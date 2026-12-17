import MatrixOperation030

namespace MatrixInitial030
open IBLP MatrixProgram030 MatrixCodec030 TreeCodec030 MatrixOperation030 OrderCodec030
open IBLP.WF030 hiding fs

def fullColumn (h : Nat) := h::(List.range h).reverse.map (·+1)
def triangle (n : Nat) : MatrixColumns := (List.range n).map fullColumn
def T : MatrixColumns := [[0],[1,1],[2,2,1]]
def S : MatrixColumns := [[0],[1,1],[2,2]]
def L : MatrixColumns := [[0],[1,1],[2,1],[3,3,1]]
def top : MatrixColumns := [[0],[1,1],[2,1],[3,3],[4,3],[5,5]]
def cap : MatrixColumns := top ++ [[6,5]]

variable {M N W : MatrixColumns} {X : Diagram} {n i j : Nat}

theorem root_value : matrix D=top := by decide
theorem triangle_three : triangle 3=T := by decide
theorem T0 : fs T 0=top.take 2 := by decide
theorem T1 : fs T 1=S := by decide
theorem T2 : fs T 2=S := by decide
theorem S0 : fs S 0=top.take 2 := by decide
theorem S1 : fs S 1=top.take 3 := by decide
theorem S2 : fs S 2=L := by decide
theorem L0 : fs L 0=top.take 3 := by decide
theorem L1 : fs L 1=top.take 4 := by decide
theorem L2 : fs L 2=top.take 5 := by decide
theorem L3 : fs L 3=cap := by decide
theorem cap0 : fs cap 0=top := by decide
theorem top_from_limit : [2,2,3,0].foldl fs (triangle 3)=top := by
  rw [triangle_three,List.foldl_cons,T2,List.foldl_cons,S2,List.foldl_cons,L3,
    List.foldl_cons,cap0,List.foldl_nil]

theorem rows_grow (k : K) (C : Pairs) (st : BlockState) (n : Nat) :
    st.out <+: (rows k C st n).out := by
  induction n with
  | zero => exact List.prefix_refl _
  | succ n ih =>
    rw [rows]
    exact ih.trans (List.prefix_append _ _)

theorem blocks_grow (k : K) (C : Pairs) (le : i≤j) :
    (blocks k C i).1 <+: (blocks k C j).1 := by
  induction le with
  | refl => exact List.prefix_refl _
  | @step n le ih =>
    apply ih.trans
    rw [blocks]
    exact rows_grow k C (beginBlock C (blocks k C n).1 (blocks k C n).2) _

theorem steps_grow (k : K) (pos : 0<i) (le : i≤j) : step k i <+: step k j := by
  by_cases z : Kp k k.length=0
  · simp [step,z]
  simp only [step,show i ≠ 0 by omega,show j ≠ 0 by omega,z,or_self,if_false]
  by_cases e : j=1
  · rw [show i=j by omega]
    exact List.prefix_refl _
  rw [if_neg e]
  split
  · exact (List.take_prefix _ _).trans (blocks_grow k _ (by omega))
  exact blocks_grow _ _ (by omega)

theorem drop_pre (pre : M <+: N) (n : Nat) : M.drop n <+: N.drop n := by
  obtain ⟨suffix,rfl⟩ := pre
  by_cases h : n≤M.length
  · rw [List.drop_append_of_le_length h]
    exact List.prefix_append _ _
  rw [List.drop_eq_nil_of_le (by omega : M.length≤n)]
  exact List.nil_prefix

theorem prefix_add (pre : M <+: N) (W : K) : W++M <+: W++N := by
  obtain ⟨tail,rfl⟩ := pre
  exact ⟨tail,List.append_assoc _ _ _⟩

theorem keep (M : K) (n : Nat) : M.dropLast <+: fs M n := by
  unfold fs
  split
  · exact List.prefix_refl _
  split
  · exact List.prefix_refl _
  · exact List.prefix_append _ _

theorem monotone (M : K) (le : i≤j) : fs M i <+: fs M j := by
  by_cases z : i=0
  · rw [fs,if_pos (Or.inl z)]
    exact keep _ _
  by_cases s : header M=0
  · simp [fs,s]
  rw [fs,fs,if_neg (by omega),if_neg (by omega)]
  cases readTree 1 [0] M with
  | none => exact List.prefix_refl _
  | some q =>
    apply prefix_add
    exact drop_pre (emit_prefix (steps_grow _ (by omega) le)) _

theorem strict_longer (pre : M <+: N) (ne : M≠N) : M<N := by
  obtain ⟨l,rfl⟩ := pre
  induction M with
  | nil =>
    cases l with
    | nil => contradiction
    | cons => exact List.Lex.nil
  | cons x xs ih =>
    exact List.Lex.cons (ih (fun e => ne (congrArg (List.cons x) e)))

theorem keep_strict (pre : M <+: N) (ne : M≠N) (i : Nat) : M <+: fs N i := by
  apply List.IsPrefix.trans _ (keep N i)
  rw [List.dropLast_eq_take,List.prefix_take_iff]
  have le := pre.length_le
  by_cases e : M.length=N.length
  · exact (ne (pre.eq_of_length e)).elim
  exact ⟨pre,by omega⟩

def AtOrBelow (M : MatrixColumns) := ∃ X : Diagram, Path D X ∧ matrix X=M
def Covered (M : MatrixColumns) :=
  T <+: M ∨ S <+: M ∨ L <+: M ∨ top <+: M ∨ AtOrBelow M

theorem below_prefix (pre : M <+: top) : AtOrBelow M := by
  let Y := D.take M.length
  have p : Path D Y := .ofPrefix (List.take_prefix _ _)
  refine ⟨Y,p,?_⟩
  have h := matrix_prefix_of_prefix (Path.here D) (List.take_prefix M.length D)
  rw [root_value] at h
  have l : M.length≤D.length := by
    have x := pre.length_le
    rw [←root_value,numeric_length] at x
    exact x
  have e := List.prefix_iff_eq_take.mp h
  rw [numeric_length,List.length_take,Nat.min_eq_left l] at e
  exact e.trans (List.prefix_iff_eq_take.mp pre).symm

theorem low (pre : M <+: top) : Covered M :=
  .inr (.inr (.inr (.inr (below_prefix pre))))

theorem tri_mem (n : Nat) : Covered (triangle n) := by
  by_cases h : 3≤n
  · left
    rw [←triangle_three,triangle,triangle]
    apply List.IsPrefix.map
    rw [List.prefix_iff_eq_take,List.length_range,List.take_range,Nat.min_eq_left h]
  apply low
  match n with
  | 0 => exact List.nil_prefix
  | 1 => exact List.take_prefix 1 top
  | 2 => exact List.take_prefix 2 top
  | n+3 => omega

theorem on_T (n : Nat) : Covered (fs T n) := by
  cases n with
  | zero => rw [T0];exact low (List.take_prefix _ _)
  | succ n =>
    right;left
    rw [←T1];exact monotone _ (by omega)

theorem on_S (n : Nat) : Covered (fs S n) := by
  match n with
  | 0 => rw [S0];exact low (List.take_prefix _ _)
  | 1 => rw [S1];exact low (List.take_prefix _ _)
  | n+2 =>
    right;right;left
    rw [←S2];exact monotone _ (by omega)

theorem on_L (n : Nat) : Covered (fs L n) := by
  match n with
  | 0 => rw [L0];exact low (List.take_prefix _ _)
  | 1 => rw [L1];exact low (List.take_prefix _ _)
  | 2 => rw [L2];exact low (List.take_prefix _ _)
  | n+3 =>
    right;right;right;left
    have pre : top <+: fs L 3 := by rw [L3];exact List.prefix_append _ _
    exact pre.trans (monotone _ (by omega))

theorem on_path (p : Path D X) (n : Nat) : Covered (fs (matrix X) n) :=
  .inr (.inr (.inr (.inr ⟨op X n,p.next n ((sound030.ofPath p).always n),
    (fs_matrix p n).symm⟩)))

theorem Covered.next (p : Covered M) (n : Nat) : Covered (fs M n) := by
  rcases p with p|p|p|p|⟨X,p,rfl⟩
  · by_cases e : T=M
    · rw [←e];exact on_T n
    exact .inl (keep_strict p e n)
  · by_cases e : S=M
    · rw [←e];exact on_S n
    exact .inr (.inl (keep_strict p e n))
  · by_cases e : L=M
    · rw [←e];exact on_L n
    exact .inr (.inr (.inl (keep_strict p e n)))
  · by_cases e : top=M
    · rw [←e,←root_value];exact on_path (.here D) n
    exact .inr (.inr (.inr (.inl (keep_strict p e n))))
  exact on_path p n

theorem Covered.many (c : Covered M) (ops : List Nat) : Covered (ops.foldl fs M) := by
  induction ops generalizing M with
  | nil => exact c
  | cons i is ih => exact ih (c.next i)

theorem Covered.small (p : Covered M) (le : M≤top) : AtOrBelow M := by
  change ¬top<M at le
  have nope {W : MatrixColumns} (high : top<W) (pre : W <+: M) : False := by
    by_cases e : W=M
    · exact le (e ▸ high)
    exact le (List.lt_trans high (strict_longer pre e))
  rcases p with p|p|p|p|p
  · exact (nope (by decide : top<T) p).elim
  · exact (nope (by decide : top<S) p).elim
  · exact (nope (by decide : top<L) p).elim
  · by_cases e : top=M
    · exact ⟨D,.here _,root_value.trans e⟩
    exact (le (strict_longer p e)).elim
  exact p

def IsStandard (M : MatrixColumns) := ∃ n is, List.foldl fs (triangle n) is=M

theorem matrix_standard (p : Path D X) : IsStandard (matrix X) := by
  obtain ⟨is,e⟩ := sound030.paths.mpr p
  refine ⟨3,[2,2,3,0]++is,?_⟩
  rw [List.foldl_append,top_from_limit,←root_value,fs_paths (Path.here D)]
  exact congrArg matrix e

theorem standard_below (M : MatrixColumns) :
    IsStandard M ∧ M≤top ↔ AtOrBelow M := by
  constructor
  · rintro ⟨⟨n,is,rfl⟩,le⟩
    exact ((tri_mem n).many is).small le
  rintro ⟨X,p,rfl⟩
  refine ⟨matrix_standard p,?_⟩
  change ¬top<matrix X
  rw [←root_value,matrix_lt_iff (.here _) p]
  exact path_le p

end MatrixInitial030

#print axioms MatrixInitial030.top_from_limit
#print axioms MatrixInitial030.standard_below
