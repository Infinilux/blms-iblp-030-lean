import TreeCodec030

namespace OrderCodec030
open IBLP IBLP.WF030 MatrixCodec030 TreeCodec030 RawColumnBridge RawStackBridge PullStackBridge

theorem key_as_selected {r : Line} {n : Nat} (sh : Shape r n) :
    r.key=n::(selected r).reverse := by
  obtain ⟨xs,e⟩ := getLastHead sh.rightLast
  have min : r.pts.take 1=[r.minPt] := by
    cases t : r.pts with
    | nil =>
      have l := sh.longer
      simp [t] at l
    | cons a as => simp [Line.minPt,Line.atN,t]
  change r.rights.reverse++r.pts.take 1 = _
  simp [e,min,selected,List.reverse_append]

theorem physical_injective030 {X Y : Diagram} (p : Path D X) (q : Path D Y)
    (e : physical X=physical Y) : X=Y := by
  apply sound030.unique p q
  have lengths : X.length=Y.length := by
    have := congrArg List.length e
    simpa [physical] using this
  apply List.ext_getElem (by simpa [keys] using lengths)
  intro j hx hy
  have lx : j<X.length := by simpa [keys] using hx
  have ly : j<Y.length := by simpa [keys] using hy
  have same := congrArg (fun (a : List (List Nat)) => a[j]?) e
  simp only [physical,List.getElem?_map,List.getElem?_eq_getElem lx,List.getElem?_eq_getElem ly,
    Option.map_some,Option.some.injEq] at same
  have a := (sound030.ofPath p).rows (j+1) (by omega) lx
  have b := (sound030.ofPath q).rows (j+1) (by omega) ly
  simp only [keys,List.getElem_map]
  rw [←line_at_succ lx,←line_at_succ ly,
    key_as_selected a,key_as_selected b,line_at_succ lx,line_at_succ ly,same]

theorem matrix_injective030 {X Y : Diagram} (p : Path D X) (q : Path D Y)
    (e : matrix X=matrix Y) : X=Y := by
  apply physical_injective030 p q
  have t := matrix_tree_pairs p
  rw [e,matrix_tree_pairs q,Option.some.injEq,Prod.mk.injEq] at t
  exact t.1.symm

theorem parent_prefix {X Y : Diagram} (pref : X <+: Y) (nz : 0<X.length) {i : Nat}
    (hi : i≤X.length) : parent X i=parent Y i := by
  cases i with
  | zero =>
    rw [zero_father,zero_father]
    exact congrArg Line.father (lineInitial pref nz (by omega)).symm
  | succ i => exact congrArg Line.father (lineInitial pref hi (by omega)).symm

theorem anc_move {g h : Nat → Nat} {x y l : Nat} (a : RawStackBridge.Anc g x y)
    (le : y≤l) (e : ∀ z, z≤l → g z=h z) :
    RawStackBridge.Anc h x y := by
  induction a with
  | refl => exact .refl
  | @step z dec earlier ih =>
    have h := e z le
    exact .step (h ▸ dec) (h ▸ ih (by omega))

theorem same_prefix_parents {X Y : Diagram} {j : Nat} (x : j<X.length) (y : j<Y.length)
    (e : X.take j=Y.take j) (s : Sound X) (t : Sound Y) : ∀ i, i≤j → parent X i=parent Y i := by
  intro i hi
  by_cases k : 0<j
  · have nz : 0<(X.take j).length := by simp [Nat.min_eq_left (Nat.le_of_lt x),k]
    have h : i≤(X.take j).length := by simp [Nat.min_eq_left (Nat.le_of_lt x),hi]
    exact ((parent_prefix (List.take_prefix _ _) nz h).symm).trans
      (e ▸ parent_prefix (List.take_prefix _ _) (e ▸ nz) (e ▸ h))
  · have z : i=0 := by omega
    subst i
    have a : parent X 0=0 := by
      rw [zero_father]
      have w := (s.rows 1 (by omega) (by omega)).left
      change parent X 1<1 at w
      omega
    have b : parent Y 0=0 := by
      rw [zero_father]
      have w := (t.rows 1 (by omega) (by omega)).left
      change parent Y 1<1 at w
      omega
    exact a.trans b.symm


theorem depth_lt_iff {P : Nat → Nat} {a b top : Nat}
    (ax : RawStackBridge.Anc P a top) (bx : RawStackBridge.Anc P b top) :
    H P a < H P b ↔ a<b := by
  refine ⟨?_,same_depth_at_most ax bx⟩
  intro h
  rcases Nat.lt_trichotomy a b with l|e|l
  · exact l
  · rw [e] at h;omega
  · have := same_depth_at_most bx ax l
    omega

theorem depth_eq_iff {P : Nat → Nat} {a b top : Nat}
    (ax : RawStackBridge.Anc P a top) (bx : RawStackBridge.Anc P b top) :
    H P a=H P b ↔ a=b := by
  refine ⟨?_,congrArg _⟩
  intro h
  rcases Nat.lt_trichotomy a b with l|e|l
  · have := same_depth_at_most ax bx l
    omega
  · exact e
  · have := same_depth_at_most bx ax l
    omega

theorem mapped_lex {P : Nat → Nat} {top : Nat} (δ : Nat) (xs ys : List Nat)
    (hx : ∀ a∈xs, RawStackBridge.Anc P a top)
    (hy : ∀ a∈ys, RawStackBridge.Anc P a top) :
    (xs.map (fun x => H P x+δ)) < (ys.map (fun x => H P x+δ)) ↔ xs<ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons a as ih =>
    cases ys with
    | nil => simp
    | cons b bs =>
      have A := hx a (by simp)
      have B := hy b (by simp)
      have dl : H P a+δ<H P b+δ ↔ a<b :=
        (by omega : H P a+δ<H P b+δ ↔ H P a<H P b).trans (depth_lt_iff A B)
      have de : H P a+δ=H P b+δ ↔ a=b :=
        (by omega : H P a+δ=H P b+δ ↔ H P a=H P b).trans (depth_eq_iff A B)
      simp only [List.map_cons,List.cons_lt_cons_iff,dl,de,
        ih bs (fun x h => hx x (by simp [h])) (fun x h => hy x (by simp [h]))]

theorem encode_order {P : Nat → Nat} {top : Nat} {xs ys : List Nat}
    (hx : ∀ a∈xs, RawStackBridge.Anc P a top)
    (hy : ∀ a∈ys, RawStackBridge.Anc P a top) :
    encodeColumn P xs < encodeColumn P ys ↔ xs.reverse<ys.reverse := by
  have wx : ∀ a∈xs.reverse, RawStackBridge.Anc P a top :=
    fun a h => hx a (List.mem_reverse.mp h)
  have wy : ∀ a∈ys.reverse, RawStackBridge.Anc P a top :=
    fun a h => hy a (List.mem_reverse.mp h)
  unfold encodeColumn
  cases ex : xs.reverse with
  | nil => cases ey : ys.reverse <;> simp
  | cons a as =>
    cases ey : ys.reverse with
    | nil => simp
    | cons b bs =>
      rw [ex] at wx
      rw [ey] at wy
      have A := wx a (by simp)
      have B := wy b (by simp)
      simp only [List.cons_lt_cons_iff,depth_lt_iff A B,depth_eq_iff A B,
        mapped_lex 1 as bs (fun x h => wx x (by simp [h])) (fun x h => wy x (by simp [h]))]

theorem encode_eq {P : Nat → Nat} {top : Nat} {xs ys : List Nat}
    (nx : xs ≠ []) (ny : ys ≠ [])
    (hx : ∀ a∈xs, RawStackBridge.Anc P a top)
    (hy : ∀ a∈ys, RawStackBridge.Anc P a top) :
    encodeColumn P xs=encodeColumn P ys ↔ xs=ys := by
  constructor
  · intro h
    have a := encode_then_tree nx hx
    rw [h,encode_then_tree ny hy,Option.some.injEq] at a
    exact a.symm
  · rintro rfl; rfl

theorem encode_change_parent {X Y : Diagram} {j : Nat} (x : j<X.length) (y : j<Y.length)
    (e : X.take j=Y.take j) (s : Sound X) (t : Sound Y) :
    let r := line Y (j+1)
    projectColumn Y r = encodeColumn (parent X) (selected r) := by
  let r := line Y (j+1)
  have sh : Shape r (j+1) := t.rows (j+1) (by omega) y
  have agree := same_prefix_parents x y e s t
  have dep : ∀ a∈selected r, H (parent Y) a=H (parent X) a := by
    intro a ha
    have old := selected_old sh ha
    unfold H
    rw [local_pointer_transport (fun i h => (agree i (by omega)).symm)]
  change encodeColumn (parent Y) (selected r) = _
  unfold encodeColumn
  cases e : (selected r).reverse with
  | nil => rfl
  | cons a as =>
    have dep' : ∀ b∈a::as, H (parent Y) b=H (parent X) b := by
      intro b h
      apply dep
      rw [←e,List.mem_reverse] at h
      exact h
    change H (parent Y) a::_=H (parent X) a::_
    rw [dep' a (by simp)]
    congr 1
    exact List.map_congr_left (fun b h => congrArg (·+1) (dep' b (by simp [h])))

theorem local_equivalence {X Y : Diagram} {j : Nat} (x : j<X.length) (y : j<Y.length)
    (e : X.take j=Y.take j) (s : Sound X) (t : Sound Y) :
    let u := line X (j+1)
    let v := line Y (j+1)
    (projectColumn X u < projectColumn Y v ↔ u.key<v.key) ∧
    (projectColumn X u = projectColumn Y v ↔ u.key=v.key) := by
  let u := line X (j+1)
  let v := line Y (j+1)
  have sx : Shape u (j+1) := s.rows (j+1) (by omega) x
  have sy : Shape v (j+1) := t.rows (j+1) (by omega) y
  have a := selected_live s x
  have b : ∀ z∈selected v, RawStackBridge.Anc (parent X) z j := by
    intro z m
    exact anc_move (selected_live t y z m) (Nat.le_refl _) 
      (fun i hi => (same_prefix_parents x y e s t i hi).symm)
  change (_ < projectColumn Y v ↔ _<_) ∧ (_=projectColumn Y v ↔ _=_)
  rw [encode_change_parent x y e s t,key_as_selected sx,key_as_selected sy]
  change (encodeColumn (parent X) (selected u) < encodeColumn (parent X) (selected v) ↔
    (j+1)::(selected u).reverse < (j+1)::(selected v).reverse) ∧
    (encodeColumn (parent X) (selected u) = encodeColumn (parent X) (selected v) ↔
    (j+1)::(selected u).reverse = (j+1)::(selected v).reverse)
  rw [encode_order a b,encode_eq (selected_nonempty _) (selected_nonempty _) a b]
  simp [u]


theorem matrix_prefix_of_prefix {X Y : Diagram} (p : Path D Y) (pref : X <+: Y) :
    matrix X <+: matrix Y := by
  have t := sound030.ofPath p
  have s := t.prefix pref
  have le := pref.length_le
  refine List.prefix_iff_getElem.mpr ⟨by simpa [matrix] using le,?_⟩
  intro j lt
  have x : j<X.length := by simpa [matrix] using lt
  have y : j<Y.length := by omega
  have eq : X.take j=Y.take j := by
    obtain ⟨rest,rfl⟩ := pref
    exact (List.take_append_of_le_length (by omega)).symm
  have same := lineInitial pref (i:=j+1) (by omega) (by omega)
  simp only [matrix,List.getElem_map]
  rw [←line_at_succ x,←line_at_succ y,←same]
  exact (encode_change_parent x y eq s t).symm

theorem extend_prefix {X Y : Diagram} (p : Path D X) (q : Path D Y)
    {j : Nat} (x : j<X.length) (y : j<Y.length) (e : X.take j=Y.take j)
    (k : (line X (j+1)).key=(line Y (j+1)).key) :
    X.take (j+1)=Y.take (j+1) := by
  apply sound030.unique (p.trans (Path.ofPrefix (List.take_prefix _ _)))
    (q.trans (Path.ofPrefix (List.take_prefix _ _)))
  rw [List.take_succ_eq_append_getElem x,List.take_succ_eq_append_getElem y]
  unfold keys
  rw [e,List.map_append,List.map_append,List.map_singleton,List.map_singleton,
    ←line_at_succ x,←line_at_succ y,k]

theorem drop_line_key {X : Diagram} (j : Nat) (x : j<X.length) (f : Line → List Nat) :
    (X.map f).drop j=f (line X (j+1))::(X.map f).drop (j+1) := by
  rw [List.drop_eq_getElem_cons (by simpa using x : j<(X.map f).length),
    List.getElem_map,line_at_succ x]

theorem suffix_order {X Y : Diagram} (p : Path D X) (q : Path D Y) (j : Nat)
    (e : X.take j=Y.take j) :
    (matrix X).drop j<(matrix Y).drop j ↔ (keys X).drop j<(keys Y).drop j := by
  by_cases x : j<X.length
  · by_cases y : j<Y.length
    · have z := local_equivalence x y e (sound030.ofPath p) (sound030.ofPath q)
      change (_<_ ↔ _<_) ∧ (_=_ ↔ _=_) at z
      unfold matrix keys
      rw [drop_line_key j x (projectColumn X),drop_line_key j y (projectColumn Y),
        drop_line_key j x Line.key,drop_line_key j y Line.key,List.cons_lt_cons_iff,
        List.cons_lt_cons_iff,z.1,z.2]
      refine or_congr Iff.rfl ?_
      refine and_congr_right (fun k => ?_)
      exact suffix_order p q (j+1) (extend_prefix p q x y e k)
    · unfold matrix keys
      rw [List.drop_eq_nil_of_le (by simpa using (show Y.length≤j by omega) :
          (Y.map (projectColumn Y)).length≤j),
        List.drop_eq_nil_of_le (by simpa using (show Y.length≤j by omega) :
          (Y.map Line.key).length≤j)]
      simp
  · unfold matrix keys
    rw [List.drop_eq_nil_of_le (by simpa using (show X.length≤j by omega) :
      (X.map (projectColumn X)).length≤j),
      List.drop_eq_nil_of_le (by simpa using (show X.length≤j by omega) :
      (X.map Line.key).length≤j)]
    by_cases y : j<Y.length
    · rw [drop_line_key j y (projectColumn Y),drop_line_key j y Line.key]
      simp
    · rw [List.drop_eq_nil_of_le (by simpa using (show Y.length≤j by omega) :
          (Y.map (projectColumn Y)).length≤j),
        List.drop_eq_nil_of_le (by simpa using (show Y.length≤j by omega) :
          (Y.map Line.key).length≤j)]
termination_by X.length-j

theorem matrix_lt_iff {X Y : Diagram} (p : Path D X) (q : Path D Y) :
    matrix X < matrix Y ↔ keys X < keys Y := by
  simpa using suffix_order p q 0 rfl

#print axioms OrderCodec030.matrix_lt_iff
#print axioms OrderCodec030.matrix_injective030
#print axioms OrderCodec030.matrix_prefix_of_prefix

end OrderCodec030
