import GreedyProbe030

namespace BinaryProbe030
open IBLP IBLP.WF030 TreeCodec030 OrderCodec030 GreedyProbe030 GreedyInverse030
abbrev Mat := List (List Nat)

def bisect (p : Nat → Bool) (l r : Nat) : Nat :=
  if r≤l+1 then r else
    let m := l+(r-l)/2
    if p m then bisect p l m else bisect p m r
termination_by r-l
decreasing_by all_goals omega

def MonotoneTest (p : Nat → Bool) := ∀ i j, i≤j → p i=true → p j=true

theorem least (p : Nat → Bool) (mono : MonotoneTest p) (l r : Nat) (h : l<r)
    (low : p l=false) (high : p r=true) :
    p (bisect p l r)=true ∧ ∀ j, j<bisect p l r → p j=false := by
  by_cases e : r≤l+1
  · rw [bisect,if_pos e]
    refine ⟨high,?_⟩
    intro j jh
    cases hold : p j with
    | false => rfl
    | true => have impossible := mono j l (by omega) hold
              rw [low] at impossible
              contradiction
  · rw [bisect,if_neg e]
    dsimp only
    split
    · rename_i t
      exact least p mono l (l+(r-l)/2) (by omega) low t
    · rename_i t
      apply least p mono (l+(r-l)/2) r (by omega) _ high
      cases held : p (l+(r-l)/2) <;> simp_all
termination_by r-l

def test (X : Diagram) (M : Mat) (n : Nat) : Bool :=
  decide (¬(matrix (op X n)).take M.length<M)

theorem test_mono {X T : Diagram} (p : Path D X) (q : Path D T) :
    MonotoneTest (test X (matrix T)) := by
  intro i j le hi
  change decide (¬(matrix (op X i)).take (matrix T).length<matrix T)=true at hi
  change decide (¬(matrix (op X j)).take (matrix T).length<matrix T)=true
  apply decide_eq_true
  intro contrary
  have h := (clipped_probe_correct p q j).mp contrary
  have no : ¬keys (op X i)<keys T :=
    fun u => of_decide_eq_true hi ((clipped_probe_correct p q i).mpr u)
  have pre := (sound030.ofPath p).nested le
  by_cases e : op X i=op X j
  · exact no (e.symm ▸ h)
  · exact no (List.lt_trans (strictPrefix pre e) h)

def binaryChoose (X : Diagram) (M : Mat) : Option Nat :=
  let p := test X M
  let k := M.length+2
  if p 0 then some 0 else
    if p k then some (bisect p 0 k) else none

theorem binary_choice_spec {X T : Diagram} (p : Path D X) (d : Path X T) (ne : X≠T) :
    ∃ n, binaryChoose X (matrix T)=some n ∧
      test X (matrix T) n=true ∧ ∀ j, j<n → test X (matrix T) j=false := by
  have ample := threshold_at_length_bound (sound030.ofPath p) d ne
  have k : (matrix T).length=T.length := List.length_map _
  have high : test X (matrix T) ((matrix T).length+2)=true := by
    rw [k,test]
    exact decide_eq_true (fun e => ample ((clipped_probe_correct p (p.trans d) _).mp e))
  unfold binaryChoose
  dsimp only
  cases lo : test X (matrix T) 0 with
  | true => exact ⟨0,by simp,lo,by omega⟩
  | false =>
    refine ⟨bisect (test X (matrix T)) 0 ((matrix T).length+2),by simp [high],?_⟩
    exact least _ (test_mono p (p.trans d)) _ _ (by omega) lo high

theorem binary_choice_eq {X T : Diagram} (p : Path D X) (d : Path X T) (ne : X≠T) :
    binaryChoose X (matrix T)=choose X (matrix T) := by
  obtain ⟨i,bi,yes,no⟩ := binary_choice_spec p d ne
  cases c : choose X (matrix T) with
  | none => exact False.elim (choose_nonempty p d ne c)
  | some n =>
    obtain ⟨testN,j,range,eq,early⟩ := List.find?_eq_some_iff_getElem.mp c
    have E : j=n := by simpa using eq
    subst j
    have noN : ∀ m, m<n → test X (matrix T) m=false := by
      intro m hm
      simpa [test,List.getElem_range] using early m hm
    have iy : i=n := by
      rcases Nat.lt_trichotomy i n with l|e|l
      · have impossible := noN i l
        rw [yes] at impossible
        contradiction
      · exact e
      · have late := no n l
        change test X (matrix T) n=true at testN
        rw [testN] at late
        contradiction
    rw [bi,iy]

theorem candidate_choice_eq {M : Mat} (x : Candidate M) (h : matrix x.val.val≠M) :
    binaryChoose x.val.val M = choose x.val.val M := by
  obtain ⟨T,d,e⟩ := x.property
  have ne : x.val.val≠T := fun k => h (k ▸ e)
  have sel := binary_choice_eq x.val.property d ne
  conv => lhs;arg 2; rw [←e]
  conv => rhs;arg 2; rw [←e]
  exact sel

local instance (M : Mat) : WellFoundedRelation (Candidate M) :=
  ⟨growsCloser,InvImage.wf Subtype.val wf030⟩

def binaryRecover (M : Mat) (x : Candidate M) : {X // Path D X ∧ matrix X=M} :=
  if h : matrix x.val.val=M then
    ⟨x.val.val,x.val.property,h⟩
  else
    match e : binaryChoose x.val.val M with
    | none => False.elim (choose_candidate_some h ((candidate_choice_eq x h).symm.trans e))
    | some n =>
      binaryRecover M 
        ⟨⟨op x.val.val n,x.val.property.next n ((sound030.ofPath x.val.property).always n)⟩,
        choose_candidate_next h ((candidate_choice_eq x h).symm.trans e)⟩
termination_by x
decreasing_by exact choose_candidate_shrinks h

def fromMatrix (M : Mat) (h : ∃ X, Path D X ∧ matrix X=M) : Diagram :=
  (binaryRecover M ⟨⟨D,Path.here _⟩,h⟩).val

theorem fromMatrix_spec (M : Mat) (h : ∃ X, Path D X ∧ matrix X=M) :
    Path D (fromMatrix M h) ∧ matrix (fromMatrix M h)=M :=
  (binaryRecover M _).property

theorem fromMatrix_inverse {X : Diagram} (p : Path D X) :
    fromMatrix (matrix X) ⟨X,p,rfl⟩=X := by
  have q := fromMatrix_spec (matrix X) ⟨X,p,rfl⟩
  exact matrix_injective030 q.1 p q.2

#print axioms BinaryProbe030.fromMatrix
#print axioms BinaryProbe030.fromMatrix_inverse
#print axioms BinaryProbe030.least
#print axioms BinaryProbe030.binary_choice_eq
end BinaryProbe030

namespace PrefixProbe030
open IBLP IBLP.WF030 TreeCodec030 OrderCodec030 GreedyProbe030

theorem matrix_take {X : Diagram} (p : Path D X) (n : Nat) :
    matrix (X.take n)=(matrix X).take n := by
  have pre := matrix_prefix_of_prefix p (List.take_prefix n X)
  have h := List.prefix_iff_eq_take.mp pre
  rw [show (matrix (X.take n)).length=min n X.length by simp [matrix]] at h
  by_cases a : n≤X.length
  · rwa [Nat.min_eq_left a] at h
  · have z : X.length≤n := by omega
    rw [Nat.min_eq_right z] at h
    have l : (matrix X).length=X.length := List.length_map _
    rw [←l,List.take_length] at h
    rw [h,List.take_of_length_le (by omega)]

theorem matrix_prefix_iff {X Y : Diagram} (p : Path D X) (q : Path D Y) :
    matrix X <+: matrix Y ↔ X <+: Y := by
  constructor
  · intro pref
    have ly : (matrix X).length=X.length := List.length_map _
    have e := List.prefix_iff_eq_take.mp pref
    rw [ly,←matrix_take q] at e
    have r := matrix_injective030 p (q.trans (Path.ofPrefix (List.take_prefix _ _))) e
    rw [r]
    exact List.take_prefix _ _
  · exact matrix_prefix_of_prefix q

theorem less_trim_at_mismatch {α : Type} [LT α] (T X : List α) (r : Nat)
    (a : r<T.length) (b : r<X.length) (h : T.take r=X.take r)
    (m : T[r]<X[r]) : T<X.take (r+1) := by
  induction r generalizing T X with
  | zero =>
    cases T with
    | nil => contradiction
    | cons t ts =>
      cases X with
      | nil => contradiction
      | cons x xs =>
        exact List.Lex.rel m
  | succ r ih =>
    cases T with
    | nil => contradiction
    | cons t ts =>
      cases X with
      | nil => contradiction
      | cons x xs =>
        simp only [List.take_succ_cons,List.cons.injEq] at h
        rcases h with ⟨rfl,h⟩
        change t::ts<t::xs.take (r+1)
        exact List.Lex.cons (ih ts xs (by simpa using a) (by simpa using b) h m)

theorem trim_keeps_target {X T : Diagram} (p : Path D X) (q : Path D T)
    (r : Nat) (a : r<(matrix T).length) (b : r<(matrix X).length)
    (h : (matrix T).take r=(matrix X).take r)
    (m : (matrix T)[r]<(matrix X)[r]) :
    Path (X.take (r+1)) T := by
  have p' := p.trans (Path.ofPrefix (List.take_prefix (r+1) X))
  have lt := less_trim_at_mismatch (matrix T) (matrix X) r a b h m
  rw [←matrix_take p] at lt
  have lower := (matrix_lt_iff q p').mp lt
  exact ((sound030.ofPath p').down ((sound030.order q p').mpr lower)).1

#print axioms PrefixProbe030.matrix_prefix_iff
#print axioms PrefixProbe030.trim_keeps_target
end PrefixProbe030
