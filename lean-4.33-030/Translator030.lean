import InverseCodec030
import MatrixInitial030

/-!
# Strict and closed BLMS/iBLP correspondence through I[0][3][0]

The theorem concerns the mathematical, unbounded DEN2 operation IBLP.op
and the independent numeric finite BLMS operation MatrixOperation030.fs.
Both standard domains are defined from their respective global limits.
There is no assumed candidate relation on rows or paths in the main
isomorphism, and equality of iBLP outputs compares the full rows,
including periods and marks, not just their projected short keys.
-/
namespace Translator030

open IBLP MatrixProgram030 MatrixCodec030 TreeCodec030 MatrixOperation030 OrderCodec030
open MatrixInitial030 InverseCodec030
open IBLP.WF030 hiding fs
set_option autoImplicit false

abbrev I := {X : Diagram // Standard X ∧ toShort X < toShort (fromLimit 0 [3,0])}
abbrev M := {A : MatrixColumns // IsStandard A ∧ A < top}

theorem source (x : I) : Path D x.val := by
  have h := x.property.2
  simp only [at030,short_eq] at h
  exact (initial030 _).mp ⟨x.property.1,List.le_of_lt h⟩

theorem target (a : M) : AtOrBelow a.val :=
  (standard_below _).mp ⟨a.property.1,List.le_of_lt a.property.2⟩

theorem forward_ok (x : I) : IsStandard (matrix x.val) ∧ matrix x.val < top := by
  have p := source x
  refine ⟨matrix_standard p,?_⟩
  rw [←root_value,matrix_lt_iff p (.here _)]
  simpa only [at030,short_eq] using x.property.2

theorem backward_ok (a : M) :
    Standard (inverse a.val (target a)) ∧
    toShort (inverse a.val (target a)) < toShort (fromLimit 0 [3,0]) := by
  have h := inverse_spec a.val (target a)
  refine ⟨(fromD h.1).1,?_⟩
  rw [at030,short_eq,short_eq,←matrix_lt_iff h.1 (.here _),h.2,root_value]
  exact a.property.2

/-- Numerical projection and a terminating inverse on the entire strict cut. -/
def forward (x : I) : M := ⟨matrix x.val,forward_ok x⟩
def backward (a : M) : I := ⟨inverse a.val (target a),backward_ok a⟩

theorem backward_forward (x : I) : backward (forward x)=x := by
  apply Subtype.ext
  exact inverse_matrix (source x)

theorem forward_backward (a : M) : forward (backward a)=a := by
  apply Subtype.ext
  exact matrix_of_inverse a.val (target a)

theorem increasing (x y : I) :
    (forward x).val < (forward y).val ↔ toShort x.val < toShort y.val := by
  simp only [short_eq]
  exact matrix_lt_iff (source x) (source y)

theorem decreasing_back (a b : M) :
    toShort (backward a).val < toShort (backward b).val ↔ a.val < b.val := by
  rw [←increasing,forward_backward,forward_backward]

theorem child_ok (x : I) (n : Nat) :
    Standard (op x.val n) ∧ toShort (op x.val n) < toShort (fromLimit 0 [3,0]) := by
  have p := source x
  have s := sound030.ofPath p
  refine ⟨(fromD (p.next n (s.always _))).1,?_⟩
  by_cases empty : x.val=[]
  · have e : op x.val n=x.val := by
      rw [empty,op]
      split
      · rfl
      · rename_i h; exact (h (.inr rfl)).elim
    rw [e]
    exact x.property.2
  have h := x.property.2
  rw [short_eq] at h
  rw [short_eq]
  exact List.lt_trans (s.smaller empty n) h

def iChild (x : I) (n : Nat) : I := ⟨op x.val n,child_ok x n⟩

theorem child_commutes (x : I) (n : Nat) :
    fs (forward x).val n=(forward (iChild x n)).val :=
  fs_matrix (source x) n

theorem matrix_child_ok (a : M) (n : Nat) :
    IsStandard (fs a.val n) ∧ fs a.val n < top := by
  have c := child_commutes (backward a) n
  rw [forward_backward] at c
  rw [c]
  exact (forward (iChild (backward a) n)).property

def mChild (a : M) (n : Nat) : M := ⟨fs a.val n,matrix_child_ok a n⟩

theorem forward_step (x : I) (n : Nat) : forward (iChild x n)=mChild (forward x) n :=
  Subtype.ext (child_commutes x n).symm

theorem backward_step (a : M) (n : Nat) : backward (mChild a n)=iChild (backward a) n := by
  have r := forward_step (backward a) n
  rw [forward_backward] at r
  rw [←r,backward_forward]

theorem forward_path (x : I) (ops : List Nat) :
    forward (ops.foldl iChild x)=ops.foldl mChild (forward x) := by
  induction ops generalizing x with
  | nil => rfl
  | cons n ns ih => rw [List.foldl_cons,List.foldl_cons,ih,forward_step]

theorem backward_path (a : M) (ops : List Nat) :
    backward (ops.foldl mChild a)=ops.foldl iChild (backward a) := by
  induction ops generalizing a with
  | nil => rfl
  | cons n ns ih => rw [List.foldl_cons,List.foldl_cons,ih,backward_step]

theorem matrix_wellFounded : WellFounded (fun a b : M => a.val < b.val) := by
  apply Subrelation.wf _ (InvImage.wf backward iblp030_strict)
  intro a b lt
  exact (decreasing_back a b).mpr lt

/-- Independent source and target definitions, both inverses, strict
order and all index strings. No blanket compatibility premise. -/
theorem strict_isomorphism :
    (∀ x : I, backward (forward x)=x) ∧
    (∀ a : M, forward (backward a)=a) ∧
    (∀ x y : I, (forward x).val < (forward y).val ↔ toShort x.val < toShort y.val) ∧
    (∀ x : I, ∀ ops : List Nat, forward (ops.foldl iChild x)=ops.foldl mChild (forward x)) ∧
    (∀ a : M, ∀ ops : List Nat, backward (ops.foldl mChild a)=ops.foldl iChild (backward a)) :=
  ⟨backward_forward,forward_backward,increasing,forward_path,backward_path⟩

/-- Including the six-row endpoint: arbitrary paths commute as well. -/
theorem endpoint (ops : List Nat) :
    ops.foldl fs ([2,2,3,0].foldl fs (triangle 3)) =
      matrix (ops.foldl op (fromLimit 0 [3,0])) := by
  rw [top_from_limit,←root_value,at030,fs_paths (Path.here D)]

theorem closed_unique (a : MatrixColumns) :
    (IsStandard a ∧ a≤top) ↔
      ∃ X : Diagram, Standard X ∧ toShort X≤toShort (fromLimit 0 [3,0]) ∧ matrix X=a ∧
        ∀ Y : Diagram, Standard Y → toShort Y≤toShort (fromLimit 0 [3,0]) → matrix Y=a → X=Y := by
  simp only [short_eq,at030]
  rw [standard_below]
  constructor
  · rintro ⟨X,p,rfl⟩
    have h := (initial030 X).mpr p
    refine ⟨X,h.1,h.2,rfl,?_⟩
    intro Y ys yl eq
    exact matrix_injective030 p ((initial030 Y).mp ⟨ys,yl⟩) eq.symm
  rintro ⟨X,s,l,e,_⟩
  exact ⟨X,(initial030 X).mp ⟨s,l⟩,e⟩

end Translator030

#check Translator030.strict_isomorphism
#check Translator030.endpoint
#check Translator030.closed_unique

#print axioms Translator030.forward
#print axioms Translator030.backward
#print axioms Translator030.forward_step
#print axioms Translator030.backward_step
#print axioms Translator030.strict_isomorphism
#print axioms Translator030.endpoint
#print axioms Translator030.closed_unique
#print axioms Translator030.matrix_wellFounded
