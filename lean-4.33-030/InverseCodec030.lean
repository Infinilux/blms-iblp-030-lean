import OrderCodec030

namespace InverseCodec030
open IBLP IBLP.WF030 MatrixCodec030 TreeCodec030 OrderCodec030

abbrev Mat := List (List Nat)

def boundedWords (B : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | i+1 =>
    [] :: (List.range (B+1)).flatMap (fun j => (boundedWords B i).map (j::·))

theorem mem_boundedWords (B : Nat) (w : List Nat) (i : Nat)
    (hl : w.length≤i) (hs : ∀ a∈w, a≤B) : w∈boundedWords B i := by
  induction w generalizing i with
  | nil => cases i <;> simp [boundedWords]
  | cons a as ih =>
    cases i with
    | zero => simp at hl
    | succ k =>
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by have := hs a (by simp); omega),?_⟩
      exact List.mem_map.mpr ⟨as,ih k (by simp at hl;omega) (fun j m => hs j (by simp [m])),rfl⟩

theorem some_boundedWords (w : List Nat) : ∃ n, w∈boundedWords n n := by
  refine ⟨w.sum+w.length,mem_boundedWords _ _ _ (by omega) ?_⟩
  intro a mem
  have aa : a≤w.sum := by
    induction w with
    | nil => simp at mem
    | cons b bs ih =>
      simp only [List.sum_cons]
      rcases List.mem_cons.mp mem with rfl|m
      · omega
      · have h := ih m;omega
  omega

def target (M : Mat) (w : List Nat) : Option Diagram :=
  let X := run op D w
  if matrix X=M then some X else none

def findWithin (M : Mat) (B : Nat) : Option Diagram :=
  (boundedWords B B).findSome? (target M)

theorem target_ok {M : Mat} {w : List Nat} {X : Diagram} (e : target M w=some X) :
    Path D X ∧ matrix X=M := by
  change (if matrix (run op D w)=M then some (run op D w) else none)=some X at e
  split at e
  · rename_i h
    have eq := Option.some.inj e
    rw [←eq]
    exact ⟨(sound030.paths).mp ⟨w,rfl⟩,h⟩
  · contradiction

theorem findSome_ok {α β : Type} {f : α → Option β} {w : List α} {Y : β}
    (e : w.findSome? f = some Y) : ∃ a∈w, f a=some Y := by
  induction w with
  | nil => contradiction
  | cons a as ih =>
    unfold List.findSome? at e
    cases eq : f a with
    | none =>
      rw [eq] at e
      obtain ⟨b,l,h⟩ := ih e
      exact ⟨b,List.mem_cons_of_mem _ l,h⟩
    | some x =>
      rw [eq] at e
      exact ⟨a,by simp,eq.trans e⟩

theorem findWithin_ok {M : Mat} {B : Nat} {X : Diagram} (e : findWithin M B=some X) :
    Path D X ∧ matrix X=M := by
  obtain ⟨w,_,h⟩ := findSome_ok e
  exact target_ok h

theorem findEventually {M : Mat} (h : ∃ X, Path D X ∧ matrix X=M) :
    ∃ B X, findWithin M B=some X := by
  obtain ⟨X,p,h⟩ := h
  obtain ⟨w,r⟩ := sound030.paths.mpr p
  obtain ⟨B,l⟩ := some_boundedWords w
  refine ⟨B,?_⟩
  cases e : findWithin M B with
  | some Y => exact ⟨Y,rfl⟩
  | none =>
    have e := List.findSome?_eq_none_iff.mp e w l
    simp [target,r,h] at e

/-- The recursion advances the finite search radius only when every
bounded integer-list path was exhausted. A witness in Prop proves
termination, but no witness is used to compute the result. -/
def Eventual (M : Mat) (n : Nat) := ∃ B, n≤B ∧ ∃ X, findWithin M B=some X

abbrev Search (M : Mat) := { n // Eventual M n }

def advanceRel (M : Mat) (next now : Search M) : Prop :=
  next.val=now.val+1 ∧ findWithin M now.val=none

theorem discover_accessible (M : Mat) (n : Search M) {b : Nat} (le : n.val≤b)
    {X : Diagram} (s : findWithin M b=some X) : Acc (advanceRel M) n := by
  apply Acc.intro n
  intro k hk
  obtain ⟨r,none⟩ := hk
  have ne : n.val≠b := by
    intro e
    rw [e,s] at none
    contradiction
  exact discover_accessible M k (by omega) s
termination_by b-n.val

theorem discover_wellFounded (M : Mat) : WellFounded (advanceRel M) := by
  refine ⟨fun k => ?_⟩
  obtain ⟨b,le,X,eq⟩ := k.property
  exact discover_accessible _ _ le eq

local instance (M : Mat) : WellFoundedRelation (Search M) :=
  ⟨advanceRel M,discover_wellFounded M⟩

theorem advance_eventual {M : Mat} {n : Search M} (e : findWithin M n.val=none) :
    Eventual M (n.val+1) := by
  obtain ⟨b,le,X,eq⟩ := n.property
  have ne : n.val≠b := by
    intro h
    rw [h,eq] at e
    contradiction
  exact ⟨b,by omega,X,eq⟩

def seek (M : Mat) (i : Search M) : {X // Path D X ∧ matrix X=M} :=
  match h : findWithin M i.val with
  | some X => ⟨X,findWithin_ok h⟩
  | none => seek M ⟨i.val+1,advance_eventual h⟩
termination_by i
decreasing_by exact ⟨rfl,h⟩

def inverse (M : Mat) (h : ∃ X, Path D X ∧ matrix X=M) : Diagram :=
  (seek M ⟨0,by
    obtain ⟨B,X,e⟩ := findEventually h
    exact ⟨B,by omega,X,e⟩⟩).val

theorem inverse_spec (M : Mat) (h : ∃ X, Path D X ∧ matrix X=M) :
    Path D (inverse M h) ∧ matrix (inverse M h)=M :=
  (seek M _).property

theorem inverse_matrix {X : Diagram} (p : Path D X) :
    inverse (matrix X) ⟨X,p,rfl⟩=X := by
  have h := inverse_spec (matrix X) ⟨X,p,rfl⟩
  exact matrix_injective030 h.1 p h.2

theorem matrix_of_inverse (M : Mat) (h : ∃ X, Path D X ∧ matrix X=M) :
    matrix (inverse M h)=M := (inverse_spec M h).2

#print axioms InverseCodec030.inverse
#print axioms InverseCodec030.inverse_matrix
#print axioms InverseCodec030.matrix_of_inverse

end InverseCodec030
