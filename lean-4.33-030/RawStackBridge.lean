import Std
namespace RawStackBridge

/-- A literal ancestor stack: follow real decreasing father pointers,
then list the active chain from oldest to newest. -/
def liveFuel (parent : Nat → Nat) : Nat → Nat → List Nat
  | 0,x => [x]
  | fuel+1,x => if parent x<x then liveFuel parent fuel (parent x) ++ [x] else [x]

def live (parent : Nat → Nat) (x : Nat) := liveFuel parent x x
def H (parent : Nat → Nat) (x : Nat) := (live parent x).length-1

theorem no_fuel_effect {parent : Nat → Nat} {x fuel more : Nat}
    (ok : x≤fuel) (ok' : x≤more) :
    liveFuel parent fuel x = liveFuel parent more x := by
  induction fuel generalizing x more with
  | zero =>
    have h : x=0 := by omega
    subst x
    cases more <;> simp [liveFuel]
  | succ fuel ih =>
    cases more with
    | zero =>
      have h : x=0 := by omega
      subst x
      simp [liveFuel]
    | succ more =>
      by_cases w : parent x<x
      · simp [liveFuel,w,ih (by omega : parent x≤fuel) (by omega : parent x≤more)]
      · simp [liveFuel,w]

theorem live_step {parent : Nat → Nat} {x : Nat} (dec : parent x<x) :
    live parent x = live parent (parent x) ++ [x] := by
  unfold live
  cases x with
  | zero => omega
  | succ n =>
    simp only [liveFuel,if_pos dec]
    rw [no_fuel_effect (by omega : parent (n+1)≤n) (Nat.le_refl _)]

theorem liveFuel_ne_nil (parent : Nat → Nat) (fuel x : Nat) :
    liveFuel parent fuel x ≠ [] := by
  cases fuel <;> simp [liveFuel]
  split <;> simp

theorem live_step_depth {parent : Nat → Nat} {x : Nat} (dec : parent x<x) :
    H parent x = H parent (parent x)+1 := by
  have non := liveFuel_ne_nil parent (parent x) (parent x)
  have pos : 0<(live parent (parent x)).length := by
    cases e : live parent (parent x) with
    | nil => exact False.elim (non e)
    | cons a as => simp
  unfold H
  rw [live_step dec]
  simp
  omega

theorem liveFuel_le {parent : Nat → Nat} {x fuel z : Nat}
    (h : z∈liveFuel parent fuel x) : z≤x := by
  induction fuel generalizing x with
  | zero =>
    have e : z=x := by simpa [liveFuel] using h
    omega
  | succ n ih =>
    by_cases dec : parent x<x
    · simp only [liveFuel,if_pos dec,List.mem_append,List.mem_singleton] at h
      exact h.elim (fun h => Nat.le_trans (ih h) (Nat.le_of_lt dec)) (fun e => by omega)
    · have e : z=x := by simpa [liveFuel,dec] using h
      omega

theorem liveFuel_sorted (parent : Nat → Nat) (fuel x : Nat) :
    (liveFuel parent fuel x).Pairwise (·<·) := by
  induction fuel generalizing x with
  | zero => simp [liveFuel]
  | succ n ih =>
    by_cases l : parent x<x
    · simp only [liveFuel,if_pos l,List.pairwise_append]
      refine ⟨ih _,by simp,?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      exact hb ▸ Nat.lt_of_le_of_lt (liveFuel_le ha) l
    · simp [liveFuel,l]

theorem live_has_self {parent : Nat → Nat} {x : Nat} :
    (live parent x).getLast?=some x := by
  unfold live
  cases x with
  | zero => rfl
  | succ n => simp [liveFuel]; split <;> simp

inductive Anc (parent : Nat → Nat) (x : Nat) : Nat → Prop where
  | refl : Anc parent x x
  | step {y} : parent y<y → Anc parent x (parent y) → Anc parent x y

theorem ancestor_stack_prefix {parent : Nat → Nat} {x y : Nat}
    (a : Anc parent x y) : live parent x <+: live parent y := by
  induction a with
  | refl => exact List.prefix_refl _
  | step dec _ ih => rw [live_step dec]; exact ih.trans (List.prefix_append _ _)

theorem ancestor_live_at {parent : Nat → Nat} {x y : Nat} (a : Anc parent x y) :
    (live parent y)[H parent x]?=some x := by
  have q := ancestor_stack_prefix a
  obtain ⟨tail,e⟩ := q
  rw [← e]
  unfold H
  have ne : live parent x ≠ [] := liveFuel_ne_nil _ _ _
  have pos : 0<(live parent x).length := List.length_pos_iff.mpr ne
  rw [List.getElem?_append_left (by omega),← List.getLast?_eq_getElem?,live_has_self]

theorem same_depth_at_most {parent : Nat → Nat} {x y top : Nat}
    (a : Anc parent x top) (b : Anc parent y top) (lt : x<y) :
    H parent x < H parent y := by
  obtain ⟨h1,e1⟩ := List.getElem?_eq_some_iff.mp (ancestor_live_at a)
  obtain ⟨h2,e2⟩ := List.getElem?_eq_some_iff.mp (ancestor_live_at b)
  rcases Nat.lt_trichotomy (H parent x) (H parent y) with l|l|l
  · exact l
  · have eq : (live parent top)[H parent x]=(live parent top)[H parent y] := by simp [l]
    omega
  · have p : (live parent top).Pairwise (·<·) := liveFuel_sorted parent top top
    have o := (List.pairwise_iff_getElem.mp p) _ _ h2 h1 l
    rw [e1,e2] at o
    omega

/-- The local band specified by actual increasing father edges has
exact depth difference, with no reference to the original proof labels. -/
theorem successive_depth_formula {parent f : Nat → Nat} {n : Nat}
    (chain : ∀ j, j<n → f j<f (j+1) ∧ parent (f (j+1))=f j) :
    ∀ j, j≤n → H parent (f j)=H parent (f 0)+j := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨o,p⟩ := chain j (by omega)
    have next := live_step_depth (parent:=parent) (x:=f (j+1)) (by rw [p];exact o)
    rw [p,ih (by omega),Nat.add_assoc] at next
    exact next

theorem ancestor_le {p : Nat → Nat} {x y : Nat} (a : Anc p x y) : x≤y := by
  induction a with
  | refl => exact Nat.le_refl _
  | step dec _ ih => omega

theorem ancestor_comparable {p : Nat → Nat} {x y t : Nat}
    (a : Anc p x t) (b : Anc p y t) (ord : x≤y) : Anc p x y := by
  induction b with
  | refl => exact a
  | @step t dec bt ih =>
    have yy := ancestor_le bt
    have l : x<t := by omega
    cases a with
    | refl => omega
    | step _ prev => exact ih prev

theorem consecutive_live_parent {p : Nat → Nat} {base top : Nat}
    (a : Anc p base top) (b : Anc p (base+1) top) : p (base+1)=base := by
  have ab := ancestor_comparable a b (by omega)
  cases ab with
  | step dec prev =>
    have l := ancestor_le prev
    omega

theorem consecutive_live_depths {p : Nat → Nat} {base top size : Nat}
    (a : ∀ j, j≤size → Anc p (base+j) top) :
      ∀ j, j≤size → H p (base+j)=H p base+j := by
  have e : ∀ j, j<size → base+j < base+(j+1) ∧ p (base+(j+1))=base+j := by
    intro j l
    refine ⟨by omega,?_⟩
    rw [← Nat.add_assoc]
    exact consecutive_live_parent (a j (by omega)) (by simpa [Nat.add_assoc] using a (j+1) (by omega))
  simpa only [Nat.add_zero] using successive_depth_formula e

theorem root_is_zero_address (parent : Nat → Nat) : live parent 0=[0] := rfl

/-- The JavaScript code first truncates live to the physical parent's
depth plus one, then appends the just-created physical index. Under a
real preserved ancestor edge this gives *exactly* the next raw stack. -/
theorem js_append_exact {parent : Nat → Nat} {prior child : Nat}
    (dec : parent child<child)
    (inOld : Anc parent (parent child) prior) :
    (live parent prior).take (H parent (parent child)+1) ++ [child] =
      live parent child := by
  obtain ⟨tail,e⟩ := ancestor_stack_prefix inOld
  have len : H parent (parent child)+1 = (live parent (parent child)).length := by
    have non : live parent (parent child)≠[] := liveFuel_ne_nil _ _ _
    have pos : 0<(live parent (parent child)).length := List.length_pos_iff.mpr non
    unfold H
    omega
  rw [len,←e,List.take_left,live_step dec]

theorem local_pointer_transport {g h : Nat → Nat} {x : Nat}
    (agree : ∀ z, z≤x → g z=h z) :
    live g x=live h x := by
  suffices p : ∀ n z, z≤x → liveFuel g n z=liveFuel h n z by
    exact p x x (Nat.le_refl _)
  intro n z le
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [liveFuel,liveFuel,agree z le]
    split
    · rename_i edge
      rw [ih (h z) (by omega)]
    · rfl

theorem ancestor_comp {p : Nat → Nat} {x y z : Nat} (a : Anc p x y) (b : Anc p y z) :
    Anc p x z := by
  induction b with
  | refl => exact a
  | step dec anc ih => exact .step dec ih

end RawStackBridge
#print axioms RawStackBridge.ancestor_live_at
#print axioms RawStackBridge.successive_depth_formula

#print axioms RawStackBridge.consecutive_live_depths

#print axioms RawStackBridge.js_append_exact
#print axioms RawStackBridge.local_pointer_transport
