import RawStackBridge

namespace PairWalk
open RawStackBridge

/-- The actual JS pairs loop, carrying collected points nearest-first.
The tested terminal address is the selected leftmost ancestor. -/
def jsWalk (p : Nat → Nat) (a width : Nat) : Nat → Nat → Option (List Nat)
  | 0,x => if x=a then some [] else none
  | fuel+1,x =>
    if a<x then
      if p x<x then
        let out := jsWalk p a width fuel (p x)
        if H p x≤H p a+width then out.map (x::·) else out
      else none
    else if x=a then some [] else none

theorem anc_depth_le {p : Nat → Nat} {x y : Nat} (a : Anc p x y) :
    H p x≤H p y := by
  induction a with
  | refl => exact Nat.le_refl _
  | step dec _ ih => rw [live_step_depth dec]; omega

theorem jsWalk_along_old_spine {p f : Nat → Nat} {d : Nat}
    (steps : ∀ j, j<d → f j<f (j+1) ∧ p (f (j+1))=f j) :
    ∀ j, j≤d → ∀ fuel, f j≤fuel →
    jsWalk p (f 0) d fuel (f j) =
      some (((List.range j).map (fun k => f (k+1))).reverse) := by
  have reach := successive_depth_formula steps
  have order : ∀ j, j≤d → f 0≤f j := by
    intro j hj
    induction j with
    | zero => omega
    | succ n ih =>
      have lt := (steps n (by omega)).1
      have le := ih (by omega)
      omega
  intro j le
  induction j with
  | zero =>
    intro fuel ok
    cases fuel <;> simp [jsWalk]
  | succ n ih =>
    intro fuel ok
    obtain ⟨a,b⟩ := steps n (by omega)
    have h0 : f 0<f (n+1) := Nat.lt_of_le_of_lt (order n (by omega)) a
    have hd : H p (f (n+1))≤H p (f 0)+d := by rw [reach _ le]; omega
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [jsWalk,if_pos h0,if_pos (by rw [b]; exact a),if_pos hd,b,
        ih (by omega) _ (by omega),List.range_succ,List.map_append,List.map_singleton,
        List.reverse_append]
      rfl

theorem jsWalk_skip_above {p : Nat → Nat} {a beyond top width : Nat}
    (head : a≤beyond)
    (bound : H p beyond=H p a+width)
    (path : Anc p beyond top)
    {expected : List Nat}
    (base : ∀ fuel, beyond≤fuel → jsWalk p a width fuel beyond=some expected) :
    ∀ fuel, top≤fuel → jsWalk p a width fuel top=some expected := by
  induction path with
  | refl => exact base
  | @step z dec earlier ih =>
    have l := Nat.le_trans head (ancestor_le earlier)
    have high := anc_depth_le earlier
    intro fuel enough
    cases fuel with
    | zero => omega
    | succ n =>
      have d : ¬ H p z≤H p a+width := by
        rw [←bound,live_step_depth dec]
        omega
      rw [jsWalk,if_pos (by omega),if_pos dec,if_neg d,ih n (by omega)]

def jsSources (p : Nat → Nat) (a count current : Nat) : Option (List Nat) :=
  (jsWalk p a count current current).map fun xs => (xs++[a]).reverse

/-- Exact decoded JS source points, including the first unselected
central point. It uses original physical native addresses, arbitrary
source length, and arbitrary depth between center and current row. -/
theorem source_pairs_exact {p f : Nat → Nat} {d current : Nat}
    (steps : ∀ j, j<d → f j<f (j+1) ∧ p (f (j+1))=f j)
    (center : Anc p (f d) current) :
    jsSources p (f 0) d current = some ((List.range (d+1)).map f) := by
  have along : Anc p (f 0) (f d) := by
    have e : ∀ j, j≤d → Anc p (f 0) (f j) := by
      intro j h
      induction j with
      | zero => exact .refl
      | succ k ih =>
        obtain ⟨lt,edge⟩ := steps k (by omega)
        apply Anc.step (by rw [edge]; exact lt)
        simpa [edge] using ih (by omega)
    exact e d (Nat.le_refl _)
  have base := jsWalk_along_old_spine steps d (Nat.le_refl _)
  have exactWalk := jsWalk_skip_above (ancestor_le along)
    (successive_depth_formula steps d (Nat.le_refl _)) center base current (Nat.le_refl _)
  rw [jsSources,exactWalk]
  simp only [Option.map_some,List.reverse_append,List.reverse_reverse,List.reverse_singleton]
  congr 1
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]
  rfl

end PairWalk
#print axioms PairWalk.source_pairs_exact
