import Std
namespace NativeStar030

/-- Literal original star trace: start at the selected right-hand point
and follow p to the given paired left-hand threshold. -/
def traceAux (parent : Nat → Option Nat) (stop : Nat) : Nat → Nat → Option (List Nat)
  | 0, x => if x=stop then some [x] else none
  | fuel+1, x =>
    if x=stop then some [x]
    else if stop<x then do
      let y ← parent x
      if y<x then
        let tail ← traceAux parent stop fuel y
        return x::tail
      else none
    else none

def trace (parent : Nat → Option Nat) (x stop : Nat) :=
  traceAux parent stop x x

inductive Pursuit (parent : Nat → Option Nat) (stop : Nat) :
    Nat → List Nat → Prop
  | done : Pursuit parent stop stop [stop]
  | cons : stop<x → parent x=some y → y<x →
      Pursuit parent stop y tail → Pursuit parent stop x (x::tail)

theorem positive_trace_exact {parent stop x path fuel}
    (p : Pursuit parent stop x path) (bound : x ≤ fuel) :
    traceAux parent stop fuel x = some path := by
  induction p generalizing fuel with
  | done => cases fuel <;> simp [traceAux]
  | @cons x y tail hx hy desc p ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [traceAux]
      have e : ¬ x=stop := by omega
      have hj := ih (fuel:=fuel) (by omega)
      simp [e,hx,hy,desc,hj]

theorem trace_exact {parent stop x path} (p : Pursuit parent stop x path) :
    trace parent x stop = some path :=
  positive_trace_exact p (Nat.le_refl _)

theorem pursuit_nonempty {parent stop x xs} (p : Pursuit parent stop x xs) : xs ≠ [] := by
  cases p <;> simp

theorem chase_append {parent stop mid x xs vs}
    (pre : Pursuit parent mid x xs) (post : Pursuit parent stop mid vs)
    (below : stop ≤ mid) : Pursuit parent stop x (xs.dropLast ++ vs) := by
  induction pre with
  | done => simpa using post
  | @cons x y tail h e l p ih =>
    rw [List.dropLast_cons_of_ne_nil (pursuit_nonempty p),List.cons_append]
    exact Pursuit.cons (by omega) e l ih

theorem chase_concat {parent stop mid x us vs}
    (pre : Pursuit parent mid x (us ++ [mid]))
    (post : Pursuit parent stop mid vs)
    (below : stop ≤ mid) :
    Pursuit parent stop x (us ++ vs) := by
  simpa using chase_append pre post below

/-- The old trace suffix (and in particular its penultimate bottom)
survives a new prefix of chase points. -/
theorem chase_concat_exact {parent stop mid x us vs}
    (pre : Pursuit parent mid x (us ++ [mid]))
    (post : Pursuit parent stop mid vs)
    (below : stop ≤ mid) :
    trace parent x stop = some (us ++ vs) :=
  trace_exact (chase_concat pre post below)

def shift (cut added x : Nat) := if cut < x then x+added else x

/-- Python's completion ledger records only newly scanned physical rows. -/
def updateLedger (pivot width : Nat) (new : List Nat)
    (ledger : List (Nat × List Nat)) : List (Nat × List Nat) :=
  ((pivot,new)::ledger).map (fun (i,t) => (shift pivot width i,t.map (shift pivot width)))

theorem ledger_beyond_start {start pivot width new ledger}
    (hp : start ≤ pivot)
    (h : ∀ p ∈ ledger, start ≤ p.1) :
    ∀ p ∈ updateLedger pivot width new ledger, start ≤ p.1 := by
  intro p e
  obtain ⟨⟨i,l⟩,hi,rfl⟩ := List.mem_map.mp e
  simp only [List.mem_cons] at hi
  have g : start≤i := by
    rcases hi with e | e
    · have eq : i = pivot := congrArg Prod.fst e
      omega
    · exact h _ e
  simp [shift]
  split <;> omega

theorem inactive_old_bottom {start stop pivot width new ledger}
    (hp : start ≤ pivot) (h : ∀ p ∈ ledger, start ≤ p.1)
    (old : stop < start) :
    ∀ data, (stop,data) ∉ updateLedger pivot width new ledger := by
  intro data mem
  have q := ledger_beyond_start hp h _ mem
  simp at q
  omega

end NativeStar030

#print axioms NativeStar030.trace_exact
#print axioms NativeStar030.chase_concat_exact
#print axioms NativeStar030.inactive_old_bottom

