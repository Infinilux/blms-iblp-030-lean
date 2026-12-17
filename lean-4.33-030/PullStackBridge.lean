import PullProof
import RawStackBridge

namespace PullStackBridge
open IBLP IBLP.WF030
open RawStackBridge
set_option maxHeartbeats 3000000

def parent (T : Diagram) (x : Nat) := (line T x).father

theorem ancient_means_raw {T : Diagram} {x y : Nat}
    (h : IBLP.WF030.Anc T x y) : RawStackBridge.Anc (parent T) x y := by
  induction h with
  | refl => exact .refl
  | step dec _ _ ih => exact .step dec ih

def jsCap (seen : Nat → Option Nat) (base h bound : Nat) : Nat → Nat → Nat
  | 0,k => k
  | n+1,k =>
    if k<bound ∧ seen (h+k)=some (base+k) then jsCap seen base h bound n (k+1) else k

theorem jsCap_finish (seen : Nat → Option Nat) (base h bound : Nat)
    (hits : ∀ j, 1≤j → j<bound → seen (h+j)=some (base+j))
    {fuel cur : Nat} (one : 1≤cur) (within : cur≤bound) (enough : bound-cur≤fuel) :
    jsCap seen base h bound fuel cur = bound := by
  induction fuel generalizing cur with
  | zero => simp only [jsCap]; omega
  | succ fuel ih =>
    by_cases c : cur<bound
    · simp only [jsCap,if_pos (show _ ∧ _ from ⟨c,hits cur one c⟩)]
      exact ih (by omega) (by omega) (by omega)
    · have eq : cur=bound := by omega
      subst cur
      simp [jsCap]

def pyActualDepth (k : Block) (i x : Nat) := H (parent (k.front i)) x
def jsCurrentPath (k : Block) (i : Nat) := live (parent (k.front i)) (k.full i).father

theorem pull_source_len {k : Block} {i x y b : Nat} (p : k.Pull i x y b) :
    pyActualDepth k i (k.φ y) - pyActualDepth k i (k.φ x) =
      (k.fill i b).length+1 := by
  let f := pathAt (k.φ x) (k.fill i b) (k.φ y)
  have chain : ∀ j, j<(k.fill i b).length+1 →
      f j < f (j+1) ∧ parent (k.front i) (f (j+1)) = f j := by
    intro j h
    have t := p.steps j (by omega)
    exact ⟨t.1,t.2.2⟩
  have z := successive_depth_formula chain _ (Nat.le_refl _)
  have lo : f 0=k.φ x := rfl
  have hi : f ((k.fill i b).length+1)=k.φ y := by simp [f]
  rw [lo,hi] at z
  unfold pyActualDepth
  omega

theorem pull_image_depth {k : Block} {i x y b : Nat} (p : k.Pull i x y b)
    {j : Nat} (bound : j≤(k.fill i b).length) :
    pyActualDepth k i (k.φ b+j) = pyActualDepth k i (k.φ b)+j := by
  exact consecutive_live_depths
    (fun j h => ancient_means_raw (p.live j h)) j bound

theorem pull_actual_image_live {k : Block} {i x y b : Nat} (p : k.Pull i x y b)
    {j : Nat} (bound : j≤(k.fill i b).length) :
    (jsCurrentPath k i)[pyActualDepth k i (k.φ b)+j]? = some (k.φ b+j) := by
  rw [← pull_image_depth p bound]
  exact ancestor_live_at (ancient_means_raw (p.live j bound))

theorem pull_source_endpoints_live {k : Block} {i x y b : Nat} (p : k.Pull i x y b) :
    (jsCurrentPath k i)[pyActualDepth k i (k.φ x)]? = some (k.φ x) ∧
    (jsCurrentPath k i)[pyActualDepth k i (k.φ y)]? = some (k.φ y) :=
  ⟨ancestor_live_at (ancient_means_raw p.left),ancestor_live_at (ancient_means_raw p.right)⟩

/-- On every filled nonterminal cell of a real original row the JS
while loop reaches the exact original width. No red data, marks, or
Board witness occur in this conclusion. `support` is the JS layer:
one for a zero-width interval and one plus the matched completed pad
for a positive-width interval. -/
theorem pull_cap_exact {k : Block} {i x y b : Nat} (p : k.Pull i x y b) :
    let len := pyActualDepth k i (k.φ y) - pyActualDepth k i (k.φ x)
    let support := if k.fill i b=[] then 1 else (k.pad b).length+1
    jsCap (fun d => (jsCurrentPath k i)[d]?) (k.φ b) (pyActualDepth k i (k.φ b))
      (min len support) len 1 = len := by
  dsimp only
  rw [pull_source_len p]
  have capacity : (k.fill i b).length+1 ≤
    (if k.fill i b=[] then 1 else (k.pad b).length+1) := by
      by_cases e : k.fill i b=[]
      · simp [e]
      · rw [if_neg e,(p.width e).2]; exact Nat.le_refl _
  rw [Nat.min_eq_left capacity]
  apply jsCap_finish <;> try omega
  intro j _ hj
  exact pull_actual_image_live p (by omega)

/-- The attached JS examines the existing path before truncating it.
Its tail may extend the native row's parent. Such additional entries
cannot affect the width guard because the required parent chain is a
literal prefix and all queried depths already occur in that prefix. -/
theorem pull_cap_exact_on_existing_path {k : Block} {i x y b prior : Nat}
    (p : k.Pull i x y b)
    (prefixProof : IBLP.WF030.Anc (k.front i) (k.full i).father prior) :
    let oldPath := live (parent (k.front i)) prior
    let len := pyActualDepth k i (k.φ y) - pyActualDepth k i (k.φ x)
    let support := if k.fill i b=[] then 1 else (k.pad b).length+1
    jsCap (fun d => oldPath[d]?) (k.φ b) (pyActualDepth k i (k.φ b))
      (min len support) len 1=len := by
  dsimp only
  rw [pull_source_len p]
  have capacity : (k.fill i b).length+1 ≤
    (if k.fill i b=[] then 1 else (k.pad b).length+1) := by
      by_cases e : k.fill i b=[]
      · simp [e]
      · rw [if_neg e,(p.width e).2]; exact Nat.le_refl _
  rw [Nat.min_eq_left capacity]
  apply jsCap_finish <;> try omega
  intro j _ hj
  have liveJ := ancient_means_raw (p.live j (by omega))
  have hh := ancestor_live_at (ancestor_comp liveJ (ancient_means_raw prefixProof))
  exact (pull_image_depth p (by omega : j≤(k.fill i b).length)) ▸ hh

theorem allReachable_native_cap {X : Diagram} (p : Path D X)
    (nz : 0<(active X).pivot) (m i : Nat)
    (l : (active X).pivot≤i) (h : i<X.length)
    {x y b : Nat} (c : Cell (line X i) x y b) :
    let k : Block := ⟨X,m⟩
    let len := pyActualDepth k i (k.φ y)-pyActualDepth k i (k.φ x)
    let support := if k.fill i b=[] then 1 else (k.pad b).length+1
    let old := live (parent (k.front i)) (k.front i).length
    jsCap (fun d => old[d]?) (k.φ b) (pyActualDepth k i (k.φ b))
      (min len support) len 1=len :=
  pull_cap_exact_on_existing_path (fullPath030 p nz m i l h c) (activeCopy030 p nz m i l h)

end PullStackBridge
#print axioms PullStackBridge.pull_source_len
#print axioms PullStackBridge.pull_actual_image_live
#print axioms PullStackBridge.pull_cap_exact

#print axioms PullStackBridge.pull_cap_exact_on_existing_path

#print axioms PullStackBridge.allReachable_native_cap
