import Std
set_option autoImplicit false
namespace OrdinaryCentral030

structure CentralRow where
  stride : Nat
  points : List Nat
  deriving Repr

def key (r : CentralRow) : List Nat :=
  r.points.take 1 ++ r.points.drop r.stride

/-- The points omitted by the native comparison key form exactly hidden.
They have length stride−1, irrespective of what that stride was before healing. -/
def row (root : Nat) (hidden tail : List Nat) : CentralRow :=
  ⟨hidden.length + 1, (root :: hidden) ++ tail⟩

theorem key_row (root : Nat) (hidden tail : List Nat) :
    key (row root hidden tail) = root :: tail := by
  unfold row key
  change [root] ++ ((root :: hidden) ++ tail).drop (hidden.length+1) = _
  exact congrArg ([root] ++ ·) (List.drop_left (l₁ := root :: hidden) (l₂ := tail))

/-- The literal row part of _native_completion's backwards operation.
With first=true this is the first (middle-only) cut. The marks are
orthogonal to this point-and-stride subroutine. -/
def cut (first : Bool) (r : CentralRow) : CentralRow :=
  if first then ⟨r.stride,r.points.dropLast⟩
  else ⟨r.stride-1,r.points.dropLast.eraseIdx (r.points.length-r.stride)⟩

theorem cut_first (root : Nat) (hidden tail : List Nat) (h : tail ≠ []) :
    cut true (row root hidden tail) = row root hidden tail.dropLast := by
  unfold cut row
  simp only [if_true]
  rw [List.dropLast_append_of_ne_nil h]

theorem cut_regular (root : Nat) (hidden tail : List Nat)
    (hpos : 0 < tail.length) (hbound : tail.length < hidden.length+1) :
    cut false (row root hidden tail) =
      row root (hidden.eraseIdx (tail.length-1)) tail.dropLast := by
  have hn : tail ≠ [] := by
    intro e
    subst tail
    simp at hpos
  have hlt : tail.length-1 < hidden.length := by omega
  have ha : ((root :: hidden) ++ tail).length - (hidden.length+1) = tail.length := by
    simp
    omega
  have hidx : tail.length < (root :: hidden).length := by simpa using hbound
  unfold cut row
  simp only [Bool.false_eq_true, if_false, ha, List.dropLast_append_of_ne_nil hn,
    List.eraseIdx_append_of_lt_length hidx]
  have he : (root :: hidden).eraseIdx tail.length =
      root :: hidden.eraseIdx (tail.length-1) := by
    cases l : tail.length with
    | zero => omega
    | succ k => rfl
  rw [he, List.length_eraseIdx_of_lt hlt]
  congr 1
  omega

/-- Follow exactly k regular backwards cuts and output rows in write order. -/
def unwind : Nat → CentralRow → List CentralRow
  | 0, r => [r]
  | k+1, r => unwind k (cut false r) ++ [r]

/-- BLMS appends each next physical member to the far-to-near selected ancestor
list of this family. The native raw key additionally includes its own index. -/
def writeKeys (outer incoming ids : List Nat) : List (List Nat) :=
  (List.range ids.length).map (fun i => outer ++ incoming ++ ids.take (i+1))

theorem writeKeys_snoc {outer incoming ids : List Nat} {i : Nat} :
    writeKeys outer incoming (ids ++ [i]) =
      writeKeys outer incoming ids ++ [outer ++ incoming ++ ids ++ [i]] := by
  unfold writeKeys
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append]
  have htake : ((ids ++ [i]).take (ids.length+1)) = ids ++ [i] := by
    simpa only [List.length_append, List.length_singleton] using (List.take_length (l := ids ++ [i]))
  have hp : (List.range ids.length).map (fun j => outer ++ incoming ++ (ids ++ [i]).take (j+1)) =
      (List.range ids.length).map (fun j => outer ++ incoming ++ ids.take (j+1)) := by
    apply List.map_congr_left
    intro x hx
    rw [List.take_append_of_le_length (by simpa using Nat.succ_le_of_lt (List.mem_range.mp hx))]
  rw [hp]
  simp [htake]

theorem central_regular (root : Nat) (incoming : List Nat)
    (k : Nat) (hidden ids : List Nat)
    (size : ids.length = k+1)
    (range : (incoming ++ ids).length < hidden.length+1) :
    (unwind k (row root hidden (incoming ++ ids))).map key =
      writeKeys [root] incoming ids := by
  induction k generalizing hidden ids with
  | zero =>
    cases ids with
    | nil => simp at size
    | cons a l =>
      have hnil : l = [] := by simpa using size
      subst l
      simp [unwind, key_row, writeKeys, List.range_succ]
  | succ k ih =>
    have hn : ids ≠ [] := by
      intro e
      subst ids
      simp at size
    obtain ⟨pre,a,he⟩ : ∃ pre a, ids = pre ++ [a] :=
      ⟨ids.dropLast, ids.getLast hn, (List.dropLast_concat_getLast hn).symm⟩
    subst ids
    have hpos : 0 < (incoming ++ (pre ++ [a])).length := by simp; omega
    rw [unwind, cut_regular root hidden _ hpos range, List.map_append, List.map_singleton, key_row, writeKeys_snoc]
    rw [show (incoming ++ (pre ++ [a])).dropLast = incoming ++ pre by
      simp only [← List.append_assoc, List.dropLast_concat]]
    rw [ih]
    · simp [List.append_assoc]
    · simp at size
      exact size
    · have ht : (incoming ++ (pre ++ [a])).length - 1 < hidden.length := by
        simp only [List.length_append, List.length_singleton] at range ⊢
        omega
      rw [List.length_eraseIdx_of_lt ht]
      simp only [List.length_append, List.length_singleton] at range ⊢
      omega

/-- Middle equality initially has len = 2*stride; the first cut reduces only
physical length. This is exactly what moves the next cuts into the strict case. -/
theorem central_first_middle (root : Nat) (incoming : List Nat)
    (k : Nat) (hidden pre : List Nat) (a : Nat)
    (size : pre.length = k+1)
    (middle : (incoming ++ (pre ++ [a])).length = hidden.length+1) :
    (unwind k (cut true (row root hidden (incoming ++ (pre ++ [a])))) ++
      [row root hidden (incoming ++ (pre ++ [a]))]).map key =
      writeKeys [root] incoming (pre ++ [a]) := by
  have hn : incoming ++ (pre ++ [a]) ≠ [] := by simp
  rw [cut_first root hidden _ hn, List.map_append, List.map_singleton, key_row, writeKeys_snoc]
  rw [show (incoming ++ (pre ++ [a])).dropLast = incoming ++ pre by
    simp only [← List.append_assoc, List.dropLast_concat]]
  rw [central_regular root incoming k hidden pre size]
  · simp [List.append_assoc]
  · simp only [List.length_append, List.length_singleton] at middle ⊢
    omega

#print axioms cut_regular
#print axioms central_regular
#print axioms central_first_middle


def emit (depths : List Nat) : List Nat :=
  match depths.reverse with
  | [] => []
  | parent::earlier => parent :: earlier.map Nat.succ

def projectKey (depth : Nat → Nat) (xs : List Nat) : List Nat :=
  emit (xs.dropLast.map depth)

/-- The local BLMS append loop starts with inherited ancestors and uses
the previous newly written physical address once the next member is begun. -/
def appendColumns (depth : Nat → Nat) (liveAncestors : List Nat) :
    List Nat → List (List Nat)
  | [] => []
  | i::rest => emit (liveAncestors.map depth) ::
      appendColumns depth (liveAncestors ++ [i]) rest

theorem appendColumns_snoc (depth : Nat → Nat) (ancestors ids : List Nat) (i : Nat) :
    appendColumns depth ancestors (ids ++ [i]) =
      appendColumns depth ancestors ids ++ [emit ((ancestors ++ ids).map depth)] := by
  induction ids generalizing ancestors with
  | nil => simp [appendColumns]
  | cons j ids ih => simp [appendColumns, ih, List.append_assoc]

theorem projected_writeKeys (depth : Nat → Nat) (outer incoming ids : List Nat)
    :
    (writeKeys outer incoming ids).map (projectKey depth) =
      appendColumns depth (outer ++ incoming) ids := by
  have aux (js : List Nat) : (writeKeys outer incoming js.reverse).map (projectKey depth) =
      appendColumns depth (outer ++ incoming) js.reverse := by
    induction js with
    | nil => rfl
    | cons a js ih =>
      rw [List.reverse_cons, writeKeys_snoc, List.map_append, List.map_singleton, ih, appendColumns_snoc]
      simp [projectKey, List.dropLast_concat]
  simpa only [List.reverse_reverse] using aux ids.reverse

theorem projected_central_regular (depth : Nat → Nat) (root : Nat)
    (incoming : List Nat) (k : Nat) (hidden ids : List Nat)
    (size : ids.length = k+1)
    (range : (incoming ++ ids).length < hidden.length+1) :
    ((unwind k (row root hidden (incoming ++ ids))).map key).map (projectKey depth) =
      appendColumns depth (root::incoming) ids := by
  rw [central_regular root incoming k hidden ids size range, projected_writeKeys]
  rfl

theorem projected_central_middle (depth : Nat → Nat) (root : Nat)
    (incoming : List Nat) (k : Nat) (hidden pre : List Nat) (a : Nat)
    (size : pre.length = k+1)
    (middle : (incoming ++ (pre ++ [a])).length = hidden.length+1) :
    ((unwind k (cut true (row root hidden (incoming ++ (pre ++ [a])))) ++
      [row root hidden (incoming ++ (pre ++ [a]))]).map key).map (projectKey depth) =
      appendColumns depth (root::incoming) (pre ++ [a]) := by
  rw [central_first_middle root incoming k hidden pre a size middle, projected_writeKeys]
  rfl

#print axioms projected_central_regular
#print axioms projected_central_middle


/-- The native chase repeatedly reads the physical penultimate point
(the actual parent) and stops at the first value at or below lower.
This returns emitted family size, one more than the recorded interiors. -/
def nativeWidth (parent : Nat → Nat) (lower : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel+1, x =>
    let next := parent x
    if next ≤ lower then some 1
    else (nativeWidth parent lower fuel next).map (·+1)

/-- Positively long surviving lower-to-upper boundary, expressed in
the native physical addresses. -/
inductive ParentWalk (parent depth : Nat → Nat) (lower : Nat) : Nat → Nat → Prop
  | last {x} (atLower : parent x = lower)
      (stepDepth : depth x = depth (parent x) + 1) :
      ParentWalk parent depth lower x 1
  | more {x n} (above : lower < parent x)
      (stepDepth : depth x = depth (parent x) + 1)
      (tail : ParentWalk parent depth lower (parent x) n) :
      ParentWalk parent depth lower x (n+1)

theorem walk_depth {parent depth : Nat → Nat} {lower x n : Nat}
    (walk : ParentWalk parent depth lower x n) : depth x = depth lower+n := by
  induction walk with
  | last atLower hd => simpa [atLower] using hd
  | more habove hd htail ih => omega

theorem nativeWidth_exact {parent depth : Nat → Nat} {lower x n : Nat}
    (walk : ParentWalk parent depth lower x n) (fuel : Nat) (ok : n ≤ fuel) :
    nativeWidth parent lower fuel x = some (depth x - depth lower) := by
  induction walk generalizing fuel with
  | @last x atLower hd =>
    cases fuel with
    | zero => omega
    | succ f =>
      rw [nativeWidth]
      have diff : depth x - depth lower = 1 := by rw [atLower] at hd; omega
      simp [atLower, diff]
  | @more x n habove hd tail ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      rw [nativeWidth]
      have kn : n ≤ f := by omega
      simp only [if_neg (by omega : ¬ parent x ≤ lower), ih f kn, Option.map_some]
      have d := walk_depth tail
      simp
      omega

/-- The live-path cap subloop. The fuel is only a totalization of the
length bound; it is chosen as bound at the call site. -/
def liveCap (seen : Nat → Option Nat) (base h bound : Nat) :
    Nat → Nat → Nat
  | 0, cap => cap
  | fuel+1, cap =>
      if cap < bound ∧ seen (h+cap) = some (base+cap) then
        liveCap seen base h bound fuel (cap+1)
      else cap

theorem liveCap_exact (seen : Nat → Option Nat) (base h bound : Nat)
    (all : ∀ t, 1 ≤ t → t < bound → seen (h+t) = some (base+t))
    (fuel cap : Nat) (pos : 1 ≤ cap) (le : cap ≤ bound)
    (enough : bound-cap ≤ fuel) :
    liveCap seen base h bound fuel cap = bound := by
  induction fuel generalizing cap with
  | zero => simp only [liveCap]; omega
  | succ fuel ih =>
    by_cases c : cap < bound
    · have hc : cap < bound ∧ seen (h+cap) = some (base+cap) := ⟨c, all cap pos c⟩
      simp only [liveCap, if_pos hc]
      exact ih (cap+1) (by omega) (by omega) (by omega)
    · have eq : cap = bound := by omega
      subst cap
      simp [liveCap]

theorem no_clipping (seen : Nat → Option Nat) (base h len support : Nat)
    (pos : 1 ≤ len) (wide : len ≤ support)
    (all : ∀ t, 1 ≤ t → t < len → seen (h+t) = some (base+t)) :
    liveCap seen base h (min len support) len 1 = len := by
  rw [Nat.min_eq_left wide]
  exact liveCap_exact _ _ _ _ all _ _ (by decide) pos (by omega)

#print axioms nativeWidth_exact
#print axioms no_clipping


/-- Relates a whole local live path, not just independent endpoint depths.
These are the three invariants required to identify native physical widths
from the shared scan. Cells off this path do not occur in the chase. -/
structure LivePath (point parent depth : Nat → Nat) (top : Nat) : Prop where
  addrStrict : ∀ a b, a < b → b ≤ top → point a < point b
  physicalParent : ∀ a, a+1 ≤ top → parent (point (a+1)) = point a
  correctDepth : ∀ a, a ≤ top → depth (point a) = a

theorem livePath_walk {point parent depth : Nat → Nat} {top : Nat}
    (p : LivePath point parent depth top) (low n : Nat) (inside : low+(n+1) ≤ top) :
    ParentWalk parent depth (point low) (point (low+(n+1))) (n+1) := by
  induction n with
  | zero =>
    apply ParentWalk.last (p.physicalParent low inside)
    rw [p.correctDepth _ inside, p.physicalParent low inside, p.correctDepth low (by omega)]
  | succ n ih =>
    have k : (low+(n+1))+1 = low+(n+1+1) := by omega
    rw [← k] at inside ⊢
    have hp := p.physicalParent (low+(n+1)) inside
    apply ParentWalk.more
    · rw [hp]
      exact p.addrStrict low (low+(n+1)) (by omega) (by omega)
    · rw [p.correctDepth _ inside, hp, p.correctDepth _ (by omega)]
    · rw [hp]
      exact ih (by omega)

theorem synced_width_of_livePath {point parent depth : Nat → Nat} {top : Nat}
    (p : LivePath point parent depth top) (low n : Nat) (inside : low+(n+1) ≤ top) :
    nativeWidth parent (point low) (n+1) (point (low+(n+1))) =
      some (depth (point (low+(n+1))) - depth (point low)) :=
  nativeWidth_exact (livePath_walk p low n inside) (n+1) (Nat.le_refl _)

#print axioms synced_width_of_livePath

end OrdinaryCentral030

