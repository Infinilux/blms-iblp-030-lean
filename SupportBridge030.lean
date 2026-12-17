import NativeStar030
import OrdinaryCentral030
namespace SupportBridge030
open NativeStar030 OrdinaryCentral030

/-- On the actual shared live path, walking from one recorded child
moves back to its native physical parent. -/
def LiveParents (seen : Nat → Option Nat) (parent : Nat → Nat) : Prop :=
  ∀ d x, seen (d+1) = some x → seen d = some (parent x)

def sameFamily (parent : Nat → Nat) (f span : Nat) : Prop :=
  ∀ t, t<span → parent (f+t+1) = f+t

/-- Native Appendix B computes a single last live family member, not an
independent premise for each JS active address. Native contiguity and
the live parent identity propagate backwards from this last member. -/
theorem live_family_backwards {seen parent f h span}
    (lp : LiveParents seen parent) (fam : sameFamily parent f span)
    (top : seen (h+span) = some (f+span)) :
    ∀ t, t≤span → seen (h+t) = some (f+t) := by
  induction span with
  | zero =>
    intro t ht
    have e : t=0 := by omega
    subst t
    exact top
  | succ s ih =>
    intro t ht
    by_cases e : t=s+1
    · subst t
      exact top
    · have low : t≤s := by omega
      have fam' : sameFamily parent f s := fun u hu => fam u (by omega)
      have last := lp (h+s) (f+s+1) (by simpa [Nat.add_assoc] using top)
      rw [fam _ (by omega)] at last
      exact ih fam' last t low

/-- A branch of the native ordinary scanner. 'short' covers the blue
one-edge case and the low-bottom-without-effective-record case. The
red high branch records its exact native ancestry, physical family
contiguity, and *last* live member; it does not presume that every
middle family address is recognized by the JavaScript cap. -/
inductive SupportCertificate (parent : Nat → Nat) (seen : Nat → Option Nat)
    (f h support : Nat) : Nat → Prop
  | short (first : seen h = some f) (seed : 1≤support) :
      SupportCertificate parent seen f h support 1
  | red {span : Nat}
      (liveParent : LiveParents seen parent)
      (continuous : sameFamily parent f span)
      (last : seen (h+span) = some (f+span))
      (available : span+1≤support) :
      SupportCertificate parent seen f h support (span+1)

def picks (head count : Nat) := (List.range count).map (head+·)

theorem scanner_picks_exact {parent seen f h support length}
    (d : SupportCertificate parent seen f h support length) :
    picks f (liveCap seen f h (min length support) length 1) = picks f length := by
  cases d with
  | short first seed =>
    have e := no_clipping seen f h 1 support (by omega) seed (by omega)
    rw [e]
  | @red span liveParent continuous last available =>
    have all := live_family_backwards liveParent continuous last
    have exactCap := no_clipping seen f h (span+1) support (by omega) available
      (fun t ht hl => all t (by omega))
    rw [exactCap]

/-- Low-bottom branch: if native filtration preserves the chain through
a fixed old bottom, the exact transported replay has no record for it,
regardless of the number of subsequent completed rows. -/
theorem fixed_bottom_no_active_record {par stop mid x us vs start pivot width new ledger}
    (pre : Pursuit par mid x (us ++ [mid]))
    (post : Pursuit par stop mid vs)
    (below : stop ≤ mid)
    (hp : start ≤ pivot) (oldLedger : ∀ p ∈ ledger, start ≤ p.1)
    {bottom : Nat} (bottomEq : vs.dropLast.getLast? = some bottom)
    (older : bottom<start) :
    ∃ path, trace par x stop = some path ∧ path.dropLast.getLast? = some bottom ∧
      ∀ data, (bottom,data) ∉ updateLedger pivot width new ledger := by
  refine ⟨us++vs,chase_concat_exact pre post below,?_,inactive_old_bottom hp oldLedger older⟩
  have non : vs.dropLast ≠ [] := by intro e; simp [e] at bottomEq
  rw [List.dropLast_append_of_ne_nil (pursuit_nonempty post),List.getLast?_append]
  cases e : vs.dropLast with
  | nil => exact False.elim (non e)
  | cons a b =>
    have hh : (a::b).getLast? = some bottom := by simpa [e] using bottomEq
    simp [hh]

/-- The exact physical premise behind the equal-width red relay: the
central upper source is already attached to the previous family's last
member. Its width then follows from physical contiguity, not a second
assumption about lengths. -/
theorem width_from_attached_parent {parent depth f span child}
    (fam : sameFamily parent f span)
    (linked : parent child = f+span)
    (later : f+span < child)
    (depthStep : ∀ x, parent x < x → depth x = depth (parent x)+1) :
    ParentWalk parent depth f child (span+1) := by
  induction span generalizing child with
  | zero =>
    exact .last (by simpa using linked) (depthStep _ (linked ▸ later))
  | succ s ih =>
    have hl : parent (f+(s+1)) = f+s := by simpa [Nat.add_assoc] using fam s (by omega)
    have tail := ih (fun t ht => fam t (by omega))
      (child := f+(s+1)) hl (by omega)
    have ab : f < parent child := by omega
    exact .more ab (depthStep _ (linked ▸ later)) (linked.symm ▸ tail)

theorem branch_width_and_live_cap {parent depth : Nat → Nat} {seen : Nat → Option Nat} {source image child h span support : Nat}
    (sourceFamily : sameFamily parent source span)
    (sourceTopParent : parent child = source+span)
    (sourceNew : source+span<child)
    (depthStep : ∀ x, parent x<x → depth x=depth (parent x)+1)
    (targetLive : LiveParents seen parent)
    (targetFamily : sameFamily parent image span)
    (targetLast : seen (h+span) = some (image+span))
    (targetSupport : span+1≤support) :
    nativeWidth parent source (span+1) child = some (span+1) ∧
      picks image (liveCap seen image h (min (depth child-depth source) support)
        (depth child-depth source) 1) = picks image (span+1) := by
  have w := width_from_attached_parent sourceFamily sourceTopParent sourceNew depthStep
  have d := walk_depth w
  have d' : depth child-depth source = span+1 := by omega
  have nw := nativeWidth_exact w (span+1) (Nat.le_refl _)
  rw [d'] at nw ⊢
  exact ⟨nw,scanner_picks_exact (.red targetLive targetFamily targetLast targetSupport)⟩

/-- The original scanner's backward list of gap points, not just its
length. It excludes both endpoints. -/
def nativeInteriors (parent : Nat → Nat) (lower : Nat) : Nat → Nat → Option (List Nat)
  | 0,_ => none
  | n+1,x => let p := parent x
              if p≤lower then some []
              else (nativeInteriors parent lower n p).map (p::·)

def descendingFamily (head : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => (head+(n+1)) :: descendingFamily head n

theorem native_interiors_exact {parent f span child fuel}
    (fam : sameFamily parent f span)
    (linked : parent child = f+span)
    (enough : span+1≤fuel) :
    nativeInteriors parent f fuel child = some (descendingFamily f span) := by
  induction span generalizing child fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ t =>
      simp [nativeInteriors,descendingFamily,linked]
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have nextLink : parent (f+(n+1)) = f+n := by simpa [Nat.add_assoc] using fam n (by omega)
      have rest := ih (fun t h => fam t (by omega)) nextLink (fuel:=fuel) (by omega)
      simp [nativeInteriors,descendingFamily,linked,show ¬ f+(n+1) ≤ f by omega,rest]

theorem first_family_member_in_native_interiors {parent f span child fuel}
    (fam : sameFamily parent f span) (linked : parent child = f+span)
    (enough : span+1≤fuel) (positive : 0<span) :
    ∃ xs, nativeInteriors parent f fuel child = some xs ∧ f+1 ∈ xs := by
  refine ⟨descendingFamily f span,native_interiors_exact fam linked enough,?_⟩
  have mem : ∀ n : Nat, f+1 ∈ descendingFamily f (n+1) := by
    intro n
    induction n with
    | zero => simp [descendingFamily]
    | succ n ih =>
      exact List.mem_cons_of_mem _ ih
  cases span with
  | zero => omega
  | succ n => exact mem n

end SupportBridge030
#print axioms SupportBridge030.live_family_backwards
#print axioms SupportBridge030.scanner_picks_exact
#print axioms SupportBridge030.fixed_bottom_no_active_record

#print axioms SupportBridge030.width_from_attached_parent
#print axioms SupportBridge030.branch_width_and_live_cap

#print axioms SupportBridge030.native_interiors_exact
#print axioms SupportBridge030.first_family_member_in_native_interiors

