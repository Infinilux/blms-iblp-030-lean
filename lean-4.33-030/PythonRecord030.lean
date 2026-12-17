import PythonOne030

/-! The original Python dictionary and its shift at a native insertion.
On active scans every stored record refers strictly to older rows.
An empty dense slot represents an absent (or empty) Python record. -/
namespace PythonRecord030
open IBLP IBLP.WF030

abbrev Dict := Nat → List Nat
def lookup (w : Book) : Dict := fun i => if i=0 then [] else w[i-1]?.getD []
def write (d : Dict) (row : Nat) (value : List Nat) : Dict :=
  fun i => if i=row then value else d i
def shift (d : Dict) (row amount : Nat) : Dict := fun i =>
  if i≤row then (d i).map (offsetPt row amount)
  else if row+amount<i then (d (i-amount)).map (offsetPt row amount)
  else []

def Earlier (w : Book) : Prop :=
  ∀ i l, 0<i → w[i-1]?=some l → ∀ x∈l, x<i

theorem shift_map_fixed {l : List Nat} {n d : Nat} (h : ∀ x∈l, x≤n) :
    l.map (offsetPt n d)=l := by
  calc
   _ = l.map id := List.map_congr_left (fun x hx => if_neg (Nat.not_lt_of_ge (h x hx)))
   _ = _ := by simp

theorem lookup_older {w : Book} (h : Earlier w) (i : Nat) :
    ∀ x∈lookup w i, x<i := by
  intro x hx
  unfold lookup at hx
  by_cases zi : i=0
  · simp [zi] at hx
  rw [if_neg zi] at hx
  cases e : w[i-1]? with
  | none => simp [e] at hx
  | some l =>
    rw [e,Option.getD_some] at hx
    exact h i l (by omega) e x hx

theorem lookup_after {w : Book} {i : Nat} (h : w.length<i) :
    lookup w i=[] := by
  unfold lookup
  rw [if_neg (by omega),List.getElem?_eq_none (by omega)]
  rfl

theorem stable_shift {w : Book} {row : Nat} {T : List Nat}
    (sz : w.length+1=row) (h : Earlier w) (bounded : ∀ x∈T, x<row) :
    shift (write (lookup w) row T) row T.length =
      lookup (w++T::List.replicate T.length []) := by
  funext i
  by_cases lo : i<row
  · rw [shift,if_pos (Nat.le_of_lt lo),write,if_neg (Nat.ne_of_lt lo),
        shift_map_fixed (fun x hx => Nat.le_of_lt (Nat.lt_trans (lookup_older h _ _ hx) lo))]
    by_cases z : i=0
    · simp [lookup,z]
    simp only [lookup,if_neg z]
    rw [List.getElem?_append_left (by omega)]
  by_cases eq : i=row
  · subst i
    rw [shift,if_pos (Nat.le_refl _),write,if_pos rfl,
      shift_map_fixed (fun x hx => Nat.le_of_lt (bounded x hx))]
    rw [lookup,if_neg (by omega),List.getElem?_append_right (by omega),
      show row-1-w.length=0 by omega,List.getElem?_cons_zero,Option.getD_some]
  have high : row<i := by omega
  by_cases beyond : row+T.length<i
  · rw [shift,if_neg (by omega),if_pos beyond,write,if_neg (by omega),
      lookup_after (by omega),List.map_nil]
    exact (lookup_after (by simp;omega)).symm
  rw [shift,if_neg (by omega),if_neg beyond]
  rw [lookup,if_neg (by omega),List.getElem?_append_right (by omega),
    show i-1-w.length=(i-row-1)+1 by omega,List.getElem?_cons_succ,List.getElem?_replicate]
  split <;> rfl

theorem nextEarlier {w : Book} {row : Nat} {T : List Nat} (sz : w.length+1=row)
    (h : Earlier w) (bounded : ∀ x∈T, x<row) :
    Earlier (w++T::List.replicate T.length []) := by
  intro i l positive e x hx
  have m : x∈lookup (w++T::List.replicate T.length []) i := by
    simpa [lookup,show i≠0 by omega,e] using hx
  rw [←stable_shift sz h bounded] at m
  by_cases lo : i<row
  · rw [shift,if_pos (by omega),write,if_neg (by omega),
      shift_map_fixed (fun x hx => Nat.le_of_lt (Nat.lt_trans (lookup_older h _ _ hx) lo))] at m
    exact lookup_older h _ _ m
  by_cases eq : i=row
  · subst i
    rw [shift,if_pos (by omega),write,if_pos rfl,
      shift_map_fixed (fun x hx => Nat.le_of_lt (bounded x hx))] at m
    exact bounded _ m
  by_cases beyond : row+T.length<i
  · simp [shift,show ¬ i≤row by omega,beyond,write,show i-T.length≠row by omega,
      lookup_after (w:=w) (i:=i-T.length) (by omega)] at m
  · simp [shift,show ¬ i≤row by omega,beyond] at m

theorem initialEarlier (n : Nat) : Earlier (List.replicate n []) := by
  intro i l _ e x hx
  rw [List.getElem?_replicate] at e
  split at e
  · cases e
    contradiction
  · contradiction

theorem native_record_older {A : Diagram} {r : Line} (sh : Shape r (A.length+1))
    (rows : Rows A) :
    ∀ x∈PythonOne030.pyGap A r, x<A.length+1 := by
  rw [PythonOne030.pyGap_eq rows sh]
  intro x hx
  have a := gapBounds rows sh hx
  have b : r.center≤A.length+1 := sh.bounded (r.idxMem sh.within)
  omega

theorem native_record_shift {A : Diagram} {r : Line} {w : Book}
    (sh : Shape r (A.length+1)) (rows : Rows A) (sz : w.length=A.length)
    (h : Earlier w) :
    let T := PythonOne030.pyGap A r
    shift (write (lookup w) (A.length+1) T) (A.length+1) T.length =
      lookup (w++T::List.replicate T.length []) :=
  stable_shift (by omega) h (native_record_older sh rows)

end PythonRecord030
#print axioms PythonRecord030.stable_shift
#print axioms PythonRecord030.native_record_shift
