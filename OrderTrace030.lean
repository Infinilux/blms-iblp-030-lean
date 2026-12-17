import Bridge030
import NativeScan030

namespace OrderTrace030
open NativeScan030 Bridge030

abbrev Healthy (i : Nat) (p : Live) :=
  p.Pairwise (· < ·) ∧ ∀ x ∈ p, x < i

theorem retained_healthy (h : Healthy i p) (d : Nat) :
    Healthy (i+1) (retainPath p d i) := by
  unfold retainPath
  constructor
  · rw [List.pairwise_append]
    refine ⟨h.1.take,by simp,?_⟩
    intro x hx y hy
    have hx' := h.2 x (List.mem_of_mem_take hx)
    simp at hy
    omega
  · intro x hx
    rcases List.mem_append.mp hx with a | a
    · have k := h.2 x (List.mem_of_mem_take a)
      omega
    · simp at a
      omega

def physical (p : Live) (i : Fin p.length) := p[i.val]

theorem mono (h : Healthy j p) (a b : Fin p.length) (ab : a.val < b.val) :
    physical p a < physical p b := by
  exact (List.pairwise_iff_getElem.mp h.1) a.val b.val a.isLt b.isLt ab

theorem phy_inj (h : Healthy j p) (a b : Fin p.length)
    (e : physical p a = physical p b) : a=b := by
  apply Fin.ext
  rcases Nat.lt_trichotomy a.val b.val with q|q|q
  · have ne := mono h a b q
    omega
  · exact q
  · have ne := mono h b a q
    omega

theorem column_eq (a b : Ancestors p) (h : Healthy j p) :
    a.physical=b.physical ↔ a.column=b.column := by
  have ph : ∀ x : Ancestors p, x.physical = (x.parent::x.farther).map (physical p) := fun _ => rfl
  have co : ∀ x : Ancestors p, x.column = encodeDepth (x.parent::x.farther) := fun _ => rfl
  rw [ph,ph,co,co,List.map_inj_right (phy_inj h)]
  exact ⟨fun e => congrArg _ e,depth_injective⟩

theorem same_head (a b : Ancestors p) (h : Healthy j p) (e : a.physical=b.physical) :
    a=b := by
  have q : (a.parent::a.farther).map (physical p) = (b.parent::b.farther).map (physical p) := e
  have q := (List.map_inj_right (phy_inj h)).mp q
  cases a; cases b
  simp only [List.cons.injEq] at q
  obtain ⟨e,k⟩ := q
  cases e;cases k
  rfl

theorem selected_lex_iff {i p} (h : Healthy i p) (rs ss : Rows i p) :
    rs.selected < ss.selected ↔ rs.project < ss.project := by
  induction rs with
  | nil => cases ss <;> simp [Rows.selected,Rows.project]
  | @cons i p a tail ih =>
    cases ss with
    | nil => simp [Rows.selected,Rows.project]
    | cons b rest =>
      rw [Rows.selected,Rows.selected,Rows.project,Rows.project]
      simp only [List.cons_lt_cons_iff]
      have c : a.physical < b.physical ↔ a.column < b.column :=
        column_order (physical p) (mono h) (a.parent::a.farther) (b.parent::b.farther)
      refine or_congr c ?_
      constructor
      · rintro ⟨e,th⟩
        have x := same_head a b h e
        subst b
        exact ⟨rfl,(ih (retained_healthy h a.parent.val) rest).mp th⟩
      · rintro ⟨e,th⟩
        have x := same_head a b h ((column_eq a b h).mpr e)
        subst b
        exact ⟨rfl,(ih (retained_healthy h a.parent.val) rest).mpr th⟩

theorem rooted_selected_order (rs ss : Rows 1 [0]) :
    rs.selected < ss.selected ↔ rs.project < ss.project :=
  selected_lex_iff (by simp [Healthy]) rs ss

/-- The original comparator retains the physical row number as a first
entry; since that number is fixed at each position it cannot change
any first-difference comparison. -/
def tagRows (i : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | a :: as => (i::a) :: tagRows (i+1) as

theorem tag_rows_eq (i : Nat) (xs ys : List (List Nat)) :
    tagRows i xs = tagRows i ys ↔ xs=ys := by
  induction xs generalizing i ys with
  | nil => cases ys <;> simp [tagRows]
  | cons a as ih => cases ys <;> simp [tagRows,ih]

theorem tag_rows_lt (i : Nat) (xs ys : List (List Nat)) :
    tagRows i xs < tagRows i ys ↔ xs<ys := by
  induction xs generalizing i ys with
  | nil => cases ys <;> simp [tagRows]
  | cons a as ih =>
    cases ys with
    | nil => simp [tagRows]
    | cons b bs =>
      simp [tagRows,List.cons_lt_cons_iff,ih,tag_rows_eq]

theorem original_row_number_order (rs ss : Rows 1 [0]) :
    tagRows 1 rs.selected < tagRows 1 ss.selected ↔ rs.project < ss.project :=
  (tag_rows_lt _ _ _).trans (rooted_selected_order rs ss)

end OrderTrace030

#print axioms OrderTrace030.selected_lex_iff
#print axioms OrderTrace030.rooted_selected_order

#print axioms OrderTrace030.original_row_number_order

