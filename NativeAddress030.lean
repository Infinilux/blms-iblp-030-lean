import Std
namespace NativeAddress030

/-- The defined cases of original iBLP _f. Let physical controller
points be c₀...c_(d+L), where the cut point is c_d and the
terminal physical address is c_(d+L). Outside the interval c₀≤x<c_d
there is no lookup. Inside it, c_j maps to c_(j+L). -/
inductive Image (c : Nat → Nat) (d L : Nat) : Nat → Nat → Prop
  | earlier {x} : x < c 0 → Image c d L x x
  | internal {j} : j < d → Image c d L (c j) (c (j+L))
  | later {x} : c d ≤ x → Image c d L x (x + (c (d+L)-c d))

theorem monotoneOn_bound {c : Nat → Nat} {bound : Nat}
    (hc : ∀ i j, i<j → j≤bound → c i<c j) {i j : Nat}
    (h : i≤j) (hb : j≤bound) : c i≤c j := by
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (hc _ _ h hb)

/-- Genuinely ordinary raw address map neither reorders nor merges
points for any possible source row on which the middle lookup is
defined. This does not presume a uniform depth shift. -/
theorem image_lt {c : Nat → Nat} {d L x y X Y : Nat}
    (hc : ∀ i j, i<j → j≤d+L → c i<c j)
    (hx : Image c d L x X) (hy : Image c d L y Y) (h : x<y) : X<Y := by
  have c0d : c 0 ≤ c d := monotoneOn_bound hc (by omega) (by omega)
  have cdn : c d ≤ c (d+L) := monotoneOn_bound hc (by omega) (by omega)
  cases hx with
  | @earlier x hx =>
    cases hy with
    | earlier hy => exact h
    | @internal j hj =>
      have H : c 0 ≤ c (j+L) := monotoneOn_bound hc (by omega) (by omega)
      omega
    | later hy => omega
  | @internal j hj =>
    have H : c 0 ≤ c j := monotoneOn_bound hc (by omega) (by omega)
    cases hy with
    | earlier hy => omega
    | @internal k hk =>
      have jk : j < k := by
        by_cases H : j<k
        · exact H
        · have G : c k ≤ c j := monotoneOn_bound hc (by omega) (by omega)
          omega
      exact hc _ _ (by omega) (by omega)
    | later hy =>
      have J : c (j+L) < c (d+L) := hc _ _ (by omega) (by omega)
      omega
  | @later x hx =>
    cases hy with
    | earlier hy => omega
    | @internal j hj =>
      have J : c j < c d := hc _ _ hj (by omega)
      omega
    | later hy => omega

theorem image_functional {c : Nat → Nat} {d L x y X Y : Nat}
    (hc : ∀ i j, i<j → j≤d+L → c i<c j)
    (hx : Image c d L x X) (hy : Image c d L y Y) (input_eq : x=y) : X=Y := by
  have c0d : c 0 ≤ c d := monotoneOn_bound hc (by omega) (by omega)
  cases hx with
  | @earlier x hx =>
    cases hy with
    | earlier hy => exact input_eq
    | @internal j hj =>
      have H : c 0 ≤ c j := monotoneOn_bound hc (by omega) (by omega)
      omega
    | later hy => omega
  | @internal j hj =>
    have H : c 0 ≤ c j := monotoneOn_bound hc (by omega) (by omega)
    cases hy with
    | earlier hy => omega
    | @internal k hk =>
      have jk : j = k := by
        rcases Nat.lt_trichotomy j k with lt | e | gt
        · have g := hc j k lt (by omega)
          omega
        · exact e
        · have g := hc k j gt (by omega)
          omega
      subst k
      rfl
    | later hy =>
      have K := hc j d hj (by omega)
      omega
  | @later x hx =>
    cases hy with
    | earlier hy => omega
    | @internal j hj =>
      have J : c j < c d := hc _ _ hj (by omega)
      omega
    | later hy => omega

inductive Moved (c : Nat → Nat) (d L : Nat) : List Nat → List Nat → Prop
  | nil : Moved c d L [] []
  | cons : Image c d L x y → Moved c d L xs ys → Moved c d L (x::xs) (y::ys)

theorem moved_member {c d L xs ys}
    (hm : Moved c d L xs ys) (y : Nat) (hy : y ∈ ys) :
    ∃ x ∈ xs, Image c d L x y := by
  induction hm with
  | nil => simp at hy
  | @cons x z xs zs head tail ih =>
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨x, by simp, head⟩
    · obtain ⟨p,hp,himg⟩ := ih hy
      exact ⟨p,by simp [hp],himg⟩

theorem moved_increasing {c d L xs ys}
    (hc : ∀ i j, i<j → j≤d+L → c i<c j)
    (hm : Moved c d L xs ys) (hs : xs.Pairwise (· < ·)) :
    ys.Pairwise (· < ·) := by
  induction hm with
  | nil => simp
  | cons head tail ih =>
    rw [List.pairwise_cons] at hs ⊢
    refine ⟨?_,ih hs.2⟩
    intro y hy
    obtain ⟨x,hx,himg⟩ := moved_member tail y hy
    exact image_lt hc head himg (hs.1 x hx)

/-- Executable version searches the entire original finite controller,
like the original _find. An internal point occurs strictly before c_d,
so successful search cannot return any index j ≥ d. -/
def nativeAddress (c : Nat → Nat) (d L x : Nat) : Option Nat :=
  if x<c 0 then some x else
  if c d≤x then some (x + (c (d+L)-c d)) else
  ((List.range (d+L+1)).find? (fun j => c j == x)).map (fun j => c (j+L))

theorem nativeAddress_graph {c d L x X}
    (hc : ∀ i j, i<j → j≤d+L → c i<c j)
    (h : nativeAddress c d L x = some X) : Image c d L x X := by
  unfold nativeAddress at h
  split at h
  · rename_i hx
    injection h with e
    subst X
    exact .earlier hx
  · split at h
    · rename_i hx
      injection h with e
      subst X
      exact .later hx
    · rename_i hleft hright
      cases hr : (List.range (d+L+1)).find? (fun j => c j == x) with
      | none => simp [hr] at h
      | some j =>
        rw [hr] at h
        have jBound : j≤d+L := by
          have jIn := List.mem_of_find?_eq_some hr
          rw [List.mem_range] at jIn
          omega
        have jb : (c j == x) = true := List.find?_some (p := fun j => c j == x) hr
        have jEq : c j=x := beq_iff_eq.mp jb
        have jlt : j<d := by
          by_cases J : j<d
          · exact J
          · have G : c d ≤ c j := monotoneOn_bound hc (by omega) jBound
            omega
        change some (c (j+L)) = some X at h
        injection h with e
        subst x
        subst X
        exact .internal jlt

theorem nativeAddress_strict {c d L x y X Y}
    (hc : ∀ i j, i<j → j≤d+L → c i<c j)
    (hx : nativeAddress c d L x = some X)
    (hy : nativeAddress c d L y = some Y) (h : x<y) : X<Y :=
  image_lt hc (nativeAddress_graph hc hx) (nativeAddress_graph hc hy) h

end NativeAddress030

#print axioms NativeAddress030.image_lt
#print axioms NativeAddress030.image_functional
#print axioms NativeAddress030.moved_increasing
#print axioms NativeAddress030.nativeAddress_strict

