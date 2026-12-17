import Std

namespace NativePairs030

def markDepth (b : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | x::xs => (x,b) :: markDepth (b+1) xs

theorem markDepth_forall (pts : List Nat) (b : Nat) :
    ∀ v ∈ markDepth b pts, b ≤ v.2 := by
  induction pts generalizing b with
  | nil => simp [markDepth]
  | cons x xs ih =>
    simp only [markDepth,List.mem_cons]
    intro v h
    rcases h with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ b) (ih _ v h)

theorem filter_depth_take (pts : List Nat) (h d : Nat) :
    ((markDepth (h+1) pts).filter
      (fun x => decide (x.2 ≤ h+d))).map Prod.fst = pts.take d := by
  induction d generalizing h pts with
  | zero =>
    simp only [Nat.add_zero, List.take_zero]
    have no : ∀ x ∈ markDepth (h+1) pts, ¬ decide (x.2 ≤ h) = true := by
      intro x hx
      have g := markDepth_forall pts (h+1) x hx
      simp only [decide_eq_true_eq]
      omega
    rw [List.filter_eq_nil_iff.mpr no]
    rfl
  | succ d ih =>
    cases pts with
    | nil => rfl
    | cons x xs =>
      have hd : h+1 ≤ h+(d+1) := by omega
      have he : h+(d+1) = h+1+d := by omega
      simp only [markDepth, List.filter_cons, hd, decide_true, if_true,
        List.map_cons, List.take_succ_cons]
      rw [he,ih]

/-- pairs visits the parent walk from near to far, discards points
too deep, adds its farthest selected ancestor a and reverses. -/
def recoverSources (a h d : Nat) (fromNear : List (Nat × Nat)) : List Nat :=
  (((fromNear.filter fun x => decide (x.2 ≤ h+d)).map Prod.fst) ++ [a]).reverse

theorem recoverSources_exact (a h d : Nat) (fromFar : List Nat) :
    recoverSources a h d (markDepth (h+1) fromFar).reverse =
      (a::fromFar).take (d+1) := by
  simp [recoverSources, List.filter_reverse, List.map_reverse, filter_depth_take]

/-- The implementation puts back the physical row index that
projectNative omitted from the image side of the pairing. -/
def recoverImages (selectedFar : List Nat) (i : Nat) : List Nat :=
  selectedFar.drop 1 ++ [i]

theorem recoverImages_exact (a i L : Nat) (rowBeforeCurrent : List Nat)
    (hL : L ≤ rowBeforeCurrent.length) :
    recoverImages (a :: (rowBeforeCurrent ++ [i]).dropLast.drop L) i =
      (rowBeforeCurrent ++ [i]).drop L := by
  simp [recoverImages, List.drop_append_of_le_length hL]

/-- Formalizes the two observed outputs of pairs conditional on the
paper's substantive invariant: the source segment is adjacent in the
actual parent walk and starts at the farthest selected ancestor. Source
adjacency is an input, not inferred from an arbitrary parsed table. -/
theorem reconstruct_paired_segments
    (a h d i L : Nat) (rowBeforeCurrent fromFar : List Nat)
    (hL : L ≤ rowBeforeCurrent.length)
    (hsource : fromFar.take d = ((rowBeforeCurrent ++ [i]).drop 1).take d)
    (ha : ∃ tail, rowBeforeCurrent = a :: tail) :
    (recoverSources a h d (markDepth (h+1) fromFar).reverse,
     recoverImages (a :: (rowBeforeCurrent ++ [i]).dropLast.drop L) i) =
    ((rowBeforeCurrent ++ [i]).take (d+1),
     (rowBeforeCurrent ++ [i]).drop L) := by
  rw [recoverSources_exact, recoverImages_exact _ _ _ _ hL]
  rcases ha with ⟨tail,rfl⟩
  simpa using hsource

/-- The pair data restores the complete original increasing point row,
including the points omitted between the farthest and nearest selected ancestors. -/
theorem recover_whole_point_row
    (a h d i L : Nat) (rowBeforeCurrent fromFar : List Nat)
    (hL : L ≤ rowBeforeCurrent.length) (hoverlap : L ≤ d+1)
    (hsource : fromFar.take d = ((rowBeforeCurrent ++ [i]).drop 1).take d)
    (ha : ∃ tail, rowBeforeCurrent = a :: tail) :
    recoverSources a h d (markDepth (h+1) fromFar).reverse ++
      (recoverImages (a :: (rowBeforeCurrent ++ [i]).dropLast.drop L) i).drop (d+1-L)
      = rowBeforeCurrent ++ [i] := by
  have h := reconstruct_paired_segments a h d i L rowBeforeCurrent fromFar hL hsource ha
  simp only [Prod.mk.injEq] at h
  rw [h.1,h.2,List.drop_drop]
  have e : L+(d+1-L) = d+1 := by omega
  rw [e,List.take_append_drop]

end NativePairs030

#print axioms NativePairs030.recoverSources_exact
#print axioms NativePairs030.recoverImages_exact
#print axioms NativePairs030.reconstruct_paired_segments
#print axioms NativePairs030.recover_whole_point_row

namespace NativePairs030

/-- Source _row_key, exactly for its list slice and reversal. -/
def sourceRowKey (L : Nat) (row : List Nat) : List Nat :=
  (if L ≤ 1 then row else if row.length < L then row
   else row.take 1 ++ row.drop L).reverse

/-- On a valid one-or-more step row from the native table, the
very first key cell is the physical row index and the remainder is
exactly the reversed list selected by projectNative. -/
theorem sourceRowKey_exact (a i L : Nat) (tail : List Nat)
    (hL : 1 ≤ L) (hmax : L ≤ (a::tail).length) :
    sourceRowKey L ((a::tail) ++ [i]) =
      i :: (a :: (a::tail).drop L).reverse := by
  by_cases h : L ≤ 1
  · have e : L=1 := by omega
    subst L
    simp [sourceRowKey, List.reverse_append]
  · have hmax' : ¬ (((a::tail) ++ [i]).length < L) := by simp; simp at hmax; omega
    rw [sourceRowKey,if_neg h,if_neg hmax']
    change (([a] ++ (((a::tail):List Nat) ++ [i]).drop L)).reverse = _
    rw [List.drop_append_of_le_length hmax]
    simp [List.reverse_append]

end NativePairs030

#print axioms NativePairs030.sourceRowKey_exact

