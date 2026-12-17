import Bridge030
namespace RawTransport030
open Bridge030

/-- A raw native row transports its entire points and marks, without
changing stride. When the map is strictly increasing, no deduplication
or re-sorting is required. -/
def moveRow (f : Nat → Nat) (r : NativeRow) : NativeRow :=
  ⟨r.points.map f,r.stepLength,r.stars.map f⟩

theorem move_key (f : Nat → Nat) (r : NativeRow) :
    (moveRow f r).key = r.key.map f := by
  simp [NativeRow.key,moveRow,List.map_reverse,List.map_append,List.map_take,List.map_drop]

theorem move_points_increasing {f : Nat → Nat} {r : NativeRow}
    (hf : ∀ x y, x<y → f x < f y) (hr : r.points.Pairwise (· < ·)) :
    (moveRow f r).points.Pairwise (· < ·) := by
  simpa only [moveRow,List.pairwise_map] using hr.imp (fun h => hf _ _ h)

theorem move_idxOf (f : Nat → Nat) (hi : ∀ x y, f x = f y → x=y)
    (p : List Nat) (a : Nat) : (p.map f).idxOf (f a) = p.idxOf a := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    by_cases h : b=a
    · subst b
      simp
    · have hm : f b ≠ f a := fun h' => h (hi _ _ h')
      have h₁ : (b == a) = false := by simpa using h
      have h₂ : (f b == f a) = false := by simpa using hm
      simp [List.idxOf_cons,h₁,h₂,ih]

/-- Step of the *actual* projection: the physical path and row
are transported by the same address function. Parent depths and all
selected depths remain exact; next live stack uses the same transport. -/
theorem project_move (f : Nat → Nat) (hi : ∀ x y, f x = f y → x=y)
    (p : List Nat) (r : NativeRow) :
    projectContext (p.map f) (moveRow f r) =
      (projectContext p r).map (fun (k,q) => (k,q.map f)) := by
  unfold projectContext
  rw [move_key]
  cases h : r.key with
  | nil => rfl
  | cons i tail =>
    cases tail with
    | nil => rfl
    | cons q others =>
      have depths : (others.map f).map (List.idxOf · (p.map f)) =
          others.map (List.idxOf · p) := by
        simp only [List.map_map,Function.comp_def,move_idxOf f hi]
      simp only [List.map_cons,List.length_map,move_idxOf f hi]
      rw [depths]
      by_cases bad : p.idxOf q ≥ p.length
      · simp [bad]
      · simp only [if_neg bad]
        split
        · simp [List.map_append,List.map_take]
        · rfl

/-- On a raw block for which the translated live entrance is exactly
the pointwise address transport, all copied selected ancestors are
genuine at every append; this does not require a separate hypothesis
about depth increments for each row. -/
theorem project_block_move (f : Nat → Nat) (hi : ∀ x y, f x = f y → x=y)
    (p : List Nat) (rs : List NativeRow) :
    projectRows (p.map f) (rs.map (moveRow f)) = projectRows p rs := by
  induction rs generalizing p with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,projectRows,projectRows,project_move f hi]
    cases e : projectContext p r with
    | none => rfl
    | some pair =>
      rcases pair with ⟨k,q⟩
      simp [ih]

/-- Marks themselves also live inside the copied point row when source
marks genuinely annotate points. Formalizes clipping-free raw copy
only: filtering can delete annotations, not force a new address. -/
theorem move_marks_points {f : Nat → Nat} {r : NativeRow}
    (h : ∀ x ∈ r.stars, x ∈ r.points) :
    ∀ y ∈ (moveRow f r).stars, y ∈ (moveRow f r).points := by
  intro y hy
  simp only [moveRow,List.mem_map] at hy ⊢
  obtain ⟨x, hx, e⟩ := hy
  exact ⟨x,h x hx,e⟩

end RawTransport030

#print axioms RawTransport030.project_move
#print axioms RawTransport030.project_block_move
#print axioms RawTransport030.move_points_increasing
#print axioms RawTransport030.move_marks_points

