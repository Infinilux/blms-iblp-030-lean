import Std
set_option autoImplicit false
namespace Concrete030
structure NativeRow where
  step : Nat
  points : List Nat
  marks : List Nat
  deriving Repr, DecidableEq
abbrev Columns := List (List Nat)
def initialNative : List NativeRow :=
  [⟨1, [0,1], []⟩, ⟨1, [0,1,2], []⟩, ⟨2, [0,1,2,3], []⟩,
   ⟨1, [2,3,4], []⟩, ⟨2, [2,3,4,5], []⟩]
def initialMatrix : Columns := [[0], [1,1], [2,1], [3,3], [4,3]]
/-- 0 is the old address 5; b+1 is first row of the b-th zero-based block. -/
def base : Nat → Nat
  | 0 => 5
  | b+1 => base b + (b+1)
def rawKey (r : NativeRow) : List Nat :=
  r.points.take 1 ++ r.points.drop r.step
def body (b t : Nat) : List Nat :=
  (List.range t).map (fun i => base (b+1) + i)
/-- Native central completion: sorted padding, ancestor, full star band, self. -/
def nativeRow (b t : Nat) : NativeRow :=
  let m := min t b
  let padding := (List.range m).map base
  let marks := body b t
  ⟨3+m, [2,3,4] ++ padding ++ [base b] ++ marks ++ [base (b+1)+t], marks⟩
def rising (b t : Nat) : List Nat :=
  (List.range t).map (fun i => b+6+i)
def ancestorDepths (b t : Nat) : List Nat := [2,b+5] ++ rising b t
def emit (depths : List Nat) : List Nat :=
  match depths.reverse with
  | [] => []
  | h :: hs => h :: hs.map Nat.succ
/-- Matrix loop appends the preceding member as next nearest ancestor. -/
def treeDepths (b : Nat) : Nat → List Nat
  | 0 => [2,b+5]
  | t+1 => treeDepths b t ++ [b+6+t]
theorem rising_succ (b t : Nat) : rising b (t+1) = rising b t ++ [b+6+t] := by
  simp [rising, List.range_succ, List.map_append]
theorem treeDepths_eq (b t : Nat) : treeDepths b t = ancestorDepths b t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [treeDepths, ih, ancestorDepths, rising_succ, List.append_assoc]
theorem native_key (b t : Nat) :
    rawKey (nativeRow b t) = [2,base b] ++ body b t ++ [base (b+1)+t] := by
  have hlen : ([2,3,4] ++ (List.range (min t b)).map base : List Nat).length =
      3 + min t b := by simp; omega
  change [2] ++ ([2,3,4] ++ (List.range (min t b)).map base ++ [base b] ++ body b t ++
    [base (b+1)+t]).drop (3 + min t b) = _
  rw [← hlen]
  simp only [List.append_assoc, List.drop_left]
  simp [List.append_assoc]
def blockDepth (b x : Nat) : Nat :=
  if x == 2 then 2
  else if x == base b then b+5
  else b+6+(x-base (b+1))
theorem base_ge (b : Nat) : 5 ≤ base b := by
  induction b with
  | zero => decide
  | succ b ih => simp only [base]; omega
theorem base_step (b : Nat) : base b < base (b+1) := by
  simp only [base]; omega
theorem depth_body (b t : Nat) : (body b t).map (blockDepth b) = rising b t := by
  unfold body rising
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  have h₁ := base_ge b
  have h₂ := base_step b
  have hne : base (b+1)+i ≠ 2 := by omega
  have hnd : base (b+1)+i ≠ base b := by omega
  simp [Function.comp_def, blockDepth, hne, hnd]; omega
def projectRow (b : Nat) (r : NativeRow) : List Nat :=
  emit (((rawKey r).take ((rawKey r).length-1)).map (blockDepth b))
def matrixRow (b t : Nat) : List Nat := emit (treeDepths b t)
theorem project_nativeRow (b t : Nat) :
    projectRow b (nativeRow b t) = matrixRow b t := by
  unfold projectRow matrixRow
  rw [native_key, treeDepths_eq, List.length_append]
  simp only [List.length_singleton, Nat.add_sub_cancel, List.take_left]
  have hb : base b ≠ 2 := by have h := base_ge b; omega
  simp [ancestorDepths, List.map_append, depth_body, blockDepth, hb]
def nativeBlock (b : Nat) : List NativeRow :=
  (List.range (b+2)).map (nativeRow b)
def matrixBlock (b : Nat) : Columns :=
  (List.range (b+2)).map (matrixRow b)
theorem project_nativeBlock (b : Nat) :
    (nativeBlock b).map (projectRow b) = matrixBlock b := by
  unfold nativeBlock matrixBlock
  rw [List.map_map]
  apply List.map_congr_left
  intro t _
  exact project_nativeRow b t
theorem nativeBlock_length (b : Nat) : (nativeBlock b).length = b + 2 := by
  simp [nativeBlock]
/-- The native middle-row completion unwinds the fully filled row backwards.
The first cut is special: remove only the row itself. The other cuts also
remove the point indexed by original length minus step and decrement step.
On these rows the star update deletes the largest star. -/
def nativeCut (first : Bool) (r : NativeRow) : NativeRow :=
  if first then ⟨r.step, r.points.dropLast, r.marks.dropLast⟩
  else ⟨r.step - 1, r.points.dropLast.eraseIdx (r.points.length-r.step), r.marks.dropLast⟩

theorem body_succ (b t : Nat) : body b (t+1) = body b t ++ [base (b+1)+t] := by
  simp [body, List.range_succ, List.map_append]

@[simp] private theorem dropLast_snoc (l : List Nat) (a : Nat) :
    (l ++ [a]).dropLast = l := by
  rw [List.dropLast_append_of_ne_nil (by simp)]
  simp

theorem native_cut_first (b : Nat) :
    nativeCut true (nativeRow b (b+1)) = nativeRow b b := by
  have h : min (b+1) b = b := by omega
  simp only [nativeCut, if_true, nativeRow, h, Nat.min_self, body_succ, dropLast_snoc]
  congr 1
  simp only [List.append_assoc]

private theorem native_padding_index (b t : Nat) :
    (nativeRow b (t+1)).points.length - (nativeRow b (t+1)).step = 3+t := by
  rw [show 3+t = 2+(t+1) by omega]
  unfold nativeRow
  simp [body]
  omega

theorem native_cut_regular (b t : Nat) (ht : t+1 ≤ b) :
    nativeCut false (nativeRow b (t+1)) = nativeRow b t := by
  unfold nativeCut
  simp only [Bool.false_eq_true, if_false, native_padding_index b t]
  have h₁ : min (t+1) b = t+1 := by omega
  have h₂ : min t b = t := by omega
  let pre := ([2,3,4] ++ (List.range t).map base : List Nat)
  have hlen : pre.length = 3+t := by simp [pre]; omega
  have hpre : [2,3,4] ++ (List.range (t+1)).map base = pre ++ [base t] := by
    simp [List.range_succ, List.map_append, List.append_assoc, pre]
  simp only [nativeRow, h₁, h₂, body_succ, hpre, dropLast_snoc, Nat.add_sub_assoc (show 1 ≤ 1 by decide), Nat.sub_self, Nat.add_zero]
  have hr : List.eraseIdx (pre ++ base t :: ([base b] ++ body b t ++ [base (b+1)+t])) (3+t) =
      pre ++ ([base b] ++ body b t ++ [base (b+1)+t]) := by
    rw [← hlen, List.eraseIdx_append_of_length_le (Nat.le_refl _), Nat.sub_self,
      List.eraseIdx_cons_zero]
  change NativeRow.mk (3+(t+1)-1)
    (List.eraseIdx (pre ++ [base t] ++ [base b] ++ (body b t ++ [base (b+1)+t])) (3+t))
    (body b t) = _
  simp only [List.append_assoc, List.singleton_append] at hr ⊢
  change NativeRow.mk (3+(t+1)-1)
    ((pre ++ base t :: (base b :: (body b t ++ [base (b+1)+t]))).eraseIdx (3+t)) (body b t) = _
  simp only [List.cons_append] at hr
  rw [hr]
  simp [pre, List.append_assoc]; omega

#print axioms native_cut_first
#print axioms native_cut_regular


def rewindNative : Nat → NativeRow → List NativeRow
  | 0, r => [r]
  | t+1, r => rewindNative t (nativeCut false r) ++ [r]

theorem rewindNative_eq (b t : Nat) (ht : t ≤ b) :
    rewindNative t (nativeRow b t) = (List.range (t+1)).map (nativeRow b) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rewindNative, native_cut_regular b t ht, ih (by omega), List.range_succ (n := t+1), List.map_append]
    rfl

def finishNative (b : Nat) (filled : NativeRow) : List NativeRow :=
  rewindNative b (nativeCut true filled) ++ [filled]

theorem finishNative_eq (b : Nat) : finishNative b (nativeRow b (b+1)) = nativeBlock b := by
  rw [finishNative, native_cut_first, rewindNative_eq b b (Nat.le_refl b),
    nativeBlock, List.range_succ (n := b+1), List.map_append]
  rfl

theorem project_completed_native (b : Nat) :
  (finishNative b (nativeRow b (b+1))).map (projectRow b) = matrixBlock b := by
  rw [finishNative_eq, project_nativeBlock]

#print axioms project_completed_native


def nativeBlocks : Nat → List (Nat × NativeRow)
  | 0 => []
  | b+1 => nativeBlocks b ++ (finishNative b (nativeRow b (b+1))).map (fun r => (b,r))
def matrixBlocks : Nat → Columns
  | 0 => []
  | b+1 => matrixBlocks b ++ matrixBlock b
def projectBlocks (r : List (Nat × NativeRow)) : Columns :=
  r.map (fun x => projectRow x.1 x.2)
theorem project_fullBlocks (b : Nat) :
    projectBlocks (nativeBlocks b) = matrixBlocks b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [nativeBlocks, finishNative_eq, matrixBlocks, projectBlocks, List.map_append, List.map_map]
    change projectBlocks (nativeBlocks b) ++ (nativeBlock b).map (projectRow b) =
      matrixBlocks b ++ matrixBlock b
    rw [ih, project_nativeBlock]
theorem fullBlocks_count (b : Nat) : (nativeBlocks b).length + 5 = base (b+1) - 1 := by
  induction b with
  | zero => decide
  | succ b ih =>
    simp only [nativeBlocks, finishNative_eq, List.length_append, List.length_map, nativeBlock_length]
    rw [show base (b+1+1) = base (b+1) + (b+2) by rfl]
    have h := base_ge (b+1)
    omega
def nativeSuffix : Nat → List (Nat × NativeRow)
  | 0 => []
  | 1 => [(0,nativeCut true (nativeRow 0 1))]
  | b+2 => nativeBlocks (b+1)
def matrixSuffix : Nat → Columns
  | 0 => []
  | 1 => [matrixRow 0 0]
  | b+2 => matrixBlocks (b+1)
theorem root_suffix_all (n : Nat) :
    projectBlocks (nativeSuffix n) = matrixSuffix n := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n => exact project_fullBlocks (n+1)
theorem root_index_one :
    initialMatrix ++ matrixSuffix 1 = [[0],[1,1],[2,1],[3,3],[4,3],[5,3]] := rfl
theorem root_index_three :
    initialMatrix ++ matrixSuffix 3 =
      [[0],[1,1],[2,1],[3,3],[4,3],[5,3],[6,6,3],[6,3],[7,7,3],[8,8,7,3]] := rfl
#print axioms project_nativeRow
#print axioms project_fullBlocks
#print axioms fullBlocks_count
#print axioms root_suffix_all
#print axioms root_index_three


section SimpleBlocks

/-- Raw copying without central filling or star completion. The stride stays
fixed and all physical addresses are transported. The native engine also
sorts and de-duplicates: when the moved addresses remain strictly increasing,
the sorted image is this list. -/
def copyRaw (σ : Nat → Nat) (r : NativeRow) : NativeRow :=
  ⟨r.step, r.points.map σ, r.marks.map σ⟩

def projectAt (depth : Nat → Nat) (r : NativeRow) : List Nat :=
  emit ((rawKey r).dropLast.map depth)

theorem rawKey_copyRaw (σ : Nat → Nat) (r : NativeRow) :
    rawKey (copyRaw σ r) = (rawKey r).map σ := by
  simp [rawKey, copyRaw, List.map_append, ← List.map_take, ← List.map_drop]

theorem projected_copyRaw (σ d : Nat → Nat) (r : NativeRow) :
    projectAt d (copyRaw σ r) = emit ((rawKey r).dropLast.map (fun x => d (σ x))) := by
  simp [projectAt, rawKey_copyRaw, ← List.map_dropLast, List.map_map, Function.comp_def]

theorem emit_shift (k : Nat) (d : List Nat) :
    emit (d.map (· + k)) = (emit d).map (· + k) := by
  unfold emit
  rw [← List.map_reverse]
  cases d.reverse with
  | nil => rfl
  | cons h ts =>
    simp only [List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply]
    omega

/-- Entire simple blocks commute with projection when inherited depths
undergo one common uniform shift on each row's selected ancestor points.
This is an explicitly conditional lemma; it neither assumes nor proves
that arbitrary native blocks satisfy its no-completion/transport premises. -/
theorem project_raw_full_block (rs : List NativeRow)
    (σ dOld dNew : Nat → Nat) (k : Nat)
    (h : ∀ r ∈ rs, ∀ x ∈ (rawKey r).dropLast, dNew (σ x) = dOld x + k) :
    (rs.map (copyRaw σ)).map (projectAt dNew) =
      (rs.map (projectAt dOld)).map (List.map (· + k)) := by
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro r hr
  simp only [Function.comp_def, projected_copyRaw]
  have hm : (rawKey r).dropLast.map (fun x => dNew (σ x)) =
      ((rawKey r).dropLast.map dOld).map (· + k) := by
    rw [List.map_map]
    exact List.map_congr_left (h r hr)
  rw [hm, emit_shift]
  rfl

#print axioms project_raw_full_block

end SimpleBlocks

end Concrete030

def main (args : List String) : IO Unit := do
  let n := args.headD "10"
  let some lim := n.toNat? | throw (IO.userError "expected last index")
  for k in List.range (lim+1) do
    let rows := Concrete030.initialNative ++ (Concrete030.nativeSuffix k).map Prod.snd
    let all := (rows.map (·.step), rows.map (·.points), rows.map (·.marks),
      Concrete030.initialMatrix ++ Concrete030.matrixSuffix k)
    IO.println (reprStr all)

