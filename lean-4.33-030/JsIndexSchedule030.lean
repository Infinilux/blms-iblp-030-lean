import MatrixInitial030
import IndexBridge

/-!
The outer loop and immediate append-stop of the pinned BLMS-v0.4
expand() routine, on the uncapped finite arithmetic semantics.
The function jsIndexOne doesn't compute any subsequent member/row.
-/
namespace JsIndexSchedule030
open IBLP IBLP.WF030 MatrixCodec030 MatrixProgram030 MatrixOperation030 MatrixClosed030
open MatrixStep030 MatrixInitial030 ControllerSites RawColumnBridge PullStackBridge

/-- Iterations of the JS loop b=1; b<Math.max(n,2); b++, in order. -/
def copiesLoop (n : Nat) := List.range' 1 (max n 2-1)

theorem copiesLoop_mem {n b : Nat} :
    b ∈ copiesLoop n ↔ 1≤b ∧ b<max n 2 := by
  rw [copiesLoop,List.mem_range'_1]
  have := Nat.le_max_right n 2
  omega

theorem copiesLoop_one : copiesLoop 1=[1] := rfl

theorem copiesLoop_many (n : Nat) (h : 2≤n) :
    copiesLoop n=List.range' 1 (n-1) := by
  rw [copiesLoop,Nat.max_eq_left h]

/-- Earliest JavaScript return with n===1; the first append uses
the nonterminal w before another iteration can add the last address to w.
The empty branch is never reached on the actual strict domain. -/
def jsIndexOne (k : K) : K :=
  let C := decodePair k k.length
  let i := cut C
  let r := decodePair k i
  let s := beginBlock C k.dropLast id
  if 0 < width C r s i (d r-1) + spill C r s i then
    s.out ++ [choices C r s i]
  else s.out

theorem rows_prefix_of_le (k : K) (C : Pairs) (s : BlockState) {i j : Nat}
    (h : i≤j) : (rows k C s i).out <+: (rows k C s j).out := by
  induction h with
  | refl => exact List.prefix_refl _
  | @step j _ ih =>
    exact ih.trans (by rw [rows]; exact List.prefix_append _ _)

theorem firstWrite_prefix (C r : Pairs) (s : BlockState) (i : Nat)
    (positive : 0 < width C r s i (d r-1) + spill C r s i) :
    s.out ++ [choices C r s i] <+: (write C r s i).out := by
  unfold write
  dsimp only
  obtain ⟨l,h⟩ : [0] <+: List.range (width C r s i (d r-1) + spill C r s i) := by
    rw [List.prefix_iff_eq_take,List.length_singleton,List.take_range,Nat.min_eq_left positive]
    rfl
  conv => rhs; arg 2; rw [← h, List.map_append]
  simp only [List.map_singleton,List.range'_zero,List.append_nil]
  rw [←List.append_assoc]
  exact List.prefix_append _ _

theorem initial_write_nonempty {X : Diagram} (p : Path D X) (nz : 0<(active X).pivot) :
    let C := decodePair (physical X) (physical X).length
    let i := cut C
    let r := decodePair (physical X) i
    let s := beginBlock C (physical X).dropLast id
    0 < width C r s i (d r-1) + spill C r s i := by
  have fr := frame_from_path p nz
  have ctrl : decodePair (physical X) (physical X).length=control X := by
    rw [plen,decodePair_exact p fr.ne (Nat.le_refl _)]
    change reprPair (line X X.length)=reprPair (active X)
    rw [activeLine]
  dsimp only
  rw [ctrl,cc,decodePair_exact p nz (Nat.le_of_lt fr.room)]
  have pre : Prior X 0 id := fun x lo hi => rfl
  have h := seed_ok (m:=0) p nz pre
  rw [expand_zero] at h
  rw [show (physical X.dropLast)= (physical X).dropLast from List.map_dropLast] at h
  let k := Block.mk X 0
  let i := (active X).pivot
  let s := beginBlock (control X) (physical X).dropLast id
  change 0 < width (control X) (data X i) s i (d (data X i)-1) + spill (control X) (data X i) s i
  have w : width (control X) (data X i) s i (d (data X i)-1) = (k.pad i).length+1 :=
     h.final_width MatrixClosed030.codec p fr (Nat.le_refl _) fr.room
  rw [w]
  omega

/-- The imperative n===1 first-append output is exactly the prefix used
by the cap-free formal expansion. This does not appeal to a trace test. -/
theorem literal_index_one {X : Diagram} (p : Path D X) (nz : 0<(active X).pivot) :
    jsIndexOne (physical X)=step (physical X) 1 := by
  let k := physical X
  let C := decodePair k k.length
  let i := cut C
  let r := decodePair k i
  let s := beginBlock C k.dropLast id
  have pos := initial_write_nonempty p nz
  change 0 < width C r s i (d r-1) + spill C r s i at pos
  have ctrl : C=control X := by
    change decodePair (physical X) (physical X).length=control X
    have fr := frame_from_path p nz
    rw [plen,decodePair_exact p fr.ne (Nat.le_refl _)]
    change reprPair (line X X.length)=reprPair (active X)
    rw [activeLine]
  have fr := frame_from_path p nz
  have before : 0<k.length-i := by
    change 0<(physical X).length-cut C
    rw [ctrl,plen,cc]
    exact Nat.sub_pos_of_lt fr.room
  have len : (s.out ++ [choices C r s i]).length=k.length := by
    have : 0<k.length := by omega
    simp [s,beginBlock,List.length_dropLast]
    omega
  have pre : s.out ++ [choices C r s i] <+: (blocks k C 1).1 := by
    have init : s.out ++ [choices C r s i] <+: (write C r s i).out :=
      firstWrite_prefix C r s i pos
    have one : 1≤k.length-cut C := before
    exact init.trans (rows_prefix_of_le k C s one)
  have stepBranch : ¬(1=0 ∨ Kp k k.length=0) := by
    rw [show k=physical X from rfl,Kp_physical p,plen,parent,activeLine,
      IndexBridge.father_zero_iff_pivot p fr.ne]
    omega
  change jsIndexOne k=step k 1
  rw [show jsIndexOne k=s.out ++ [choices C r s i] by
    unfold jsIndexOne
    exact if_pos pos]
  rw [step,if_neg stepBranch,if_pos rfl]
  exact (List.prefix_iff_eq_take.mp pre).trans (by rw [len])

theorem literal_index_one_physical {X : Diagram} (p : Path D X)
    (nz : 0<(active X).pivot) :
    jsIndexOne (physical X)=physical (op X 1) :=
  (literal_index_one p nz).trans (physical_step p 1)

end JsIndexSchedule030
#print axioms JsIndexSchedule030.literal_index_one
#print axioms JsIndexSchedule030.literal_index_one_physical
