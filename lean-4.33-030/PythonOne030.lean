import NativePython030
import UncappedFilter030
import IndexBridge

namespace PythonOne030
open IBLP IBLP.WF030 MatrixStep030 UncappedFilter030 NativePython030 IndexBridge ControllerSites

/-- cap-free Python _native_completion computes in descending order
the chain of penultimate points. Shift is dealt with elsewhere. -/
def pyGap (A : Diagram) (r : Line) : List Nat :=
  if 2*r.period < r.pts.length then []
  else (inside (A++[r]) r.pivot r.center r.center).reverse

theorem inside_prefix_at {A B : Diagram} (p : A <+: B) (stop fuel cur : Nat)
    (rows : Rows A) (pos : 0<cur) (bound : cur≤A.length) :
    inside B stop fuel cur=inside A stop fuel cur := by
  induction fuel generalizing cur with
  | zero => rfl
  | succ n ih =>
    rw [inside,inside,lineInitial p bound pos]
    by_cases next : (line A cur).father≤stop
    · rw [if_pos next,if_pos next]
    · rw [if_neg next,if_neg next,
        ih _ (by omega) (Nat.le_trans (Nat.le_of_lt ((rows _ pos bound).left)) bound)]

theorem pyGap_eq {A : Diagram} {r : Line} (rows : Rows A)
    (h : Shape r (A.length+1)) : pyGap A r = IBLP.gap A r := by
  by_cases long : 2*r.period<r.pts.length
  · simp [pyGap,IBLP.gap,long]
  by_cases one : r.period=1
  · have len := h.longer
    have done : r.center=A.length+1 := by
      rw [Line.center,Line.count,one,h.final]
    have eq : r.father=r.pivot := by
      unfold Line.father Line.pivot Line.count
      rw [one, show r.pts.length - 1 - 1=r.pts.length-2 by omega]
    have read : line (A++[r]) (A.length+1)=r := by
      have q := lineApp A [r] rfl 0
      simp [line] at q ⊢
    rw [pyGap,if_neg long,IBLP.gap,if_pos (Or.inl one),done,inside,read,eq,if_pos (Nat.le_refl _), List.reverse_nil]
  · have lt := h.beforeEnd (j:=r.count) (by have := h.sum;have := h.pos;omega)
    simpa [pyGap,IBLP.gap,long,one] using
      congrArg List.reverse (inside_prefix_at (List.prefix_append A [r]) r.pivot
        r.center r.center rows (by have := h.pivotCenter;omega) (show r.center≤A.length from by change r.center<A.length+1 at lt;omega))

/-- Finite lists represent Python mark sets with increasing order.
Python does not call _mark_completion at index one (its record is
empty). Sorting marks changes only their representation. -/
def sortMarks (r : Line) : Line := {r with marks:=ordered r.marks}

theorem blank_sorted {A : Diagram} {r : Line} {N : Nat}
    (h : Shape r N) (book : Nat) :
    markCompletion A (List.replicate book []) r = sortMarks r := by
  have left : r.marks.flatMap (record A (List.replicate book []) r)=[] :=
    List.flatMap_eq_nil_iff.mpr (fun _ _ => emptyRecords _ _ _ _)
  have right : r.marks.flatMap (fun b => List.range' (b+1)
      (record A (List.replicate book []) r b).length)=[] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro b _
    rw [emptyRecords]
    rfl
  by_cases nil : r.marks=[]
  · rw [markCompletion,if_pos (List.isEmpty_iff.mpr nil)]
    cases r with
    | mk per pts marks =>
      change marks=[] at nil
      subst marks
      simp [sortMarks,ordered]
  rw [markCompletion,if_neg (by simpa using nil)]
  dsimp only
  rw [left,right]
  have pts := sortedSelf h.inc
  cases r
  simp [sortMarks,pts]

def cutEach (B : Diagram) : Nat → Diagram
  | 0 => B
  | n+1 => (cutEach B n).dropLast

theorem cutEach_eq (B : Diagram) (n : Nat) :
    cutEach B n = B.take (B.length-n) := by
  induction n with
  | zero => simp [cutEach]
  | succ k ih =>
    rw [cutEach,ih,List.dropLast_eq_take,List.length_take,Nat.min_eq_left (by omega),List.take_take]
    congr 1
    omega

/-- Python uses _copy_one_top_row_replace_last, calls the native completion
on this row, and cuts exactly the number of inserted rows. -/
def pyOne (X : Diagram) : Diagram :=
  let A := X.dropLast
  let s := sortMarks (pyTransfer X (rootLine X))
  let T := pyGap A s
  cutEach (A ++ pyFamily X.length s T) T.length

theorem pyOne_eq {X : Diagram} (p : Path D X) (nz : 0<(active X).pivot) :
    pyOne X = op X 1 := by
  let A := X.dropLast
  let r := replacement X
  let s := sortMarks r
  have fr := frame_from_path p nz
  have bare := (setup p nz 0).toBare
  have frontSize : A.length+1=X.length := by
    rw [show A=X.dropLast from rfl,List.length_dropLast,Nat.sub_add_cancel fr.ne]
  have rH : Shape r (A.length+1) := by
    rw [frontSize]
    exact fr.ready.shaped fr.rows
  have sH : Shape s (A.length+1) := by
    exact ⟨rH.inc,rH.last,rH.pos,rH.len,rH.kind⟩
  have bw : Window s := by
    intro b mb
    have inRaw : b∈r.marks := by
      have e := List.mergeSort_perm r.marks (fun x y : Nat => decide (x≤y))
      exact (e.mem_iff).mp mb
    have ink := bare.mark (Nat.le_refl (active X).pivot) (Nat.le_of_lt fr.room)
    have same : line (copy X) (shiftPt X (active X).pivot)=r := by
      exact fr.here (Nat.le_refl _) (Nat.le_of_lt fr.room)
    have v := ink.window
    change ∀ b∈(line (copy X) (shiftPt X (active X).pivot)).marks,
      Interior (line (copy X) (shiftPt X (active X).pivot)) b at v
    rw [same] at v
    exact v b inRaw
  have cv : Layout s := by
    have mem : rootLine X∈X := by
      unfold rootLine line
      rw [List.getElem?_eq_getElem (by have := fr.room;omega),Option.getD_some]
      exact List.getElem_mem _
    have orig := transfer_layout (X:=X) (C:=active X) (true_layout p _ mem)
    change Layout r at orig
    rcases orig with one|big
    · exact Or.inl ⟨one.1,by change ordered r.marks=[]; simp [one.2,ordered]⟩
    · exact Or.inr big
  have eqF : pyFamily X.length s (IBLP.gap A s) = family X.length s (IBLP.gap A s) := by
    by_cases e : IBLP.gap A s=[]
    · simp [pyFamily,family,e]
    have g := inGap fr.rows.dropLast sH
    have wide := gapBounds fr.rows.dropLast sH (List.getLast_mem e)
    have big : 2≤s.count := by
      rcases cv with o|o
      · exact False.elim (by have := o.1; have := wide.1;omega)
      · exact o.1
    rw [←frontSize]
    exact familyExact (familyShape sH wide.1 big g) bw
  have filt : pyTransfer X (rootLine X)=r :=
    pyTransfer_eq bare (low_fix p nz) (Nat.le_refl _) (Nat.le_of_lt fr.room)
  have front := fr.ready.start
  obtain ⟨tail,hcopy⟩ := front
  have cutRaw : (copy X).dropLast.drop (X.length-1)=r::tail := by
    rw [hcopy,← List.length_dropLast,List.drop_left]
  have lenFam : (family X.length s (IBLP.gap A s)).length=(IBLP.gap A s).length+1 := by
    unfold family
    split
    · rename_i e
      rw [List.isEmpty_iff.mp e]
      rfl
    simp
  have book : markCompletion A (List.replicate (X.length-1) []) r=s :=
    blank_sorted rH _
  rw [op,if_neg (by omega),if_pos rfl]
  unfold pyOne
  rw [filt]
  change cutEach (A ++ pyFamily X.length s (pyGap A s)) (pyGap A s).length =
    (expand X 1).take X.length
  rw [pyGap_eq fr.rows.dropLast sH,eqF,cutEach_eq,List.length_append,lenFam,
    show A.length+((IBLP.gap A s).length+1)-(IBLP.gap A s).length=X.length by omega]
  rw [expand,copies,copies,cutRaw,List.length_cons,scan]
  change (A++family X.length s (IBLP.gap A s)).take X.length =
    (scan _ (A++family (A.length+1) (markCompletion A _ r) (IBLP.gap A (markCompletion A _ r))) _ _).take X.length
  simp only [book,frontSize]
  have equal_take {C B : Diagram} (pre : C <+: B) (bound : X.length≤C.length) :
      C.take X.length = B.take X.length := by
    have a := congrArg (List.take X.length) (List.prefix_iff_eq_take.mp pre)
    rw [List.take_take,Nat.min_eq_left bound] at a
    exact a
  exact equal_take (scanPrior _ _ _ _) (by rw [List.length_append,lenFam];omega)
/-- Python's zero sentinel is represented by the empty Lean diagram.
On nonempty diagrams its literal successor condition is two points
with initial point 0. -/
def pyTrivial (X : Diagram) : Prop :=
  X=[] ∨ ((active X).pts.length=2 ∧ (active X).minPt=0)

theorem py_trivial_iff {X : Diagram} (p : Path D X) :
    pyTrivial X ↔ (active X).pivot=0 := by
  by_cases empty : X=[]
  · subst X
    exact ⟨fun _ => rfl,fun _ => .inl rfl⟩
  let r := active X
  have len : 0<X.length := List.length_pos_iff.mpr empty
  have sh : Shape r X.length := (sound030.ofPath p).rows.top len
  have cnt := sh.posCount
  have sum := sh.sum
  have per := sh.pos
  constructor
  · rintro (bad|⟨n,z⟩)
    · contradiction
    have one : r.count=1 := by change r.pts.length=2 at n;omega
    change r.minPt=0 at z
    change r.pivot=0
    simpa [Line.pivot,Line.minPt,one] using z
  · intro hz
    change r.pivot=0 at hz
    have one : r.count=1 := by
      apply Nat.le_antisymm _ (by omega)
      apply Nat.le_of_not_gt
      intro h
      have t := sh.strictly (j:=0) (k:=r.count-1) (by omega) (by omega)
      change r.atN 0<r.pivot at t
      omega
    have short : r.period=1 := count_one_period_one p (ControllerSites.active_member len) one
    right
    refine ⟨by change r.pts.length=2;omega,?_⟩
    change r.minPt=0
    simpa [Line.pivot,Line.minPt,one] using hz

end PythonOne030
#print axioms PythonOne030.pyOne_eq
#print axioms PythonOne030.py_trivial_iff
