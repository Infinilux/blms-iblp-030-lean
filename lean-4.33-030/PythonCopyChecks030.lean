import UncappedFilter030

namespace PythonCopyChecks030
open IBLP IBLP.WF030 MatrixStep030 UncappedFilter030
variable {X : Diagram} {x y v : Nat}

/-- Exact optional map from Python's f closure. The middle
binary search is represented by the index of a present value. -/
def pyMap (X : Diagram) (x : Nat) : Option Nat :=
  let r := active X
  if x<r.minPt then some x
  else if r.pivot≤x then some (x+(X.length-r.pivot))
  else if x∈r.pts then r.pts[r.pts.idxOf x+r.period]? else none

theorem pyMap_if_valid (fr : Frame X) (h : CanSend (active X) x) :
    pyMap X x = some (shiftPt X x) := by
  by_cases lo : x<(active X).minPt
  · simp [pyMap,shiftPt,Line.ap,lo]
  by_cases hi : (active X).pivot≤x
  · simp [pyMap,shiftPt,Line.ap,lo,hi]
  have mem := List.mem_of_mem_take (h (by omega) (by omega))
  have idx := fr.ctrl.oldLoc mem (by omega)
  have sz := fr.ctrl.sum
  have z : (active X).pts.idxOf x+(active X).period < (active X).pts.length := by omega
  simp only [pyMap,if_neg lo,if_neg hi,if_pos mem,shiftPt,Line.ap]
  rw [Line.atN,List.getElem?_eq_getElem z]
  rfl

/-- No None from either point mapping or mark mapping, and the
inverse dictionary has no collision on any two distinct source points. -/
theorem row_py_map (fr : Bare X n) (lo : (active X).pivot≤v) (hi : v≤X.length) :
    (∀ x∈(line X v).pts, pyMap X x = some (shiftPt X x)) ∧
    (∀ x∈(line X v).marks, pyMap X x = some (shiftPt X x)) ∧
    ∀ x∈(line X v).pts, ∀ y∈(line X v).pts, pyMap X x=pyMap X y → x=y := by
  have points : ∀ x∈(line X v).pts, pyMap X x=some (shiftPt X x) :=
    fun _ m => pyMap_if_valid fr.toFrame (fr.dom lo hi m)
  refine ⟨points,?_,?_⟩
  · intro x m
    exact points x (((fr.ink v lo hi).window x m).data
      (fr.rows v (Nat.lt_of_lt_of_le fr.pos lo) hi)).1
  intro x xm y ym e
  rw [points x xm,points y ym,Option.some.injEq] at e
  rcases Nat.lt_trichotomy x y with h|h|h
  · have le := fr.order (fr.dom lo hi xm) (fr.dom lo hi ym) h
    omega
  · exact h
  · have le := fr.order (fr.dom lo hi ym) (fr.dom lo hi xm) h
    omega

/-- Sorting a set of the mapped destinations cannot delete a point or
change the already increasing result. This characterizes exactly any
implementation of sorted(set(mapped)): no iteration order of the set
is assumed. -/
theorem sorted_set_exact (fr : Frame X) (lo : (active X).pivot≤v) (hi : v≤X.length)
    (l : List Nat) (strict : l.Pairwise (·<·))
    (set_eq : ∀ x, x∈l ↔ ∃ y∈(line X v).pts, pyMap X y=some x) :
    l = (transfer X (active X) (line X v)).pts := by
  let w := (transfer X (active X) (line X v)).pts
  have inc : w.Pairwise (·<·) := (fr.transferred lo hi).inc
  refine List.Perm.eq_of_pairwise (le:=fun a b : Nat => a≤b)
    (fun a b _ _ lhs rhs => Nat.le_antisymm lhs rhs) (strict.imp Nat.le_of_lt)
    (inc.imp Nat.le_of_lt) ?_
  apply (List.perm_ext_iff_of_nodup (strict.imp Nat.ne_of_lt) (inc.imp Nat.ne_of_lt)).mpr
  intro x
  rw [set_eq]
  change _ ↔ x∈(line X v).pts.map (shiftPt X)
  rw [List.mem_map]
  constructor
  · rintro ⟨y,ym,e⟩
    rw [pyMap_if_valid fr (fr.dom lo hi ym),Option.some.injEq] at e
    exact ⟨y,ym,e⟩
  · rintro ⟨y,ym,e⟩
    exact ⟨y,ym,by rw [pyMap_if_valid fr (fr.dom lo hi ym),e]⟩

theorem copies_py_map_exact (p : Path D X) (nz : 0<(active X).pivot) (m : Nat)
    {v : Nat} (lo : (active (copies X m)).pivot≤v) (hi : v≤(copies X m).length) :
    ∀ x∈(line (copies X m) v).pts, pyMap (copies X m) x = some (shiftPt (copies X m) x) :=
  (row_py_map ((setup p nz 0).toBare.all m) lo hi).1
end PythonCopyChecks030
#print axioms PythonCopyChecks030.row_py_map
#print axioms PythonCopyChecks030.sorted_set_exact
#print axioms PythonCopyChecks030.copies_py_map_exact
