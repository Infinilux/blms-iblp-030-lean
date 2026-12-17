import Translator030
namespace UncappedFilter030
open IBLP IBLP.WF030 MatrixStep030
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X : Diagram} {v t b m n : Nat}

/-- A marked source edge cannot straddle the marked controller's start
when its bottom is low. This is imposed neither on the expand function
nor on reachability. -/
def LowFix (X : Diagram) := ∀ v, (active X).pivot≤v → v≤X.length →
  ∀ b t, b∈(line X v).marks → Strand (line X) ((line X v).paired b) t b →
  t<(active X).pivot → (line X v).paired b < (active X).minPt →
  (active X).marks≠[] → (line X v).afterPaired b<(active X).minPt

theorem low_fix (p : Path D X) (nz : 0<(active X).pivot) : LowFix X := by
  intro v lo hi b t mark path lt lower someMark
  by_cases e : v=X.length
  · subst v
    rw [activeLine] at lower
    have h := (ControllerSites.frame_from_path p nz).ctrl
    have mem := ((sound030.ofPath p).indexed X.length (by omega) (Nat.le_refl _)).window
    rw [activeLine] at mark mem
    have present := ((mem _ mark).data h).2.2.1
    have l := List.idxOf_lt_length_of_mem present
    have bnd := h.mono (Nat.zero_le _) l
    rw [Line.indexValue present] at bnd
    exact (Nat.not_lt_of_ge bnd lower).elim
  exact (allFills030 p nz 0 v lo (by omega)).lowFix b t mark path lt lower someMark

theorem min_shift (fr : Frame X) :
    (active (copy X)).minPt=shiftPt X (active X).minPt := by
  rw [fr.ready.control,Line.minPt,transferAt _ _ _ (by have := fr.ctrl.longer;omega)]
  rfl

theorem before_min_iff (fr : Frame X) {x : Nat} (dom : CanSend (active X) x) :
    shiftPt X x < (active (copy X)).minPt ↔ x < (active X).minPt := by
  rw [min_shift fr]
  have min := fr.ctrl.domain fr.ctrl.minMem
  refine ⟨?_,fr.order dom min⟩
  intro lt
  rcases Nat.lt_trichotomy x (active X).minPt with r|r|r
  · exact r
  · rw [r] at lt;omega
  have := fr.order min dom r
  omega

theorem advance_at (fr : Bare X n) (inv : LowFix X) (lo : (active X).pivot≤v)
    (hi : v≤X.length) (mb : b∈(line (copy X) (shiftPt X v)).marks)
    (str : Strand (line (copy X)) ((line (copy X) (shiftPt X v)).paired b) t b)
    (lt : t<(active (copy X)).pivot)
    (low : (line (copy X) (shiftPt X v)).paired b < (active (copy X)).minPt)
    (mks : (active (copy X)).marks≠[]) :
    (line (copy X) (shiftPt X v)).afterPaired b < (active (copy X)).minPt := by
  rw [fr.here lo hi] at mb
  obtain ⟨z,g,rfl⟩ := List.mem_map.mp mb
  have mark := (List.mem_filter.mp g).1
  have ink := fr.ink _ lo hi
  have cv := ink.window _ mark
  have sh := fr.rows _ (Nat.lt_of_lt_of_le fr.pos lo) hi
  have sh' : Shape (line (copy X) (shiftPt X v)) (shiftPt X v) := by
    rw [fr.here lo hi];exact fr.transferred lo hi
  obtain ⟨_,a,b⟩ := (fr.single lo hi).star sh sh' cv
  change Strand (line (copy X)) ((line (copy X) (shiftPt X v)).paired (shiftPt X z))
    t (shiftPt X z) at str
  change (line (copy X) (shiftPt X v)).paired (shiftPt X z) < _ at low
  change (line (copy X) (shiftPt X v)).afterPaired (shiftPt X z) < _
  rw [a] at low str
  rw [b]
  have ws := cv.data sh
  have paired := fr.dom lo hi ws.2.2.1
  have after := fr.dom lo hi ws.2.2.2.1
  have next := (before_min_iff fr.toFrame paired).mp low
  have activeMark : (active X).marks≠[] := by
    intro e
    apply mks
    rw [fr.ready.control]
    simp [transfer,e]
  obtain ⟨u,ray,_⟩ := ink.target _ mark
  apply (before_min_iff fr.toFrame after).mpr
  apply inv v lo hi z u mark ray _ next activeMark
  apply Nat.lt_of_not_ge
  intro hiu
  have last := ws.2.1
  have lift : Strand (line (copy X)) (shiftPt X ((line X v).paired z))
      (shiftPt X u) (shiftPt X z) :=
    ray.lift _ (fun w p q => fr.edgeMap (Nat.le_trans hiu p) (by omega))
  have eq : t=shiftPt X u := Option.some.inj
      ((str.chaseLast (Nat.le_refl _)).symm.trans (lift.chaseLast (Nat.le_refl _)))
  rw [fr.ready.nextPivot fr.ctrl,eq,fr.strip hiu] at lt
  have := fr.room
  omega

theorem advance (fr : Bare X n) (inv : LowFix X) : LowFix (copy X) := by
  intro v lo hi b t
  rw [fr.ready.nextPivot fr.ctrl] at lo
  rw [fr.ready.size] at hi
  have := fr.room
  let u := (active X).pivot+(v-X.length)
  have l : (active X).pivot≤u := by unfold u;omega
  have h : u≤X.length := by unfold u;omega
  have e : shiftPt X u=v := by rw [fr.strip l];unfold u;omega
  rw [←e]
  exact advance_at fr inv l h

theorem all_bare (p : Path D X) (nz : 0<(active X).pivot) (m : Nat) :
    LowFix (copies X m) := by
  induction m with
  | zero => exact low_fix p nz
  | succ m ih => exact advance ((setup p nz 0).toBare.all m) ih
variable {x : Nat} {r : Line}

/-- Python's incoming trace includes the threshold. The fuel is the starting
address: each successful pivot move decreases it. The resource cap is treated
separately below. -/
def pyChain (X : Diagram) (cut : Nat) : Nat → Nat → Option (List Nat)
  | 0, v => if v = cut then some [v] else none
  | f+1, v =>
    if v = cut then some [v] else if cut < v ∧ v ≤ X.length ∧
        (line X v).period < (line X v).pts.length then
      (pyChain X cut f (line X v).pivot).map (v :: ·)
    else none

theorem pyChain_stop (X : Diagram) (x m : Nat) : pyChain X x m x=some [x] := by
  cases m <;> simp [pyChain]

theorem pyChain_exact (s : Rows X) (str : Strand (line X) x t b)
    (hb : b≤X.length) (hi : b≤m) :
    pyChain X x m b=some (chase X x m b ++ [x]) := by
  induction str generalizing m with
  | last l e =>
    have len := (s t (by omega) hb).len
    cases m with
    | zero => omega
    | succ m =>
      rw [pyChain,if_neg (by omega),if_pos ⟨l,hb,len⟩,chase,if_neg (by omega),e,pyChain_stop]
      cases m <;> simp [chase]
  | @step u v l e path ih =>
    have ends := path.ends
    have len := (s v (by omega) hb).len
    cases m with
    | zero => omega
    | succ m =>
      rw [pyChain,if_neg (by omega),if_pos ⟨by omega,hb,len⟩,chase,if_neg (by omega),e,
        ih (by omega) (by omega)]
      rfl

def pyTrace (X : Diagram) (r : Line) (b : Nat) : Option (List Nat) :=
  if b∈r.pts ∧ r.period≤r.pts.idxOf b then pyChain X (r.paired b) b b else none

theorem interior_index (s : Shape r v) (cv : Interior r b) :
    b∈r.pts ∧ r.period≤r.pts.idxOf b := by
  refine ⟨(cv.data s).1,?_⟩
  obtain ⟨k,_,hi,rfl⟩ := cv
  rw [s.indexAt (by have := s.sum; omega)]
  omega

theorem pyTrace_exact (s : Rows X) (sh : Shape r v) (hi : v≤X.length)
    (cv : Interior r b) (str : Strand (line X) (r.paired b) t b) :
    pyTrace X r b=some (trace X r b ++ [r.paired b]) := by
  rw [pyTrace,if_pos (interior_index sh cv)]
  exact pyChain_exact s str (Nat.le_trans (Nat.le_of_lt (cv.data sh).2.1) hi) (Nat.le_refl _)

def destination (X : Diagram) (r : Line) : Line := ⟨r.period,r.pts.map (shiftPt X),[]⟩

/-- Original check at the destination index q+1-L; the destination's
zero-based point index is therefore q-L, not q-L+1. -/
def pyCheck (X : Diagram) (r : Line) (b z : Nat) : Bool :=
  let C := active X
  let d := destination X r
  let y := shiftPt X b
  let jj := C.pts.idxOf z+C.period
  decide (z∈C.pts ∧ jj < C.pts.length ∧ C.atN jj∈C.marks ∧
    y∈d.pts ∧ d.period≤d.pts.idxOf y ∧ d.paired y ≤ C.minPt)

def pyFilter (X : Diagram) (r : Line) (b : Nat) : Bool :=
  let C := active X
  match pyTrace X r b with
  | none => false
  | some tr =>
    match tr.dropLast.getLast? with
    | none => false
    | some t =>
      if C.pivot≤t then true else
        match tr.find? (fun z => decide (z<C.pivot)) with
        | none => true
        | some z => if z<C.minPt then true else pyCheck X r b z

theorem low_test (fr : Bare X n) (inv : LowFix X) (lo : (active X).pivot≤v)
    (hi : v≤X.length) (mb : b∈(line X v).marks)
    (str : Strand (line X) ((line X v).paired b) t b)
    (lt : t<(active X).pivot) (mks : (active X).marks≠[]) :
    shiftPt X ((line X v).paired b) ≤ (active X).minPt ↔
    shiftPt X ((line X v).afterPaired b) ≤ (active X).minPt := by
  have w := ((fr.ink _ lo hi).window _ mb).data
    (fr.rows _ (Nat.lt_of_lt_of_le fr.pos lo) hi)
  constructor
  · intro le
    have lower := fr.stepBack (fr.dom lo hi w.2.2.1) le
    have next := inv v lo hi b t mb str lt lower mks
    rw [shiftPt,Line.ap,if_pos next]
    exact Nat.le_of_lt next
  intro le
  have upper := fr.stepBack (fr.dom lo hi w.2.2.2.1) le
  have lower := Nat.lt_trans w.2.2.2.2.1 upper
  rw [shiftPt,Line.ap,if_pos lower]
  exact Nat.le_of_lt lower

theorem pyCheck_exact (fr : Bare X n) (inv : LowFix X) (lo : (active X).pivot≤v)
    (hi : v≤X.length) (mb : b∈(line X v).marks)
    (str : Strand (line X) ((line X v).paired b) t b)
    (lt : t<(active X).pivot) {z : Nat} (meet : Meet X z b) (zl : (active X).minPt≤z) :
    pyCheck X (line X v) b z = (decide (shiftPt X ((line X v).afterPaired b) ≤
      (active X).minPt) && (active X).marks.contains (shiftPt X z)) := by
  have cv := (fr.ink _ lo hi).window _ mb
  have sh := fr.rows _ (Nat.lt_of_lt_of_le fr.pos lo) hi
  have sh' : Shape (destination X (line X v)) (shiftPt X v) := by
    have h := fr.transferred lo hi
    exact ⟨h.inc,h.last,h.pos,h.len,h.kind⟩
  have a : Mapped (shiftPt X) (line X v) (destination X (line X v)) := ⟨rfl,rfl⟩
  obtain ⟨cv',paired,_⟩ := a.star sh sh' cv
  have idx := interior_index sh' cv'
  have w := cv.data sh
  have ez := meet.ends.2
  have mem := List.mem_of_mem_take (meet.can fr.toFrame (fr.dom lo hi w.1)
    (Nat.le_trans (Nat.le_of_lt w.2.1) hi) zl ez)
  have jl : (active X).pts.idxOf z + (active X).period < (active X).pts.length := by
    have := fr.ctrl.oldLoc mem ez
    have := fr.ctrl.sum
    omega
  have ez' : shiftPt X z = (active X).atN ((active X).pts.idxOf z + (active X).period) :=
    (fr.ctrl.mapLow mem zl ez).1
  apply Bool.eq_iff_iff.mpr
  simp only [pyCheck,decide_eq_true_eq,mem,jl,idx.1,idx.2,paired,Bool.and_eq_true,
    List.contains_iff_mem,ez',true_and]
  constructor
  · rintro ⟨valid,pass⟩
    have non : (active X).marks ≠ [] := by intro e; rw [e] at valid; contradiction
    exact ⟨(low_test fr inv lo hi mb str lt non).mp pass,valid⟩
  rintro ⟨pass,valid⟩
  have non : (active X).marks ≠ [] := by intro e; rw [e] at valid; contradiction
  exact ⟨valid,(low_test fr inv lo hi mb str lt non).mpr pass⟩

theorem pyFilter_exact (fr : Bare X n) (inv : LowFix X) (lo : (active X).pivot≤v)
    (hi : v≤X.length) {b : Nat} (mb : b∈(line X v).marks) :
    pyFilter X (line X v) b = survives X (active X) (line X v) b := by
  have ink := fr.ink _ lo hi
  have cv := ink.window _ mb
  have sh := fr.rows _ (Nat.lt_of_lt_of_le fr.pos lo) hi
  obtain ⟨t,str,_⟩ := ink.target _ mb
  have e := pyTrace_exact fr.rows sh hi cv str
  have last : (trace X (line X v) b).getLast?=some t := str.chaseLast (Nat.le_refl _)
  simp only [pyFilter,e,List.dropLast_concat,last]
  by_cases high : (active X).pivot≤t
  · rw [if_pos high,str.survives high]
  have low : t<(active X).pivot := by omega
  obtain ⟨z,meet,ray⟩ := Meet.fromLow str low
  have ok : (trace X (line X v) b).find? (fun z => decide (z<(active X).pivot))=some z :=
    meet.first (Nat.lt_of_lt_of_le ray.ends.1 ray.ends.2.1) (Nat.le_refl _)
  simp only [if_neg high,List.find?_append,ok,Option.or,survives]
  by_cases l : z<(active X).minPt
  · simp [l]
  rw [if_neg l,decide_eq_false l,Bool.false_or]
  exact pyCheck_exact fr inv lo hi mb str low meet (by omega)

/-- A ceiling in entries, when a caller explicitly imposes one. It
counts both endpoints. -/
def cappedTrace (ceiling : Nat) (X : Diagram) (r : Line) (b : Nat) : Option (List Nat) :=
  (pyTrace X r b).filter fun tr => decide (tr.length≤ceiling)

theorem cappedTrace_iff (fr : Bare X n) (lo : (active X).pivot≤v)
    (hi : v≤X.length) (mb : b∈(line X v).marks) (ceiling : Nat) :
    cappedTrace ceiling X (line X v) b = pyTrace X (line X v) b ↔
      (trace X (line X v) b).length < ceiling := by
  have ink := fr.ink _ lo hi
  have cv := ink.window _ mb
  have sh := fr.rows _ (Nat.lt_of_lt_of_le fr.pos lo) hi
  obtain ⟨t,str,_⟩ := ink.target _ mb
  rw [cappedTrace,pyTrace_exact fr.rows sh hi cv str]
  simp [Option.filter,Nat.lt_iff_add_one_le]

def pyTransfer (X : Diagram) (r : Line) : Line :=
  ⟨r.period,r.pts.map (shiftPt X),(r.marks.filter (pyFilter X r)).map (shiftPt X)⟩

def pyCopy (X : Diagram) : Diagram :=
  X.dropLast ++ (X.drop ((active X).pivot-1)).map (pyTransfer X)

def pyCopies (X : Diagram) : Nat → Diagram
  | 0 => X
  | k+1 => pyCopy (pyCopies X k)

theorem pyTransfer_eq (fr : Bare X n) (inv : LowFix X) (lo : (active X).pivot≤v)
    (hi : v≤X.length) :
    pyTransfer X (line X v) = transfer X (active X) (line X v) := by
  have e := List.filter_congr (l:=(line X v).marks)
    (fun _ h => pyFilter_exact fr inv lo hi h)
  rw [pyTransfer,e]
  rfl

theorem pyCopy_eq (fr : Bare X n) (inv : LowFix X) : pyCopy X = copy X := by
  unfold pyCopy copy
  congr 1
  apply List.map_congr_left
  intro r hr
  obtain ⟨j,hj,rfl⟩ := List.mem_drop_iff_getElem.mp hr
  rw [Nat.add_comm] at hj
  rw [← MatrixCodec030.line_at_succ hj]
  exact pyTransfer_eq fr inv (by omega) (by omega)

theorem pyCopies_eq (p : Path D X) (nz : 0<(active X).pivot) (k : Nat) :
    pyCopies X k = copies X k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pyCopies,ih,copies]
    exact pyCopy_eq ((setup p nz 0).toBare.all k) (all_bare p nz k)

def pyFilterExpand (X : Diagram) (k : Nat) : Diagram :=
  let src := (pyCopies X k).dropLast.drop (X.length-1)
  scan src.length X.dropLast (List.replicate (X.length-1) []) src

/-- A deliberately partial change of implementation: replace the bare-copy
star filter only. The completion scan is still the DEN2 scan. -/
def pyFilterOp (X : Diagram) (k : Nat) : Diagram :=
  if k=0 ∨ (active X).pivot=0 then X.dropLast
  else if k=1 then (pyFilterExpand X 1).take X.length else pyFilterExpand X (k-1)

theorem pyFilterOp_eq (p : Path D X) (k : Nat) : pyFilterOp X k = op X k := by
  by_cases hz : (active X).pivot=0
  · simp [pyFilterOp,op,hz]
  have nz : 0<(active X).pivot := by omega
  simp only [pyFilterOp,op,pyFilterExpand,expand,pyCopies_eq p nz]

#print axioms all_bare
#print axioms cappedTrace_iff
#print axioms pyFilter_exact
#print axioms pyFilterOp_eq
end UncappedFilter030
