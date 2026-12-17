import MatrixProgram030
import JsOrdinary030

namespace MatrixStep030

open IBLP IBLP.WF030 MatrixProgram030 MatrixCodec030 PullStackBridge RawColumnBridge
open JsOrdinary030 ControllerSites

set_option autoImplicit false
set_option maxHeartbeats 1200000

def reprPair (r : Line) : Pairs := ((List.range (r.count+1)).map r.atN,r.rights)
def control (X : Diagram) := reprPair (active X)
def data (X : Diagram) (i : Nat) := reprPair (line X i)

/-- Interface proved independently from the raw columns. -/
structure Codec : Prop where
  kp : ∀ {X : Diagram}, Path D X → Kp (physical X) = parent X
  pairs : ∀ {X : Diagram}, Path D X → ∀ {i}, 0<i → i≤X.length →
    decodePair (physical X) i = data X i
  stop : ∀ {X : Diagram}, Path D X →
    ((active X).father=0 ↔ (active X).pivot=0)

variable {X : Diagram} {n m i j x : Nat} {r : Line}

@[simp] theorem plen (X : Diagram) : (physical X).length=X.length := List.length_map _

theorem pu (r : Line) (j : Nat) (h : j≤r.count) : u (reprPair r) j=r.atN j := by
  rw [u,reprPair]
  simp only [List.getElem?_map,List.getElem?_range (show j<r.count+1 from by omega)]
  rfl

theorem pv (sh : Shape r i) (j : Nat) (h : j<r.count) : v (reprPair r) j=r.dst j := by
  rw [v,reprPair,sh.rightEq]
  simp only [List.getElem?_map,List.getElem?_range h]
  rfl

@[simp] theorem pd (r : Line) : d (reprPair r)=r.count := by
  simp [d,reprPair,Line.rights,Line.count]

@[simp] theorem pa (r : Line) : a (reprPair r)=r.minPt := pu r 0 (Nat.zero_le _)
@[simp] theorem pcut (r : Line) : cut (reprPair r)=r.pivot := by
  rw [cut,pd,pu _ _ (by omega)];rfl

@[simp] theorem cc (X : Diagram) : cut (control X)=(active X).pivot := pcut _
@[simp] theorem ac (X : Diagram) : a (control X)=(active X).minPt := pa _

theorem ushape (sh : Shape r i) :
    (reprPair r).1=r.pts.take (r.count+1) := by
  apply List.ext_getElem
  · have := sh.within
    simp [reprPair,Nat.min_eq_left (by omega : r.count+1≤r.pts.length)]
  · intro j l h
    simp only [List.length_take] at h
    simp only [reprPair,List.getElem_map,List.getElem_range,List.getElem_take]
    exact r.idx (by omega)

theorem idx_take {xs : List Nat} (inside : x ∈ xs.take n) :
    (xs.take n).idxOf x = xs.idxOf x := by
  conv => rhs; arg 2; rw [← List.take_append_drop n xs]
  rw [List.idxOf_append,if_pos inside]

theorem setup (p : Path D X) (nz : 0<(active X).pivot) (m : Nat) :
    (Block.mk X m).SetUp := by
  have s := sound030.ofPath p
  have bare := (Complete.mk s s.indexed).bare (s.ready nz)
  induction m with
  | zero =>
    refine ⟨bare,?_⟩
    intro i lo hi
    change X.length≤i at lo
    change i<X.length at hi
    omega
  | succ m ih =>
    let k := Block.mk X m
    have hits : k.Hits (X.length-1) := by
      intro i lo hi
      exact allFills030 p nz m i lo (by have := bare.ne;omega)
    have z := hits.pre ih (show k.P ≤ (X.length-1)+1 from by
      change (active X).pivot ≤ _
      have := bare.room
      omega) (by change X.length-1<X.length; have := bare.ne;omega)
    change k.PriorPivots (k.atRaw (X.length-1+1)) at z
    rw [Nat.sub_add_cancel bare.ne,ih.terminal] at z
    exact ⟨bare,z⟩

theorem front_reached (p : Path D X) (nz : 0<(active X).pivot)
    (m i : Nat) (lo : (active X).pivot≤i) (hi : i<X.length) :
    Path D ((Block.mk X m).front i) := by
  let s := sound030.ofPath p
  have q : Path D (expand X (m+1)) := by
    have h := p.next (m+2) (s.always _)
    rw [op,if_neg (by omega),if_neg (by omega)] at h
    exact h
  exact q.trans (.ofPrefix ((List.prefix_append _ _).trans (allFills030 p nz m i lo hi).advance))

def Prior (X : Diagram) (m : Nat) (prev : Nat → Nat) : Prop :=
  ∀ x, (active X).pivot≤x → x<X.length → prev x=site X m x

structure Inv (k : Block) (i : Nat) (s : BlockState) : Prop where
  out : s.out=physical (k.front i)
  cur : ∀ x, k.A≤x → x<i → CanSend k.C x → s.cur x=k.φ x
  sup : ∀ x, s.sup x=jsSupport k i x

variable {s : BlockState} {prev : Nat → Nat} {k : Block}

theorem seed_ok (p : Path D X) (nz : 0<(active X).pivot)
    (h : Prior X m prev) :
    Inv (Block.mk X m) (active X).pivot (beginBlock (control X) (physical (expand X m)) prev) := by
  have fr := frame_from_path p nz
  refine ⟨?_,?_,?_⟩
  · exact (congrArg physical (setup p nz m).before).symm
  · intro x low high dom
    have mem : x∈(active X).pts.take (active X).count := dom low high
    have full := List.mem_of_mem_take mem
    have takeLarge : x∈(active X).pts.take ((active X).count+1) :=
      by
        apply List.mem_take_iff_getElem.mpr
        obtain ⟨j,q,hh⟩ := List.mem_take_iff_getElem.mp mem
        exact ⟨j,by omega,hh⟩
    have loc := fr.ctrl.oldLoc full high
    have rang := actual_control_mid_range p nz low high full
    let j := (active X).pts.idxOf x
    have hj : j+1<(active X).count := by unfold j; omega
    change MatrixProgram030.seed (control X) prev x = site X (m+1) x
    simp only [MatrixProgram030.seed,control,ushape fr.ctrl,idx_take takeLarge,pd]
    rw [if_pos hj]
    rw [pv fr.ctrl _ (by omega),fr.siteMid low high full]
    have equal : (active X).dst j = shiftPt X x := by
      rw [Line.dst,Nat.add_comm]
      exact (fr.ctrl.mapLow full low high).1.symm
    rw [equal,h _ rang.1 rang.2]
  · intro x
    change 1=jsSupport (Block.mk X m) (active X).pivot x
    simp only [jsSupport,Block.P,Block.C]
    rw [if_neg (by omega)]

theorem Inv.image_ok (z : Inv k i s) (fr : Frame k.X) (bound : x<i)
    (access : CanSend k.C x) :
    image (control k.X) s x=k.φ x := by
  rw [MatrixProgram030.image,ac]
  split
  · rename_i h
    exact (fr.siteOld h _).symm
  · rename_i h
    exact z.cur x (Nat.le_of_not_lt h) bound access

theorem Inv.atRow (z : Inv k i s) (fr : Frame k.X) (lo : k.P≤i) (hi : i<k.X.length)
    (point : x∈(k.row i).pts) (older : x<i) :
    image (control k.X) s x=k.φ x :=
  z.image_ok fr older (fr.dom lo (Nat.le_of_lt hi) point)

theorem Inv.base_eq (z : Inv k i s) (a : k.SetUp) (lo : k.P≤i) :
    MatrixProgram030.base s=k.φ i := by
  rw [MatrixProgram030.base,z.out,plen]
  exact a.frontLength lo

end MatrixStep030

namespace MatrixStep030
open IBLP IBLP.WF030 MatrixProgram030 MatrixCodec030 PullStackBridge RawColumnBridge
open JsOrdinary030 ControllerSites
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {k : Block} {s : BlockState} {i j : Nat}

theorem Inv.depth_eq (z : Inv k i s) (c : Codec) (p : Path D k.X) (fr : Frame k.X)
    (lo : k.P≤i) (hi : i<k.X.length) :
    depth s=pyActualDepth k i := by
  rw [depth,z.out,c.kp (front_reached p fr.pos k.m i lo hi)];rfl

theorem Inv.stack_eq (z : Inv k i s) (c : Codec) (p : Path D k.X) (fr : Frame k.X)
    (lo : k.P≤i) (hi : i<k.X.length) :
    stack s=jsCurrent k i := by
  rw [stack,z.out,c.kp (front_reached p fr.pos k.m i lo hi),plen];rfl

theorem Inv.width_eq (z : Inv k i s) (c : Codec) (p : Path D k.X) (fr : Frame k.X)
    (lo : k.P≤i) (hi : i<k.X.length) (early : j+1<(k.row i).count) :
    MatrixProgram030.width (control k.X) (data k.X i) s i j =
      jsWidth k i ((k.row i).atN j) ((k.row i).atN (j+1)) := by
  let r := k.row i
  have sh : Shape r i := fr.rows _ (Nat.lt_of_lt_of_le fr.pos lo) (Nat.le_of_lt hi)
  have lt : j+1<r.pts.length-1 := by have := sh.within; change j+1<r.count at early;omega
  have before := sh.beforeEnd lt
  have first := sh.beforeEnd (j:=j) (by omega)
  change j+1<r.count at early
  change MatrixProgram030.width (control k.X) (reprPair r) s i j = _
  rw [MatrixProgram030.width,pu _ _ (Nat.le_of_lt early),pu _ _ (by omega),
    if_neg (Nat.ne_of_lt before),z.depth_eq c p fr lo hi,
    z.atRow fr lo hi (r.idxMem (by omega)) before,z.atRow fr lo hi (r.idxMem (by omega)) first]
  rfl

theorem Inv.count_eq (z : Inv k i s) (c : Codec) (p : Path D k.X) (fr : Frame k.X)
    (lo : k.P≤i) (hi : i<k.X.length) (early : j+1<(k.row i).count) :
    count (control k.X) (data k.X i) s i j =
      jsTakeCell k i ((k.row i).atN j) ((k.row i).atN (j+1)) ((k.row i).dst j) := by
  have sh : Shape (k.row i) i := fr.rows _ (Nat.lt_of_lt_of_le fr.pos lo) (Nat.le_of_lt hi)
  have dst : v (data k.X i) j=(k.row i).dst j := pv sh j (by omega)
  have mem := sh.dstMem (i:=j) (by omega)
  have map := z.atRow fr lo hi mem (sh.dstOld early)
  simp only [count,z.width_eq c p fr lo hi early,dst,z.sup,map,z.depth_eq c p fr lo hi,
    z.stack_eq c p fr lo hi]
  rfl

theorem Inv.no_deficit (z : Inv k i s) (c : Codec) (p : Path D k.X) (fr : Frame k.X)
    (lo : k.P≤i) (hi : i<k.X.length) (early : j+1<(k.row i).count) :
    count (control k.X) (data k.X i) s i j =
      MatrixProgram030.width (control k.X) (data k.X i) s i j := by
  have cell : Cell (line k.X i) ((k.row i).atN j) ((k.row i).atN (j+1))
      ((k.row i).dst j) := Cell.atIndex early
  rw [z.count_eq c p fr lo hi early,z.width_eq c p fr lo hi early]
  exact (count_completed_cell p fr.pos k.m i lo hi cell).trans
    (pull_source_len (fullPath030 p fr.pos k.m i lo hi cell)).symm

theorem sum_of_zero {f : Nat → Nat} {l : List Nat}
    (h : ∀ j∈l, f j=0) : (l.map f).sum=0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,h x (by simp),ih (fun y m => h y (by simp [m])),Nat.zero_add]

theorem Inv.no_spill (z : Inv k i s) (c : Codec) (p : Path D k.X) (fr : Frame k.X)
    (lo : k.P≤i) (hi : i<k.X.length) :
    spill (control k.X) (data k.X i) s i=0 := by
  apply sum_of_zero
  intro j mem
  have h := List.mem_range.mp mem
  rw [data,pd] at h
  have le : j+1<(k.row i).count := by change j<(k.row i).count-1 at h;omega
  simp only [spilled,z.no_deficit c p fr lo hi le,Nat.sub_self,ite_self]

theorem Inv.final_width (z : Inv k i s) (c : Codec) (p : Path D k.X) (fr : Frame k.X)
    (lo : k.P≤i) (hi : i<k.X.length) :
    MatrixProgram030.width (control k.X) (data k.X i) s i (d (data k.X i)-1) =
      (k.pad i).length+1 := by
  let r := k.row i
  have sh : Shape r i := fr.rows _ (Nat.lt_of_lt_of_le fr.pos lo) (Nat.le_of_lt hi)
  have cap := sh.within
  have h := sh.posCount
  have stop : jsFinalWidth k i=(k.pad i).length+1 :=
    final_loop_exact p fr.pos k.m i lo hi
  change MatrixProgram030.width (control k.X) (reprPair r) s i (d (reprPair r)-1) = _
  rw [←stop,MatrixProgram030.width,pd,Nat.sub_add_cancel h,pu _ _ (Nat.le_refl _),
    pu _ _ (by omega)]
  change (if r.center=i then 1 else depth s (MatrixProgram030.image (control k.X) s r.center)
    -depth s (MatrixProgram030.image (control k.X) s r.pivot)) =
    if r.center=i then 1 else jsWidth k i r.pivot r.center
  split
  · rfl
  · rename_i ne
    have cm : r.center ∈ r.pts := r.idxMem sh.within
    have pm : r.pivot ∈ r.pts := r.idxMem (by omega)
    have cl : r.center<i := Nat.lt_of_le_of_ne (sh.bounded cm) ne
    rw [z.depth_eq c p fr lo hi,z.atRow fr lo hi cm cl,
      z.atRow fr lo hi pm sh.pivotLt]
    rfl

theorem prefix_right {k : Block} {i : Nat} (sh : Shape (k.row i) i) :
    (jsWholeRight k i).dropLast =
      (List.range ((k.row i).count-1)).flatMap fun j =>
        List.range' (k.φ ((k.row i).dst j))
          (jsTakeCell k i ((k.row i).atN j) ((k.row i).atN (j+1)) ((k.row i).dst j)) := by
  have pos := sh.posCount
  unfold jsWholeRight
  dsimp only
  conv =>
    lhs;arg 1;arg 2;arg 1
    rw [← Nat.sub_add_cancel pos]
  rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,if_neg (by omega),
    List.dropLast_concat]
  simp only [List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro j m
  have e := List.mem_range.mp m
  rw [if_pos (by omega)]

theorem Inv.choices_eq (z : Inv k i s) (c : Codec) (p : Path D k.X) (fr : Frame k.X)
    (lo : k.P≤i) (hi : i<k.X.length) :
    choices (control k.X) (data k.X i) s i =
      k.φ (k.row i).minPt :: (jsWholeRight k i).dropLast := by
  let r := k.row i
  have sh : Shape (k.row i) i := fr.rows _ (Nat.lt_of_lt_of_le fr.pos lo) (Nat.le_of_lt hi)
  have minp : (k.row i).minPt<i := sh.beforeEnd (j:=0) (by have := sh.longer;omega)
  have ar : a (data k.X i)=(k.row i).minPt := pa _
  have dr : d (data k.X i)=(k.row i).count := pd _
  rw [choices,ar,z.atRow fr lo hi sh.minMem minp,dr,prefix_right sh]
  congr 1
  simp only [List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro j m
  have e := List.mem_range.mp m
  have early : j+1<(k.row i).count := by omega
  have dst : v (data k.X i) j=(k.row i).dst j := pv sh j (by omega)
  rw [dst,z.atRow fr lo hi (sh.dstMem (by omega)) (sh.dstOld early),
    z.count_eq c p fr lo hi early]

end MatrixStep030

namespace MatrixStep030
open IBLP IBLP.WF030 MatrixProgram030 MatrixCodec030 PullStackBridge RawColumnBridge
open JsOrdinary030 ControllerSites
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {k : Block} {s : BlockState} {i j : Nat}

theorem group_selected (p : Path D k.X) (fr : Frame k.X)
    (lo : k.P≤i) (hi : i<k.X.length) :
    physical (k.group i) =
      (List.range ((k.pad i).length+1)).map (fun j =>
        (k.φ (k.row i).minPt :: (jsWholeRight k i).dropLast) ++ List.range' (k.φ i) j) := by
  have a : k.SetUp := setup p fr.pos k.m
  have sz := a.packetLength lo
  apply List.ext_getElem
  · simp only [plen,sz,List.length_map,List.length_range]
  intro j l e
  rw [plen] at l
  rw [List.length_map,List.length_range] at e
  simp only [physical,List.getElem_map,List.getElem_map,List.getElem_range]
  have member : (k.group i)[j]=k.rowAt i j := by
    change _ = ((k.group i)[j]?).getD default
    rw [List.getElem?_eq_getElem l,Option.getD_some]
  rw [member]
  exact outgoing_loop_exact p fr.pos k.m i lo hi (Nat.le_of_lt_succ e)

theorem Inv.write_out (z : Inv k i s) (c : Codec) (p : Path D k.X) (fr : Frame k.X)
    (lo : k.P≤i) (hi : i<k.X.length) :
    (write (control k.X) (data k.X i) s i).out=physical (k.front (i+1)) := by
  have a : k.SetUp := setup p fr.pos k.m
  have next : k.front (i+1)=k.front i++k.group i := a.split lo
  simp only [write,z.final_width c p fr lo hi,z.no_spill c p fr lo hi,Nat.add_zero,
    z.base_eq a lo,z.choices_eq c p fr lo hi,z.out,next]
  change physical (k.front i) ++ _ = physical (_ ++ _)
  rw [show physical (k.front i ++ k.group i) =
      physical (k.front i) ++ physical (k.group i) from List.map_append,
    group_selected p fr lo hi]

theorem Inv.advance (z : Inv k i s) (c : Codec) (p : Path D k.X) (fr : Frame k.X)
    (lo : k.P≤i) (hi : i<k.X.length) :
    Inv k (i+1) (write (control k.X) (data k.X i) s i) := by
  have a : k.SetUp := setup p fr.pos k.m
  refine ⟨z.write_out c p fr lo hi, ?_, ?_⟩
  · intro x low high dom
    simp only [write]
    by_cases eq : x=i
    · subst x
      rw [if_pos rfl,z.no_spill c p fr lo hi,Nat.add_zero,z.base_eq a lo]
    rw [if_neg eq,z.cur x low (by omega) dom]
  · intro x
    simp only [write]
    by_cases eq : x=i
    · subst x
      rw [if_pos rfl,z.final_width c p fr lo hi,jsSupport,if_pos ⟨lo,by omega⟩]
    rw [if_neg eq,z.sup,jsSupport,jsSupport]
    have equ : x<i ↔ x<i+1 := by omega
    simp only [equ]

theorem rows_inv (c : Codec) (p : Path D k.X) (fr : Frame k.X)
    (initial : Inv k k.P s) {n : Nat} (enough : n≤k.X.length-k.P) :
    Inv k (k.P+n) (rows (physical k.X) (control k.X) s n) := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    have low : k.P≤k.P+n := Nat.le_add_right _ _
    have high : k.P+n<k.X.length := by omega
    have pos : 0<k.P+n := Nat.lt_of_lt_of_le fr.pos low
    rw [rows,cc,c.pairs p pos (Nat.le_of_lt high)]
    exact (ih (by omega)).advance c p fr low high

theorem end_of_block (c : Codec) (p : Path D k.X) (fr : Frame k.X)
    (initial : Inv k k.P s) :
    let result := rows (physical k.X) (control k.X) s (k.X.length-k.P)
    result.out=physical (expand k.X (k.m+1)) ∧ Prior k.X (k.m+1) result.cur := by
  dsimp only
  have a : k.SetUp := setup p fr.pos k.m
  have h := rows_inv c p fr initial (Nat.le_refl _)
  rw [Nat.add_sub_of_le (Nat.le_of_lt fr.room)] at h
  have endEq : k.front k.X.length=expand k.X (k.m+1) := by
    have fin := a.finish
    rw [Block.done,Nat.sub_add_cancel a.ne] at fin
    exact fin
  refine ⟨h.out.trans (congrArg physical endEq),?_⟩
  intro x lo hi
  exact h.cur x (Nat.le_trans fr.ctrl.minimum lo) hi (by intro _ below;exact (Nat.not_lt_of_ge lo below).elim)

theorem blocks_exact (c : Codec) {X : Diagram} (p : Path D X) (nz : 0<(active X).pivot) (m : Nat) :
    (blocks (physical X) (control X) m).1=physical (expand X m) ∧
      Prior X m (blocks (physical X) (control X) m).2 := by
  induction m with
  | zero =>
    rw [blocks,expand_zero]
    exact ⟨List.map_dropLast.symm,fun x _ _ => rfl⟩
  | succ m ih =>
    have start := seed_ok p nz ih.2
    have endEq := end_of_block c p (frame_from_path p nz) start
    simp only [blocks,ih.1,plen,cc]
    exact endEq

theorem step_exact (c : Codec) {X : Diagram} (p : Path D X) (n : Nat) :
    step (physical X) n=physical (op X n) := by
  have stop : (Kp (physical X) (physical X).length=0 ↔ (active X).pivot=0) := by
    rw [plen,c.kp p,parent,activeLine,c.stop p]
  rw [step,op]
  simp only [stop]
  by_cases cond : n=0 ∨ (active X).pivot=0
  · rw [if_pos cond,if_pos cond]
    exact List.map_dropLast.symm
  rw [if_neg cond,if_neg cond]
  have nz : 0<(active X).pivot := by omega
  have fr := frame_from_path p nz
  have ctrl : decodePair (physical X) (physical X).length=control X := by
    rw [plen,c.pairs p fr.ne (Nat.le_refl _),data,activeLine];rfl
  rw [ctrl,plen]
  by_cases one : n=1
  · rw [if_pos one,if_pos one,(blocks_exact c p nz 1).1]
    exact List.map_take.symm
  rw [if_neg one,if_neg one]
  exact (blocks_exact c p nz _).1

end MatrixStep030
