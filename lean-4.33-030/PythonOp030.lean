import StarPass030
import PythonRecord030
import Productive030

namespace PythonOp030
open IBLP IBLP.WF030 MatrixStep030 UncappedFilter030 NativePython030 PythonOne030 StarPass030
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {X : Diagram} {r : Line} {x y b i m n j : Nat} {k : Block}

/-- In _mark_completion the loop inspects each pair of consecutive
positions in the pivot trace except its final threshold edge. -/
theorem busyGuard (h : Busy X x b) (le : b≤m) :
    ∃ t, chase X x m b=b::t ∧ StarPass030.guard X (b::t ++ [x])=true ∧ x<b := by
  induction h generalizing m with
  | @last b lt hi eq =>
    cases m with
    | zero => omega
    | succ m =>
      refine ⟨[],?_,rfl,lt⟩
      rw [chase,if_neg (by omega),eq]
      cases m <;> simp [chase]
  | @step u b lt hi eq mem pre ih =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨t,g,h,small⟩ := ih (m:=m) (by omega)
      refine ⟨u::t,?_,?_,by omega⟩
      · rw [chase,if_neg (by omega),eq,g]
      · cases t <;> simp only [List.cons_append,List.nil_append] at h ⊢ <;>
          rw [StarPass030.guard,decide_eq_true (And.intro (by omega) (And.intro hi mem)),
            Bool.true_and] <;> exact h

theorem guardAll (h : k.WellFilled i (k.row i)) (hit : k.Hit i) :
    Guarded (k.front i) (table k i) (k.basic i) := by
  intro b mb non
  obtain ⟨z,mz,_,rfl⟩ := h.origin mb
  rw [readFill mb] at non
  have cv := h.window mz
  have cell := Cell.mark h.shape.toShape cv
  obtain ⟨t,eq,yes,_⟩ := busyGuard ((hit.pull cell).busy non) (Nat.le_refl _)
  rw [trace,(h.map.star h.shape.toShape h.base.toShape cv).2.1,eq]
  exact yes

structure Correct (Y : Diagram) (w : Book) (r : Line) : Prop where
  rows : Rows Y
  enhanced : Shape (markCompletion Y w r) (Y.length+1)
  stars : mark Y w r=markCompletion Y w r
  chain : pyGap Y (markCompletion Y w r) = gap Y (markCompletion Y w r)
  body : let s := markCompletion Y w r
         let T := gap Y s
         pyFamily (Y.length+1) s T=family (Y.length+1) s T

theorem correct (p : Path D X) (nz : 0<(active X).pivot) (m i : Nat)
    (lo : (active X).pivot≤i) (hi : i<X.length) :
    let k := Block.mk X m
    Correct (k.front i) (table k i) (k.basic i) := by
  let k := Block.mk X m
  have a := setup p nz m
  have front := (sound030.ofPath (front_reached p nz m i lo hi)).rows
  have len := a.frontLength lo
  by_cases big : 1<(line X i).period
  · have t := Productive030.productive p nz m i lo hi big
    have comp : Complex (k.full i) ((k.front i).length+1) := by
      rw [len];exact t.complex
    refine ⟨front,comp.toShape,?_,pyGap_eq front comp.toShape,rowExact front comp
      (Productive030.window_full p nz m i lo hi big)⟩
    exact (realData t (prior p nz lo hi) front).markExact
      (guardAll t (allFills030 p nz m i lo hi))
  have sh := (sound030.ofPath p).rows i (by omega) (by omega)
  have per : (line X i).period=1 := by have := sh.pos;omega
  have no : (line X i).marks=[] := by
    have mem : line X i∈X := by
      rw [line,List.getElem?_eq_getElem (by omega),Option.getD_some]
      exact List.getElem_mem _
    rcases IndexBridge.true_layout p _ mem with h|h
    · exact h.2
    omega
  have no' : (k.basic i).marks=[] := a.noMarks lo hi no
  have per' : (k.basic i).period=1 := (a.mapped lo hi).per.trans per
  have shape : Shape (k.basic i) ((k.front i).length+1) := by
    rw [len];exact a.raisedShape lo
  have eq : markCompletion (k.front i) (table k i) (k.basic i) = k.basic i := a.blank lo hi no
  constructor
  · exact front
  · rw [eq];exact shape
  · rw [eq]
    change mark (k.front i) (table k i) (k.basic i)=k.basic i
    apply line_ext <;> simp [mark,no',ordered,StarPass030.run]
  · rw [eq]
    exact pyGap_eq front shape
  dsimp only
  rw [eq,IBLP.gap,if_pos (Or.inl per')]
  rfl

theorem prepared (fr : Bare X X.length) (lo : X.length≤i) :
    pushLine (stage X i).addr (bareRow X i) = shifted X i := by
  have sh := fr.bareShape (Nat.lt_of_lt_of_le fr.ne lo)
  have a : ∀ w ∈ (bareRow X i).pts, (stage X i).addr w=pin X w := by
    intro w g
    have := sh.bounded g
    exact fr.finalAddr (by omega)
  have e : ∀ w∈(bareRow X i).marks,(stage X i).addr w=pin X w :=
    fun _ g => a _ ((((fr.rawStars lo).window _ g).data sh).1)
  simp only [shifted,pushLine,List.map_congr_left a,List.map_congr_left e]

theorem atCursor (p : Path D X) (nz : 0<(active X).pivot) (j : Nat) :
    let e := cursor X j
    Correct e.out e.book (pushLine e.addr (bareRow X (X.length+j))) := by
  have bare := (setup p nz 0).toBare
  have l : X.length≤X.length+j := by omega
  have eq : cursor X j=stage X (X.length+j) := by rw [stage,Nat.add_sub_cancel_left]
  dsimp only
  rw [eq,prepared bare l]
  obtain ⟨m,i,lo,hi,val⟩ := bare.cover l
  rw [←val]
  exact correct p nz m i lo hi

open PythonRecord030

def pack (len : Nat) (d : Dict) : Book :=
  (List.range len).map (fun i => d (i+1))

theorem pack_lookup (w : Book) (eq : w.length=n) :
    pack n (lookup w) = w := by
  subst n
  apply List.ext_getElem
  · simp [pack]
  intro i _ hi
  simp [pack,lookup,List.getElem?_eq_getElem hi]

/-- Finite natural-number transcription of the uncapped Python scan.
The incoming list is split just before the next raw row. Record lists
are stored in increasing order; the only reader passes them straight
to the unordered union in the star update. -/
def scanPy : Nat → Diagram → Dict → Diagram → Diagram
  | 0,Y,_,_ => Y
  | _+1,Y,_,[] => Y
  | fuel+1,Y,d,r::tail =>
    let N := Y.length+1
    let s := mark Y (pack Y.length d) r
    let T := pyGap Y s
    let group := pyFamily N s T
    let later := if T.isEmpty then tail else tail.map (raiseAfter N T.length)
    let d' := shift (PythonRecord030.write d N T) N T.length
    scanPy fuel (Y++group) d' later

theorem next (e : Editor) (r : Line) (tail : Diagram)
    (ok : Correct e.out e.book (pushLine e.addr r)) (good : Earlier e.book)
    (sz : e.book.length=e.out.length) :
    scanPy (tail.length+1) e.out (lookup e.book) ((r::tail).map (pushLine e.addr)) =
      scanPy tail.length (e.add r).out (lookup (e.add r).book)
        (tail.map (pushLine (e.add r).addr)) := by
  have book := native_record_shift ok.enhanced ok.rows sz good
  have body := ok.body
  dsimp only at book body
  rw [List.map_cons,scanPy,pack_lookup _ sz,ok.stars,book,ok.chain,body]
  change scanPy _ (e.add r).out (lookup (e.add r).book)
    (if (e.fill r).isEmpty then tail.map (pushLine e.addr) else
       (tail.map (pushLine e.addr)).map (raiseAfter (e.out.length+1) (e.fill r).length))=_
  congr 1
  split
  · rename_i empty
    have eq : (e.add r).addr=e.addr := by
      funext v
      simp [Editor.add,List.isEmpty_iff.mp empty,offsetPt]
    rw [eq]
  rw [List.map_map]
  apply List.map_congr_left
  intro q _
  simp only [Function.comp_apply,pushLine,raiseAfter,List.map_map,Editor.add];rfl

theorem bookEarlier (p : Path D X) (nz : 0<(active X).pivot) (j : Nat) :
    Earlier (cursor X j).book := by
  induction j with
  | zero => exact initialEarlier _
  | succ j ih =>
    have ok := atCursor p nz j
    have bound := native_record_older ok.enhanced ok.rows
    rw [ok.chain] at bound
    rw [cursor]
    exact nextEarlier (congrArg (·+1) (cursor.bookLength X j)) ih bound

theorem cursorRun (p : Path D X) (nz : 0<(active X).pivot) (j m : Nat) :
    scanPy m (cursor X j).out (lookup (cursor X j).book)
      (((List.range' (X.length+j) m).map (bareRow X)).map (pushLine (cursor X j).addr)) =
    (cursor X (j+m)).out := by
  induction m generalizing j with
  | zero => rw [scanPy,Nat.add_zero]
  | succ m ih =>
    rw [List.range'_succ,List.map_cons]
    have h := next (cursor X j) (bareRow X (X.length+j))
      ((List.range' (X.length+j+1) m).map (bareRow X))
      (atCursor p nz j) (bookEarlier p nz j) (cursor.bookLength _ _)
    rw [List.length_map,List.length_range'] at h
    rw [h,←cursor,show X.length+j+1=X.length+(j+1) by omega,ih,show j+1+m=j+(m+1) by omega]

def expandPy (X : Diagram) (m : Nat) :=
  let raw := (pyCopies X m).dropLast.drop (X.length-1)
  scanPy raw.length X.dropLast (fun _ => []) raw

theorem expand_eq (p : Path D X) (nz : 0<(active X).pivot) (m : Nat) :
    expandPy X m = expand X m := by
  have fr := (setup p nz m).toFrame
  have run := cursorRun p nz 0 ((copies X m).length-X.length)
  have id' : pushLine id=id := by funext r; simp [pushLine]
  have empty : lookup (List.replicate (X.length-1) [])=(fun _ => []) := by
    funext n
    simp [lookup,List.getElem?_replicate]
    split <;> intro <;> rfl
  rw [expandPy,pyCopies_eq p nz,fr.raw,List.length_map,List.length_range',fr.read]
  simpa only [cursor,Editor.start,id',List.map_id_fun,id_eq,empty,Nat.add_zero,Nat.zero_add] using run

def successor (r : Line) := r.pts.length=2 ∧ r.minPt=0

theorem successor_iff (p : Path D X) (ne : X≠[]) :
    successor (active X) ↔ (active X).pivot=0 := by
  have pos := List.length_pos_iff.mpr ne
  have sh := (sound030.ofPath p).rows.top pos
  have q := IndexBridge.true_layout p (active X) (ControllerSites.active_member pos)
  have s := sh.sum
  have lo := sh.posCount
  have per := sh.pos
  constructor
  · rintro ⟨len,eq⟩
    rw [Line.pivot,show (active X).count-1=0 by omega]
    exact eq
  intro zero
  have one : (active X).count=1 := by
    by_cases e : 1<(active X).count
    · have lt := sh.strictly (j:=0) (k:=(active X).count-1) (by omega) (by omega)
      rw [Line.pivot] at zero
      omega
    omega
  rw [Line.pivot,one] at zero
  refine ⟨?_,zero⟩
  rcases q with ⟨u,_⟩|u <;> omega

/-- Python _apply_number, natural numbers and no resource ceiling. -/
def pyOp (X : Diagram) (n : Nat) : Diagram :=
  if X.isEmpty then X
  else if n=0 ∨ (active X).pts.length=2 ∧ (active X).minPt=0 then X.dropLast
  else if n=1 then pyOne X else expandPy X (n-1)

theorem pyOp_eq (p : Path D X) (n : Nat) : pyOp X n=op X n := by
  by_cases e : X=[]
  · subst X
    rw [pyOp,if_pos (show ([]:Diagram).isEmpty=true by rfl),op,
      if_pos (show n=0 ∨ (active []).pivot=0 from Or.inr rfl)]
    rfl
  have z := successor_iff p e
  unfold successor at z
  rw [pyOp,if_neg (by simpa using e)]
  simp only [z]
  by_cases short : n=0 ∨ (active X).pivot=0
  · rw [if_pos short,op,if_pos short]
  have nz : 0<(active X).pivot := by omega
  rw [if_neg short]
  split
  · rename_i n1
    subst n;exact pyOne_eq p nz
  · rename_i n1
    rw [expand_eq p nz,op,if_neg short,if_neg n1]

theorem pyPaths_eq (p : Path D X) (ns : List Nat) :
    ns.foldl pyOp X=ns.foldl op X := by
  induction ns generalizing X with
  | nil => rfl
  | cons n ns ih =>
    rw [List.foldl_cons,List.foldl_cons,pyOp_eq p]
    exact ih (p.next n ((sound030.ofPath p).always n))

def initial : Diagram := I0 ++ [⟨2,[2,3,4,5],[]⟩]

set_option maxRecDepth 30000 in
theorem pyEndpoint : [0,3,0].foldl pyOp initial=D := by decide +kernel

open TreeCodec030 Translator030
theorem same_paths (ns : List Nat) :
    matrix (([0,3,0]++ns).foldl pyOp initial) =
      ns.foldl MatrixOperation030.fs ([2,2,3,0].foldl MatrixOperation030.fs
        (MatrixInitial030.triangle 3)) := by
  rw [List.foldl_append,pyEndpoint,pyPaths_eq (.here D),Translator030.endpoint,at030]

def pyChild (x : I) (n : Nat) : I :=
  ⟨pyOp x.val n,by rw [pyOp_eq (source x)];exact child_ok x n⟩

theorem same_child : pyChild = iChild := by
  funext x n
  exact Subtype.ext (pyOp_eq (source x) n)

theorem strict_isomorphism :
    (∀ x : I, backward (forward x)=x) ∧
    (∀ a : M, forward (backward a)=a) ∧
    (∀ x y : I, (forward x).val < (forward y).val ↔ toShort x.val < toShort y.val) ∧
    (∀ x : I, ∀ ops : List Nat, forward (ops.foldl pyChild x)=ops.foldl mChild (forward x)) ∧
    (∀ a : M, ∀ ops : List Nat, backward (ops.foldl mChild a)=ops.foldl pyChild (backward a)) := by
  rw [same_child]
  exact Translator030.strict_isomorphism

#print axioms guardAll
#print axioms pyOp_eq
#print axioms pyEndpoint
#print axioms same_paths
#print axioms strict_isomorphism

end PythonOp030
