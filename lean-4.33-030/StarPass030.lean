import UncappedFilter030
namespace StarPass030
open IBLP IBLP.WF030 MatrixStep030 UncappedFilter030
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {X : Diagram} {r : Line} {w : Book} {f : Slots} {n i j x y b c : Nat}
  {L A B : List Nat}

def guard (X : Diagram) : List Nat → Bool
  | u::v::(t::tail) => decide (0<u ∧ u≤X.length ∧ v+1∈(line X u).pts) &&
      guard X (v::t::tail)
  | _ => true

/-- Read a record by tracing the current row, including the threshold.
The input pattern has already been split just before this row. -/
def pyRead (X : Diagram) (w : Book) (r : Line) (b : Nat) : List Nat :=
  match pyTrace X r b with
  | none => []
  | some tr =>
    match tr.dropLast.getLast? with
    | none => []
    | some t => if guard X tr then w[t-1]?.getD [] else []

def write (r : Line) (b : Nat) (s : List Nat) : Line :=
  let add := List.range' (b+1) s.length
  ⟨r.period+s.length,ordered (r.pts ++ s ++ add),
    ordered (r.marks.filter (fun a => decide (a∉s)) ++ add)⟩

def run (X : Diagram) (w : Book) : List Nat → Line → Line
  | [],r => r
  | b::rest,r => run X w rest (write r b (pyRead X w r b))

def mark (X : Diagram) (w : Book) (r : Line) : Line :=
  run X w (ordered r.marks) { r with marks := ordered r.marks }

def batch (r : Line) (f : Slots) (A : List Nat) : Line :=
  ⟨r.period+(A.flatMap f).length,ordered (r.pts ++ A.flatMap f ++ A.flatMap (rightRec f)),
    ordered (r.marks ++ A.flatMap (rightRec f))⟩

structure Data (X : Diagram) (w : Book) (r : Line) : Prop where
  rows : Rows X
  sh : Shape r (X.length+1)
  big : 1<r.period
  distinct : r.marks.Nodup
  window : ∀ b∈r.marks, Interior r b
  strands : ∀ b∈r.marks, ∃ t, Strand (line X) (r.paired b) t b
  left : ∀ b∈r.marks, ∀ x∈record X w r b, r.paired b<x ∧ x<r.afterPaired b
  right : ∀ b∈r.marks, ∀ c∈r.marks, b<c → ∀ x∈rightRec (record X w r) b, x<c

def Guarded (X : Diagram) (w : Book) (r : Line) := ∀ b∈r.marks, record X w r b≠[] →
  guard X (trace X r b ++ [r.paired b])=true

theorem ordPerm (L : List Nat) : (ordered L).Perm L := List.mergeSort_perm _ _

theorem ordSorted (L : List Nat) : (ordered L).Pairwise (·≤·) := by
  let rel := fun a b : Nat => decide (a≤b)
  exact (List.pairwise_mergeSort (le:=rel) (by simp [rel];omega) (by simp [rel];omega) L).imp
    (fun h => of_decide_eq_true h)

theorem ordEq (h : A.Perm B) : ordered A=ordered B := by
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm) (ordSorted A) (ordSorted B)
    ((ordPerm A).trans (h.trans (ordPerm B).symm))

theorem flatEq (h : A.Perm B) (f : Slots) : (A.flatMap f).Perm (B.flatMap f) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons a h ih =>
    simp only [List.flatMap_cons]
    exact List.Perm.append_left _ ih
  | swap a b l =>
    simp only [List.flatMap_cons,←List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ i j => exact i.trans j

theorem indexCount (s : A.Pairwise (·≤·)) (m : x∈A) :
    A.idxOf x=A.countP (fun z => decide (z<x)) := by
  induction A with
  | nil => contradiction
  | cons a A ih =>
    obtain ⟨le,pw⟩ := List.pairwise_cons.mp s
    rw [List.idxOf_cons,List.countP_cons]
    by_cases e : a=x
    · subst a
      have eq : A.countP (fun z => decide (z<x))=0 := List.countP_eq_zero.mpr
        (fun z mz => by simpa using Nat.not_lt_of_ge (le _ mz))
      simp [eq]
    have mx := (List.mem_cons.mp m).resolve_left (Ne.symm e)
    have lt : a<x := Nat.lt_of_le_of_ne (le _ mx) e
    simp [beq_eq_false_iff_ne.mpr e,lt,ih pw mx]

theorem batchIndex (s : Shape r n) (m : x∈r.pts) (A : List Nat) (f : Slots) :
    (batch r f A).pts.idxOf x = r.pts.idxOf x +
      (A.flatMap f).countP (fun z => decide (z<x)) +
      (A.flatMap (rightRec f)).countP (fun z => decide (z<x)) := by
  unfold batch
  dsimp only
  rw [indexCount (ordSorted _) ((ordPerm _).symm.subset (List.mem_append_left _
    (List.mem_append_left _ m))),(ordPerm _).countP_eq,
    List.countP_append,List.countP_append,indexCount (s.inc.imp (fun lt => Nat.le_of_lt lt)) m]

namespace Data
variable (h : Data X w r)
include h

theorem earlier (mb : b∈r.marks) (mc : c∈r.marks) (lt : b<c) :
    r.afterPaired b ≤ r.paired c := by
  obtain ⟨i,_,hi,rfl⟩ := h.window _ mb
  obtain ⟨j,_,hj,rfl⟩ := h.window _ mc
  have ij : i<j := by
    apply Nat.lt_of_not_ge
    intro q
    exact Nat.not_lt_of_ge (h.sh.mono (Nat.add_le_add_left q _) (by have := h.sh.sum;omega)) lt
  rw [h.sh.nextAt (by omega),h.sh.pairedAt (by omega)]
  exact h.sh.mono ij (by have := h.sh.sum;omega)

theorem rightFar (mb : b∈r.marks) : r.pivot<b :=
  Nat.lt_trans (h.sh.rightKey h.big).1 ((h.window _ mb).data h.sh).2.2.2.2.2.2.1

theorem stays (mb : b∈r.marks) (sub : A ⊆ r.marks) (old : ∀ a∈A,a<b) :
    let q := batch r (record X w r) A
    b∈q.pts ∧ q.period≤q.pts.idxOf b ∧ q.paired b=r.paired b := by
  let f := record X w r
  have cv := h.window _ mb
  have z := cv.data h.sh
  have i0 := (interior_index h.sh cv).2
  have ia : r.pts.idxOf (r.paired b)=r.pts.idxOf b-r.period := by
    rw [Line.paired,h.sh.indexAt (by have := List.idxOf_lt_length_of_mem z.1;omega)]
  have le : r.paired b<r.pivot := Nat.lt_of_lt_of_le z.2.2.2.2.1 z.2.2.2.2.2.1
  have far := h.rightFar mb
  have ls : ∀ x∈A.flatMap f, x<r.paired b := by
    intro x m
    obtain ⟨c,g,y⟩ := List.mem_flatMap.mp m
    exact Nat.lt_of_lt_of_le (h.left _ (sub g) x y).2 (h.earlier (sub g) mb (old _ g))
  have rs : ∀ x∈A.flatMap (rightRec f), r.paired b<x ∧ x<b := by
    intro x m
    obtain ⟨c,g,y⟩ := List.mem_flatMap.mp m
    have ub := h.right _ (sub g) _ mb (old _ g) x y
    have gap := h.rightFar (sub g)
    have a := List.mem_range'_1.mp y
    omega
  have bl := batchIndex h.sh z.1 A f
  have pl := batchIndex h.sh z.2.2.1 A f
  rw [List.countP_eq_length.mpr (fun x m => decide_eq_true (ls x m)),
    List.countP_eq_zero.mpr (fun x m => by simpa using Nat.not_lt_of_ge (Nat.le_of_lt (rs x m).1)),
    ia] at pl
  rw [List.countP_eq_length.mpr (fun x m => decide_eq_true (Nat.lt_trans (ls x m)
      (Nat.lt_trans le far))),List.countP_eq_length.mpr (fun x m => decide_eq_true (rs x m).2),
    rightLength] at bl
  have prev : ∀ x∈r.pts, x∈(batch r f A).pts := by
    intro x m
    exact (ordPerm _).symm.subset (List.mem_append_left _ (List.mem_append_left _ m))
  have per : (batch r f A).period=r.period+(A.flatMap f).length := rfl
  refine ⟨prev _ z.1,?_,?_⟩
  · change (batch r f A).period ≤ (batch r f A).pts.idxOf b
    omega
  change (batch r f A).paired b=_
  rw [Line.paired,show (batch r f A).pts.idxOf b-(batch r f A).period=
      (batch r f A).pts.idxOf (r.paired b) by omega]
  exact Line.indexValue (prev _ z.2.2.1)

theorem readExact (g : Guarded X w r) (mb : b∈r.marks)
    (sub : A ⊆ r.marks) (old : ∀ a∈A,a<b) :
    pyRead X w (batch r (record X w r) A) b = record X w r b := by
  obtain ⟨mem,le,pair⟩ := h.stays mb sub old
  obtain ⟨t,str⟩ := h.strands _ mb
  have hi := (h.window _ mb).data h.sh
  have chain := pyChain_exact h.rows str (Nat.le_of_lt_succ hi.2.1) (Nat.le_refl b)
  have last := str.chaseLast (Nat.le_refl b)
  have eq : record X w r b = w[t-1]?.getD [] := by
    rw [record,trace,last];rfl
  simp only [pyRead,pyTrace,if_pos (And.intro mem le),pair,chain,List.dropLast_concat,last]
  rw [←eq]
  split
  · rfl
  rename_i no
  exact Eq.symm (Classical.byContradiction (fun ne => no (g _ mb ne)))

theorem clean (mb : b∈r.marks) (sub : A ⊆ r.marks) :
    let q := batch r (record X w r) A
    q.marks.filter (fun x => decide (x∉record X w r b))=q.marks := by
  intro q
  rw [List.filter_eq_self]
  intro x m
  have lt : r.pivot<x := by
    have a := (ordPerm (r.marks ++ A.flatMap (rightRec (record X w r)))).subset
      (a:=x) m
    rcases List.mem_append.mp a with u|u
    · exact h.rightFar u
    obtain ⟨c,v,j⟩ := List.mem_flatMap.mp u
    have := h.rightFar (sub v)
    have := List.mem_range'_1.mp j
    omega
  apply decide_eq_true
  intro y
  have := (h.left _ mb x y).2
  have := ((h.window _ mb).data h.sh).2.2.2.2.2.1
  omega

theorem next (mb : b∈r.marks) (sub : A ⊆ r.marks) :
    let f := record X w r
    write (batch r f A) b (f b) = batch r f (A++[b]) := by
  intro f
  have eq := h.clean mb sub
  change (batch r f A).marks.filter (fun x => decide (x∉f b))=(batch r f A).marks at eq
  rw [write,eq]
  apply line_ext
  · simp [batch,Nat.add_assoc]
  · change ordered ((batch r f A).pts ++ f b ++ rightRec f b) = _
    apply ordEq
    simp only [batch,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    apply List.Perm.trans (((ordPerm _).append_right _).append_right _)
    rw [←List.append_assoc r.pts,←List.append_assoc (r.pts++_++_)]
    exact List.Perm.append_right _ (by
      rw [List.append_assoc,List.append_assoc (r.pts ++ _)]
      exact List.Perm.append_left _ List.perm_append_comm)
  change ordered ((batch r f A).marks ++ rightRec f b)=_
  apply ordEq
  simp only [batch,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    ←List.append_assoc]
  exact (ordPerm _).append_right _

theorem runExact (g : Guarded X w r) (sub : A++B ⊆ r.marks)
    (sorted : (A++B).Pairwise (·<·)) :
    run X w B (batch r (record X w r) A) = batch r (record X w r) (A++B) := by
  induction B generalizing A with
  | nil => simp [run]
  | cons b B ih =>
    have sm : A⊆r.marks := fun _ m => sub (List.mem_append_left _ m)
    have mb : b∈r.marks := sub (List.mem_append_right _ List.mem_cons_self)
    have before : ∀ a∈A,a<b := fun a m => (List.pairwise_append.mp sorted).2.2 _ m _ List.mem_cons_self
    rw [run,h.readExact g mb sm before,h.next mb sm]
    have same : A++[b]++B=A++b::B := by simp
    rw [←same]
    exact ih (by rw [same];exact sub) (by rw [same];exact sorted)

theorem markExact (g : Guarded X w r) :
    mark X w r=markCompletion X w r := by
  have perm := ordPerm r.marks
  have nd := perm.symm.nodup h.distinct
  have sort : (ordered r.marks).Pairwise (·<·) :=
    List.Pairwise.imp₂ (fun _ _ => Nat.lt_of_le_of_ne) (ordSorted _) nd
  have start : {r with marks := ordered r.marks}=batch r (record X w r) [] := by
    simp [batch,sortedSelf h.sh.inc]
  rw [mark,start,h.runExact g (by simpa using perm.subset) (by simpa using sort),List.nil_append]
  by_cases e : r.marks=[]
  · rw [markCompletion,if_pos (by simp [e])]
    apply line_ext <;> simp [batch,e,show ordered []=[] by simp [ordered],sortedSelf h.sh.inc]
  rw [markCompletion,if_neg (by simpa using e)]
  apply line_ext
  · exact congrArg (r.period+·) (flatEq perm _).length_eq
  · exact ordEq ((List.Perm.append_left _ (flatEq perm _)).append (flatEq perm _))
  exact ordEq (List.Perm.append_left _ (flatEq perm _))

end Data


variable {k : Block}

abbrev table (k : Block) (i : Nat) : Book := (stage k.X (k.atRaw i)).book

theorem readFill (m : k.φ b∈(k.basic i).marks) :
    record (k.front i) (table k i) (k.basic i) (k.φ b) = k.fill i b := by
  rw [Block.fill,if_pos m]
  rfl

theorem realData (h : k.WellFilled i (k.row i)) (pre : k.PriorPivots (k.atRaw i))
    (rows : Rows (k.front i)) : Data (k.front i) (table k i) (k.basic i) := by
  refine ⟨rows,by rw [h.frontLength h.lo];exact h.base.toShape,
    h.base.large,h.distinct,h.shiftedWindow,?_,?_,?_⟩
  · intro b mb
    obtain ⟨a,ma,ka,rfl⟩ := h.origin mb
    obtain ⟨t,s,_⟩ := (h.ink _ h.lo (Nat.le_of_lt h.hi)).target _ ma
    exact ⟨_,(h.probe h.lo h.hi pre ma ka s).1⟩
  · intro b mb x e
    obtain ⟨a,ma,_,rfl⟩ := h.origin mb
    rw [readFill mb] at e
    have cv := h.window ma
    have c := Cell.mark h.shape.toShape cv
    obtain ⟨_,u,v⟩ := h.map.star h.shape.toShape h.base.toShape cv
    rw [u,v]
    exact h.leftBox c x e
  intro b mb c mc lt x e
  obtain ⟨a,ma,_,rfl⟩ := h.origin mb
  obtain ⟨d,md,_,rfl⟩ := h.origin mc
  rw [rightRec,readFill mb,List.mem_range'_1] at e
  have cv := h.window ma
  have m := (cv.data h.shape.toShape).1
  have m' := ((h.window md).data h.shape.toShape).1
  have ad : a<d := by
    rcases Nat.lt_trichotomy a d with z|rfl|z
    · exact z
    · omega
    have := h.tight m' m z
    omega
  have := h.next ad m m' (Cell.mark h.shape.toShape cv)
  omega

theorem prior {m : Nat} (p : Path D X) (nz : 0<(active X).pivot)
    (lo : (active X).pivot≤i) (hi : i<X.length) :
    (Block.mk X m).PriorPivots ((Block.mk X m).atRaw i) := by
  have hits : (Block.mk X m).Hits (i-1) := by
    intro j h l
    exact allFills030 p nz m j h (by omega)
  have e : i-1+1=i := by omega
  have q := hits.pre (setup p nz m) (by rw [e];exact lo) (by change _ < X.length;omega)
  rwa [e] at q

#print axioms Data.markExact
#print axioms realData
end StarPass030
