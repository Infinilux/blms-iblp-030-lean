import PythonOp030

/-! Resource-check variant. The ceiling is measured in entries of each
individual inclusive trace, not rows or total steps. Whenever the original
trace would be cut off this version drops that individual record or star.
The comparison theorem assumes safety *at every dynamically reached call*,
not just on the final pattern. No semantic equality is assumed. -/
namespace CappedPython030
open IBLP IBLP.WF030 PythonOp030 UncappedFilter030 PythonOne030 NativePython030
open PythonRecord030 StarPass030
set_option autoImplicit false

variable (limit : Nat)

def fits (X : Diagram) (r : Line) (b : Nat) : Bool :=
  match pyTrace X r b with
  | none => true
  | some l => decide (l.length≤limit)

theorem fits_iff (X : Diagram) (r : Line) (b : Nat) :
    fits limit X r b=true ↔ cappedTrace limit X r b=pyTrace X r b := by
  unfold fits cappedTrace
  cases pyTrace X r b with
  | none => simp
  | some l => simp [Option.filter]

def transferC (X : Diagram) (r : Line) : Line :=
  ⟨r.period,r.pts.map (shiftPt X),
    (r.marks.filter (fun b => fits limit X r b && pyFilter X r b)).map (shiftPt X)⟩

def CopySafe (X : Diagram) (r : Line) := ∀ b∈r.marks,fits limit X r b=true

theorem transfer_eq {X : Diagram} {r : Line} (h : CopySafe limit X r) :
    transferC limit X r=pyTransfer X r := by
  have e : r.marks.filter (fun b => fits limit X r b && pyFilter X r b) =
      r.marks.filter (pyFilter X r) :=
    List.filter_congr (fun b m => by rw [h b m,Bool.true_and])
  rw [transferC,e]
  rfl

def copyC (X : Diagram) := X.dropLast ++ (X.drop ((active X).pivot-1)).map (transferC limit X)

def copiesC (X : Diagram) : Nat → Diagram
  | 0 => X
  | k+1 => copyC limit (copiesC X k)

def CopiesSafe (X : Diagram) (m : Nat) := ∀ j, j<m →
  let Y := pyCopies X j
  ∀ r∈Y.drop ((active Y).pivot-1),CopySafe limit Y r

theorem copies_eq {X : Diagram} {m : Nat} (h : CopiesSafe limit X m) :
    copiesC limit X m=pyCopies X m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [copiesC,ih (fun j z => h j (by omega)),pyCopies,copyC,pyCopy]
    congr 1
    exact List.map_congr_left (fun _ r => transfer_eq limit (h m (by omega) _ r))

def runC (X : Diagram) (w : Book) : List Nat → Line → Line
  | [],r => r
  | b::tail,r =>
    let s := if fits limit X r b then pyRead X w r b else []
    runC X w tail (StarPass030.write r b s)

def RunSafe (X : Diagram) (w : Book) : List Nat → Line → Prop
  | [],_ => True
  | b::tail,r => fits limit X r b=true ∧
    RunSafe X w tail (StarPass030.write r b (pyRead X w r b))

theorem run_eq {X : Diagram} {w : Book} {L : List Nat} {r : Line}
    (h : RunSafe limit X w L r) : runC limit X w L r=StarPass030.run X w L r := by
  induction L generalizing r with
  | nil => rfl
  | cons b tail ih =>
    rw [RunSafe] at h
    rw [runC,if_pos h.1,StarPass030.run,ih h.2]

def scanC : Nat → Diagram → Dict → Diagram → Diagram
  | 0,Y,_,_ => Y
  | _+1,Y,_,[] => Y
  | fuel+1,Y,d,r::tail =>
    let N := Y.length+1
    let s := runC limit Y (pack Y.length d) (ordered r.marks) (sortMarks r)
    let T := pyGap Y s
    let group := pyFamily N s T
    let later := if T.isEmpty then tail else tail.map (raiseAfter N T.length)
    let d' := shift (PythonRecord030.write d N T) N T.length
    scanC fuel (Y++group) d' later

def ScanSafe : Nat → Diagram → Dict → Diagram → Prop
  | 0,_,_,_ => True
  | _+1,_,_,[] => True
  | fuel+1,Y,d,r::tail =>
    let N := Y.length+1
    let s := mark Y (pack Y.length d) r
    let T := pyGap Y s
    let group := pyFamily N s T
    let later := if T.isEmpty then tail else tail.map (raiseAfter N T.length)
    let d' := shift (PythonRecord030.write d N T) N T.length
    RunSafe limit Y (pack Y.length d) (ordered r.marks) (sortMarks r) ∧
      ScanSafe fuel (Y++group) d' later

theorem scan_eq {m : Nat} {Y raw : Diagram} {d : Dict}
    (h : ScanSafe limit m Y d raw) : scanC limit m Y d raw=scanPy m Y d raw := by
  induction m generalizing Y raw d with
  | zero => rfl
  | succ m ih =>
    cases raw with
    | nil => rfl
    | cons r tail =>
      rw [ScanSafe] at h
      rw [scanC,run_eq limit h.1,scanPy]
      exact ih h.2

def oneC (X : Diagram) : Diagram :=
  let A := X.dropLast
  let s := sortMarks (transferC limit X (rootLine X))
  let T := pyGap A s
  cutEach (A ++ pyFamily X.length s T) T.length

def expandC (X : Diagram) (m : Nat) :=
  let raw := (copiesC limit X m).dropLast.drop (X.length-1)
  scanC limit raw.length X.dropLast (fun _ => []) raw

def opC (X : Diagram) (n : Nat) : Diagram :=
  if X.isEmpty then X
  else if n=0 ∨ (active X).pts.length=2 ∧ (active X).minPt=0 then X.dropLast
  else if n=1 then oneC limit X else expandC limit X (n-1)

def Safe (X : Diagram) (n : Nat) : Prop :=
  if X.isEmpty then True
  else if n=0 ∨ (active X).pts.length=2 ∧ (active X).minPt=0 then True
  else if n=1 then CopySafe limit X (rootLine X) else
    let raw := (pyCopies X (n-1)).dropLast.drop (X.length-1)
    CopiesSafe limit X (n-1) ∧ ScanSafe limit raw.length X.dropLast (fun _ => []) raw

theorem op_eq {X : Diagram} {n : Nat} (h : Safe limit X n) :
    opC limit X n=pyOp X n := by
  unfold Safe at h
  unfold opC pyOp
  split
  · rfl
  rename_i z
  rw [if_neg z] at h
  split
  · rfl
  rename_i a
  rw [if_neg a] at h
  split
  · rename_i b
    rw [if_pos b] at h
    rw [oneC,transfer_eq limit h]
    rfl
  rename_i b
  rw [if_neg b] at h
  rw [expandC,copies_eq limit h.1,expandPy]
  exact scan_eq limit h.2

def SafePath : Diagram → List Nat → Prop
  | _,[] => True
  | X,n::ns => Safe limit X n ∧ SafePath (opC limit X n) ns

theorem paths_eq {X : Diagram} {ns : List Nat} (h : SafePath limit X ns) :
    ns.foldl (opC limit) X=ns.foldl pyOp X := by
  induction ns generalizing X with
  | nil => rfl
  | cons n ns ih =>
    rw [SafePath] at h
    rw [List.foldl_cons,List.foldl_cons,ih h.2,op_eq limit h.1]

theorem capped_same_paths (ns : List Nat) (h : SafePath 200000 initial ([0,3,0]++ns)) :
    TreeCodec030.matrix (([0,3,0]++ns).foldl (opC 200000) initial) =
      ns.foldl MatrixOperation030.fs ([2,2,3,0].foldl MatrixOperation030.fs
        (MatrixInitial030.triangle 3)) := by
  rw [paths_eq _ h,same_paths]

#print axioms op_eq
#print axioms paths_eq
#print axioms capped_same_paths
end CappedPython030
