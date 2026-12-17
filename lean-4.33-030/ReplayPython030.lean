import FastPython030
import CappedPython030

/- Runtime-only comparison tool; not imported by any proof. -/
open IBLP IBLP.WF030 TreeCodec030 MatrixInitial030 PythonOp030
def rowsForTest (X : Diagram) : List (List (List Nat)) :=
  X.map fun r => [[r.period],r.pts,r.marks.mergeSort]

def main (args : List String) : IO Unit := do
  let input ← IO.FS.readFile (args.head?.getD "paths.txt")
  for line in (input.splitOn "\n") do
    if line.startsWith ":" then
      let is := ((line.drop 1).toString.splitOn " ").filterMap String.toNat?
      let raw := ([0,3,0]++is).foldl pyOp initial
      let den := is.foldl op (fromLimit 0 [3,0])
      if raw ≠ den then throw (IO.userError s!"Mismatch: {is}")
      let cap := ([0,3,0]++is).foldl (CappedPython030.opC 200000) initial
      if raw ≠ cap then throw (IO.userError s!"Unexpected cap mismatch: {is}")
      let M := is.foldl MatrixOperation030.fs top
      IO.println s!"[{is},{M},{matrix raw},{rowsForTest raw}]"
