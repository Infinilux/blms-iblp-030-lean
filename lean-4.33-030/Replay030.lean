import Translator030

/- Runtime-only comparison tool. No declaration here is imported by the proof. -/
open IBLP IBLP.WF030 TreeCodec030 MatrixInitial030
def rowsForTest (X : Diagram) : List (List (List Nat)) :=
  X.map fun r => [[r.period],r.pts,r.marks.mergeSort]

def main (args : List String) : IO Unit := do
  let input ← IO.FS.readFile (args.head?.getD "paths.txt")
  for line in (input.splitOn "\n") do
    if line.startsWith ":" then
      let is := ((line.drop 1).toString.splitOn " ").filterMap String.toNat?
      let raw := is.foldl op (fromLimit 0 [3,0])
      let M := is.foldl MatrixOperation030.fs top
      IO.println s!"[{is},{M},{matrix raw},{rowsForTest raw}]"
