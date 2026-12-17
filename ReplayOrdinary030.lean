import Bridge030
import NonRoot030
import OrdinaryLong030
open Bridge030

def rowsData (rs : List NativeRow) : List (Nat × List Nat × List Nat) :=
  rs.map fun r => (r.stepLength,r.points,r.stars)

def main (args : List String) : IO Unit := do
  let n := (args.headD "30").toNat?.getD 30
  for k in List.range (n+1) do
    IO.println (repr (rowsData (NonRoot030.nativeNext k),NonRoot030.matrixNext k,
      rowsData (OrdinaryLong030.fixedRows ++ OrdinaryLong030.tailN k),
      OrdinaryLong030.fixedMatrix ++ OrdinaryLong030.tailM k))

