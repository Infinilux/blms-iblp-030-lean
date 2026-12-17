import RawColumnBridge
import PairWalk

namespace MatrixCodec030
open IBLP RawColumnBridge

def Kp (K : List (List Nat)) (i : Nat) : Nat := ((K[i-1]?).getD []).getLast?.getD 0
def physical (X : Diagram) : List (List Nat) := X.map selected
def decodePair (K : List (List Nat)) (i : Nat) : List Nat × List Nat :=
  let c := (K[i-1]?).getD []
  ((PairWalk.jsSources (Kp K) (c.head?.getD 0) c.length i).getD [], c.tail ++ [i])

end MatrixCodec030
