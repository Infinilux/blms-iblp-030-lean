import InverseCodec030
open IBLP IBLP.WF030 TreeCodec030 InverseCodec030

def tinyOne : Diagram := op D 2
def tinyTwo : Diagram := op (op D 2) 3
theorem tinyWitness : Path D tinyTwo :=
  (Path.single _ 2 (sound030.always _)).trans (Path.single _ 3 ((sound030.next 2).always _))

#eval matrix tinyTwo
#eval inverse (matrix tinyTwo) ⟨tinyTwo,tinyWitness,rfl⟩
#eval (inverse (matrix tinyTwo) ⟨tinyTwo,tinyWitness,rfl⟩)==tinyTwo

theorem markedWitness : Path D tinyOne := Path.single _ 2 (sound030.always _)
#eval inverse (matrix tinyOne) ⟨tinyOne,markedWitness,rfl⟩
#eval ((inverse (matrix tinyOne) ⟨tinyOne,markedWitness,rfl⟩).getLast?).map Line.marks
