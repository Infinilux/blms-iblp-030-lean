import Translator030
import BinaryProbe030

namespace FastTranslator030
open IBLP IBLP.WF030 TreeCodec030 OrderCodec030 Translator030
open MatrixOperation030 hiding fs

theorem fast_backward_ok (a : M) :
    Standard (BinaryProbe030.fromMatrix a.val (target a)) ∧
      toShort (BinaryProbe030.fromMatrix a.val (target a)) < toShort (fromLimit 0 [3,0]) := by
  have h := BinaryProbe030.fromMatrix_spec a.val (target a)
  refine ⟨(fromD h.1).1,?_⟩
  rw [at030,short_eq,short_eq,←matrix_lt_iff h.1 (.here _),h.2,MatrixInitial030.root_value]
  exact a.property.2

/-- Same uniform backwards map, using exact clipped-and-bisected
probes instead of unbounded enumeration of paths. -/
def backwardFast (a : M) : I := ⟨BinaryProbe030.fromMatrix a.val (target a),fast_backward_ok a⟩

theorem backwardFast_eq (a : M) : backwardFast a=backward a := by
  apply Subtype.ext
  have p := BinaryProbe030.fromMatrix_spec a.val (target a)
  have q := InverseCodec030.inverse_spec a.val (target a)
  exact matrix_injective030 p.1 q.1 (p.2.trans q.2.symm)

theorem backwardFast_forward (x : I) : backwardFast (forward x)=x := by
  rw [backwardFast_eq,backward_forward]

theorem forward_backwardFast (a : M) : forward (backwardFast a)=a := by
  rw [backwardFast_eq,forward_backward]

theorem backwardFast_path (a : M) (ops : List Nat) :
    backwardFast (ops.foldl mChild a)=ops.foldl iChild (backwardFast a) := by
  rw [backwardFast_eq,backwardFast_eq,backward_path]

#print axioms FastTranslator030.backwardFast_eq
#print axioms FastTranslator030.backwardFast_forward
#print axioms FastTranslator030.forward_backwardFast
#print axioms FastTranslator030.backwardFast_path
end FastTranslator030
