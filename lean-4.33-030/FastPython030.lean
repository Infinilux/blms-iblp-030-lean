import PythonOp030
import FastTranslator030

namespace FastPython030
open IBLP IBLP.WF030 Translator030 PythonOp030 FastTranslator030

theorem fast_backward_step (a : M) (n : Nat) :
    backwardFast (mChild a n)=pyChild (backwardFast a) n := by
  rw [same_child,backwardFast_eq,backwardFast_eq,backward_step]

/-- Binary-search inverse and the uncapped Python-style source semantics,
on the full strict domains, with all finite index strings. -/
theorem strict_isomorphism :
    (∀ x : I, backwardFast (forward x)=x) ∧
    (∀ a : M, forward (backwardFast a)=a) ∧
    (∀ x y : I, (forward x).val < (forward y).val ↔ toShort x.val < toShort y.val) ∧
    (∀ x : I, ∀ ops : List Nat, forward (ops.foldl pyChild x)=ops.foldl mChild (forward x)) ∧
    (∀ a : M, ∀ ops : List Nat, backwardFast (ops.foldl mChild a)=ops.foldl pyChild (backwardFast a)) := by
  rw [same_child]
  exact ⟨backwardFast_forward,forward_backwardFast,increasing,forward_path,backwardFast_path⟩

#print axioms fast_backward_step
#print axioms strict_isomorphism
end FastPython030
