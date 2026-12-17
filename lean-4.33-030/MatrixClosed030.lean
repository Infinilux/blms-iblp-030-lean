import MatrixStep030
import MatrixCodec030

namespace MatrixClosed030
open IBLP IBLP.WF030 MatrixProgram030 MatrixCodec030 MatrixStep030

theorem codec : Codec := by
  refine ⟨fun {_} p => Kp_physical p,fun {_} p {_} lo hi => decodePair_exact p lo hi,?_⟩
  intro X p
  by_cases h : 0<X.length
  · exact IndexBridge.father_zero_iff_pivot p h
  · have empty : X=[] := List.length_eq_zero_iff.mp (by omega)
    subst X
    rfl

theorem physical_step {X : Diagram} (p : Path D X) (n : Nat) :
    step (physical X) n=physical (op X n) := step_exact codec p n

theorem physical_blocks {X : Diagram} (p : Path D X) (nz : 0<(active X).pivot) (m : Nat) :
    (blocks (physical X) (decodePair (physical X) X.length) m).1=physical (expand X m) := by
  rw [decodePair_exact p (ControllerSites.frame_from_path p nz).ne (Nat.le_refl _),activeLine]
  exact (blocks_exact codec p nz m).1

theorem physical_paths {X : Diagram} (p : Path D X) (ops : List Nat) :
    ops.foldl step (physical X) = physical (ops.foldl op X) := by
  induction ops generalizing X with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldl_cons,List.foldl_cons,physical_step p]
    exact ih (p.next i ((sound030.ofPath p).always i))

end MatrixClosed030

#print axioms MatrixClosed030.physical_step
#print axioms MatrixClosed030.physical_blocks
#print axioms MatrixClosed030.physical_paths
