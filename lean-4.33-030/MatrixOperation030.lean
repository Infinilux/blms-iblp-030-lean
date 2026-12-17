import MatrixClosed030
import OrderCodec030

/-!
The numeric BLMS operation. readTree validates the incoming column stack;
the expansion itself consumes and writes physical K rows. The serializer
uses only the parent array available by the time of the current write.
The old numeric prefix is retained verbatim. The error branch for invalid
input retains only the old proper prefix; no such branch is used on the
domain of the translation.
-/
namespace MatrixOperation030
open IBLP IBLP.WF030 MatrixProgram030 MatrixCodec030 MatrixClosed030 TreeCodec030
open RawColumnBridge RawStackBridge PullStackBridge OrderCodec030

def emitAt (k : K) (j : Nat) :=
  encodeColumn (Kp (k.take (j+1))) (k[j]?.getD [])

def emit (k : K) := (List.range k.length).map (emitAt k)

def header (X : MatrixColumns) := (X.getLast?.getD []).head?.getD 0

def fs (X : MatrixColumns) (n : Nat) : MatrixColumns :=
  if n=0 ∨ header X=0 then X.dropLast
  else
    match readTree 1 [0] X with
    | none => X.dropLast
    | some (k,_) => X.dropLast ++ (emit (step k n)).drop (X.length-1)

variable {M N : MatrixColumns} {X Y : Diagram} {i j n : Nat}

theorem emit_take (k : K) (n : Nat) :
    emit (k.take n)=(emit k).take n := by
  rw [emit,emit,List.length_take,← List.map_take,List.take_range]
  apply List.map_congr_left
  intro j mem
  have h := List.mem_range.mp mem
  rw [emitAt,emitAt,List.take_take,Nat.min_eq_left (by omega),List.getElem?_take,if_pos (by omega)]

theorem emit_prefix (pre : M <+: N) : emit M <+: emit N := by
  have e := List.prefix_iff_eq_take.mp pre
  exact (congrArg emit e).trans (emit_take N M.length) ▸ List.take_prefix M.length (emit N)

theorem encode_congr {P Q : Nat → Nat} {w : List Nat} (h : ∀ x ∈ w, H P x=H Q x) :
    encodeColumn P w=encodeColumn Q w := by
  unfold encodeColumn
  cases r : w.reverse with
  | nil => rfl
  | cons a as =>
    have e : ∀ x∈a::as, H P x=H Q x := by
      intro x m
      apply h
      rw [←r,List.mem_reverse] at m
      exact m
    dsimp only
    rw [e a (by simp)]
    congr 1
    apply List.map_congr_left
    exact fun x m => congrArg (·+1) (e x (by simp [m]))

theorem emit_actual (p : Path D X) : emit (physical X)=matrix X := by
  have plen := MatrixStep030.plen X
  apply List.ext_getElem
  · simp [emit,matrix,plen]
  intro j h l
  have jx : j<X.length := by simpa [matrix] using l
  have jp : j<(physical X).length := by omega
  simp only [emit,List.getElem_map,List.getElem_range,matrix]
  rw [emitAt,List.getElem?_eq_getElem jp,Option.getD_some]
  have raw : (physical X)[j]=selected X[j] := List.getElem_map _
  rw [raw,projectColumn]
  apply encode_congr
  intro i mem
  have old : i<j+1 := by
    rw [←line_at_succ jx] at mem
    exact selected_old ((sound030.ofPath p).rows (j+1) (by omega) jx) mem
  rw [← Kp_physical p]
  unfold H
  congr 2
  apply local_pointer_transport
  intro z hz
  rw [Kp,Kp,List.getElem?_take,if_pos (by omega)]

theorem numeric_length (X : Diagram) : (matrix X).length=X.length := List.length_map _

theorem projected_header (p : Path D X) : header (matrix X)=0 ↔ (active X).pivot=0 := by
  by_cases e : X=[]
  · subst X
    rfl
  have nz := List.length_pos_iff.mpr e
  have last : (matrix X).getLast?=some (projectColumn X (active X)) := by
    rw [matrix,List.getLast?_map,active,List.getLast?_eq_some_getLast e];rfl
  have h := IndexBridge.project_first (X:=X) ((sound030.ofPath p).rows.top nz)
    (IndexBridge.count_one_period_one p (ControllerSites.active_member nz))
  rw [header,last,Option.getD_some,h,Option.getD_some,
      IndexBridge.height_zero_iff (sound030.ofPath p).rows
        (Nat.le_of_lt ((sound030.ofPath p).rows.top nz).left),
      IndexBridge.father_zero_iff_pivot p nz]

theorem matrix_dropLast (p : Path D X) : (matrix X).dropLast=matrix X.dropLast := by
  have h := List.prefix_iff_eq_take.mp (matrix_prefix_of_prefix p (List.dropLast_prefix X))
  rw [List.dropLast_eq_take,numeric_length,h,numeric_length,List.length_dropLast]

theorem fs_matrix (p : Path D X) (n : Nat) :
    fs (matrix X) n=matrix (op X n) := by
  by_cases f : n=0 ∨ (active X).pivot=0
  · rw [fs,if_pos (show n=0 ∨ header (matrix X)=0 from f.imp_right (projected_header p).mpr),
      op,if_pos f,matrix_dropLast p]
  have q := p.next n ((sound030.ofPath p).always n)
  have e : ¬ (n=0 ∨ header (matrix X)=0) := fun h => f (h.imp_right (projected_header p).mp)
  rw [fs,if_neg e,matrix_tree_pairs p]
  dsimp only
  rw [physical_step p,emit_actual q,matrix_dropLast p,numeric_length]
  have keep := List.prefix_iff_eq_take.mp (matrix_prefix_of_prefix q (opLength X n))
  rw [numeric_length,List.length_dropLast] at keep
  rw [keep,List.take_append_drop]

theorem fs_paths (p : Path D X) (ops : List Nat) :
    ops.foldl fs (matrix X) = matrix (ops.foldl op X) := by
  induction ops generalizing X with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldl_cons,List.foldl_cons,fs_matrix p]
    exact ih (p.next i ((sound030.ofPath p).always i))

theorem strict_step (p : Path D X) (ne : X≠[]) (n : Nat) : fs (matrix X) n < matrix X := by
  rw [fs_matrix p,matrix_lt_iff (p.next n ((sound030.ofPath p).always n)) p]
  exact (sound030.ofPath p).smaller ne n

end MatrixOperation030

#print axioms MatrixOperation030.fs_matrix
#print axioms MatrixOperation030.fs_paths
#print axioms MatrixOperation030.strict_step
