import PythonOp030
import PythonCopyChecks030

/-! Points in StarPass030 and NativePython030 are sorted using mergeSort.
This file certifies that multiplicities have no effect throughout a scan:
the lists represent exactly the sorted unions of Python finite sets. -/
namespace PythonSet030
open IBLP IBLP.WF030 StarPass030 NativePython030
set_option autoImplicit false
variable {X : Diagram} {k : Block} {i n : Nat} {r : Line} {A B T : List Nat}

theorem partialNoDuplicates (h : k.WellFilled i (k.row i))
    (p : (A ++ B).Perm (k.basic i).marks) :
    let partialRow := batch (k.basic i) (k.readStar i) A
    partialRow.pts.Nodup ∧ partialRow.marks.Nodup := by
  have pts := h.frozen.pts.nodup (h.complex.inc.imp (fun e => Nat.ne_of_lt e))
  have mks := (Block.InScan.perm (k:=k) (n:=i)).nodup h.marks
  have lp := flatEq p.symm (k.readStar i)
  have rp := flatEq p.symm (rightRec (k.readStar i))
  rw [List.flatMap_append] at lp rp
  have pnd := ((List.Perm.append_left _ lp).append rp).nodup pts
  have mnd := (List.Perm.append_left _ rp).nodup mks
  have left := List.sublist_append_left (A.flatMap (k.readStar i)) (B.flatMap (k.readStar i))
  have right := List.sublist_append_left (A.flatMap (rightRec (k.readStar i)))
    (B.flatMap (rightRec (k.readStar i)))
  exact ⟨(ordPerm _).symm.nodup (pnd.sublist (((List.Sublist.refl _).append left).append right)),
    (ordPerm _).symm.nodup (mnd.sublist ((List.Sublist.refl _).append right))⟩

theorem allStarPrefixes (p : Path D X) (nz : 0<(active X).pivot) (m i : Nat)
    (lo : (active X).pivot≤i) (hi : i<X.length) (big : 1<(line X i).period)
    (split : ordered ((Block.mk X m).basic i).marks=A++B) :
    let k := Block.mk X m
    let q := batch (k.basic i) (record (k.front i) (table k i) (k.basic i)) A
    q.pts.Nodup ∧ q.marks.Nodup :=
  partialNoDuplicates (Productive030.productive p nz m i lo hi big)
    (B:=B) (by rw [←split];exact ordPerm _)

theorem nativeNoDuplicates (h : FamilyData r n T) (w : Window r) (distinct : r.marks.Nodup)
    (le : i≤T.length) :
    (native n r T i).pts.Nodup ∧ (native n r T i).marks.Nodup := by
  refine ⟨(h.rows _ le).inc.imp (fun q => Nat.ne_of_lt q),?_⟩
  rw [nativeMarks _ _ le,List.nodup_append]
  refine ⟨distinct,List.nodup_range' 1,?_⟩
  intro x mx y my
  have old := (markOld h w mx).2
  have later := List.mem_range'_1.mp my
  omega

theorem nativeUnion (h : FamilyData r n T) (w : Window r) (distinct : r.marks.Nodup) (ne : T≠[]) :
    (r.pts ++ T ++ List.range' (n+1) T.length).Nodup ∧
    (r.marks ++ List.range' n T.length).Nodup := by
  have marks := nativeNoDuplicates h w distinct (Nat.le_refl _)
  rw [←lastExact h w ne] at marks
  have mk := nativeNoDuplicates h w distinct (Nat.le_refl _)
  rw [nativeMarks _ _ (Nat.le_refl _)] at mk
  exact ⟨(ordPerm _).nodup marks.1,mk.2⟩

#print axioms allStarPrefixes
#print axioms nativeUnion
end PythonSet030
