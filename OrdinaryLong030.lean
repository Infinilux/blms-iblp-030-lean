import Bridge030
import NonRoot030
namespace OrdinaryLong030
open Bridge030

def lowerRow : NativeRow := ⟨[0,1,5,6],2,[]⟩
def lowerNative := native030.take 5 ++ [lowerRow]
def lowerMatrix : List (List Nat) := [[0],[1,1],[2,1],[3,3],[4,3],[5,1]]
theorem lower_projection : projectRows [0] lowerNative = some lowerMatrix := by decide

def fixedRows : List NativeRow := native030.take 5
def fixedMatrix : List (List Nat) := [[0],[1,1],[2,1],[3,3],[4,3]]

def shiftRow (a : Nat) (r : NativeRow) : NativeRow :=
  ⟨r.points.map (a+·),r.stepLength,r.stars.map (a+·)⟩
def shiftCol (a : Nat) (c : List Nat) : List Nat := c.map (a+·)

/-- The old working source is [a,a+1], with its first image at a+5.
Both the middle address and everything in the copied part shift by 5. -/
def addr (a x : Nat) :=
  if x<a then x else if x=a then a+5 else x+5

theorem address_shift (a x : Nat) : addr a (a+x) = (a+5)+x := by
  simp [addr, show ¬ a+x<a by omega]
  split <;> omega

theorem row_shift (a : Nat) (r : NativeRow) :
    ⟨(shiftRow a r).points.map (addr a),(shiftRow a r).stepLength,
      (shiftRow a r).stars.map (addr a)⟩ = shiftRow (a+5) r := by
  simp [shiftRow,List.map_map,Function.comp_def,address_shift]

theorem central_edges (a : Nat) :
    (shiftRow a ⟨[0,1,2,3],2,[]⟩).points[2]? =
      (shiftRow a ⟨[0,1,2],1,[]⟩).points[2]? ∧
    (shiftRow a ⟨[2,3,4,5],2,[]⟩).points[2]? =
      (shiftRow a ⟨[2,3,4],1,[]⟩).points[2]? := by constructor <;> rfl

theorem idx_range (x m : Nat) (h : x<m) : (List.range m).idxOf x = x := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ,List.idxOf_append]
    by_cases hx : x<m
    · rw [if_pos (List.mem_range.mpr hx),ih hx]
    · have e : x=m := by omega
      subst x
      simp [Nat.lt_irrefl]

theorem project_chain {k : Nat} (hpos : 0<k)
    {r : NativeRow} {opts : List Nat}
    (hk : r.key = k :: (k-1) :: opts)
    (hs : ∀ a ∈ opts, a < k-1) :
    projectContext (List.range k) r = some ((k-1)::opts.map (·+1),List.range (k+1)) := by
  unfold projectContext
  rw [hk]
  simp only [idx_range _ _ (by omega : k-1<k),List.length_range]
  have M : opts.map ((List.range k).idxOf) = opts := by
    calc
      _ = opts.map id := by
        apply List.map_inj_left.mpr
        intro a ha
        exact idx_range a k (by have h := hs a ha; omega)
      _ = opts := List.map_id _
  rw [M]
  have a : opts.all (· < k-1) = true := List.all_eq_true.mpr (fun a ha => by simpa using hs a ha)
  have b : (List.range k).take (k-1+1) = List.range k := by
    rw [List.take_of_length_le];simp;omega
  simp [a,b,List.range_succ,show ¬ k≤k-1 by omega]

/-- The original scan in a full genuine five-row block, including
the nontrivial retained path at the next join. -/
theorem scan_offset (a : Nat) (tail : List NativeRow) :
    projectRows (List.range (a+1)) ((fixedRows.map (shiftRow a)) ++ tail) =
    (do let t ← projectRows (List.range (a+6)) tail
        return fixedMatrix.map (shiftCol a) ++ t) := by
  have c1 := project_chain (k:=a+1) (by omega) (r:=shiftRow a ⟨[0,1],1,[]⟩)
    (opts:=[]) (by simp [NativeRow.key,shiftRow]) (by simp)
  have c2 := project_chain (k:=a+2) (by omega) (r:=shiftRow a ⟨[0,1,2],1,[]⟩)
    (opts:=[a]) (by simp [NativeRow.key,shiftRow,Nat.add_sub_cancel_right]) (by simp)
  have c3 := project_chain (k:=a+3) (by omega) (r:=shiftRow a ⟨[0,1,2,3],2,[]⟩)
    (opts:=[a]) (by simp [NativeRow.key,shiftRow,Nat.add_sub_cancel_right]) (by simp)
  have c4 := project_chain (k:=a+4) (by omega) (r:=shiftRow a ⟨[2,3,4],1,[]⟩)
    (opts:=[a+2]) (by simp [NativeRow.key,shiftRow,Nat.add_sub_cancel_right]) (by simp)
  have c5 := project_chain (k:=a+5) (by omega) (r:=shiftRow a ⟨[2,3,4,5],2,[]⟩)
    (opts:=[a+2]) (by simp [NativeRow.key,shiftRow,Nat.add_sub_cancel_right]) (by simp)
  simp [fixedRows,native030,fixedMatrix,shiftCol,projectRows,c1,c2,c3,c4,c5,Nat.add_sub_cancel_right,
    Nat.add_assoc]
  cases projectRows (List.range (a+6)) tail <;> rfl

def blocks (a : Nat) : Nat → List NativeRow
  | 0 => []
  | n+1 => fixedRows.map (shiftRow a) ++ blocks (a+5) n
def columns (a : Nat) : Nat → List (List Nat)
  | 0 => []
  | n+1 => fixedMatrix.map (shiftCol a) ++ columns (a+5) n

theorem project_blocks (n a : Nat) (ha : 5≤a) :
    projectRows (List.range (a+1)) (blocks a n) = some (columns a n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [blocks,scan_offset a,columns]
    simpa [Nat.add_assoc] using (show
      (do let t ← projectRows (List.range ((a+5)+1)) (blocks (a+5) n)
          return fixedMatrix.map (shiftCol a) ++ t) = some (fixedMatrix.map (shiftCol a) ++ columns (a+5) n)
      from by rw [ih _ (by omega)];rfl)

def tailN : Nat → List NativeRow
  | 0 => []
  | 1 => [shiftRow 5 ⟨[0,1],1,[]⟩]
  | n+2 => blocks 5 (n+1)
def tailM : Nat → List (List Nat)
  | 0 => []
  | 1 => [[5]]
  | n+2 => columns 5 (n+1)

theorem project_tail (n : Nat) : projectRows (List.range 6) (tailN n) = some (tailM n) := by
  match n with
  | 0 => decide
  | 1 => decide
  | n+2 => exact project_blocks (n+1) 5 (by decide)

theorem ordinary_all_indices (n : Nat) :
    projectRows [0] (fixedRows ++ tailN n) = some (fixedMatrix ++ tailM n) := by
  have e1 : fixedRows.map (shiftRow 0) = fixedRows := by decide
  have e2 : fixedMatrix.map (shiftCol 0) = fixedMatrix := by decide
  have h := scan_offset 0 (tailN n)
  rw [e1,e2,project_tail] at h
  exact h

end OrdinaryLong030

#print axioms OrdinaryLong030.row_shift
#print axioms OrdinaryLong030.scan_offset
#print axioms OrdinaryLong030.project_blocks

#print axioms OrdinaryLong030.ordinary_all_indices

