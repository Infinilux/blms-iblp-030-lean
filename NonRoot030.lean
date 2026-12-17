import Bridge030
namespace NonRoot030
open Bridge030

/-- The genuinely reachable non-root controller reached by 030[1][1][1]. -/
def endRow : NativeRow := ⟨[5,6],1,[]⟩
def baseNative : List NativeRow := native030.take 5
def activeNative : List NativeRow := native030.take 5 ++ [endRow]
def activeMatrix : List (List Nat) := [[0],[1,1],[2,1],[3,3],[4,3],[5]]

theorem project_active : projectRows [0] activeNative = some activeMatrix := by decide

/-- At each bare copy, working terminal row is (old,last)/1. The
only source row in the block is (2,3,4,old)/2. -/
def working (k : Nat) : NativeRow := ⟨[k,k+1],1,[]⟩
def source (k : Nat) : NativeRow := ⟨[2,3,4,k],2,[]⟩
def bareAddress (a p n x : Nat) : Nat :=
  if x<a then x else if p≤x then x+(n-p) else x
def bareRow (a p n : Nat) (r : NativeRow) : NativeRow :=
  ⟨r.points.map (bareAddress a p n),r.stepLength,r.stars.map (bareAddress a p n)⟩

theorem copy_source (k : Nat) (h : 5 ≤ k) :
    bareRow k k (k+1) (source k) = source (k+1) := by
  have h1 : 2<k := by omega
  have h2 : 3<k := by omega
  have h3 : 4<k := by omega
  simp [bareRow,bareAddress,source,h1,h2,h3]

theorem copy_working (k : Nat) :
    bareRow k k (k+1) (working k) = working (k+1) := by
  simp [bareRow,bareAddress,working,show ¬k+1<k by omega,show k+1-k=1 by omega]

/-- The input row, central edge and mask used by the exact native
dispatch. q(4)=3 certifies the central edge 3→4 has no interior. -/
theorem inert_copied_row (k : Nat) :
    (source (k+1)).stars = [] ∧
    (source (k+1)).points[1]? = some 3 ∧
    (source (k+1)).points[2]? = some 4 ∧
    (native030[3]?.map (fun r => r.points[1]?)) = some (some 3) := by
  simp [source,native030]

def nativeCopies (start : Nat) : Nat → List NativeRow
  | 0 => []
  | n+1 => source start :: nativeCopies (start+1) n

/-- Carries the actual active stack, not an arbitrary array of depths. -/
theorem project_source (prev k : Nat) :
    projectContext [0,1,2,3,4,prev] (source k) =
      some ([4,3],[0,1,2,3,4,k]) := by
  rfl

theorem project_copies (n start prev : Nat) (h : 5≤start) :
    projectRows [0,1,2,3,4,prev] (nativeCopies start n) =
      some (List.replicate n [4,3]) := by
  induction n generalizing start prev with
  | zero => rfl
  | succ n ih =>
    simp [projectRows,nativeCopies,project_source prev start,
      ih (start+1) start (by omega),List.replicate_succ]

/-- One copy for index 1; index n≥2 means n−1 completed blocks. -/
def emitted : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => n+1

def nativeNext (n : Nat) : List NativeRow :=
  baseNative ++ nativeCopies 6 (emitted n)
def matrixNext (n : Nat) : List (List Nat) :=
  [[0],[1,1],[2,1],[3,3],[4,3]] ++ List.replicate (emitted n) [4,3]

theorem nonroot_all_indices (n : Nat) :
    projectRows [0] (nativeNext n) = some (matrixNext n) := by
  have eval1 : projectContext [0] ⟨[0,1],1,[]⟩ = some ([0],[0,1]) := rfl
  have eval2 : projectContext [0,1] ⟨[0,1,2],1,[]⟩ = some ([1,1],[0,1,2]) := rfl
  have eval3 : projectContext [0,1,2] ⟨[0,1,2,3],2,[]⟩ = some ([2,1],[0,1,2,3]) := rfl
  have eval4 : projectContext [0,1,2,3] ⟨[2,3,4],1,[]⟩ = some ([3,3],[0,1,2,3,4]) := rfl
  have eval5 : projectContext [0,1,2,3,4] ⟨[2,3,4,5],2,[]⟩ = some ([4,3],[0,1,2,3,4,5]) := rfl
  simp [nativeNext,matrixNext,baseNative,native030,projectRows,eval1,eval2,eval3,eval4,eval5,
    project_copies (emitted n) 6 5 (by decide)]

end NonRoot030

#print axioms NonRoot030.copy_source
#print axioms NonRoot030.copy_working
#print axioms NonRoot030.inert_copied_row
#print axioms NonRoot030.nonroot_all_indices

