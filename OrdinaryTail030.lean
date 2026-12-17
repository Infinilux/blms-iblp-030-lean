import Bridge030
namespace OrdinaryTail030
open Bridge030

def two (a : Nat) : NativeRow := ⟨[a,a+1],1,[]⟩
def three (a : Nat) : NativeRow := ⟨[a,a+1,a+2],1,[]⟩

/-- Native bare block address equation for the ordinary controller
[a,a+1,a+2]/1. The middle image is selected using the original row and stride. -/
def shift (a x : Nat) : Nat :=
  if x < a then x else if a+1 ≤ x then x+1 else a+1

theorem shift_exact (a x : Nat) : shift a x = if x < a then x else x+1 := by
  unfold shift
  split <;> rename_i h
  · rfl
  · split <;> omega

theorem shift_strict (a x y : Nat) (h : x<y) : shift a x < shift a y := by
  simp only [shift_exact]
  split <;> split <;> omega

def rawCopy (a : Nat) (r : NativeRow) : NativeRow :=
  ⟨r.points.map (shift a),r.stepLength,r.stars.map (shift a)⟩

/-- Before the native ordset, both fixed raw rows have no repeated
points and are increasing; ordinary sort/de-duplication cannot change
these rows. The mark loops are empty. -/
theorem raw_copy_exact (a : Nat) :
    rawCopy a (two a) = two (a+1) ∧ rawCopy a (three a) = three (a+1) := by
  simp [rawCopy,two,three,shift_exact,Nat.add_assoc]

theorem two_shape (a : Nat) :
    (two a).points.Pairwise (· < ·) ∧ (two a).stars = [] := by
  simp [two]

theorem three_shape (a : Nat) :
    (three a).points.Pairwise (· < ·) ∧ (three a).stars = [] := by
  simp [three,show a+1<a+2 by omega]

theorem source_key_two (a : Nat) : (two a).key = [a+1,a] := rfl
theorem source_key_three (a : Nat) : (three a).key = [a+2,a+1,a] := rfl

/-- Exact first central completion lookup for a two-point stride-one
row: p is its first point; e is its second point, its own address;
the penultimate point of row e is already p, so f<=p immediately. -/
theorem central_zero (a : Nat) :
    (two a).points[(two a).points.length - (two a).stepLength - 1]? =
      some a ∧
    (two a).points[(two a).points.length - (two a).stepLength]? =
      some (a+1) ∧
    (two a).points[(two a).points.length - 2]? = some a := by
  exact ⟨rfl,rfl,rfl⟩

def bare (a : Nat) (first : Bool) : List NativeRow :=
  if first then [rawCopy a (two a)]
  else [rawCopy a (two a),rawCopy a (three a)]

/-- A full repeated raw block keeps its final controller to make the
next copy. In the final nativeStep this controller is popped. -/
def rawLoop (a : Nat) : Nat → List NativeRow
  | 0 => [three a]
  | k+1 => rawCopy a (two a) :: rawLoop (a+1) k

def line (a : Nat) : Nat → List NativeRow
  | 0 => []
  | k+1 => two a :: line (a+1) k

theorem bare_first_exact (a : Nat) : bare a true = [two (a+1)] := by
  simp [bare,(raw_copy_exact a).1]

theorem bare_full_exact (a : Nat) :
    bare a false = [two (a+1),three (a+1)] := by
  simp [bare,(raw_copy_exact a).1,(raw_copy_exact a).2]

theorem cut_loop_exact (a k : Nat) : (rawLoop a k).dropLast = line (a+1) k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have nonempty : rawLoop (a+1) k ≠ [] := by cases k <;> simp [rawLoop]
    change ([rawCopy a (two a)] ++ rawLoop (a+1) k).dropLast = _
    rw [List.dropLast_append_of_ne_nil nonempty,ih,(raw_copy_exact a).1]
    rfl

/-- The raw loop's terminal row is exactly the next actual controller,
so the arithmetic copy identities can be used in the next native round. -/
theorem loop_controller_exact (a k : Nat) :
    rawLoop a k = line (a+1) k ++ [three (a+k)] := by
  induction k generalizing a with
  | zero => simp [rawLoop,line]
  | succ k ih =>
    have ha : a+1+k = a+(k+1) := by omega
    simp [rawLoop,line,ih,(raw_copy_exact a).1,ha]

def stepTail (a : Nat) (n : Nat) : List NativeRow :=
  match n with
  | 0 => []
  | 1 => bare a true
  | n+2 => (rawLoop a (n+1)).dropLast

/-- Because every emitted native row is a two-point row, the original
mark loop is empty and the exact central trace stops after its first
lookup. The retained rows therefore have their original stride and keys. -/
theorem step_all_indices (a n : Nat) :
    let s := match n with | 0 => 0 | 1 => 1 | k+2 => k+1
    stepTail a n = line (a+1) s := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => simpa [stepTail,line] using bare_first_exact a
    | succ k => exact cut_loop_exact a (k+1)

/-- An actual live-stack append, not a table with independently assigned
depths. The previous physical index a is its last entry, and the raw new
row has that sole genuine selected ancestor. -/
theorem singleton_project (p : List Nat) (a : Nat) (h : a ∉ p) :
    projectContext (p ++ [a]) (two a) =
      some ([p.length], p ++ [a,a+1]) := by
  unfold projectContext
  simp only [source_key_two, List.idxOf_append, if_neg h,List.idxOf_cons_self,Nat.add_zero,Nat.zero_add,
    List.length_append,List.length_cons,List.length_nil, Nat.not_le.mpr (Nat.lt_succ_self _),
    List.map_nil,List.all_nil,true_and, if_true, if_false]
  have takeFull : (p ++ [a]).take (p.length+1) = p ++ [a] := by
    apply List.take_of_length_le
    simp
  rw [takeFull,List.append_assoc]
  rfl

def cols (start : Nat) : Nat → List (List Nat)
  | 0 => []
  | k+1 => [start] :: cols (start+1) k

/-- Every actual emitted row satisfies live-path ancestry and has
the right singleton comparison column. Carries the physical stack
through an arbitrary number of raw blocks. -/
theorem repeated_live_project (p : List Nat) (a k : Nat) (h : ∀ t ∈ p, t < a) :
    projectRows (p ++ [a]) (line a k) = some (cols p.length k) := by
  induction k generalizing p a with
  | zero => rfl
  | succ k ih =>
    have na : a ∉ p := fun g => (Nat.lt_irrefl a) (h a g)
    have nx : ∀ t ∈ p ++ [a], t < a+1 := by
      intro t ht
      simp only [List.mem_append,List.mem_singleton] at ht
      rcases ht with ht | rfl
      · exact Nat.lt_trans (h _ ht) (Nat.lt_succ_self _)
      · exact Nat.lt_succ_self _
    have eq : p ++ [a,a+1] = (p++[a]) ++ [a+1] := by simp
    rw [line,projectRows,singleton_project p a na]
    change ((projectRows (p ++ [a,a+1]) (line (a+1) k)).bind (fun tail => some ([p.length] :: tail))) = _
    rw [eq,ih _ _ nx]
    simp [cols]

/-- The matrix source row is itself a two-point pairing, so its sole
edge has e=i. The immutable width is one and each selected live
parent is the image of the original lower endpoint. -/
def matrixWidth (i e depthSource depthImage : Nat) : Nat :=
  if e=i then 1 else depthImage-depthSource

theorem last_edge_width (i hs ht : Nat) : matrixWidth i i hs ht = 1 := by
  simp [matrixWidth]

theorem ordinary_family_commutes (p : List Nat) (a n : Nat)
    (h : ∀ t ∈ p, t < a+1) :
    let s := match n with | 0 => 0 | 1 => 1 | k+2 => k+1
    projectRows (p ++ [a+1]) (stepTail a n) = some (cols p.length s) := by
  simp [step_all_indices,repeated_live_project _ _ _ h]

/-- Concrete non-root input is the native and matrix state reached in the
two pinned executable replays by 030[0][0][0][2]. -/
def realPrefix : List NativeRow :=
  [⟨[0,1],1,[]⟩,⟨[0,1,2],1,[]⟩,two 2]
def realInput : List NativeRow := realPrefix ++ [three 2]
theorem real_input_project : projectRows [0] realInput = some [[0],[1,1],[2],[3,3]] :=
  by decide

theorem real_branch_all_indices (n : Nat) :
    let s := match n with | 0 => 0 | 1 => 1 | k+2 => k+1
    projectRows [0] (realPrefix ++ stepTail 2 n) =
      some ([[0],[1,1],[2]] ++ cols 3 s) := by
  have eq₁ : projectContext [0] ⟨[0,1],1,[]⟩ = some ([0],[0,1]) := rfl
  have eq₂ : projectContext [0,1] ⟨[0,1,2],1,[]⟩ = some ([1,1],[0,1,2]) := rfl
  have eq₃ : projectContext [0,1,2] (two 2) = some ([2],[0,1,2,3]) := rfl
  have eq₄ := ordinary_family_commutes [0,1,2] 2 n (by decide)
  simp [realPrefix,projectRows,eq₁,eq₂,eq₃]
  change projectRows [0,1,2,3] (stepTail 2 n) = some (cols 3 _) at eq₄
  rw [eq₄]
  rfl

/-- The new first differing matrix column is a literal strict prefix
of the old controller column. No selected-ancestor comparison is lost
within the proof that this branch strictly descends. -/
theorem ordinary_output_below_controller (h n : Nat) :
    (cols h n) < [[h,h]] := by
  cases n with
  | zero => exact List.Lex.nil
  | succ n =>
    change List.Lex (· < ·) ([h] :: cols (h+1) n) [[h,h]]
    apply List.Lex.rel
    change List.Lex (· < ·) [h] [h,h]
    exact List.Lex.cons List.Lex.nil

/-- Concrete specialization of BLMS expand for the above branch.
C.u=[a,a+1,a+2], C.v=[a+1,a+2]; the only previous-block lookup is
the image of a+1, which is exactly the freshly appended physical row.
Each source has a single final edge, so its loop count is fixed at one. -/
def blmsOneEdge (p : List Nat) (parent fresh : Nat) :
    Option (List Nat × List Nat) :=
  if p.getLast? = some parent then
    some ([p.length-1],p ++ [fresh])
  else none

def blmsRawLoop (p : List Nat) (parent : Nat) : Nat → Option (List (List Nat))
  | 0 => some []
  | k+1 => do
    let (column,live) ← blmsOneEdge p parent (parent+1)
    let tail ← blmsRawLoop live (parent+1) k
    pure (column::tail)

theorem blms_ordinary_loop (p : List Nat) (parent k : Nat) :
    blmsRawLoop (p ++ [parent]) parent k = some (cols p.length k) := by
  induction k generalizing p parent with
  | zero => rfl
  | succ k ih =>
    unfold blmsRawLoop blmsOneEdge
    have eq : p ++ [parent] ++ [parent+1] = (p ++ [parent]) ++ [parent+1] := rfl
    simp only [List.getLast?_concat,Option.some.injEq,if_true,List.length_append,
      List.length_cons,List.length_nil,Nat.zero_add,Nat.add_sub_cancel]
    change ((blmsRawLoop ((p ++ [parent]) ++ [parent+1]) (parent+1) k).bind
      (fun tail => some ([p.length]::tail))) = _
    rw [ih]
    simp [cols]

theorem ordinary_branch_source_matrix (p : List Nat) (a n : Nat)
    (h : ∀ t ∈ p, t < a+1) :
    let s := match n with | 0 => 0 | 1 => 1 | k+2 => k+1
    projectRows (p ++ [a+1]) (stepTail a n) =
      blmsRawLoop (p ++ [a+1]) (a+1) s := by
  simp [ordinary_family_commutes _ _ _ h,blms_ordinary_loop]

end OrdinaryTail030

#print axioms OrdinaryTail030.raw_copy_exact
#print axioms OrdinaryTail030.central_zero
#print axioms OrdinaryTail030.cut_loop_exact
#print axioms OrdinaryTail030.repeated_live_project
#print axioms OrdinaryTail030.real_branch_all_indices
#print axioms OrdinaryTail030.loop_controller_exact
#print axioms OrdinaryTail030.ordinary_output_below_controller
#print axioms OrdinaryTail030.ordinary_branch_source_matrix

