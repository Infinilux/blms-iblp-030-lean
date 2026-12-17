import MatrixCodec030

namespace TreeCodec030
open IBLP IBLP.WF030 MatrixCodec030 PullStackBridge RawStackBridge RawColumnBridge

abbrev MatrixColumns := List (List Nat)

theorem selected_nonempty (r : Line) : selected r ≠ [] := by
  simp [selected]

theorem selected_old {r : Line} {n a : Nat} (sh : Shape r n) (h : a∈selected r) :
    a<n := by
  simp only [selected,List.mem_cons] at h
  rcases h with rfl|h
  · exact sh.beforeEnd (by have := sh.longer;omega)
  · obtain ⟨j,lt,e⟩ := List.getElem_of_mem h
    rw [List.getElem_dropLast] at e
    have less : j+1<r.count := by
      have h := sh.rightLen
      rw [List.length_dropLast,h] at lt
      omega
    have ep : r.dst j=a := by
      have e' : r.rights[j]?=some a := List.getElem?_eq_some_iff.mpr ⟨_,e⟩
      rw [sh.rightEq,List.getElem?_map,List.getElem?_eq_getElem (by simpa using (show j<r.count by omega)),List.getElem_range] at e'
      exact Option.some.inj e'
    rw [←ep]
    exact sh.dstOld less

theorem selected_sorted {r : Line} {n : Nat} (sh : Shape r n) :
    (selected r).Pairwise (·<·) := by
  simp only [selected,List.pairwise_cons]
  refine ⟨?_,List.Pairwise.sublist (List.dropLast_sublist _) sh.inc.drop⟩
  intro a h
  obtain ⟨j,lt,e⟩ := List.getElem_of_mem ((List.dropLast_prefix _).subset h)
  have l : r.period+j<r.pts.length := by
    rw [sh.rightLen] at lt
    have := sh.sum
    omega
  unfold Line.rights at lt e
  rw [List.getElem_drop] at e
  rw [←e,←r.idx l]
  exact sh.strictly (by have := sh.pos; omega) l

theorem selected_live {X : Diagram} (s : Sound X) {j : Nat} (h : j<X.length) :
    ∀ a ∈ selected (line X (j+1)), RawStackBridge.Anc (parent X) a j := by
  intro a mem
  have sh := s.rows (j+1) (by omega) h
  exact ancestor_comp (old_raw_on_father s h (selected_in_native sh mem)
    (selected_old sh mem)) (SoundPrefixFather s h)

/-- The column tree decoder is written nearest-first. Its numeric guard
is equivalent to scanning farther tokens in reverse as the JS does,
because each token's physical address is read on the same live path. -/
def checkOrder : Nat → List Nat → Bool
  | _, [] => true
  | h, a::xs => decide (0<a ∧ a-1<h) && checkOrder (a-1) xs

def checkColumn (stack : List Nat) : List Nat → Bool
  | [] => false
  | h::far => decide (h<stack.length) && checkOrder h far

def readTree : Nat → List Nat → MatrixColumns → Option (MatrixColumns × List Nat)
  | _, stack, [] => some ([],stack)
  | i, stack, c::cs =>
    if checkColumn stack c then do
      let w ← pickFromColumn stack c
      let next ← readTree (i+1) (stack.take (c.head?.getD 0+1) ++ [i]) cs
      return (w::next.1,next.2)
    else none

def matrix (X : Diagram) : MatrixColumns := X.map (projectColumn X)

theorem stepCode {X : Diagram} {j : Nat} (h : j<X.length) :
    (matrix X)[j]?.getD []=projectColumn X (line X (j+1)) := by
  simp [matrix,List.getElem?_eq_getElem h,line_at_succ h]

theorem true_step_physical {X : Diagram} (p : Path D X) {j : Nat} (h : j<X.length) :
    pickFromColumn (live (parent X) j) (projectColumn X (line X (j+1))) =
       some (selected (line X (j+1))) :=
  encode_then_tree (selected_nonempty _) (selected_live (sound030.ofPath p) h)

theorem checkOrder_true {P : Nat → Nat} {a : Nat} {xs : List Nat}
    (s : (a::xs).Pairwise (·>·)) (top : Nat)
    (walk : ∀ x∈a::xs, RawStackBridge.Anc P x top) :
    checkOrder (H P a) (xs.map (fun x => H P x+1))=true := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    have ab : b<a := (List.pairwise_cons.mp s).1 b (by simp)
    have depth := same_depth_at_most (walk b (by simp)) (walk a (by simp)) ab
    simp [checkOrder,depth,ih (List.pairwise_cons.mp s).2
      (fun x h => walk x (List.mem_cons_of_mem _ h))]

theorem true_step_guard {X : Diagram} (p : Path D X) {j : Nat} (h : j<X.length) :
    checkColumn (live (parent X) j) (projectColumn X (line X (j+1)))=true := by
  let r := line X (j+1)
  let P := parent X
  have sh : Shape r (j+1) := (sound030.ofPath p).rows (j+1) (by omega) h
  cases e : (selected r).reverse with
  | nil => simpa [selected] using congrArg List.reverse e
  | cons a as =>
    have w : ∀ x∈a::as, RawStackBridge.Anc P x j := by
      intro x m
      exact selected_live (sound030.ofPath p) h x (by rw [←e,List.mem_reverse] at m;exact m)
    have high := List.getElem?_eq_some_iff.mp (ancestor_live_at (w a (by simp)))
    have sorted : (a::as).Pairwise (·>·) := by
      rw [←e,List.pairwise_reverse];exact selected_sorted sh
    change checkColumn (live P j) (encodeColumn P (selected r))=true
    simp [encodeColumn,e,checkColumn,high.1,checkOrder_true sorted j w]

theorem true_step_header {X : Diagram} (p : Path D X) {j : Nat} (h : j<X.length) :
    (projectColumn X (line X (j+1))).head?.getD 0 =
      H (parent X) (line X (j+1)).father := by
  let r := line X (j+1)
  have sh : Shape r (j+1) := (sound030.ofPath p).rows (j+1) (by omega) h
  have e := selected_parent sh (sizeOK030 p (j+1) (by omega) h)
  change (encodeColumn (parent X) (selected r)).head?.getD 0 = _
  cases rev : (selected r).reverse with
  | nil => simpa [selected] using congrArg List.reverse rev
  | cons a as =>
    have f : a=r.father := by
      have := congrArg List.head? rev
      simpa [List.head?_reverse,e] using this.symm
    simp [encodeColumn,rev,f,r]

theorem readTree_suffix {X : Diagram} (p : Path D X) (j : Nat) (le : j≤X.length) :
    readTree (j+1) (live (parent X) j) ((matrix X).drop j) =
      some ((physical X).drop j,live (parent X) X.length) := by
  by_cases e : j=X.length
  · subst j
    simp [matrix,physical,readTree,List.drop_eq_nil_of_le]
  · have lt : j<X.length := by omega
    have cut (f : Line → List Nat) :
        (X.map f).drop j=f (line X (j+1))::(X.map f).drop (j+1) := by
      rw [List.drop_eq_getElem_cons (by simpa using lt : j<(X.map f).length),List.getElem_map,line_at_succ lt]
    change readTree (j+1) (live (parent X) j) ((X.map _).drop j) = some ((X.map _).drop j,_)
    rw [cut (projectColumn X),cut selected,readTree,if_pos (true_step_guard p lt),
      true_step_physical p lt,true_step_header p lt]
    have sh := (sound030.ofPath p).rows (j+1) (by omega) lt
    have ap := js_append_exact (parent:=parent X) sh.left (SoundPrefixFather (sound030.ofPath p) lt)
    dsimp only [parent] at ap
    change (live (parent X) j).take (H (parent X) (line X (j+1)).father+1) ++ [j+1] = _ at ap
    rw [ap]
    have ih := readTree_suffix p (j+1) (by omega)
    unfold matrix physical at ih
    rw [ih]
    rfl
termination_by X.length-j

theorem matrix_tree_pairs {X : Diagram} (p : Path D X) :
    readTree 1 [0] (matrix X)=some (physical X,live (parent X) X.length) := by
  simpa only [root_is_zero_address,List.drop_zero] using readTree_suffix p 0 (Nat.zero_le _)

#print axioms TreeCodec030.matrix_tree_pairs
end TreeCodec030
