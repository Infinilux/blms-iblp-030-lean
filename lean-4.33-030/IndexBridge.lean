import RawColumnBridge
import ControllerSites

namespace IndexBridge
open IBLP IBLP.WF030 RawStackBridge RawColumnBridge PullStackBridge

/-- Shallow rows have no marks. Every other row has at least two source
points, and has middle or short geometry in the uncapped original rule. -/
def Layout (r : Line) : Prop :=
  (r.period=1 ∧ r.marks=[]) ∨ (2≤r.count ∧ r.count≤r.period ∧ r.period≤r.count+1)

def Layouts (X : Diagram) : Prop := ∀ r∈X, Layout r

theorem transfer_layout {X : Diagram} {C r : Line} (h : Layout r) :
    Layout (transfer X C r) := by
  rcases h with ⟨p,m⟩|h
  · exact Or.inl ⟨p,by simp [transfer,m]⟩
  · exact Or.inr (by simpa [transfer,Line.count] using h)

theorem raise_layout {r : Line} (N a : Nat) (h : Layout r) :
    Layout (raiseAfter N a r) := by
  rcases h with ⟨p,m⟩|h
  · exact Or.inl ⟨p,by simp [raiseAfter,m]⟩
  · exact Or.inr (by simpa [raiseAfter,Line.count] using h)

theorem copy_layout {X : Diagram} (h : Layouts X) :
    Layouts (copy X) := by
  intro r e
  unfold copy at e
  rcases List.mem_append.mp e with e|e
  · exact h _ ((List.dropLast_prefix _).subset e)
  · obtain ⟨z,j,rfl⟩ := List.mem_map.mp e
    exact transfer_layout (h _ (List.mem_of_mem_drop j))

theorem copies_layout {X : Diagram} (h : Layouts X) (n : Nat) :
    Layouts (copies X n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact copy_layout ih

theorem ordered_len (l : List Nat) : (ordered l).length=l.length := by
  simp [ordered]

theorem complete_layout (X : Diagram) (w : Book) {r : Line} (h : Layout r) :
    Layout (markCompletion X w r) := by
  rcases h with ⟨p,m⟩|h
  · rw [show markCompletion X w r=r by simp [markCompletion,m]]
    exact Or.inl ⟨p,m⟩
  by_cases no : r.marks.isEmpty
  · rw [markCompletion,if_pos no]
    exact Or.inr h
  let l := (r.marks.flatMap (record X w r)).length
  let s := (r.marks.flatMap (fun b => List.range' (b+1) (record X w r b).length)).length
  have both : s=l := by
    unfold s l
    simp only [List.length_flatMap,List.length_range']
  have per : (markCompletion X w r).period=r.period+l := by simp [markCompletion,no,l]
  have pt : (markCompletion X w r).pts.length=r.pts.length+l+l := by
    rw [markCompletion,if_neg no]
    change (ordered (r.pts ++ _ ++ _)).length = _
    rw [ordered_len, List.length_append,List.length_append]
    change r.pts.length+l+s = _
    rw [both]
  rcases h with ⟨a,b,c⟩
  unfold Line.count at a b c
  apply Or.inr
  unfold Line.count
  rw [per,pt]
  omega

theorem member_layout {r : Line} {N : Nat} {G : List Nat} {j : Nat}
    (h : 2≤r.count ∧ r.count≤r.period ∧ r.period≤r.count+1) (b : j≤G.length)
    (_ne : G≠[]) :
    Layout (member N r G j) := by
  rcases h with ⟨cl,cp,pc⟩
  have pp : r.period≤r.pts.length := by
    unfold Line.count at cl; omega
  have lp : r.pts.length=r.period+r.count := by unfold Line.count;omega
  have tl : (G.take (j+1)).length = if j=G.length then j else j+1 := by
    rw [List.length_take]
    split <;> omega
  have base : (r.pts.take r.count).length = r.count := by
    rw [List.length_take]; omega
  have rd : (r.pts.drop r.period).length=r.count := by
    rw [List.length_drop,Line.count]
  apply Or.inr
  unfold member
  dsimp only
  simp only [Line.count,ordered_len,List.length_append,List.length_range',tl]
  by_cases last : j=G.length
  · simp [last,lp]
    omega
  · by_cases short : r.pts.length<2*r.period
    · simp [last,short,rd]
      omega
    · have short' : ¬ r.period+r.count<2*r.period := by omega
      simp [last,short',lp]
      omega

theorem family_layout (X : Diagram) {r : Line} (h : Layout r) :
    Layouts (family (X.length+1) r (gap X r)) := by
  by_cases e : IBLP.gap X r=[]
  · intro a ha
    simpa [family,e] using (show a=r → Layout a from fun eq => eq ▸ h) (by simpa [family,e] using ha)
  have hp : r.period ≠ 1 := by
    intro z
    apply e
    simp [IBLP.gap,z]
  have h' := h.resolve_left (fun hp' => hp hp'.1)
  intro a ha
  unfold family at ha
  simp only [List.isEmpty_iff, e, if_false, List.mem_map,List.mem_range] at ha
  obtain ⟨j,jh,rfl⟩ := ha
  exact member_layout h' (by omega) e

theorem scan_layout (fuel : Nat) {X t : Diagram} {w : Book}
    (start : Layouts X) (inRows : Layouts t) : Layouts (scan fuel X w t) := by
  induction fuel generalizing X t w with
  | zero => exact start
  | succ fuel ih =>
    cases t with
    | nil => exact start
    | cons r t =>
      rw [scan]
      apply ih
      · intro z e
        exact (List.mem_append.mp e).elim (start z)
          (family_layout X (complete_layout X w (inRows r (by simp))) z)
      · intro z e
        split at e
        · exact inRows _ (by simp [e])
        · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp e
          exact raise_layout _ _ (inRows r (by simp [hr]))

theorem expand_layout {X : Diagram} (h : Layouts X) (n : Nat) :
    Layouts (IBLP.expand X n) := by
  apply scan_layout
  · exact fun r e => h _ ((List.dropLast_prefix _).subset e)
  · exact fun r e => copies_layout h n _ ((List.dropLast_prefix _).subset (List.mem_of_mem_drop e))

theorem op_layout {X : Diagram} (h : Layouts X) (n : Nat) :
    Layouts (op X n) := by
  unfold op
  split
  · exact fun r e => h _ ((List.dropLast_prefix _).subset e)
  split
  · exact fun r e => expand_layout h 1 _ (List.mem_of_mem_take e)
  exact expand_layout h _

theorem root_layout : Layouts D := by
  unfold Layouts D B four base
  intro r e
  simp at e
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Layout <;> decide

theorem true_layout {X : Diagram} (p : Path D X) : Layouts X := by
  induction p with
  | here => exact root_layout
  | next prev n allowed ih => exact op_layout ih n

theorem father_zero_iff_pivot {X : Diagram} (p : Path D X)
    (non : 0<X.length) : (active X).father=0 ↔ (active X).pivot=0 := by
  let r:=active X
  have sh : Shape r X.length := (sound030.ofPath p).rows.top non
  have q := true_layout p r (ControllerSites.active_member non)
  have sum := sh.sum
  have one := sh.pos
  have low := sh.posCount
  change r.father=0 ↔ r.pivot=0
  constructor
  · intro h
    have := sh.mono (i:=r.count-1) (j:=r.pts.length-2) (by omega) (by omega)
    change r.pivot≤r.father at this
    omega
  · intro h
    rcases q with ⟨u,_⟩|⟨u,v,w⟩
    · simpa [Line.father,Line.pivot,show r.pts.length-2=r.count-1 by omega] using h
    · have := sh.strictly (j:=0) (k:=r.count-1) (by omega) (by omega)
      change r.atN 0<r.pivot at this
      omega

theorem count_one_period_one {X : Diagram} (p : Path D X)
    {r : Line} (hr : r∈X) (count : r.count=1) : r.period=1 := by
  rcases true_layout p r hr with h|h
  · exact h.1
  · omega

theorem selected_last {r : Line} {i : Nat} (h : Shape r i)
    (thin : r.count=1 → r.period=1) :
    (selected r).getLast?=some r.father := by
  have cr := h.posCount
  by_cases one : r.count=1
  · have per := thin one
    have sz := h.sum
    have minEq : r.father=r.minPt := by
      unfold Line.father Line.minPt
      rw [show r.pts.length-2=0 by omega]
    have ds : r.rights.dropLast=[] := List.length_eq_zero_iff.mp
      (by simp [h.rightLen,one])
    simp [selected,ds,minEq]
  · have lg : 1<r.rights.length := by rw [h.rightLen]; omega
    unfold selected
    rw [List.getLast?_cons,List.getLast?_dropLast,if_neg (by omega)]
    simp [h.rightNear (by omega : 2≤r.count)]

theorem project_first {X : Diagram} {r : Line} {i : Nat}
    (h : Shape r i) (thin : r.count=1 → r.period=1) :
    (projectColumn X r).head? = some (H (parent X) r.father) := by
  have e := selected_last h thin
  unfold projectColumn encodeColumn
  cases z : (selected r).reverse with
  | nil =>
    rw [←List.head?_reverse,z] at e
    contradiction
  | cons a t =>
    rw [←List.head?_reverse,z] at e
    simp at e
    simp [e]

theorem height_zero_iff {X : Diagram} (rows : Rows X) {j : Nat} (hi : j≤X.length) :
    H (parent X) j=0 ↔ j=0 := by
  by_cases e : j=0
  · subst j
    simp [H,live,liveFuel]
  have sh := rows j (by omega) hi
  have pos := live_step_depth (show parent X j<j from sh.left)
  omega

/-- The JS finite isLimit branch sees the output's last foremost entry.
This equals the original nonzero-pivot test at every true state. -/
theorem projected_last_zero_iff_pivot {X : Diagram} (p : Path D X) (non : 0<X.length) :
    (projectColumn X (active X)).head?=some 0 ↔ (active X).pivot=0 := by
  have rows := (sound030.ofPath p).rows
  have first := project_first (X:=X) (rows.top non)
    (count_one_period_one p (ControllerSites.active_member non))
  rw [first, Option.some.injEq,(height_zero_iff rows (Nat.le_of_lt (rows.top non).left)),
    father_zero_iff_pivot p non]

end IndexBridge
#print axioms IndexBridge.true_layout
#print axioms IndexBridge.father_zero_iff_pivot
#print axioms IndexBridge.projected_last_zero_iff_pivot
