import Translator030
namespace NativePython030
open IBLP IBLP.WF030 MatrixStep030
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {r : Line} {n i j x y : Nat} {T : List Nat}

/-- Deleting rows downwards. The special first deletion for a middle
input removes only the final point; all other deletions remove the point
at index len-period as well. -/
def pyBack (midstep : Bool) (n : Nat) (cur : Line) : Line :=
  let cols := cur.pts.erase n
  let stars := cur.marks.erase n
  if midstep then
    ⟨cur.period,cols,stars.erase (n-1)⟩
  else
    ⟨cur.period-1,cols.erase cur.center,(stars.erase cur.center).erase (n-1)⟩

def pyLast (n : Nat) (r : Line) (T : List Nat) : Line :=
  let xs := ordered (r.pts ++ T ++ List.range' (n+1) T.length)
  let ink := (r.marks ++ List.range' n T.length).erase (n+T.length)
  ⟨r.period+T.length,xs,ink.filter (fun z => decide (z∉T))⟩

def pyDown (mid : Bool) (n t : Nat) : Nat → Line → Diagram → Diagram
  | 0,cur,acc => cur::acc
  | i+1,cur,acc =>
    let prev := pyBack (mid && decide (i+1=t)) (n+(i+1)) cur
    pyDown mid n t i prev (cur::acc)

def pyFamily (n : Nat) (r : Line) (T : List Nat) : Diagram :=
  if T.isEmpty then [r] else
    pyDown (decide (r.pts.length=2*r.period)) n T.length T.length (pyLast n r T) []

def Window (r : Line) := ∀ b∈r.marks, Interior r b

theorem eqLine {r s : Line} (p : r.period=s.period) (h : r.pts=s.pts)
    (m : r.marks=s.marks) : r=s := by
  cases r;cases s;congr

theorem markOld (h : FamilyData r n T) (w : Window r) (m : x∈r.marks) :
    r.center<x ∧ x<n := by
  have u := (w _ m).data h.sh
  exact ⟨Nat.lt_of_le_of_lt (h.sh.rightKey h.large).2 u.2.2.2.2.2.2.1,u.2.1⟩

theorem markBounds (h : FamilyData r n T) (w : Window r) {j : Nat}
    (m : x∈r.marks ++ List.range' n j) : r.center<x ∧ x<n+j := by
  rcases List.mem_append.mp m with e|e
  · have b := markOld h w e
    omega
  have b : r.center<n := h.sh.beforeEnd (by have := h.sh.sum;have := h.large;omega)
  have := List.mem_range'_1.mp e
  omega

theorem lastExact (h : FamilyData r n T) (w : Window r) (ne : T≠[]) :
    pyLast n r T = native n r T T.length := by
  rw [nativeAt ne (Nat.le_refl _),member,pyLast]
  simp only [decide_true,Bool.not_true,Bool.and_false,Bool.false_eq_true,if_false,Bool.or_true,
    if_true,List.take_of_length_le (show T.length≤T.length+1 by omega)]
  have no : n+T.length ∉ r.marks ++ List.range' n T.length := by
    intro x;have := markBounds h w x;omega
  rw [List.erase_of_not_mem no,List.filter_eq_self.mpr]
  intro z m
  apply decide_eq_true
  intro t
  have := h.gap.bounds _ t
  have := markBounds h w m
  omega

theorem kill {a b : List Nat} (h : (a++[x]++b).Pairwise (·<·)) :
    (a++[x]++b).erase x = a++b := by
  have no : x ∉ a := by
    intro hx
    have := (List.pairwise_append.mp (List.pairwise_append.mp h).1).2.2 x hx x (by simp)
    omega
  rw [List.append_assoc,List.erase_append_right _ no]
  simp

theorem killTail {a : List Nat} (h : (a++[x]).Pairwise (·<·)) :
    (a++[x]).erase x=a := by
  simpa using (kill (a:=a) (b:=[]) (x:=x) (by simpa using h))

theorem removeLast (h : FamilyData r n T) (l : i<T.length) :
    (native n r T (i+1)).pts.erase (n+(i+1)) =
      r.lefts ++ T.take (i+1) ++ betweenPts r T (i+1) ++ r.rights ++ follows n i := by
  have inc := (h.rows (i+1) l).inc
  rw [(h.parts l).2,follows,List.range'_1_concat,← List.append_assoc,
    show n+1+i=n+(i+1) by omega] at inc ⊢
  exact killTail inc

theorem unstarEnd (h : FamilyData r n T) (w : Window r) (l : i<T.length) :
    (native n r T (i+1)).marks.erase (n+(i+1)) =
      r.marks ++ List.range' n i ++ [n+i] := by
  rw [nativeMarks _ _ l,List.erase_of_not_mem]
  · rw [List.range'_1_concat,← List.append_assoc]
  intro m;have := markBounds h w m;omega

theorem unstarPrev (h : FamilyData r n T) (w : Window r) :
    (r.marks ++ List.range' n i ++ [n+i]).erase (n+i)=r.marks ++ List.range' n i := by
  have no : n+i ∉ r.marks ++ List.range' n i := by
    intro e;have := markBounds h w e;omega
  rw [List.erase_append_right _ no]
  simp

theorem midIff (h : FamilyData r n T) (l : i<T.length) :
    (r.pts.length=2*r.period ∧ i+1=T.length) ↔ betweenPts r T (i+1)=[] := by
  have := h.sh.sum
  by_cases e : i+1=T.length
  · simp [betweenPts,e,Line.stub]
    omega
  simp [betweenPts,show i+1<T.length by omega,e]

theorem lowCenter (h : FamilyData r n T) (l : i≤T.length) :
    (native n r T i).center ≤ r.center := by
  rcases Nat.eq_or_lt_of_le l with rfl|l
  · exact Nat.le_of_eq h.topCenter
  rw [h.centerAt (Nat.le_of_lt l),pathSucc l]
  exact Nat.le_of_lt (h.gap.bounds _ (List.getElem_mem l)).2

theorem centerSing (h : FamilyData r n T) (l : i≤T.length)
    (ne : betweenPts r T i≠[]) :
    betweenPts r T i = [(native n r T i).center] := by
  rcases Nat.eq_or_lt_of_le l with rfl|l
  · rw [h.topCenter,betweenPts,dif_neg (by omega),Line.stub]
    split
    · rename_i e
      simp [betweenPts,Line.stub,e] at ne
    rfl
  rw [h.centerAt (Nat.le_of_lt l),pathSucc l,betweenPts,dif_pos l]

theorem noCenter (h : FamilyData r n T) (w : Window r) (l : i<T.length) :
    (native n r T (i+1)).center ∉ r.marks ++ List.range' n i ++ [n+i] := by
  rw [List.append_assoc,←List.range'_1_concat]
  intro m
  have a := markBounds h w m
  have b := lowCenter (i:=i+1) h l
  omega

theorem stepExact (h : FamilyData r n T) (w : Window r) (l : i<T.length) :
    pyBack (decide (r.pts.length=2*r.period) && decide (i+1=T.length))
      (n+(i+1)) (native n r T (i+1)) = native n r T i := by
  have z := h.gap.less h.sh h.large l
  rw [List.append_assoc r.lefts,←List.take_succ_eq_append_getElem l] at z
  have parts := h.parts (i:=i+1) l
  have up := (h.rows (i+1) l).inc
  rw [parts.2] at up
  simp only [pyBack,removeLast h l,unstarEnd h w l,Bool.and_eq_true,decide_eq_true_eq,
    midIff h l,show n+(i+1)-1=n+i by omega]
  split
  · rename_i e
    apply eqLine
    · simp only [parts.1,z.1,e,List.length_nil]
      omega
    · simp only [e,List.append_nil,z.2]
    · exact (unstarPrev h w).trans (nativeMarks _ _ (Nat.le_of_lt l)).symm
  rename_i ne
  have e := centerSing (i:=i+1) h l ne
  apply eqLine
  · simp only [parts.1,z.1,e,List.length_singleton]
    omega
  · rw [e,follows,List.range'_1_concat,← List.append_assoc] at up
    have low := (List.pairwise_append.mp up).1
    rw [List.append_assoc (r.lefts ++ T.take (i+1) ++ _)] at low
    rw [e,List.append_assoc (r.lefts ++ T.take (i+1) ++ _),follows,kill low,z.2,←List.append_assoc]
    rfl
  · rw [List.erase_of_not_mem (noCenter h w l),unstarPrev h w,nativeMarks _ _ (Nat.le_of_lt l)]

theorem downExact (h : FamilyData r n T) (w : Window r) (l : i≤T.length)
    (acc : Diagram) :
    pyDown (decide (r.pts.length=2*r.period)) n T.length i (native n r T i) acc =
      (List.range (i+1)).map (native n r T) ++ acc := by
  induction i generalizing acc with
  | zero => rfl
  | succ i ih =>
    rw [pyDown,stepExact h w l,ih (Nat.le_of_succ_le l),List.range_succ (n:=i+1),
      List.map_append,List.append_assoc]
    rfl

theorem familyExact (h : FamilyData r n T) (w : Window r) :
    pyFamily n r T = family n r T := by
  by_cases e : T=[]
  · subst T;rfl
  rw [pyFamily,if_neg (by simpa using e),lastExact h w e,downExact h w (Nat.le_refl _),
    List.append_nil,familyAll]

theorem rowExact {X : Diagram} (a : Rows X) (c : Complex r (X.length+1)) (w : Window r) :
    pyFamily (X.length+1) r (gap X r) = family (X.length+1) r (gap X r) :=
  familyExact (familyShape c.toShape c.large c.size (inGap a c.toShape)) w

#print axioms familyExact
#print axioms rowExact
end NativePython030
