import InverseCodec030

namespace GreedyProbe030
open IBLP IBLP.WF030 TreeCodec030 OrderCodec030

theorem path_no_reverse {X T : Diagram} (s : Sound X) (p : Path X T) :
    ¬keys X<keys T := by
  intro contrary
  rcases pathCases p with rfl|d
  · exact List.lt_irrefl _ contrary
  · exact List.lt_irrefl _ (List.lt_trans contrary (s.down d).2)

theorem prefix_no_reverse {X T : Diagram} (p : X <+: T) :
    ¬keys T<keys X := by
  intro contrary
  by_cases e : X=T
  · exact List.lt_irrefl _ (e ▸ contrary)
  · exact List.lt_irrefl _ (List.lt_trans (strictPrefix p e) contrary)

theorem threshold_keeps_target {X T : Diagram} (s : Sound X) (p : Path X T) (ne : X≠T)
    (n : Nat) (sufficient : ¬keys (op X n)<keys T)
    (minimal : ∀ i, i<n → keys (op X i)<keys T) :
    Path (op X n) T := by
  rcases unroll p with h|⟨_,i,desc⟩
  · exact (ne h).elim
  have nle : n≤i := by
    apply Classical.byContradiction; intro h
    exact path_no_reverse (s.next i) desc (minimal i (by omega))
  rcases barrier desc (s.nested nle) with pre|below
  · by_cases e : op X n=T
    · rw [e];exact Path.here _
    · exact (sufficient (strictPrefix pre e)).elim
  · exact below

theorem threshold_at_length_bound {X T : Diagram} (s : Sound X) (p : Path X T) (ne : X≠T) :
    ¬keys (op X (T.length+2))<keys T := by
  intro contrary
  rcases unroll p with eq|⟨_,i,desc⟩
  · exact (ne eq).elim
  by_cases piv : (active X).pivot=0
  · have eq : op X (T.length+2)=op X i := by simp [op,piv]
    rw [eq] at contrary
    exact path_no_reverse (s.next i) desc contrary
  have ready := s.ready (by omega : 0<(active X).pivot)
  have shape := s.rows.top (Nat.lt_trans ready.1 ready.2.1)
  by_cases le : i≤T.length+2
  · have pre := s.nested le
    rcases pathCases desc with eq|ed
    · exact prefix_no_reverse pre (by simpa [eq] using contrary)
    · exact path_no_reverse (s.next i) desc
        (by by_cases eq : op X i=op X (T.length+2)
            · simpa [eq] using contrary
            · exact List.lt_trans (strictPrefix pre eq) contrary)
  · have pre := s.nested (by omega : T.length+2≤i)
    rcases barrier desc pre with back|back
    · have long : T.length≤(op X (T.length+2)).length := by
        rw [ready.opExpand]
        have := ready.sizeExpand shape (T.length+1)
        omega
      have e := back.eq_of_length (Nat.le_antisymm back.length_le long)
      exact List.lt_irrefl _ (e ▸ contrary)
    · exact path_no_reverse (s.next _) back contrary

theorem take_target_lt {α : Type} [LT α] (X T : List α) :
    X.take T.length<T ↔ X<T := by
  induction T generalizing X with
  | nil => cases X <;> simp
  | cons t ts ih =>
    cases X with
    | nil => simp
    | cons x xs =>
      simp only [List.length_cons,List.take_succ_cons,List.cons_lt_cons_iff,ih]

/-- The comparator test applied to a clipped probe gives exactly the
same threshold as comparing the entire real basic-sequence term. -/
theorem clipped_probe_correct {X T : Diagram} (p : Path D X) (q : Path D T) (n : Nat) :
    ((matrix (op X n)).take (matrix T).length < matrix T) ↔ keys (op X n)<keys T :=
  (take_target_lt ..).trans (matrix_lt_iff (p.next n ((sound030.ofPath p).always n)) q)

theorem least_clipped_probe_preserves {X T : Diagram}
    (p : Path D X) (d : Path X T) (ne : X≠T)
    (n : Nat) (sufficient : ¬(matrix (op X n)).take (matrix T).length < matrix T)
    (minimal : ∀ i, i<n → (matrix (op X i)).take (matrix T).length < matrix T) :
    Path (op X n) T := by
  have s := sound030.ofPath p
  exact threshold_keeps_target s d ne n
    (fun e => sufficient ((clipped_probe_correct p (p.trans d) n).mpr e))
    (fun i h => (clipped_probe_correct p (p.trans d) i).mp (minimal i h))

#print axioms GreedyProbe030.threshold_keeps_target
#print axioms GreedyProbe030.threshold_at_length_bound
#print axioms GreedyProbe030.least_clipped_probe_preserves

end GreedyProbe030

namespace GreedyInverse030
open IBLP IBLP.WF030 TreeCodec030 OrderCodec030 GreedyProbe030
abbrev Mat := List (List Nat)

def choose (X : Diagram) (M : Mat) : Option Nat :=
  (List.range (M.length+3)).find? (fun i => decide
    (¬(matrix (op X i)).take M.length<M))

theorem choose_nonempty {X T : Diagram} (p : Path D X) (d : Path X T) (ne : X≠T) :
    choose X (matrix T)≠none := by
  intro h
  have b : (matrix T).length = T.length := List.length_map _
  have atBound := List.find?_eq_none.mp h (T.length+2)
    (List.mem_range.mpr (by rw [b]; omega))
  have ample := threshold_at_length_bound (sound030.ofPath p) d ne
  have t := clipped_probe_correct p (p.trans d) (T.length+2)
  exact atBound (decide_eq_true (fun e => ample (t.mp e)))

theorem choose_preserves {X T : Diagram} (p : Path D X) (d : Path X T) (ne : X≠T)
    {i : Nat} (h : choose X (matrix T)=some i) :
    Path (op X i) T := by
  obtain ⟨suff,j,range,e,m⟩ := List.find?_eq_some_iff_getElem.mp h
  have z : j=i := by simpa using e
  subst j
  refine least_clipped_probe_preserves p d ne i (of_decide_eq_true suff) ?_
  intro n l
  have u := m n l
  simpa [List.getElem_range] using u

def Candidate (M : Mat) :=
  { x : Domain D // ∃ T, Path x.val T ∧ matrix T=M }

def growsCloser {M : Mat} (y x : Candidate M) : Prop :=
  Earlier D y.val x.val

local instance (M : Mat) : WellFoundedRelation (Candidate M) :=
  ⟨growsCloser,InvImage.wf Subtype.val wf030⟩

theorem choose_candidate_some {M : Mat} {x : Candidate M} (ne : matrix x.val.val≠M) :
    choose x.val.val M≠none := by
  obtain ⟨T,d,e⟩ := x.property
  have k := choose_nonempty x.val.property d (fun eq => ne (eq ▸ e))
  exact fun h => k ((congrArg (choose x.val.val) e).trans h)

theorem choose_candidate_next {M : Mat} {x : Candidate M} {n : Nat}
    (ne : matrix x.val.val≠M) (h : choose x.val.val M=some n) :
    ∃ T, Path (op x.val.val n) T ∧ matrix T=M := by
  obtain ⟨T,d,e⟩ := x.property
  have h' : choose x.val.val (matrix T)=some n := (congrArg (choose x.val.val) e).trans h
  have neq : x.val.val≠T := fun eq => ne (eq ▸ e)
  exact ⟨T,choose_preserves x.val.property d neq h',e⟩

theorem choose_candidate_shrinks {M : Mat} {x : Candidate M} {n : Nat}
    (ne : matrix x.val.val≠M) :
    Descent (op x.val.val n) x.val.val := by
  refine .single ⟨?_,n,rfl⟩
  intro e
  obtain ⟨T,d,k⟩ := x.property
  rcases pathCases d with a|a
  · exact ne (a ▸ k)
  · have contra := (sound030.ofPath x.val.property).down a
    have h := contra.2
    rw [e] at h
    cases T <;> simp [keys] at h

/-- Mathematical greedy translator. Earlier is a well-founded strict
descent on actual original diagrams. At each iteration we select the
least successful probe, using a bounded linear scan in this executable
reference implementation. The deployed NER binary search and finite
resource budgets are not invoked by Lean. -/
def recover (M : Mat) (x : Candidate M) : {X // Path D X ∧ matrix X=M} :=
  if h : matrix x.val.val=M then
    ⟨x.val.val,x.val.property,h⟩
  else
    match e : choose x.val.val M with
    | none => False.elim (choose_candidate_some h e)
    | some n =>
      recover M ⟨⟨op x.val.val n,x.val.property.next n ((sound030.ofPath x.val.property).always n)⟩,
        choose_candidate_next h e⟩
termination_by x
decreasing_by exact choose_candidate_shrinks h

def fromMatrix (M : Mat) (h : ∃ X, Path D X ∧ matrix X=M) : Diagram :=
  (recover M ⟨⟨D,Path.here _⟩,h⟩).val

theorem fromMatrix_spec (M : Mat) (h : ∃ X, Path D X ∧ matrix X=M) :
    Path D (fromMatrix M h) ∧ matrix (fromMatrix M h)=M :=
  (recover M _).property

theorem fromMatrix_is_inverse {X : Diagram} (p : Path D X) :
    fromMatrix (matrix X) ⟨X,p,rfl⟩=X := by
  have q := fromMatrix_spec (matrix X) ⟨X,p,rfl⟩
  exact matrix_injective030 q.1 p q.2

#print axioms GreedyInverse030.fromMatrix
#print axioms GreedyInverse030.fromMatrix_is_inverse

end GreedyInverse030
