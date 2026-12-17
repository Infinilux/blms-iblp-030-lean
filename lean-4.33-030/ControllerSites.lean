import PullProof

namespace ControllerSites
open IBLP IBLP.WF030

def Tiny (r : Line) : Prop := r.period=1 → r.pts.length≤3 ∧ r.marks=[]
def TinyRows (X : Diagram) := ∀ r∈X, Tiny r

theorem tiny_transfer {X : Diagram} {C r : Line} (h : Tiny r) :
    Tiny (transfer X C r) := by
  intro per
  have kr := h per
  unfold transfer
  simp [kr.1,kr.2]

theorem tiny_copy {X : Diagram} (h : TinyRows X) : TinyRows (copy X) := by
  intro r hr
  unfold copy at hr
  rcases List.mem_append.mp hr with front|copied
  · exact h _ ((List.dropLast_prefix X).subset front)
  · obtain ⟨s,mem,rfl⟩ := List.mem_map.mp copied
    exact tiny_transfer (h s (List.mem_of_mem_drop mem))

theorem tiny_copies {X : Diagram} (h : TinyRows X) (n : Nat) :
    TinyRows (copies X n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact tiny_copy ih

theorem mark_period_nondecrease (X : Diagram) (B : Book) (r : Line) :
    r.period ≤ (markCompletion X B r).period := by
  unfold markCompletion
  split <;> simp

theorem raised_tiny {r : Line} (a n : Nat) (h : Tiny r) :
    Tiny (raiseAfter a n r) := by
  intro per
  have u := h per
  simp [raiseAfter,u.1,u.2]

theorem pack_tiny {X : Diagram} {B : Book} {r : Line} (h : Tiny r) (pos : 0<r.period) :
    let s := markCompletion X B r
    TinyRows (family (X.length+1) s (IBLP.gap X s)) := by
  by_cases one : r.period=1
  · have marks := (h one).2
    simp only [markCompletion,marks,List.isEmpty_nil,if_true,IBLP.gap,one,true_or,
      family]
    intro v e
    have e2 := List.mem_singleton.mp e
    subst v
    exact h
  · intro s v e
    have lp := mark_period_nondecrease X B r
    change r.period ≤ s.period at lp
    have strong : 1<s.period := by omega
    unfold family at e
    split at e
    · have eq := List.mem_singleton.mp e
      subst v
      unfold Tiny
      intro e
      omega
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp e
      intro eq
      unfold member at eq
      dsimp only at eq
      split at eq <;> omega

def LegalShort (r : Line) := 0<r.period ∧ Tiny r
def LegalRows (X : Diagram) := ∀ r∈X, LegalShort r

theorem legal_transfer {X : Diagram} {C r : Line} (h : LegalShort r) :
    LegalShort (transfer X C r) := ⟨h.1,tiny_transfer h.2⟩

theorem legal_copy {X : Diagram} (h : LegalRows X) : LegalRows (copy X) := by
  intro r hr
  unfold copy at hr
  rcases List.mem_append.mp hr with front|copied
  · exact h _ ((List.dropLast_prefix X).subset front)
  · obtain ⟨s,mem,rfl⟩ := List.mem_map.mp copied
    exact legal_transfer (h s (List.mem_of_mem_drop mem))

theorem legal_copies {X : Diagram} (h : LegalRows X) (n : Nat) :
    LegalRows (copies X n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact legal_copy ih

theorem pack_legal {X : Diagram} {B : Book} {r : Line} (h : LegalShort r) :
    let s := markCompletion X B r
    LegalRows (family (X.length+1) s (IBLP.gap X s)) := by
  dsimp only
  intro v mem
  refine ⟨?_, pack_tiny h.2 h.1 v mem⟩
  let s := markCompletion X B r
  have lt := Nat.lt_of_lt_of_le h.1 (mark_period_nondecrease X B r)
  change 0<s.period at lt
  unfold family at mem
  split at mem
  · have eq := List.mem_singleton.mp mem
    subst v
    exact lt
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    unfold member
    change 0 < ((if _ then s.period else s.period+1)+i)
    split
    · exact Nat.add_pos_left lt _
    · exact Nat.add_pos_left (Nat.succ_pos _) _

theorem legal_scan (fuel : Nat) {X tail : Diagram} {B : Book}
    (past : LegalRows X) (future : LegalRows tail) :
    LegalRows (scan fuel X B tail) := by
  induction fuel generalizing X tail B with
  | zero => exact past
  | succ n ih =>
    cases tail with
    | nil => exact past
    | cons r rest =>
      rw [scan]
      apply ih
      · intro z hz
        have f := pack_legal (X:=X) (B:=B) (future r (by simp))
        exact (List.mem_append.mp hz).elim (past z) (f z)
      · intro z hz
        by_cases e : (IBLP.gap X (markCompletion X B r)).isEmpty
        · simp [e] at hz
          exact future z (by simp [hz])
        · simp [e] at hz
          obtain ⟨u,hu,rfl⟩ := hz
          have norm := future u (by simp [hu])
          exact ⟨norm.1,raised_tiny _ _ norm.2⟩

theorem legal_expand {X : Diagram} (h : LegalRows X) (n : Nat) : LegalRows (expand X n) := by
  apply legal_scan
  · exact fun r mem => h r ((List.dropLast_prefix X).subset mem)
  · exact fun r mem => legal_copies h n r ((List.dropLast_prefix _).subset (List.mem_of_mem_drop mem))

theorem legal_op {X : Diagram} (h : LegalRows X) (n : Nat) : LegalRows (op X n) := by
  unfold op
  split
  · exact fun r m => h r ((List.dropLast_prefix _).subset m)
  · split
    · exact fun r m => legal_expand h 1 r (List.mem_of_mem_take m)
    · exact legal_expand h _

theorem root_legal : LegalRows D := by
  unfold LegalRows LegalShort D B four base Tiny
  intro r h
  simp at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem true_rows_legal {X : Diagram} (p : Path D X) : LegalRows X := by
  induction p with
  | here => exact root_legal
  | next a n ok ih => exact legal_op ih n

theorem frame_from_path {X : Diagram} (p : Path D X) (nz : 0<(active X).pivot) :
    Frame X := by
  have s := sound030.ofPath p
  have a := s.always 2
  rcases a with eq | eq | a
  · omega
  · omega
  · exact ⟨a 0 (by decide),s.rows⟩

theorem active_member {X : Diagram} (ne : 0<X.length) : active X∈X := by
  unfold active
  cases k : X.getLast? with
  | none =>
    have hs := List.getLast?_eq_none_iff.mp k
    simp [hs] at ne
  | some r =>
    simp only [Option.getD_some]
    exact List.mem_of_getLast? k

theorem controlPeriodFits {X : Diagram} (p : Path D X) (nz : 0<(active X).pivot) :
    (active X).count-1≤(active X).period := by
  have a := frame_from_path p nz
  have n : 0<X.length := by have := a.room; omega
  have tiny := (true_rows_legal p _ (active_member n)).2
  rcases a.ctrl.kind with u|u|u
  · have h := (tiny u).1
    unfold Line.count
    omega
  · omega
  · omega

theorem actual_control_mid_range {X : Diagram} (p : Path D X) (nz : 0<(active X).pivot)
    {x : Nat} (small : (active X).minPt≤x) (inside : x<(active X).pivot)
    (defined : x∈(active X).pts) :
      (active X).pivot≤shiftPt X x ∧ shiftPt X x<X.length := by
  have h := (frame_from_path p nz).ctrl
  have native := h.mapLow defined small inside
  refine ⟨?_,native.2.2.1⟩
  rw [Line.pivot,show shiftPt X x=(active X).atN
    ((active X).pts.idxOf x+(active X).period) from native.1]
  exact h.mono (by have := controlPeriodFits p nz; omega)
    (by have := h.oldLoc defined inside; have := h.sum; omega)

def seed (k : Block) (x : Nat) : Option Nat :=
  if k.A≤x ∧ x<k.P ∧ x∈k.C.pts then some (k.prev (shiftPt k.X x)) else none

/-- The JavaScript cur map starts with only the strictly middle keys,
then each family stores its own true base under its source column. -/
def cur (k : Block) : Nat → Nat → Option Nat
  | 0,x => seed k x
  | n+1,x => if x=k.P+n then some (k.φ x) else cur k n x

def curImage (k : Block) (n x : Nat) : Option Nat :=
  if x<k.A then some x else cur k n x

theorem cur_before_cut {k : Block} {x : Nat} (early : x<k.P) (n : Nat) :
    cur k n x=seed k x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cur,show x≠k.P+n by omega,ih]

theorem cur_of_written {k : Block} {x n : Nat}
    (notOlder : k.P≤x) (written : x<k.P+n) :
    cur k n x=some (k.φ x) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases w : x=k.P+n
    · simp [cur,w]
    · simp [cur,w,ih (by omega)]

theorem cur_after_write {k : Block} {x n : Nat} (future : k.P+n≤x) :
    cur k n x=none := by
  induction n with
  | zero => simp [cur,seed,show ¬ x<k.P by omega]
  | succ n ih => simp [cur,show x≠k.P+n by omega,ih (by omega)]

theorem curImage_exact_middle {X : Diagram} (p : Path D X) (nz : 0<(active X).pivot)
    (m n x : Nat) (low : (active X).minPt≤x) (high : x<(active X).pivot)
    (defined : x∈(active X).pts) :
    curImage (Block.mk X m) n x = some (site X (m+1) x) := by
  let k := Block.mk X m
  have eo : k.φ x=k.prev (shiftPt X x) := (frame_from_path p nz).siteMid low high defined m
  change curImage k n x = some (k.φ x)
  have w : ¬ x<k.A := by exact Nat.not_lt_of_ge low
  rw [curImage,if_neg w,cur_before_cut high,seed,if_pos ⟨low,high,defined⟩,eo]

theorem curImage_exact_fixed {X : Diagram} (p : Path D X) (nz : 0<(active X).pivot)
    (m n x : Nat) (low : x<(active X).minPt) :
    curImage (Block.mk X m) n x = some (site X (m+1) x) := by
  rw [(frame_from_path p nz).siteOld low (m+1),curImage]
  exact if_pos low

theorem curImage_exact_written {X : Diagram} (p : Path D X) (nz : 0<(active X).pivot)
    (m n x : Nat) (start : (active X).pivot≤x)
    (endAt : x<(active X).pivot+n) :
    curImage (Block.mk X m) n x = some (site X (m+1) x) := by
  let k := Block.mk X m
  have low := Nat.le_trans (frame_from_path p nz).ctrl.minimum start
  change curImage k n x=some (k.φ x)
  rw [curImage,if_neg (Nat.not_lt_of_ge low),cur_of_written start endAt]

/-- The actual mid seed for every strict reachable controller is a
real old/previous output key, never the deleted temporary endpoint. -/
theorem cur_mid_seed_reads_written {X : Diagram} (p : Path D X)
    (nz : 0<(active X).pivot) (m n x : Nat)
    (low : (active X).minPt≤x) (high : x<(active X).pivot)
    (defined : x∈(active X).pts) :
    (active X).pivot≤shiftPt X x ∧ shiftPt X x<X.length ∧
    curImage ⟨X,m⟩ n x = some (site X m (shiftPt X x)) := by
  have hit := actual_control_mid_range p nz low high defined
  have e := curImage_exact_middle p nz m n x low high defined
  rw [(frame_from_path p nz).siteMid low high defined m] at e
  exact ⟨hit.1,hit.2,e⟩

end ControllerSites

#print axioms ControllerSites.true_rows_legal

#print axioms ControllerSites.cur_mid_seed_reads_written
#print axioms ControllerSites.curImage_exact_written
