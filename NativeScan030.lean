import Std

namespace NativeScan030

/-- Active path, indexed from the virtual root (depth zero), stores physical row indices. -/
abbrev Live := List Nat

def retainPath (p : Live) (h i : Nat) : Live :=
  p.take (h+1) ++ [i]

/-- Near-to-far selected ancestors, as Lean depths. The JSON/JS
column leaves parent depth unchanged, increments all other depths. -/
structure Ancestors (p : Live) where
  parent : Fin p.length
  farther : List (Fin p.length)
  fartherLt : ∀ f ∈ farther, f.val < parent.val
  decreasing : List.Pairwise (fun a b => b.val < a.val) farther

def Ancestors.column {p : Live} (a : Ancestors p) : List Nat :=
  a.parent.val :: a.farther.map (fun f => f.val+1)

def Ancestors.physical {p : Live} (a : Ancestors p) : List Nat :=
  p[a.parent.val] :: a.farther.map (fun f => p[f.val])

/-- Implementation's index arithmetic: all non-parent cells are the
depth plus one. Return exact physical addresses in nearest-first order. -/
def selectFar (p : Live) : List Nat → Option (List Nat)
  | [] => some []
  | 0 :: _ => none
  | (d+1) :: ds => do
    let j ← p[d]?
    let js ← selectFar p ds
    pure (j :: js)

def select (p : Live) : List Nat → Option (Nat × List Nat)
  | [] => none
  | d :: ds => do
    let j ← p[d]?
    let js ← selectFar p ds
    pure (d,j :: js)

theorem selectFar_map (p : Live) (ds : List (Fin p.length)) :
  selectFar p (ds.map (fun f => f.val+1)) = some (ds.map (fun f => p[f.val])) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp [selectFar, List.getElem?_eq_getElem d.isLt, ih]

theorem select_column {p : Live} (a : Ancestors p) :
  select p a.column = some (a.parent.val,a.physical) := by
  simp [Ancestors.column, Ancestors.physical, select, selectFar_map,
    List.getElem?_eq_getElem a.parent.isLt]

/-- Scan encoded columns in order. This is the ancestor-address
portion of tree(), without its extra shape checks for arbitrary inputs. -/
def scan (i : Nat) (p : Live) : List (List Nat) → Option (List (List Nat) × Live)
  | [] => some ([],p)
  | c :: cs => do
    let (h,s) ← select p c
    let (ss,q) ← scan (i+1) (retainPath p h i) cs
    pure (s::ss,q)

/-- A native table records its genuine parent/selected ancestor data
relative to the same active path that is changed by the new physical row. -/
inductive Rows : Nat → Live → Type
  | nil {i p} : Rows i p
  | cons {i p} (a : Ancestors p) :
      Rows (i+1) (retainPath p a.parent.val i) → Rows i p

def Rows.project : Rows i p → List (List Nat)
  | .nil => []
  | .cons a rs => a.column :: rs.project

def Rows.selected : Rows i p → List (List Nat)
  | .nil => []
  | .cons a rs => a.physical :: rs.selected

def Rows.liveAtEnd : Rows i p → Live
  | .nil => p
  | .cons _ rs => rs.liveAtEnd

/-- Not merely row-by-row: for every compatible native table, scanning
its projected columns restores all the selected physical ancestor
lists and the entire final live path, with no hidden length bound. -/
theorem scan_project (rs : Rows i p) :
    scan i p rs.project = some (rs.selected, rs.liveAtEnd) := by
  induction rs with
  | nil => rfl
  | cons a rs ih => simp [Rows.project, Rows.selected, Rows.liveAtEnd, scan, select_column, ih]

theorem ancestor_data_unique (rs ss : Rows i p)
    (h : rs.project = ss.project) :
    rs.selected = ss.selected ∧ rs.liveAtEnd = ss.liveAtEnd := by
  have eq := congrArg (scan i p) h
  rw [scan_project,scan_project] at eq
  simpa only [Option.some.injEq, Prod.mk.injEq] using eq

theorem retainPath_prefix (p : Live) (h i d : Nat) (hd : d ≤ h)
    (hh : h < p.length) :
    (retainPath p h i)[d]? = p[d]? := by
  unfold retainPath
  have t : (p.take (h+1)).length = h+1 := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  rw [List.getElem?_append_left (by omega),List.getElem?_take]
  simp [show d<h+1 by omega]

theorem retainPath_new (p : Live) (h i : Nat) (hh : h < p.length) :
    (retainPath p h i)[h+1]? = some i := by
  unfold retainPath
  have t : (p.take (h+1)).length = h+1 := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  rw [List.getElem?_append_right (by omega), t]
  simp

end NativeScan030

#print axioms NativeScan030.select_column
#print axioms NativeScan030.scan_project
#print axioms NativeScan030.ancestor_data_unique
#print axioms NativeScan030.retainPath_prefix
#print axioms NativeScan030.retainPath_new

namespace NativeScan030

theorem physical_lt {p : Live} (hp : p.Pairwise (· < ·))
    (a b : Fin p.length) : p[a.val] < p[b.val] ↔ a.val < b.val := by
  have mono := List.pairwise_iff_getElem.mp hp
  constructor
  · intro h
    rcases Nat.lt_trichotomy a.val b.val with h'|h'|h'
    · exact h'
    · have e : a=b := Fin.ext h'
      subst b
      omega
    · have h'' := mono _ _ b.isLt a.isLt h'
      omega
  · intro h
    exact mono _ _ a.isLt b.isLt h

theorem physical_eq {p : Live} (hp : p.Pairwise (· < ·))
    (a b : Fin p.length) : p[a.val] = p[b.val] ↔ a=b := by
  constructor
  · intro h
    apply Fin.ext
    rcases Nat.lt_trichotomy a.val b.val with k|k|k
    · have z := (physical_lt hp a b).2 k
      omega
    · exact k
    · have z := (physical_lt hp b a).2 k
      omega
  · rintro rfl
    rfl

theorem lex_map_compat {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hi : ∀ a b, f a = f b ↔ a=b)
    (ho : ∀ a b, s (f a) (f b) ↔ r a b) (x y : List α) :
    List.Lex s (x.map f) (y.map f) ↔ List.Lex r x y := by
  induction x generalizing y with
  | nil => cases y <;> simp
  | cons a as ih => cases y <;> simp [List.cons_lex_cons_iff,hi,ho,ih]

theorem farther_code_lt {p : Live} (hp : p.Pairwise (· < ·))
    (as bs : List (Fin p.length)) :
    (as.map fun a => p[a.val]) < (bs.map fun b => p[b.val]) ↔
    (as.map fun a => a.val+1) < (bs.map fun b => b.val+1) := by
  show List.Lex (· < ·) (as.map fun a => p[a.val]) (bs.map fun b => p[b.val]) ↔
    List.Lex (· < ·) (as.map fun a => a.val+1) (bs.map fun b => b.val+1)
  rw [lex_map_compat (r:=fun a b => a.val<b.val) _ (physical_eq hp) (physical_lt hp)]
  rw [lex_map_compat (r:=fun a b => a.val<b.val) _ (fun a b => by
    constructor
    · intro h; apply Fin.ext; omega
    · rintro rfl; rfl) (fun a b => by change a.val+1 < b.val+1 ↔ _; omega)]

theorem projected_row_lt {p : Live} (hp : p.Pairwise (· < ·)) (a b : Ancestors p) :
    a.physical < b.physical ↔ a.column < b.column := by
  change List.Lex (· < ·) (_::_) (_::_) ↔ List.Lex (· < ·) (_::_) (_::_)
  simp only [Ancestors.physical,Ancestors.column,List.cons_lex_cons_iff,
    physical_lt hp,physical_eq hp,farther_code_lt hp]
  exact or_congr Iff.rfl (and_congr ⟨congrArg Fin.val,Fin.ext⟩ (farther_code_lt hp _ _))

theorem projected_row_eq {p : Live} (hp : p.Pairwise (· < ·)) (a b : Ancestors p) :
    a.physical = b.physical ↔ a.column = b.column := by
  have i := fun x y : Fin p.length => (physical_eq hp x y).1
  have j : ∀ x y : Fin p.length, x.val+1 = y.val+1 → x=y := by
    intro x y h
    exact Fin.ext (by omega)
  simp only [Ancestors.physical, Ancestors.column, List.cons.injEq,physical_eq hp,
    List.map_inj_right i, List.map_inj_right j]
  exact and_congr ⟨congrArg Fin.val,Fin.ext⟩ Iff.rfl

theorem retain_sorted {p : Live} {i h : Nat} (hp : p.Pairwise (· < ·))
    (hi : ∀ v ∈ p, v < i) : (retainPath p h i).Pairwise (· < ·) := by
  unfold retainPath
  refine List.pairwise_append.mpr ⟨hp.take,by simp,?_⟩
  intro a ha b hb
  simp only [List.mem_singleton] at hb
  subst b
  exact hi a (List.mem_of_mem_take ha)

theorem retain_below {p : Live} {i h : Nat} (hi : ∀ v ∈ p, v < i) :
    ∀ a ∈ retainPath p h i, a < i+1 := by
  intro a ha
  simp only [retainPath,List.mem_append,List.mem_singleton] at ha
  rcases ha with ha | rfl
  · exact Nat.lt_trans (hi _ (List.mem_of_mem_take ha)) (Nat.lt_succ_self _)
  · exact Nat.lt_succ_self _

/-- Whole-table lexicographic comparison. At equal first rows both
tables have written the same parent and have the same next live path;
otherwise the first differing row completely decides the comparison. -/
theorem projected_table_lt (A B : Rows i p)
    (hp : p.Pairwise (· < ·)) (hi : ∀ v ∈ p, v<i) :
    A.selected < B.selected ↔ A.project < B.project := by
  induction A with
  | nil => cases B <;> simp [Rows.project,Rows.selected]
  | @cons i p a as ih =>
    cases B with
    | nil => simp [Rows.project,Rows.selected]
    | cons b bs =>
      change List.Lex (· < ·) (a.physical::_) (b.physical::_) ↔
        List.Lex (· < ·) (a.column::_) (b.column::_)
      simp only [List.cons_lex_cons_iff,projected_row_lt hp, projected_row_eq hp]
      apply or_congr Iff.rfl
      constructor
      · rintro ⟨h,k⟩
        refine ⟨h,?_⟩
        have e : a.parent = b.parent := Fin.ext (List.cons.inj h).1
        cases a
        cases b
        dsimp at e
        subst_vars
        exact (ih _ (retain_sorted hp hi) (retain_below hi)).1 k
      · rintro ⟨h,k⟩
        refine ⟨h,?_⟩
        have e : a.parent = b.parent := Fin.ext (List.cons.inj h).1
        cases a
        cases b
        dsimp at e
        subst_vars
        exact (ih _ (retain_sorted hp hi) (retain_below hi)).2 k

theorem projected_table_lt_root (A B : Rows 1 [0]) :
    A.selected < B.selected ↔ A.project < B.project := by
  exact projected_table_lt A B (by simp) (by simp)

end NativeScan030

#print axioms NativeScan030.projected_table_lt_root

namespace NativeScan030

/-- Native comparison prepends current physical index to each selected
ancestor list; compare_patterns then compares these lists in order. -/
def Rows.key : Rows i p → List (List Nat)
  | .nil => []
  | @cons i _ a rs => (i::a.physical) :: rs.key

theorem key_comparison (A B : Rows i p) (hp : p.Pairwise (· < ·))
    (hi : ∀ v ∈ p, v<i) :
    A.key < B.key ↔ A.selected < B.selected := by
  induction A with
  | nil => cases B <;> simp [Rows.key,Rows.selected]
  | @cons i p a as ih =>
    cases B with
    | nil => simp [Rows.key,Rows.selected]
    | cons b bs =>
      change List.Lex (· < ·) ((i::a.physical)::_) ((i::b.physical)::_) ↔
        List.Lex (· < ·) (a.physical::_) (b.physical::_)
      have kee : (i::a.physical) < (i::b.physical) ↔ a.physical < b.physical := by
        show List.Lex (· < ·) (_::_) (_::_) ↔ List.Lex (· < ·) _ _
        simp [List.cons_lex_cons_iff]
      simp only [List.cons_lex_cons_iff,List.cons.injEq,true_and,kee]
      apply or_congr Iff.rfl
      constructor
      · rintro ⟨h,k⟩
        refine ⟨h,?_⟩
        have e : a.parent=b.parent := (physical_eq hp _ _).1 (List.cons.inj h).1
        cases a
        cases b
        dsimp at e
        subst_vars
        exact (ih _ (retain_sorted hp hi) (retain_below hi)).1 k
      · rintro ⟨h,k⟩
        refine ⟨h,?_⟩
        have e : a.parent=b.parent := (physical_eq hp _ _).1 (List.cons.inj h).1
        cases a
        cases b
        dsimp at e
        subst_vars
        exact (ih _ (retain_sorted hp hi) (retain_below hi)).2 k

theorem source_key_projected_table_lt_root (A B : Rows 1 [0]) :
    A.key < B.key ↔ A.project < B.project :=
  (key_comparison A B (by simp) (by simp)).trans (projected_table_lt_root A B)

end NativeScan030

#print axioms NativeScan030.source_key_projected_table_lt_root

