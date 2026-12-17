import Std
namespace Bridge030

local instance : Std.Irrefl (α := Nat) (· < ·) := ⟨Nat.lt_irrefl⟩

theorem kkTrans {x y z : List (List Nat)} (a : x<y) (b : y<z) : x<z :=
  List.lex_trans (List.lex_trans Nat.lt_trans) a b

def keys (f : α → List Nat) (x : List α) := x.map f
abbrev Pfx (x y : List α) := List.IsPrefix x y

structure Rule (α : Type) (key : α → List Nat) where
  step : List α → List α → Prop
  desc : ∀ {x y}, step x y → keys key y < keys key x
  tailLocal : ∀ {x y}, step x y → x.dropLast <+: y
  nested : ∀ {x y z}, step x y → step x z → y <+: z ∨ z <+: y
  trim : ∀ {x a}, step (x ++ [a]) x

inductive Path (R : List α → List α → Prop) : Nat → List α → List α → Prop
  | nil (x) : Path R 0 x x
  | cons : R x y → Path R n y z → Path R (n+1) x z

def Reach (R : List α → List α → Prop) (a b : List α) := ∃ n, Path R n a b

theorem path_trans {R : List α → List α → Prop}
    (h : Path R n x y) (k : Path R m y z) : Path R (m+n) x z := by
  induction h with
  | nil => exact k
  | cons e p ih => exact .cons e (ih k)

theorem reach_trans {R : List α → List α → Prop}
    (h : Reach R x y) (k : Reach R y z) : Reach R x z := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact ⟨_,path_trans h k⟩

theorem reach_refl (R : List α → List α → Prop) (x) : Reach R x x := ⟨0,.nil _⟩

theorem prefix_key_le (f : α → List Nat) {x y : List α} (h : x <+: y) :
    ¬keys f y < keys f x := by
  obtain ⟨s,rfl⟩ := h
  unfold keys
  rw [List.map_append]
  exact List.le_append_left

theorem prefix_key_lt (f : α → List Nat) {x y : List α} (h : x <+: y) (e : x ≠ y) :
    keys f x < keys f y := by
  obtain ⟨s,rfl⟩ := h
  cases s with
  | nil => simp at e
  | cons a s =>
    unfold keys
    rw [List.map_append]
    simpa using (List.append_left_lt (l₁ := List.map f x) (List.nil_lt_cons (f a) (List.map f s)))

theorem reach_from_prefix {f : α → List Nat} (r : Rule α f) {a b : List α}
    (h : a <+: b) : Reach r.step b a := by
  obtain ⟨s,rfl⟩ := h
  rw [← List.reverse_reverse s]
  induction s.reverse with
  | nil => simpa using reach_refl r.step a
  | cons x s ih =>
    rw [List.reverse_cons, ← List.append_assoc]
    exact reach_trans ⟨1,.cons r.trim (.nil _)⟩ ih

theorem step_leaves_prefix {f : α → List Nat} (r : Rule α f)
    {a x y : List α} (e : r.step x y) (h : a <+: x) (ne : a ≠ x) : a <+: y := by
  have hd : x.dropLast <+: x := List.dropLast_prefix x
  apply (List.prefix_of_prefix_length_le h hd _).trans (r.tailLocal e)
  have hl := h.length_le
  have hn : a.length ≠ x.length := fun he => ne (h.eq_of_length he)
  simp [List.length_dropLast]
  omega

theorem prefix_crossing {f : α → List Nat} (r : Rule α f)
    {a x y : List α} {n} (h : Path r.step n x y) (pre : a <+: x) :
    a <+: y ∨ ∃ m, m ≤ n ∧ Path r.step m a y := by
  induction h with
  | nil => exact Or.inl pre
  | @cons x b n y e p ih =>
    by_cases eq : a = x
    · subst a
      exact Or.inr ⟨_,Nat.le_refl _,.cons e p⟩
    · rcases ih (step_leaves_prefix r e pre eq) with k | ⟨m,hm,k⟩
      · exact Or.inl k
      · exact Or.inr ⟨m,by omega,k⟩

theorem path_desc {f : α → List Nat} (r : Rule α f)
    {a b : List α} {n} (p : Path r.step n a b) :
    a=b ∨ keys f b < keys f a := by
  induction p with
  | nil => exact Or.inl rfl
  | @cons a c n b e p ih =>
    rcases ih with h | h
    · subst b
      exact Or.inr (r.desc e)
    · exact Or.inr (kkTrans h (r.desc e))

theorem rooted_comparable {f : α → List Nat} (r : Rule α f)
    {root a b : List α} {n m} (p : Path r.step n root a) (q : Path r.step m root b) :
    Reach r.step a b ∨ Reach r.step b a := by
  have h : ∀ s, ∀ {root a b n m}, n+m=s →
      Path r.step n root a → Path r.step m root b →
      Reach r.step a b ∨ Reach r.step b a := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s IH =>
      intro root a b n m eq p q
      cases p with
      | nil => exact Or.inl ⟨_,q⟩
      | @cons _ u nu _ eu pu =>
        cases q with
        | nil => exact Or.inr ⟨_,.cons eu pu⟩
        | @cons _ v nv _ ev pv =>
          rcases r.nested eu ev with huv | hvu
          · rcases prefix_crossing r pv huv with pre | ⟨k,hk,pk⟩
            · exact Or.inr (reach_trans (reach_from_prefix r pre) ⟨_,pu⟩)
            · exact IH (nu+k) (by omega) rfl pu pk
          · rcases prefix_crossing r pu hvu with pre | ⟨k,hk,pk⟩
            · exact Or.inl (reach_trans (reach_from_prefix r pre) ⟨_,pv⟩)
            · exact IH (k+nv) (by omega) rfl pk pv
  exact h (n+m) rfl p q

theorem reachable_mask_unique {f : α → List Nat} (r : Rule α f)
    (p : Path r.step n root a) (q : Path r.step m root b)
    (eq : keys f a = keys f b) : a=b := by
  rcases rooted_comparable r p q with ⟨_,w⟩ | ⟨_,w⟩
  · rcases path_desc r w with h | h
    · exact h
    · rw [eq] at h
      exact False.elim (List.lex_irrefl (List.lex_irrefl (fun _ => Nat.lt_irrefl _)) _ h)
  · rcases path_desc r w with h | h
    · exact h.symm
    · rw [eq] at h
      exact False.elim (List.lex_irrefl (List.lex_irrefl (fun _ => Nat.lt_irrefl _)) _ h)

theorem strict_key_iff_reach {f : α → List Nat} (r : Rule α f)
    (p : Path r.step n root a) (q : Path r.step m root b) :
    keys f a < keys f b ↔ Reach r.step b a ∧ a ≠ b := by
  constructor
  · intro hk
    have hn : a ≠ b := by
      intro h; subst b
      exact List.lex_irrefl (List.lex_irrefl (fun _ => Nat.lt_irrefl _)) _ hk
    refine ⟨?_,hn⟩
    rcases rooted_comparable r p q with ⟨_,w⟩ | h
    · rcases path_desc r w with e | e
      · exact False.elim (hn e)
      · have h := kkTrans hk e
        exact False.elim (List.lex_irrefl (List.lex_irrefl (fun _ => Nat.lt_irrefl _)) _ h)
    · exact h
  · rintro ⟨⟨_,w⟩,hn⟩
    rcases path_desc r w with e | e
    · exact False.elim (hn e.symm)
    · exact e

/-- The columns carry their real ancestor depths, with no out-of-range integers. -/
def encodeDepth {n : Nat} : List (Fin n) → List Nat
  | [] => []
  | h :: t => h.val :: t.map (fun x => x.val + 1)

def decodeZero (n x : Nat) : Option (Fin n) :=
  if p : x < n then some ⟨x,p⟩ else none

def decodeOne (n : Nat) : List Nat → Option (List (Fin n))
  | [] => some []
  | 0 :: _ => none
  | (x+1) :: xs => do
    let a ← decodeZero n x
    let b ← decodeOne n xs
    return a :: b

def decodeDepth (n : Nat) : List Nat → Option (List (Fin n))
  | [] => some []
  | h :: xs => do
    let a ← decodeZero n h
    let b ← decodeOne n xs
    return a :: b

theorem decodeZero_fin (x : Fin n) : decodeZero n x.val = some x := by
  simp [decodeZero, x.isLt]

theorem decodeOne_fin (xs : List (Fin n)) :
    decodeOne n (xs.map (fun x => x.val+1)) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [decodeOne, decodeZero_fin, ih]

theorem depth_inverse (xs : List (Fin n)) :
    decodeDepth n (encodeDepth xs) = some xs := by
  cases xs with
  | nil => rfl
  | cons x xs => simp [encodeDepth,decodeDepth,decodeZero_fin,decodeOne_fin]

theorem depth_injective {xs ys : List (Fin n)}
    (h : encodeDepth xs = encodeDepth ys) : xs=ys := by
  have a := congrArg (decodeDepth n) h
  rwa [depth_inverse, depth_inverse, Option.some.injEq] at a

theorem lex_map_iff {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) (i : ∀ a b, f a = f b → a=b)
    (l : ∀ a b, S (f a) (f b) ↔ R a b) (x y : List α) :
    List.Lex S (x.map f) (y.map f) ↔ List.Lex R x y := by
  induction x generalizing y with
  | nil => cases y with
    | nil => simp
    | cons y ys => simp
  | cons a as ih =>
    cases y with
    | nil => simp
    | cons b bs =>
      simp only [List.map_cons,List.cons_lex_cons_iff,l,ih]
      exact or_congr Iff.rfl (and_congr (⟨i _ _, fun e => congrArg f e⟩) Iff.rfl)

/-- On one live path compare physical point indices (original) or depth
codes (matrix). The same order on the active path proves equivalence. -/
theorem column_order (physical : Fin n → Nat)
    (ordered : ∀ a b, a.val < b.val → physical a < physical b)
    (x y : List (Fin n)) :
    x.map physical < y.map physical ↔ encodeDepth x < encodeDepth y := by
  have iffLt : ∀ a b : Fin n, physical a < physical b ↔ a.val < b.val := by
    intro a b; constructor
    · intro h
      rcases Nat.lt_trichotomy a.val b.val with k|k|k
      · exact k
      · have e : a=b := Fin.ext k
        subst b
        omega
      · have k' := ordered b a k
        omega
    · exact ordered a b
  have inj : ∀ a b : Fin n, physical a = physical b → a=b := by
    intro a b h
    apply Fin.ext
    rcases Nat.lt_trichotomy a.val b.val with k|k|k
    · have z := ordered a b k
      omega
    · exact k
    · have z := ordered b a k
      omega
  have p := lex_map_iff (R := fun a b : Fin n => a.val < b.val)
    (S := (· < ·)) physical inj iffLt x y
  refine p.trans ?_
  cases x with
  | nil => cases y <;> simp [encodeDepth]
  | cons a as =>
    cases y with
    | nil => simp [encodeDepth]
    | cons b bs =>
      have q := lex_map_iff (R := fun a b : Fin n => a.val<b.val) (S := (· < ·))
        (fun a => a.val+1) (fun a b h => Fin.ext (by change a.val+1 = b.val+1 at h; omega))
        (fun a b => by change (a.val+1 < b.val+1) ↔ (a.val<b.val); omega) as bs
      change List.Lex (fun a b : Fin n => a.val<b.val) (a::as) (b::bs) ↔
        List.Lex (· < ·) (encodeDepth (a::as)) (encodeDepth (b::bs))
      simp only [encodeDepth,List.cons_lex_cons_iff,q]
      exact or_congr Iff.rfl (and_congr ⟨congrArg Fin.val,Fin.ext⟩ Iff.rfl)

/-- The original row is the two ancestor segments with their overlap
removed. This recovers the entire ascending point list, not merely its key. -/
def reassemble (d L : Nat) (u v : List Nat) := u ++ v.drop (d+1-L)

theorem point_list_inverse (points : List Nat) (d L : Nat) (hl : L ≤ d+1) :
    reassemble d L (points.take (d+1)) (points.drop L) = points := by
  unfold reassemble
  rw [List.drop_drop]
  have e : L + (d+1-L) = d+1 := by omega
  rw [e,List.take_append_drop]

/-- Infer the original step length from shape, by exactly the local
tests in the paper: two-point, long, medium, or short. The row shape
guarantees that no unlisted alternative is selected. -/
def inferStep (d firstImage firstAfterStart central : Nat) : Nat :=
  if d = 1 then 1 else
  if d = 2 ∧ firstImage = firstAfterStart then 1 else
  if firstImage = central then d else d+1

inductive Shape (d L firstImage firstAfterStart central : Nat) : Prop
  | two : d=1 → L=1 → Shape d L firstImage firstAfterStart central
  | long : d=2 → L=1 → firstImage=firstAfterStart → Shape d L firstImage firstAfterStart central
  | medium : 2≤d → L=d → firstAfterStart < firstImage → firstImage=central →
      Shape d L firstImage firstAfterStart central
  | short : 2≤d → L=d+1 → firstAfterStart < firstImage → central < firstImage →
      Shape d L firstImage firstAfterStart central

theorem inferred_step_correct (h : Shape d L f a c) : inferStep d f a c = L := by
  cases h with
  | two x y => simp [inferStep,x,y]
  | long x y z => simp [inferStep,x,y,z]
  | medium x y z w =>
    have hd : d ≠ 1 := by omega
    have hfa : f ≠ a := by omega
    have hca : c ≠ a := by omega
    simp [inferStep,hd,hca,w,y]
  | short x y z w =>
    have hd : d ≠ 1 := by omega
    have hfa : f ≠ a := by omega
    have hfc : f ≠ c := by omega
    simp [inferStep,hd,hfa,hfc,y]


/-- The native data include the exact sorted star list, not just a comparison key. -/
structure NativeRow where
  points : List Nat
  stepLength : Nat
  stars : List Nat
  deriving DecidableEq, Repr

def native030 : List NativeRow :=
  [⟨[0,1],1,[]⟩, ⟨[0,1,2],1,[]⟩, ⟨[0,1,2,3],2,[]⟩,
   ⟨[2,3,4],1,[]⟩, ⟨[2,3,4,5],2,[]⟩, ⟨[4,5,6],1,[]⟩]

def matrix030 : List (List Nat) :=
  [[0],[1,1],[2,1],[3,3],[4,3],[5,5]]

def NativeRow.key (r : NativeRow) : List Nat :=
  (r.points.take 1 ++ r.points.drop r.stepLength).reverse

theorem NativeRow.key_one (r : NativeRow) (h : r.stepLength=1) :
    r.key = r.points.reverse := by
  unfold NativeRow.key
  rw [h,List.take_append_drop]

/-- Executable form of the original projection used in the single-file
translator. Option.none is a bad local path, not a proof of nonstandardness. -/
def projectContext (path : List Nat) (row : NativeRow) : Option (List Nat × List Nat) := do
  let r :: q :: others := row.key | none
  let h := path.idxOf q
  if h ≥ path.length then none
  else if (others.map path.idxOf).all (· < h) then
    some ((h :: (others.map path.idxOf).map (· + 1)), path.take (h+1) ++ [r])
  else none

def projectRows (path : List Nat) : List NativeRow → Option (List (List Nat))
  | [] => some []
  | r :: rs => do
    let (column,newPath) ← projectContext path r
    let tail ← projectRows newPath rs
    return column :: tail

theorem project_base030 : projectRows [0] native030 = some matrix030 := by decide

/-- Declared rule operations are partial: there is no step from zero.
No claims about an external executable are built into the definition. -/
structure Numbered {α : Type} {key : α → List Nat} (r : Rule α key) where
  op : List α → Nat → Option (List α)
  step_iff : ∀ {a b}, r.step a b ↔ ∃ n, op a n = some b

structure ComparisonKit {α β : Type} {f : α → List Nat} {g : β → List Nat}
    (r : Rule α f) (s : Rule β g) (rn : Numbered r) (sn : Numbered s)
    (nr : List α) (sr : List β) where
  project : List α → List β
  root : project nr = sr
  sync : ∀ {a}, Reach r.step nr a → ∀ i, (rn.op a i).map project = sn.op (project a) i
  compare : ∀ {a b}, Reach r.step nr a → Reach r.step nr b →
    (keys f a < keys f b ↔ keys g (project a) < keys g (project b))

namespace ComparisonKit
variable {α β : Type} {f : α → List Nat} {g : β → List Nat}
variable {r : Rule α f} {s : Rule β g} {rn : Numbered r} {sn : Numbered s}
variable {nr : List α} {sr : List β}
variable (C : ComparisonKit r s rn sn nr sr)

theorem forward_step {a b} (h : Reach r.step nr a) (e : r.step a b) :
    s.step (C.project a) (C.project b) := by
  obtain ⟨i,hi⟩ := rn.step_iff.mp e
  apply sn.step_iff.mpr
  refine ⟨i,?_⟩
  rw [← C.sync h i, hi]
  rfl

theorem lift_step {a y} (h : Reach r.step nr a) (e : s.step (C.project a) y) :
    ∃ b, r.step a b ∧ C.project b=y := by
  obtain ⟨i,hi⟩ := sn.step_iff.mp e
  rw [← C.sync h i] at hi
  cases hn : rn.op a i with
  | none => simp [hn] at hi
  | some b =>
    exact ⟨b,rn.step_iff.mpr ⟨i,hn⟩,by simpa [hn] using hi⟩

theorem forward_path {a b} (h : Reach r.step nr a)
    (p : Path r.step n a b) : Path s.step n (C.project a) (C.project b) := by
  induction p with
  | nil => exact .nil _
  | cons e p ih =>
    exact .cons (C.forward_step h e) (ih (reach_trans h ⟨1,.cons e (.nil _)⟩))

theorem lift_path {a y} (h : Reach r.step nr a)
    (p : Path s.step n (C.project a) y) :
    ∃ b, Path r.step n a b ∧ C.project b=y := by
  generalize hp : C.project a = x at p
  induction p generalizing a with
  | nil => exact ⟨_,.nil _,hp⟩
  | @cons x y n z e p ih =>
    have e' : s.step (C.project a) y := hp ▸ e
    obtain ⟨b,ab,hb⟩ := C.lift_step h e'
    obtain ⟨c,bc,hc⟩ := ih (reach_trans h ⟨1,.cons ab (.nil _)⟩) hb
    exact ⟨c,.cons ab bc,hc⟩

abbrev Strict (R : List γ → List γ → Prop) (root : List γ) :=
  {x : List γ // Reach R root x ∧ x ≠ root}

theorem root_reachable {a} (h : Reach r.step nr a) :
    Reach s.step sr (C.project a) := by
  obtain ⟨_,p⟩ := h
  exact Eq.mp (congrArg (fun b => Reach s.step b (C.project a)) C.root)
    ⟨_,C.forward_path (reach_refl r.step nr) p⟩

theorem reachable_project_injective {a b}
    (ha : Reach r.step nr a) (hb : Reach r.step nr b) (eq : C.project a=C.project b) :
    a=b := by
  obtain ⟨_,p⟩ := ha; obtain ⟨_,q⟩ := hb
  have hi : ∀ x : List (List Nat), ¬ x < x :=
    List.lex_irrefl (List.lex_irrefl (fun _ => Nat.lt_irrefl _))
  rcases rooted_comparable r p q with ⟨_,h⟩ | ⟨_,h⟩
  · rcases path_desc r h with e | e
    · exact e
    · have k := (C.compare ⟨_,q⟩ ⟨_,p⟩).mp e
      rw [eq] at k
      exact False.elim (hi _ k)
  · rcases path_desc r h with e | e
    · exact e.symm
    · have k := (C.compare ⟨_,p⟩ ⟨_,q⟩).mp e
      rw [eq] at k
      exact False.elim (hi _ k)

def translate (x : Strict r.step nr) : Strict s.step sr :=
  ⟨C.project x.val,C.root_reachable x.property.1,
    fun h => x.property.2 (C.reachable_project_injective x.property.1
      (reach_refl _ _) (h.trans C.root.symm))⟩

theorem translate_surjective (y : Strict s.step sr) :
    ∃ x, C.translate x=y := by
  obtain ⟨_,p⟩ := y.property.1
  have q := Eq.mp (congrArg (fun b => Path s.step _ b y.val) C.root.symm) p
  obtain ⟨x,q,h⟩ := C.lift_path (reach_refl r.step nr) q
  have nx : x≠nr := by
    intro e; subst x
    exact y.property.2 (h.symm.trans C.root)
  exact ⟨⟨x,⟨_,q⟩,nx⟩,Subtype.ext h⟩

noncomputable def inverse (y : Strict s.step sr) : Strict r.step nr :=
  Classical.choose (C.translate_surjective y)

theorem translate_inverse (y : Strict s.step sr) : C.translate (C.inverse y)=y :=
  Classical.choose_spec (C.translate_surjective y)

theorem inverse_translate (x : Strict r.step nr) : C.inverse (C.translate x)=x := by
  apply Subtype.ext
  apply C.reachable_project_injective (C.inverse (C.translate x)).property.1 x.property.1
  exact congrArg Subtype.val (C.translate_inverse (C.translate x))

theorem translate_order (x y : Strict r.step nr) :
    keys f x.val < keys f y.val ↔
    keys g (C.translate x).val < keys g (C.translate y).val :=
  C.compare x.property.1 y.property.1

end ComparisonKit

namespace BlockForm

/-- List of already completed physical blocks. The constructor does not
guess marks; an actual implementation may provide each block concretely. -/
def full (B : Nat → List α) : Nat → List α
  | 0 => []
  | n+1 => full B n ++ B n

def suffix (B : Nat → List α) : Nat → List α
  | 0 => []
  | 1 => (B 0).take 1
  | n+2 => full B (n+1)

theorem full_nested (B : Nat → List α) (h : n ≤ m) : full B n <+: full B m := by
  induction m with
  | zero =>
    have e : n=0 := by omega
    subst n
    exact List.prefix_rfl
  | succ m ih =>
    by_cases e : n=m+1
    · subst n; exact List.prefix_rfl
    · exact (ih (by omega)).trans (List.prefix_append _ _)

theorem suffix_nested (B : Nat → List α) (h : n ≤ m) : suffix B n <+: suffix B m := by
  match n with
  | 0 => exact List.nil_prefix
  | 1 =>
    match m with
    | 0 => omega
    | 1 => exact List.prefix_rfl
    | m+2 =>
      have a : (B 0).take 1 <+: full B 1 := by simpa [full] using List.take_prefix 1 (B 0)
      exact a.trans (full_nested B (by omega : 1 ≤ m+1))
  | n+2 =>
    match m with
    | 0 => omega
    | 1 => omega
    | m+2 => exact full_nested B (by omega : n+1 ≤ m+1)

def steps (F : List α → Nat → List α) (a b : List α) : Prop :=
  a ≠ [] ∧ ∃ i, b = a.dropLast ++ suffix (F a) i

theorem tailLocal (h : steps F a b) : a.dropLast <+: b := by
  obtain ⟨_, i, rfl⟩ := h
  exact List.prefix_append _ _

theorem nested (h : steps F a b) (k : steps F a c) : b <+: c ∨ c <+: b := by
  obtain ⟨_,i,rfl⟩ := h
  obtain ⟨_,j,rfl⟩ := k
  rcases Nat.le_total i j with le | le
  · obtain ⟨t, ht⟩ := suffix_nested (F a) le
    exact Or.inl ⟨t, by rw [List.append_assoc,ht]⟩
  · obtain ⟨t, ht⟩ := suffix_nested (F a) le
    exact Or.inr ⟨t, by rw [List.append_assoc,ht]⟩

def asRule (F : List α → Nat → List α) (f : α → List Nat)
    (desc : ∀ {a b}, steps F a b → keys f b < keys f a) : Rule α f where
  step := steps F
  desc := desc
  tailLocal := tailLocal
  nested := nested
  trim := fun {a x} => ⟨by simp, 0, by simp [suffix]⟩

def asNumbered (F : List α → Nat → List α) (f : α → List Nat)
    (desc : ∀ {a b}, steps F a b → keys f b < keys f a) :
    Numbered (asRule F f desc) where
  op a i := if a.isEmpty then none else some (a.dropLast ++ suffix (F a) i)
  step_iff := by
    intro a b
    cases a with
    | nil => simp [asRule,steps]
    | cons x xs =>
      simp [asRule,steps]
      constructor
      · intro ⟨i,e⟩; exact ⟨i,e.symm⟩
      · intro ⟨i,e⟩; exact ⟨i,e.symm⟩
end BlockForm

end Bridge030

#print axioms Bridge030.rooted_comparable
#print axioms Bridge030.reachable_mask_unique
#print axioms Bridge030.strict_key_iff_reach

#print axioms Bridge030.depth_inverse
#print axioms Bridge030.column_order
#print axioms Bridge030.point_list_inverse
#print axioms Bridge030.inferred_step_correct

#print axioms Bridge030.ComparisonKit.forward_path
#print axioms Bridge030.ComparisonKit.lift_path
#print axioms Bridge030.ComparisonKit.translate_inverse
#print axioms Bridge030.ComparisonKit.inverse_translate
#print axioms Bridge030.ComparisonKit.translate_order

#print axioms Bridge030.project_base030

#print axioms Bridge030.BlockForm.suffix_nested
#print axioms Bridge030.BlockForm.asNumbered

