import MatrixBase030

/-!
Finite-matrix operation in the physical addresses of the JS K array. A Map
is implemented by a pure update at each key; the previous block is kept as
a read-only function. There are no source-iBLP data, row objects, stars or
oracle answers in this operation. On the reached domain theorems in
MatrixStep030 prove that every used lookup addresses a written entry.
-/
namespace MatrixProgram030
open MatrixCodec030 RawStackBridge PullStackBridge
abbrev K := List (List Nat)
abbrev Pairs := List Nat × List Nat
def u (r : Pairs) (j : Nat) := (r.1[j]?).getD 0
def v (r : Pairs) (j : Nat) := (r.2[j]?).getD 0
def d (r : Pairs) := r.2.length
def a (r : Pairs) := u r 0
def cut (r : Pairs) := u r (d r-1)
def center (r : Pairs) := u r (d r)

structure BlockState where
  out : K
  cur : Nat → Nat
  sup : Nat → Nat

/-- Unwritten entries of cur are represented by zero, including indices
past the end of u. Only u[0],...,u[d-2] are installed at block start. -/
def seed (C : Pairs) (prev : Nat → Nat) (x : Nat) :=
  let j := C.1.idxOf x
  if j+1<d C then prev (v C j) else 0

def beginBlock (C : Pairs) (Y : K) (prev : Nat → Nat) : BlockState :=
  ⟨Y,seed C prev,fun _ => 1⟩

def image (C : Pairs) (s : BlockState) (x : Nat) :=
  if x<a C then x else s.cur x

def base (s : BlockState) := s.out.length+1
def depth (s : BlockState) := H (Kp s.out)
def stack (s : BlockState) := live (Kp s.out) s.out.length

def width (C r : Pairs) (s : BlockState) (i j : Nat) :=
  if u r (j+1)=i then 1
  else depth s (image C s (u r (j+1))) - depth s (image C s (u r j))

def count (C r : Pairs) (s : BlockState) (i j : Nat) :=
  let len := width C r s i j
  let z := v r j
  let f := image C s z
  jsCap (fun t => (stack s)[t]?) f (depth s f) (min len (s.sup z)) len 1

def spilled (C r : Pairs) (s : BlockState) (i j : Nat) :=
  let z := v r j
  let f := image C s z
  let c := count C r s i j
  if u r (j+1)=z ∧ f+c=base s ∧ z=a C ∧ u C 1=v C 0
  then width C r s i j - c else 0

def spill (C r : Pairs) (s : BlockState) (i : Nat) :=
  ((List.range (d r-1)).map (spilled C r s i)).sum

def choices (C r : Pairs) (s : BlockState) (i : Nat) :=
  image C s (a r) :: (List.range (d r-1)).flatMap fun j =>
    List.range' (image C s (v r j)) (count C r s i j)

/-- For each successive member the next selected ancestor is the
physical address of the preceding new member. The first member gets
the empty list range' base 0. -/
def write (C r : Pairs) (s : BlockState) (i : Nat) : BlockState :=
  let n := width C r s i (d r-1)
  let w := choices C r s i
  let extra := spill C r s i
  ⟨s.out ++ (List.range (n+extra)).map (fun j => w ++ List.range' (base s) j),
    fun x => if x=i then base s+extra else s.cur x,
    fun x => if x=i then n else s.sup x⟩

def rows (X : K) (C : Pairs) (first : BlockState) : Nat → BlockState
  | 0 => first
  | n+1 => write C (decodePair X (cut C + n)) (rows X C first n) (cut C + n)

def blocks (X : K) (C : Pairs) : Nat → K × (Nat → Nat)
  | 0 => (X.dropLast,id)
  | m+1 =>
    let last := blocks X C m
    let s := rows X C (beginBlock C last.1 last.2) (X.length-cut C)
    (s.out,s.cur)

/-- Index one is the prefix containing the first fresh column. -/
def step (X : K) (n : Nat) :=
  if n=0 ∨ Kp X X.length=0 then X.dropLast
  else
    let C := decodePair X X.length
    if n=1 then ((blocks X C 1).1).take X.length
    else (blocks X C (n-1)).1

end MatrixProgram030
