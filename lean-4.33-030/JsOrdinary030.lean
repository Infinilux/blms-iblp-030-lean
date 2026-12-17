import RawColumnBridge
import ControllerSites

namespace JsOrdinary030
open IBLP IBLP.WF030 PullStackBridge RawColumnBridge RawStackBridge

def jsSupport (k : Block) (i b : Nat) :=
  if k.P≤b ∧ b<i then (k.pad b).length+1 else 1

def jsCurrent (k : Block) (i : Nat) := live (parent (k.front i)) (k.front i).length
def jsWidth (k : Block) (i x y : Nat) :=
  pyActualDepth k i (k.φ y)-pyActualDepth k i (k.φ x)

def jsTakeCell (k : Block) (i x y b : Nat) :=
  let len := jsWidth k i x y
  jsCap (fun j => (jsCurrent k i)[j]?) (k.φ b) (pyActualDepth k i (k.φ b))
    (min len (jsSupport k i b)) len 1

theorem count_completed_cell {X : Diagram} (p : Path D X)
    (nz : 0<(active X).pivot) (m i : Nat) (lo : (active X).pivot≤i) (hi : i<X.length)
    {x y b : Nat} (c : Cell (line X i) x y b) :
    jsTakeCell ⟨X,m⟩ i x y b = ((Block.mk X m).fill i b).length+1 := by
  let k : Block := ⟨X,m⟩
  have q := fullPath030 p nz m i lo hi c
  have ar := activeCopy030 p nz m i lo hi
  have less : b<i := by
    have s := (sound030.ofPath p).rows i (by omega) (by omega)
    obtain ⟨j,e,_,_,rfl⟩ := c
    exact s.dstOld e
  by_cases short : k.fill i b=[]
  · have len := pull_source_len q
    change jsTakeCell k i x y b = _
    unfold jsTakeCell jsWidth
    rw [len,short]
    simp only [List.length_nil,Nat.zero_add]
    have gt : 1≤jsSupport k i b := by unfold jsSupport; split <;> omega
    rw [Nat.min_eq_left gt]
    rfl
  · have w := q.width short
    have e : jsSupport k i b = (k.pad b).length+1 := by
      unfold jsSupport
      rw [if_pos ⟨w.1,less⟩]
    have h := pull_cap_exact_on_existing_path q ar
    dsimp only at h
    rw [if_neg short] at h
    change jsTakeCell k i x y b = _
    rw [jsTakeCell,e]
    exact h.trans (pull_source_len q)

/-- Exact real-array construction for one column before its right end:
nonterminal cells append their precise index ranges and the last
cell stops the collection and leaves the native row's own address. -/
def jsWholeRight (k : Block) (i : Nat) :=
  let r := k.row i
  (List.range r.count).flatMap (fun j =>
    if j+1<r.count then
      List.range' (k.φ (r.dst j)) (jsTakeCell k i (r.atN j) (r.atN (j+1)) (r.dst j))
    else [k.φ i])

theorem right_loop_exact {X : Diagram} (p : Path D X)
    (nz : 0<(active X).pivot) (m i : Nat) (lo : (active X).pivot≤i) (hi : i<X.length) :
    jsWholeRight ⟨X,m⟩ i = rightBand ⟨X,m⟩ i := by
  let k : Block := ⟨X,m⟩
  have h := allFills030 p nz m i lo hi
  have sh := (sound030.ofPath p).rows i (by omega) (by omega)
  simp only [jsWholeRight,rightBand,List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro j hj
  have lim := List.mem_range.mp hj
  by_cases early : j+1<(k.row i).count
  · rw [if_pos early]
    rw [count_completed_cell p nz m i lo hi (show Cell (line X i)
      ((k.row i).atN j) ((k.row i).atN (j+1)) ((k.row i).dst j) from Cell.atIndex early)]
    rfl
  · rw [if_neg early]
    have eq : j=(k.row i).count-1 := by change j<(k.row i).count at lim; omega
    subst j
    unfold Block.segment
    rw [h.lastEmpty,sh.dstEnd]
    rfl

theorem outgoing_loop_exact {X : Diagram} (p : Path D X)
    (nz : 0<(active X).pivot) (m i : Nat) (lo : (active X).pivot≤i) (hi : i<X.length)
    {j : Nat} (tier : j≤((Block.mk X m).pad i).length) :
    let k : Block := ⟨X,m⟩
    selected (k.rowAt i j) =
      k.φ (k.row i).minPt :: ((jsWholeRight k i).dropLast ++ List.range' (k.φ i) j) := by
  dsimp only
  rw [right_loop_exact p nz m i lo hi]
  exact exact_family_member_selected p nz m i lo hi tier

def jsFinalWidth (k : Block) (i : Nat) :=
    if (k.row i).center=i then 1 else jsWidth k i (k.row i).pivot (k.row i).center

theorem final_loop_exact {X : Diagram} (p : Path D X)
    (nz : 0<(active X).pivot) (m i : Nat) (lo : (active X).pivot≤i) (hi : i<X.length) :
    jsFinalWidth ⟨X,m⟩ i = ((Block.mk X m).pad i).length+1 := by
  let k : Block := ⟨X,m⟩
  let r := k.row i
  have sh : Shape r i := (sound030.ofPath p).rows i (by omega) (by omega)
  have e := allFills030 p nz m i lo hi
  have ep := (sound030.ofPath p).expanded nz m
  have front : k.front i <+: expand X (m+1) :=
    (List.prefix_append _ _).trans e.advance
  have pad := e.padded _ front ep.rows
  change jsFinalWidth k i = (k.pad i).length+1
  by_cases short : r.period=1
  · have endpoint : r.center=i := by
      have t := sh.final
      change r.atN (r.pts.length-1)=i at t
      simpa [Line.center,Line.count,short] using t
    have e0 : k.pad i=[] := pad.trans (if_pos short)
    rw [jsFinalWidth,if_pos (show (k.row i).center=i from endpoint),e0]
    rfl
  · have old : r.center<i := by
      apply sh.beforeEnd
      unfold Line.count
      have := sh.pos
      have := sh.len
      omega
    have notEnd : (k.row i).center≠i := Nat.ne_of_lt old
    rw [jsFinalWidth,if_neg notEnd]
    let f := pathAt (k.φ r.pivot) (k.pad i) (k.φ r.center)
    have trueChain : ∀ j, j<(k.pad i).length+1 →
        f j<f (j+1) ∧ parent (k.front i) (f (j+1))=f j := by
      intro j bound
      have z := e.centralSteps short j (Nat.le_of_lt_succ bound)
      exact ⟨z.1,z.2.2⟩
    have depth := successive_depth_formula trueChain _ (Nat.le_refl _)
    have low : f 0=k.φ r.pivot := rfl
    have high : f ((k.pad i).length+1)=k.φ r.center := by simp [f]
    rw [low,high] at depth
    unfold jsWidth pyActualDepth
    change H (parent (k.front i)) (k.φ r.center) - H (parent (k.front i)) (k.φ r.pivot) = _
    omega

end JsOrdinary030
#print axioms JsOrdinary030.count_completed_cell
#print axioms JsOrdinary030.right_loop_exact
#print axioms JsOrdinary030.outgoing_loop_exact

#print axioms JsOrdinary030.final_loop_exact
