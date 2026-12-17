import PullStackBridge

namespace RawColumnBridge
open IBLP IBLP.WF030 RawStackBridge PullStackBridge

def encodeColumn (P : Nat → Nat) (farToNear : List Nat) : List Nat :=
  match farToNear.reverse with
  | [] => []
  | a::rest => H P a::rest.map (fun x => H P x+1)

def lookupFar (live : List Nat) : List Nat → Option (List Nat)
  | [] => some []
  | 0::_ => none
  | (j+1)::tail => do
    let z ← live[j]?
    let prev ← lookupFar live tail
    return z::prev

/-- Reads the logical content of the JS tree() loop at one column;
the accumulated index-order side conditions are proved separately. -/
def pickFromColumn (stack : List Nat) : List Nat → Option (List Nat)
  | [] => none
  | h::far => do
    let par ← stack[h]?
    let rest ← lookupFar stack far
    return (par::rest).reverse

theorem lookupFarFromRaw {P : Nat → Nat} {top : Nat} {xs : List Nat}
    (h : ∀ x∈xs, RawStackBridge.Anc P x top) :
    lookupFar (live P top) (xs.map (fun x => H P x+1))=some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := ancestor_live_at (h x (by simp))
    simp [lookupFar,hx,ih (fun y e => h y (by simp [e]))]

theorem encode_then_tree {P : Nat → Nat} {top : Nat} {xs : List Nat}
    (non : xs≠[])
    (h : ∀ x∈xs, RawStackBridge.Anc P x top) :
    pickFromColumn (live P top) (encodeColumn P xs)=some xs := by
  cases rev : xs.reverse with
  | nil =>
    have e := congrArg List.reverse rev
    simp at e
    exact False.elim (non e)
  | cons a as =>
    have nh : ∀ x∈a::as, RawStackBridge.Anc P x top := by
      intro x mem
      rw [← rev,List.mem_reverse] at mem
      exact h _ mem
    have h1 := ancestor_live_at (nh a (by simp))
    have h2 := lookupFarFromRaw (P:=P) (top:=top) (xs:=as) (by
      intro x e; exact nh x (by simp [e]))
    rw [encodeColumn,rev,pickFromColumn,h1]
    simp only [h2]
    change some ((a::as).reverse) = some xs
    rw [← rev,List.reverse_reverse]

theorem ascending_address_depth {P : Nat → Nat} {top : Nat} {xs : List Nat}
    (strict : xs.Pairwise (·<·))
    (h : ∀ x∈xs, RawStackBridge.Anc P x top) :
    (xs.map (H P)).Pairwise (·<·) :=
  List.pairwise_map.mpr (strict.imp_of_mem (fun {a b} am bm lt =>
    same_depth_at_most (h a am) (h b bm) lt))

def selected (r : Line) := r.minPt :: r.rights.dropLast

def projectColumn (X : Diagram) (r : Line) := encodeColumn (parent X) (selected r)

theorem selected_length {r : Line} {i : Nat} (h : Shape r i) :
    (selected r).length = r.count := by
  have pos := h.posCount
  simp [selected,h.rightLen]
  omega

theorem selected_in_native {r : Line} {i : Nat} (h : Shape r i) :
    selected r ⊆ r.pts := by
  intro x hx
  simp only [selected,List.mem_cons] at hx
  rcases hx with rfl|e
  · exact h.minMem
  · exact List.mem_of_mem_drop ((List.dropLast_prefix _).subset e)

/-- The native image coordinate vector includes self as its final
entry, exactly like JS `K[i].slice(1).concat(i)`. -/
theorem decoder_right_list {r : Line} {i : Nat} (h : Shape r i) :
    (selected r).tail ++ [i] = r.rights := by
  have e := h.rightLast
  obtain ⟨l,rl⟩ := getLastHead e
  simp [selected,rl]

def rightBand (k : Block) (i : Nat) :=
  (List.range (k.row i).count).flatMap (k.segment i)

def jsOutgoing (k : Block) (i j : Nat) : List Nat :=
  k.φ (k.row i).minPt :: ((rightBand k i).dropLast ++ List.range' (k.φ i) j)

theorem band_has_native_self {k : Block} {i : Nat}
    (old : Shape (k.row i) i) (h : k.Hit i) :
    (rightBand k i).getLast?=some (k.φ i) := by
  have pos := old.posCount
  have e : (k.row i).count=(k.row i).count-1+1 := by omega
  unfold rightBand
  rewrite [e,List.range_succ,List.flatMap_append,List.flatMap_singleton]
  have eq : k.segment i ((k.row i).count-1)=[k.φ i] := by
    unfold Block.segment
    rw [h.lastEmpty,old.dstEnd]
    rfl
  rw [eq,List.getLast?_append]
  rfl

theorem rightBand_old_self {k : Block} {i : Nat}
    (old : Shape (k.row i) i) (h : k.Hit i) :
    rightBand k i=(rightBand k i).dropLast++[k.φ i] := by
  obtain ⟨l,e⟩ := getLastHead (band_has_native_self old h)
  simp [e]

theorem members_pick_eq {k : Block} {i j : Nat}
    (old : Shape (k.row i) i) (h : k.Hit i)
    (range : j≤(k.pad i).length) :
    selected (k.rowAt i j) = jsOutgoing k i j := by
  unfold selected jsOutgoing
  rw [h.nativeMin j range,h.member j range]
  change _ :: (rightBand k i ++ List.range' (k.φ i+1) j).dropLast = _
  congr 1
  if jz : j=0 then
    simp [jz]
  else
    conv => lhs; arg 1; arg 1; rw [rightBand_old_self old h]
    rw [List.append_assoc]
    change (_ ++ List.range' (k.φ i) (j+1)).dropLast = _
    rw [List.range'_1_concat,← List.append_assoc,List.dropLast_concat]
    
theorem exact_family_member_selected {X : Diagram} (p : Path D X)
    (nz : 0<(active X).pivot) (m i : Nat) (lo : (active X).pivot≤i) (hi : i<X.length)
    {j : Nat} (h : j≤((Block.mk X m).pad i).length) :
    selected ((Block.mk X m).rowAt i j) = jsOutgoing ⟨X,m⟩ i j := by
  have sh : Shape (line X i) i := (sound030.ofPath p).rows i (by omega) (by omega)
  exact members_pick_eq sh (allFills030 p nz m i lo hi) h

end RawColumnBridge
#print axioms RawColumnBridge.encode_then_tree
#print axioms RawColumnBridge.decoder_right_list

#print axioms RawColumnBridge.exact_family_member_selected
