import Translator030

namespace Productive030
open IBLP IBLP.WF030
open MatrixStep030

theorem productive {X : Diagram} (p : Path D X) (nz : 0<(active X).pivot)
    (m i : Nat) (lo : (active X).pivot≤i) (hi : i<X.length)
    (big : 1<(line X i).period) : (Block.mk X m).WellFilled i (line X i) := by
  let k := Block.mk X m
  let r := line X i
  have s := sound030.ofPath p
  have ip : 0<i := by omega
  have sh : Shape r i := s.rows i ip (by omega)
  have mem : r∈X := by
    obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ip)
    change line X i∈X
    rw [e, MatrixCodec030.line_at_succ (by omega)]
    exact List.getElem_mem (by omega)
  have sz : 2≤r.count := by
    rcases IndexBridge.true_layout p r mem with h|h
    · have t := h.1
      change 1<r.period at big
      omega
    · exact h.1
  have front := sound030.ofPath (front_reached p nz m i lo hi)
  have end_le {a b c : Nat} (h : Cell r a b c) : k.φ b≤(k.front i).length := by
    have f := fullPath030 p nz m i lo hi h
    have gg := f.steps (k.fill i c).length (Nat.le_refl _)
    dsimp only at gg
    rw [pathEnd] at gg
    exact gg.2.1
  refine ⟨⟨setup p nz m,lo,hi,rfl,⟨sh,big,sz⟩⟩,?_,?_,?_⟩
  · intro a b c h
    rw [(fullPath030 p nz m i lo hi h).all,inner,List.pairwise_reverse]
    exact insideSorted front.rows (end_le h) _ _
  · intro a b c h z occurs
    rw [(fullPath030 p nz m i lo hi h).all,inner,List.mem_reverse] at occurs
    exact insideBounds front.rows (end_le h) _ _ occurs
  · intro a b c h active
    have f := (fullPath030 p nz m i lo hi h).width active
    exact ⟨f.1,Nat.le_of_eq f.2⟩

theorem window_full {X : Diagram} (p : Path D X) (nz : 0<(active X).pivot)
    (m i : Nat) (lo : (active X).pivot≤i) (hi : i<X.length)
    (big : 1<(line X i).period) :
    ∀ b∈((Block.mk X m).full i).marks, Interior ((Block.mk X m).full i) b := by
  let k := Block.mk X m
  let r := line X i
  have w := productive p nz m i lo hi big
  intro b occurs
  obtain ⟨x,y,c,cells,above,_,j,within,eq⟩ := w.marked occurs
  have w' := w.col cells within
  rw [←eq]
  apply w'.interior
  rw [w.head]
  apply Nat.lt_of_lt_of_le _ (Nat.le_add_right _ _)
  exact w.tight (w.shape.dstMem w.shape.posCount)
    (List.mem_of_mem_drop (cells.right w.shape.toShape)) above

theorem window_full_all {X : Diagram} (p : Path D X) (nz : 0<(active X).pivot)
    (m i : Nat) (lo : (active X).pivot≤i) (hi : i<X.length) :
    ∀ b∈((Block.mk X m).full i).marks, Interior ((Block.mk X m).full i) b := by
  let r := line X i
  have ip : 0<i := by omega
  have mem : r∈X := by
    obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ip)
    change line X i∈X
    rw [e, MatrixCodec030.line_at_succ (by omega)]
    exact List.getElem_mem (by omega)
  rcases IndexBridge.true_layout p r mem with ⟨_,blank⟩|⟨low,period,_⟩
  · have z := setup p nz m
    have out := z.blank lo hi blank
    have no := z.noMarks lo hi blank
    rw [out,no]
    intro b l
    exact False.elim (List.not_mem_nil l)
  · exact window_full p nz m i lo hi (by change 1<r.period;omega)

#print axioms Productive030.window_full_all
#print axioms Productive030.productive
#print axioms Productive030.window_full
end Productive030
