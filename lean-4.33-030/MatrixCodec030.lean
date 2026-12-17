import MatrixBase030
import IndexBridge

namespace MatrixCodec030
open IBLP IBLP.WF030 RawColumnBridge PullStackBridge RawStackBridge

def SizeOK (X : Diagram) :=
  ∀ i, 0<i → i≤X.length → (line X i).count=1 → (line X i).period=1

theorem line_at_succ {X : Diagram} {j : Nat} (h : j<X.length) :
    line X (j+1)=X[j] := by
  rw [line,Nat.add_sub_cancel,List.getElem?_eq_getElem h,Option.getD_some]

theorem zero_father (X : Diagram) : parent X 0 = parent X 1 := rfl

theorem selected_parent {r : Line} {n : Nat} (h : Shape r n)
    (good : r.count=1 → r.period=1) : (selected r).getLast?=some r.father := by
  by_cases c : r.count=1
  · obtain ⟨l,rr⟩ := getLastHead h.rightLast
    have z : l=[] := by
      have t := h.rightLen
      rw [rr,c] at t
      simp at t
      simpa using t
    have e : r.father=r.minPt := by
      unfold Line.father Line.minPt
      congr
      have s := h.sum
      have g := good c
      omega
    simp [selected,rr,z,e]
  · obtain ⟨l,rr⟩ := getLastHead h.rightLast
    have ne : l≠[] := by
      intro q
      have u := h.rightLen
      simp [rr,q] at u
      omega
    have eq := List.dropLast_concat_getLast ne
    have f : r.father=l.getLast ne :=
      h.beforeLast (by
        rw [rr]
        exact (congrArg (· ++ [n]) eq.symm).trans (List.append_assoc _ _ _))
    rw [selected,rr,List.dropLast_concat,f]
    simpa [List.getLast?_eq_some_getLast ne] using
      (List.getLast?_cons_of_ne_nil (x:=r.minPt) ne)

theorem Kp_physical_of_size {X : Diagram} (s : Sound X) (good : SizeOK X) :
    Kp (physical X) = parent X := by
  funext i
  unfold Kp physical parent line
  rw [List.getElem?_map]
  by_cases e : i-1<X.length
  · rw [List.getElem?_eq_getElem e]; simp only [Option.map_some,Option.getD_some]
    have f : X[i-1]=line X (i-1+1) := (line_at_succ e).symm
    have g := selected_parent (s.rows (i-1+1) (by omega) (by omega))
      (good (i-1+1) (by omega) (by omega))
    rw [←f] at g
    rw [g]
    rfl
  · rw [List.getElem?_eq_none (by omega)]
    rfl

theorem anc_prefix_raw {X Y : Diagram} {x y : Nat} (pref : X <+: Y)
    (a : IBLP.WF030.Anc X x y) : RawStackBridge.Anc (parent Y) x y := by
  induction a with
  | refl => exact .refl
  | @step j dec cap prev ih =>
    have pos : 0<j := by omega
    have eq : parent Y j = (line X j).father := by
      simp only [parent,lineInitial pref cap pos]
    exact .step (by rwa [eq]) (by rwa [eq])

theorem SoundPrefixFather {X : Diagram} (s : Sound X) {j : Nat} (h : j<X.length) :
    RawStackBridge.Anc (parent X) (line X (j+1)).father j := by
  exact anc_prefix_raw (List.take_prefix j X) (s.prevAnc j h)

theorem old_raw_on_father {X : Diagram} (s : Sound X) {j x : Nat} (h : j<X.length)
    (mem : x∈(line X (j+1)).pts) (lt : x<j+1) :
    RawStackBridge.Anc (parent X) x (line X (j+1)).father := by
  have p := List.take_prefix (j+1) X
  have te := (s.prefix p).tether
  rw [Tether,List.take_succ_eq_append_getElem h,lastLine,List.dropLast_concat,
      List.length_append,List.length_singleton,List.length_take,
      Nat.min_eq_left (Nat.le_of_lt h),←line_at_succ h] at te
  exact anc_prefix_raw (List.take_prefix j X) (te x mem lt)

theorem center_ancestor {X : Diagram} (s : Sound X) {j : Nat} (h : j<X.length) :
    let r := line X (j+1)
    RawStackBridge.Anc (parent X) r.center (j+1) := by
  let r := line X (j+1)
  have sh : Shape r (j+1) := s.rows (j+1) (by omega) h
  change RawStackBridge.Anc (parent X) r.center (j+1)
  have mem : r.center∈r.pts := r.idxMem sh.within
  have le := sh.bounded mem
  by_cases eq : r.center=j+1
  · rw [eq]; exact .refl
  · exact .step sh.left (old_raw_on_father s h mem (by omega))

theorem decodePair_exact_of_size {X : Diagram}
    (p : Path D X) (good : SizeOK X) {i : Nat} (lo : 0<i) (hi : i≤X.length) :
    decodePair (physical X) i =
      ((List.range ((line X i).count+1)).map (line X i).atN, (line X i).rights) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt lo)
  have s := sound030.ofPath p
  have jlt : j<X.length := hi
  have E := line_at_succ jlt
  let r := line X (j+1)
  have sh : Shape r (j+1) := s.rows (j+1) (by omega) hi
  have code : (physical X)[j]?.getD []=selected r := by
    simp [physical,List.getElem?_eq_getElem jlt,r,E]
  unfold decodePair
  simp only [Nat.succ_sub_one]
  rw [code,Kp_physical_of_size s good, selected_length sh,decoder_right_list sh]
  have edges : ∀ u, u<r.count → r.atN u<r.atN (u+1) ∧
      parent X (r.atN (u+1))=r.atN u := by
    intro u hu
    exact ⟨sh.strictly (by omega) (by have := sh.within; omega),oldEdges030 p j jlt u hu⟩
  have eq := PairWalk.source_pairs_exact edges (center_ancestor s jlt)
  change ((PairWalk.jsSources (parent X) (r.atN 0) r.count (j+1)).getD [],_) = _
  rw [eq]
  rfl

theorem sizeOK030 {X : Diagram} (p : Path D X) : SizeOK X := by
  intro i lo hi c
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt lo)
  have lt : j<X.length := hi
  change (line X (j+1)).count=1 at c
  have mem : line X (j+1)∈X := by rw [line_at_succ lt];exact List.getElem_mem lt
  rcases IndexBridge.true_layout p _ mem with ⟨h,_⟩|⟨b,_,_⟩
  · exact h
  · omega

theorem Kp_physical {X : Diagram} (p : Path D X) : Kp (physical X) = parent X :=
  Kp_physical_of_size (sound030.ofPath p) (sizeOK030 p)

theorem decodePair_exact {X : Diagram} (p : Path D X) {i : Nat} (lo : 0<i) (hi : i≤X.length) :
    decodePair (physical X) i =
      ((List.range ((line X i).count+1)).map (line X i).atN, (line X i).rights) :=
  decodePair_exact_of_size p (sizeOK030 p) lo hi

#print axioms MatrixCodec030.Kp_physical
#print axioms MatrixCodec030.decodePair_exact
#print axioms MatrixCodec030.decodePair_exact_of_size
end MatrixCodec030
