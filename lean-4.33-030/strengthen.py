#!/usr/bin/env python3
"""Produce the genuine DEN2 030 extension from hzyhhzy/laver-table-results at
d736642700645d84b608f9cf264a91f80889d543, iblp/030/lean/IBLP030.lean .
No operational rule is changed. Only the proof predicate and its derivations
carry additional information.
"""
import hashlib, pathlib
raw = pathlib.Path('IBLP030.lean').read_bytes()
assert hashlib.sha256(raw).hexdigest() == '28b8869f9dbaaa5b11a345910c929b152cf422ac64396d96023313d407ccc146'
lines = [''] + raw.decode().splitlines(keepends=True)
orig = list(lines)
def get(i,j):
    return ''.join(orig[i:j+1])
def cut(i, j):
    for k in range(i,j+1): lines[k]=''
    return get(i,j)
def replace(i, a, b):
    assert a in lines[i], (i,a,lines[i])
    lines[i]=lines[i].replace(a,b)
def indent(q):
    return ''.join('  '+t for t in q.splitlines(keepends=True))
earlier = (cut(6197,6201) + cut(11019,11021) + cut(6210,6213) +
           'namespace Block\n' + cut(6221,6236) + cut(6684,6684) + cut(11240,11240)
           + cut(6252,6253))
early_proof = """
/-- Every non-final cell corresponds to a genuine old father edge and to
    the ENTIRE new father path. In particular, inserted entries cannot be
    merely an arbitrary increasing subsequence of this path. -/
structure RawPull (k : Block) (i x y b : Nat) : Prop where
  old : (line k.X y).father=x
  all : k.fill i b=inner (k.front i) (k.φ x) (k.φ y)
  steps : ∀ j, j≤(k.fill i b).length →
    let p := pathAt (k.φ x) (k.fill i b) (k.φ y)
    p j<p (j+1) ∧ p (j+1)≤(k.front i).length ∧
    (line (k.front i) (p (j+1))).father=p j
  width : k.fill i b≠[] → k.P≤b ∧ (k.fill i b).length=(k.pad b).length

"""
early_proof += cut(6254,6260) + """
  pull : ∀ ⦃x y b⦄, Cell (k.row i) x y b → k.RawPull i x y b

end Block

def Accurate (X : Diagram) := 0<(active X).pivot →
  ∀ m i, (active X).pivot≤i → i<X.length → (Block.mk X m).Hit i

"""
lines[3096]=earlier+early_proof+lines[3096]
lines[6214]+='variable (k : Block)\n'
lines[3097]+='      (sync : Accurate X)\n'
lines[3104]+='theorem Sound.accurate (s : Sound X) : Accurate X := by cases s; assumption\n'
replace(3111,'_ sub','_ _ sub')
replace(3123,'_ ih','_ _ ih')
replace(3129,'(fun e => (e rfl).elim)','(fun _ _ _ _ hi => (Nat.not_lt_zero _ hi).elim) (fun e => (e rfl).elim)')
lines[3135]+='    (sync : Accurate X)\n'
replace(3139,' ?_', ' sync ?_')
replace(3144,' ?_', ' sync ?_')
replace(14427,'allowed sub','allowed sync sub')
replace(14432,'allowed sub','allowed sync sub')
ind=indent(get(9005,9014))
cut(8996,9014)
lines[8996]='''  have reach : 0<r.pivot → ∀ n, ∃ t, Previous s r n t ∧ Gamma b t := by
    intro p n
'''+ind+get(8996,8997).replace('?_,a.indexed','?_ ?_,a.indexed')+'''  · intro p m i lo hi
    rw [lastLine] at p
    obtain ⟨t,prev,_⟩ := reach p (m+1)
    cases prev with
    | step h =>
      have u : i≤s.raw.length := by simpa using (Nat.le_of_lt_succ (show i<s.raw.length+1 from by simpa using hi))
      exact h.hits i lo u
  · rw [lastLine]
    intro p m _
    obtain ⟨t,u,h⟩ := reach p m
    have z := h.sound
    rwa [u.raw] at z
'''
lines[14336]='''    (fun _ => D_ready.permit D_rows) (by
      intro _ m i lo hi
      obtain ⟨s,h⟩ := rootBlocks m
      exact h.hits i lo (show i≤5 from by change i<6 at hi; omega))
    (fun _ m _ => (expansions m).sound)
'''

# Move the prefix-extension lemma (independent of the subsequent development).

lines[10531] += '\nnamespace IBLP\nopen WF030\nvariable {x y : Nat}\n'+cut(10906,10920)+'end IBLP\n'
lines[10556]+='''
theorem RawPull.make {x y b : Nat} (f : s.raw <+: k.X)
    (g : t.raw <+: k.front i) (rows : Rows t.raw) (e : s.edge x y)
    (arc : t.Arc (k.φ x) (k.fill i b) (k.φ y))
    (width : k.fill i b≠[] → k.P≤b ∧ (k.fill i b).length=(k.pad b).length) :
    k.RawPull i x y b := by
  refine ⟨?_,?_,?_,width⟩
  · rw [lineInitial f (s.bounded e.right) (Nat.lt_of_le_of_lt (Nat.zero_le _) e.lt)]
    exact e.qeq
  · rw [extendInner g rows (t.bounded arc.right),arc.calcInner]
  · intro j l
    have edge := arc.step l
    have lt := edge.lt
    have cap := t.bounded edge.right
    exact ⟨lt, Nat.le_trans cap g.length_le, by
      rw [lineInitial g cap (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)]
      exact edge.qeq⟩

'''
replace(10561,') : k.Hit i',')\n    (sync : ∀ ⦃x y b⦄, Cell (k.row i) x y b → k.RawPull i x y b) : k.Hit i')
lines[10577]+='  · exact sync\n'
replace(10580,'(nil : r.marks=[]) :','(nil : r.marks=[])\n    (flat : ∀ ⦃x y b⦄, Cell r x y b → s.edge x y ∧ s.slot y≠0) :')
replace(10591,'m.center sh)','m.center sh) (by\n      intro x y b c\n      rw [v] at c\n      obtain ⟨edge,blue⟩ := flat c\n      have empty : k.fill s.nxt b=[] := by simp [fill,p.noMarks a h marks]\n      apply RawPull.make (t:=t) (p.sub.trans (List.dropLast_prefix _)) (by rw [←p.raw];exact List.prefix_refl _) p.out.rows edge\n      · rw [empty];exact .single (p.edge edge (p.short edge blue))\n      exact fun w => (w empty).elim)')
lines[10633]=lines[10633].rstrip()+''' (by
    rintro x y c ⟨j,w,_⟩
    change j+1<1 at w
    omega)
'''
lines[10683]=lines[10683].rstrip()+''' (by
    rintro x y c ⟨j,w,rfl,rfl,rfl⟩
    change j+1<2 at w
    have : j=0 := by omega
    subst j
    exact ⟨u.edge,show s.slot s.tip≠0 from by rw [u.slot]; decide⟩)
'''
replace(11493,') : k.Hit n',')\n    (sync : ∀ ⦃x y b⦄, Cell r x y b → k.RawPull n x y b) : k.Hit n')
lines[11502]+='  · rw [p.row];exact sync\n'
lines[11898]=lines[11898].rstrip()+''' (by
    intro x y z c
    apply RawPull.make (t:=t) (d.got.sub.trans (List.dropLast_prefix _)) (by rw [←d.got.raw];exact List.prefix_refl _) d.got.out.rows (d.work.edge c)
    · rw [d.fill c];exact d.got.path (d.work.edge c)
    rw [d.fill c]
    intro h
    obtain ⟨a,b,e⟩ := d.wide c h
    have p := d.got.old e
    have q := (d.work.red c a).2
    exact ⟨(p.rayWidth q b).1,(p.rayPad q b).symm⟩)
'''
lines[13554]=lines[13554].rstrip()+''' (by
      intro x y b cell
      have edge : s.edge x y := by
        rcases (d.cell le).mp cell with ⟨rfl,rfl,rfl⟩|⟨j,q,rfl,rfl,rfl⟩
        · exact d.edge
        exact d.central _ (by omega)
      apply RawPull.make (t:=t) (d.got.sub.trans (List.dropLast_prefix _)) (d.plate i) d.got.out.rows edge
      · rcases (d.cell le).mp cell with ⟨rfl,rfl,rfl⟩|⟨j,q,rfl,rfl,rfl⟩
        · rw [d.startEmpty le];exact .single d.startEdge
        rw [d.fill le q prev,(rest _ q).2];exact d.got.path (d.central _ (by omega))
      intro n
      rcases (d.cell le).mp cell with ⟨rfl,rfl,rfl⟩|⟨j,q,rfl,rfl,rfl⟩
      · exact (n (d.startEmpty le)).elim
      rw [d.fill le q prev];exact ⟨d.high _,rfl⟩)
'''

lines[14287]=lines[14287].rstrip()+''' (by
  rintro x y b ⟨j,q,rfl,rfl,rfl⟩
  change j+1<2 at q
  have : j=0 := by omega
  subst j
  change k.RawPull 5 2 3 4
  have m := h.noMarks h.scan.lo h.scan.hi (by rw [h.row];rfl)
  have empty : k.fill 5 4=[] := by simp [fill,m]
  refine ⟨by rw [h.root];rfl, ?_, ?_, fun w => (w empty).elim⟩
  · rw [empty,h.front,h.fixed2,h.fixed3,(Board.Arc.single h.pool.edge).calcInner]
  · intro j l
    rw [empty] at l
    have z : j=0 := by simpa using l
    subst j
    rw [empty,h.front,h.fixed2,h.fixed3]
    exact ⟨h.pool.edge.lt,s.bounded h.pool.edge.right,h.pool.edge.qeq⟩)
'''
lines[14356]='''
theorem allFills030 {X : Diagram} (p : Path D X) : Accurate X :=
  (sound030.ofPath p).accurate

theorem fullPath030 {X : Diagram} (p : Path D X) (nz : 0<(active X).pivot)
    (m i : Nat) (lo : (active X).pivot≤i) (hi : i<X.length)
    {x y b : Nat} (c : Cell (line X i) x y b) : (Block.mk X m).Pull i x y b :=
  (allFills030 p nz m i lo hi).pull c

#print axioms allFills030
#print axioms fullPath030
''' + lines[14356]


# Every written point is on its old physical father-chain, not merely
# numerically less than the father.
lines[3096]='''
inductive Anc (X : Diagram) (x : Nat) : Nat → Prop where
  | refl (h : x≤X.length) : Anc X x x
  | step {y : Nat} (lt : (line X y).father<y) (cap : y≤X.length)
      (pre : Anc X x (line X y).father) : Anc X x y

def Tether (X : Diagram) :=
  ∀ x∈(active X).pts, x<X.length → Anc X.dropLast x (active X).father

''' + lines[3096]
replace(3096,'end Block','''  advance : k.front i++[native (k.φ i) (k.full i) (k.pad i) 0] <+: expand k.X (k.m+1)
  baseFather : (native (k.φ i) (k.full i) (k.pad i) 0).father=(k.full i).father
  visible : ∀ ⦃x y b⦄, Cell (k.row i) x y b → ∀ j, j≤(k.fill i b).length →
    Cell (native (k.φ i) (k.full i) (k.pad i) 0)
      (pathAt (k.φ x) (k.fill i b) (k.φ y) j)
      (pathAt (k.φ x) (k.fill i b) (k.φ y) (j+1)) (k.φ b+j)

structure Pull (k : Block) (i x y b : Nat) : Prop extends k.RawPull i x y b where
  live : ∀ j, j≤(k.fill i b).length → Anc (k.front i) (k.φ b+j) (k.full i).father
  left : Anc (k.front i) (k.φ x) (k.full i).father
  right : Anc (k.front i) (k.φ y) (k.full i).father

end Block''')
lines[3097]+='      (attached : Tether X)\n'
lines[3104]+='theorem Sound.tether (s : Sound X) : Tether X := by cases s; assumption\n'
replace(3111,'_ sub','_ _ sub')
replace(3123,'_ ih','_ _ ih')
replace(3129,'(fun e => (e rfl).elim)','(fun _ _ hi => (Nat.not_lt_zero _ hi).elim) (fun e => (e rfl).elim)')
lines[3135]+='    (attached : Tether X)\n'
replace(3139,' sync ?_', ' sync attached ?_')
replace(3144,' sync ?_', ' sync attached ?_')
replace(14427,'sync sub','sync attached sub')
replace(14432,'sync sub','sync attached sub')
lines[8990]+='''
theorem Board.Stem.ancestor (w : s.Stem) (a : s.on i) (z : s.on j) (le : i≤j) :
    Anc s.raw i j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rcases Nat.eq_or_lt_of_le le with e|l
    · subst j;exact .refl (s.bounded a)
    have e := w.parent z (by omega)
    exact .step e.lt (s.bounded z) (ih _ e.lt e.left (w.tight e a l))

def Held (s : Board) (r : Line) :=
  r.father=s.tip ∧ ∀ x∈r.pts, x<s.raw.length+1 → s.on x

theorem Held.tether (a : Held s r) (w : s.Stem) : Tether (s.raw++[r]) := by
  rw [Tether,lastLine,List.dropLast_concat,List.length_append,List.length_singleton,a.1]
  intro x m h
  exact w.ancestor (a.2 x m h) w.top (w.max (a.2 x m h))
'''
replace(8992, '(g : Gamma b s)','(g : Gamma b s) (held : Held s r)')
replace(8996,'?_ ?_,a.indexed','?_ (held.tether w.toStem) ?_,a.indexed')
replace(9568,'s) : Complete','s) (held : Held s r) : Complete')
replace(9569,'.single g (','.single g held (')
replace(9655,'.single g (','''.single g ⟨rfl,by
    intro x m l
    rcases List.mem_cons.mp m with rfl|q
    · exact g.live.top
    exact (Nat.ne_of_lt l (List.mem_singleton.mp q)).elim⟩ (''')
replace(9866,'(usual : Usual s r)','(usual : Usual s r) (held : Held s r)')
replace(9869,'usual.single g','usual.single g held')
replace(9879,') big', ''') ⟨rfl, by
      intro x m l
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl
      · exact e.left
      · exact e.right
      exact (Nat.lt_irrefl _ l).elim⟩ big''')
replace(11602,'.single g','.single g ⟨d.parent,d.refs⟩')
replace(14336, '    (fun _ m _ =>', '''    (by
      intro x m h
      change x∈[4,5,6] at m
      change x<6 at h
      change Anc B x 5
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl
      · exact .step (by decide) (by decide) (.refl (by decide))
      · exact .refl (by decide)
      · omega)
    (fun _ m _ =>''')

lines[10531]+='\nnamespace IBLP\nopen WF030\n'+cut(12451,12456)+'\n'+get(12000,12004)+cut(12005,12016)+'end FamilyData\nend IBLP\n'
lines[10531]+='''
namespace IBLP.WF030.Cell
variable {r z : Line} {n x y b : Nat} {f : Nat → Nat}
variable (p : Cell r x y b) (h : Shape r n)
include p h
'''+cut(11089,11093)+'''
end IBLP.WF030.Cell
'''
lines[10556]+='''
theorem SetUp.advanceHead (p : k.SetUp) (a : k.P≤i) (z : i<k.X.length) :
    k.front i++[native (k.φ i) (k.full i) (k.pad i) 0] <+: expand k.X (k.m+1) := by
  rw [←p.finish]
  apply List.IsPrefix.trans (l₂:=k.done i)
  · rw [p.split a,groupEq,familyAll,List.range_eq_range',List.range'_succ,List.map_cons]
    exact ⟨_,by rw [List.append_assoc]; rfl⟩
  exact p.prior (Nat.le_succ_of_le a) (by omega)
'''
replace(10557,'(a : k.P≤i) (pad','(a : k.P≤i) (hi : i<k.X.length) (blank : (k.row i).marks=[]) (pad')
replace(10590,'p.emptyHit a z','p.emptyHit a h marks z')
lines[10577]+='''  · exact p.advanceHead a hi
  · rw [pad,nativeEmpty]
  · intro x y b c j hj
    have empty : k.fill i b=[] := by simp [fill,p.noMarks a hi blank]
    rw [empty] at hj
    have z : j=0 := by simpa using hj
    subst j
    rw [empty,pad,nativeEmpty,p.blank a hi blank]
    exact c.mapped (p.rows _ (Nat.lt_of_lt_of_le p.pos a) (Nat.le_of_lt hi)) (p.mapped a hi)
'''
lines[11502]+='''  · exact p.advanceHead p.lo p.hi
  · exact h.father
  · rw [p.row]
    intro x y b cell j l
    exact h.baseCell.mpr (p.col cell l)
'''

replace(14356,'theorem fullPath030', '''theorem Cell.ancestors {Y : Diagram} {r : Line} {x y b : Nat}
    (c : Cell r x y b) (s : Sound (Y++[r])) :
    Anc Y x r.father ∧ Anc Y y r.father ∧ Anc Y b r.father := by
  have shape : Shape r (Y.length+1) := by
    have q := s.rows.top (show 0<(Y++[r]).length by simp)
    simpa only [lastLine,List.length_append,List.length_singleton] using q
  have tether := s.tether
  rw [Tether,lastLine,List.dropLast_concat,List.length_append,List.length_singleton] at tether
  obtain ⟨i,l,rfl,rfl,rfl⟩ := c
  have := shape.within
  exact ⟨tether _ (r.idxMem (by omega)) (shape.beforeEnd (by omega)),
    tether _ (r.idxMem (by omega)) (shape.beforeEnd (by omega)),
    tether _ (shape.dstMem (by omega)) (shape.dstOld l)⟩

theorem Sound.expanded {X : Diagram} (s : Sound X) (nz : 0<(active X).pivot) (m : Nat) :
    Sound (expand X (m+1)) := by
  have p := s.next (m+2)
  rw [op,if_neg (by omega),if_neg (by omega)] at p
  exact p

theorem fullPath030''')
replace(14356,'  (allFills030 p nz m i lo hi).pull c','''  by
    let k := Block.mk X m
    have h := allFills030 p nz m i lo hi
    have s := ((sound030.ofPath p).expanded nz m).prefix h.advance
    refine ⟨h.pull c, ?_, ?_, ?_⟩
    · intro j l
      rw [←h.baseFather]
      exact ((h.visible c j l).ancestors s).2.2
    · rw [←h.baseFather]
      exact ((h.visible c 0 (Nat.zero_le _)).ancestors s).1
    · rw [←h.baseFather]
      have q := ((h.visible c _ (Nat.le_refl _)).ancestors s).2.1
      rwa [pathEnd] at q''')


# Strengthen the game-side Proper condition under genuine prunes, pushes,
# single-row additions and whole retained staircases.
replace(3096,'def Tether (X : Diagram)', '''theorem Anc.trans {X : Diagram} {x y z : Nat} (h : Anc X x y) (k : Anc X y z) :
    Anc X x z := by
  induction k with
  | refl => exact h
  | step lt cap _ ih => exact .step lt cap ih

def PreorderOK (X : Diagram) := Anc X.dropLast (active X).father X.dropLast.length

def Tether (X : Diagram)''')
replace(3096,'/-- Every non-final cell',cut(12039,12039)+'''
def segment (k : Block) (i a : Nat) :=
  List.range' (k.φ ((k.row i).dst a)) ((k.fill i ((k.row i).dst a)).length+1)

/-- Every non-final cell''')
replace(3096,'structure Pull (k : Block)', '''  member : ∀ j, j≤(k.pad i).length →
    (k.rowAt i j).rights = (List.range (k.row i).count).flatMap (k.segment i) ++ List.range' (k.φ i+1) j
  lastEmpty : k.fill i ((k.row i).dst ((k.row i).count-1))=[]
  first : (k.full i).minPt=k.φ (k.row i).minPt
  father : (k.full i).father=k.φ (k.row i).father+(k.fill i (k.row i).father).length
  countStep : k.φ (i+1) = k.φ i+(k.pad i).length+1
  nextFather : ∀ j, j+1≤(k.pad i).length → (k.rowAt i (j+1)).father=k.φ i+j
  nativeMin : ∀ j, j≤(k.pad i).length → (k.rowAt i j).minPt=k.φ (k.row i).minPt

structure Pull (k : Block)''')
lines[3097]+='      (preorder : PreorderOK X)\n'
lines[3104]+='theorem Sound.preorder (s : Sound X) : PreorderOK X := by cases s; assumption\n'
replace(3111,'_ sub','_ _ sub')
replace(3123,'_ ih','_ _ ih')
replace(3129,'(fun e => (e rfl).elim)','(.refl (Nat.le_refl _)) (fun e => (e rfl).elim)')
lines[3135]+='    (preorder : PreorderOK X)\n'
replace(3139,' attached ?_', ' attached preorder ?_')
replace(3144,' attached ?_', ' attached preorder ?_')
replace(14427,'attached sub','attached preorder sub')
replace(14432,'attached sub','attached preorder sub')
lines[5541]+='  priorTip : Anc s.raw s.tip s.raw.length\n'
for i in (5909,5910):replace(i,'t.covers,t.sound','t.covers,t.sound,t.priorTip')
first,second=lines[8990].split('theorem Board.Stem.ancestor')
moved,rest=second.split('def Held')
lines[8990]=first+'def Held'+rest
lines[6187]='variable {s : Board} {i j : Nat}\n'+'theorem Board.Stem.ancestor'+moved+lines[6187]
replace(8299,'by rw [p.raw];exact w.sound⟩','''by rw [p.raw];exact w.sound,by
    rw [p.raw]
    exact (w.toStem.ancestor p.endAt w.top (w.max p.endAt)).trans w.priorTip⟩''')
replace(8996,'(held.tether w.toStem) ?_', '''(held.tether w.toStem)
      (by rw [PreorderOK,lastLine,List.dropLast_concat,held.1]; exact w.priorTip) ?_''')
replace(10502,'a.sound⟩','''a.sound,by
    have h : (s.add r n).raw.length=(s.add r n).tip := by simp [add,nxt]
    rw [h];exact .refl (Nat.le_of_eq h.symm)⟩''')
replace(10704,'?_,Sound.nil⟩','?_,Sound.nil,.refl (Nat.le_refl _)⟩')
replace(13123,'  exact ⟨g,','''  have leg : ∀ j, j≤m → Anc t.raw s.nxt (s.nxt+j) := by
    intro j h
    induction j with
    | zero => exact .refl (a.tip ▸ t.bounded r.top)
    | succ j ih =>
      have f : (line t.raw (s.nxt+(j+1))).father=s.nxt+j := by
        rw [eq,deckAt _ _ h]
        exact (d.steps _ h).last
      refine .step (by rw [f];omega) ?_ (by rw [f];exact ih (by omega))
      rw [eq,List.length_append,deck_length,nxt];omega
  have prev : Anc t.raw t.tip t.raw.length := by
    have hl : t.raw.length=s.nxt+m := by rw [eq,List.length_append,deck_length,nxt];omega
    rw [a.tip,hl]
    exact leg _ (Nat.le_refl _)
  exact ⟨g,''')
replace(13123,'r,cov,ok.sound','r,cov,ok.sound,prev')
replace(14336,'    (fun _ m _ =>','    (.refl (Nat.le_refl _))\n    (fun _ m _ =>')

lines[10577]+='''  · intro j l
    have z : j=0 := by simpa [pad] using l
    have e (x) : k.fill i x=[] := by simp [fill,p.noMarks a hi blank]
    have src := p.rows _ (Nat.lt_of_lt_of_le p.pos a) (Nat.le_of_lt hi)
    have map := p.mapped a hi
    have f : (k.basic i).rights=(k.row i).rights.map k.φ := by
      rw [Line.rights,Line.rights,map.pts,map.per,List.map_drop]
    subst j
    rw [rowAt,pad,nativeEmpty,p.blank a hi blank,f,src.rightEq]
    have flat (L : List Nat) :
        (L.map (k.row i).dst).map k.φ=L.flatMap (k.segment i) := by
      induction L with
      | nil => rfl
      | cons x xs ih =>
        rw [List.map_cons,List.map_cons,List.flatMap_cons,ih,segment,e]
        rfl
    rw [List.range'_zero,List.append_nil]
    exact flat _
  · simp [fill,p.noMarks a hi blank]
  · rw [p.blank a hi blank,Line.minPt,(p.mapped a hi).val
        (Nat.lt_of_le_of_lt (Nat.zero_le _) (p.rows _ (Nat.lt_of_lt_of_le p.pos a) (Nat.le_of_lt hi)).longer)]
    rfl
  · rw [p.blank a hi blank,(p.mapped a hi).father
        (p.rows _ (Nat.lt_of_lt_of_le p.pos a) (Nat.le_of_lt hi))]
    simp [fill,p.noMarks a hi blank]
  · exact p.step a
  · intro j l; simp [pad] at l
  · intro j l
    have z : j=0 := by simpa [pad] using l
    subst j
    rw [rowAt,pad,nativeEmpty,p.blank a hi blank,Line.minPt,(p.mapped a hi).val
        (Nat.lt_of_le_of_lt (Nat.zero_le _) (p.rows _ (Nat.lt_of_lt_of_le p.pos a) (Nat.le_of_lt hi)).longer)]
    rfl
'''
lines[11502]+='''  · intro j l
    rw [rowAt,h.rights l,p.aligned.right,p.map.count,p.row]
    unfold band
    apply congrArg (fun (xs : List Nat) => xs ++ List.range' (k.φ n+1) j)
    simp only [List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro a mem
    have b := List.mem_range.mp mem
    rw [followers,p.dst b,p.strip b,segment,p.row]
    rfl
  · rw [p.row];exact p.finalEmpty
  · rw [p.row];exact p.first
  · rw [p.row];exact p.father
  · exact p.step p.lo
  · intro j l; exact h.parent l
  · intro j l; rw [rowAt,h.minAt l,p.row,p.first]
'''

replace(14356,'#print axioms allFills030','''
theorem activeCopy030 {X : Diagram} (p : Path D X) (nz : 0<(active X).pivot)
    (m i : Nat) (lo : (active X).pivot≤i) (hi : i<X.length) :
    let k := Block.mk X m
    Anc (k.front i) (k.full i).father (k.front i).length := by
  have h := allFills030 p nz m i lo hi
  have pre := (((sound030.ofPath p).expanded nz m).prefix h.advance).preorder
  rw [PreorderOK,lastLine,List.dropLast_concat,h.baseFather] at pre
  exact pre

theorem Sound.prevAnc {X : Diagram} (s : Sound X) (i : Nat) (h : i<X.length) :
    Anc (X.take i) (line X (i+1)).father i := by
  have a := (s.prefix (List.take_prefix (i+1) X)).preorder
  rw [PreorderOK,List.take_succ_eq_append_getElem h,List.dropLast_concat,
      lastLine,List.length_take,Nat.min_eq_left (Nat.le_of_lt h)] at a
  rw [line,Nat.add_sub_cancel,List.getElem?_eq_getElem h,Option.getD_some]
  exact a

theorem prevAnc030 {X : Diagram} (p : Path D X) (i : Nat) (h : i<X.length) :
    Anc (X.take i) (line X (i+1)).father i :=
  (sound030.ofPath p).prevAnc i h

#print axioms activeCopy030
#print axioms prevAnc030
#print axioms allFills030''')
replace(3096,'def Tether (X : Diagram)', '''def Spine (X : Diagram) :=
  ∀ j, j<(active X).count → (line X ((active X).atN (j+1))).father=(active X).atN j
def Tether (X : Diagram)''')
lines[3097]+='      (spine : Spine X)\n'
lines[3104]+='theorem Sound.spine (s : Sound X) : Spine X := by cases s; assumption\n'
replace(3111,'_ sub','_ _ sub')
replace(3123,'_ ih','_ _ ih')
replace(3129,'(fun e => (e rfl).elim)','(fun _ h => (Nat.not_lt_zero _ h).elim) (fun e => (e rfl).elim)')
lines[3135]+='    (spine : Spine X)\n'
replace(3139,' preorder ?_', ' preorder spine ?_')
replace(3144,' preorder ?_', ' preorder spine ?_')
replace(14427,'preorder sub','preorder spine sub')
replace(14432,'preorder sub','preorder spine sub')
replace(8992,'(held : Held s r)','(held : Held s r) (spine : Spine (s.raw++[r]))')
replace(8996,'exact w.priorTip) ?_', 'exact w.priorTip) spine ?_')
replace(9568,'(held : Held s r)','(held : Held s r) (spine : Spine (s.raw++[r]))')
replace(9569,'.single g held (','.single g held spine (')
replace(9866,'(held : Held s r)','(held : Held s r) (spine : Spine (s.raw++[r]))')
replace(9869,'usual.single g held','usual.single g held spine')
replace(9655,'elim⟩ (fun _ => feedsEqual','''elim⟩ (by
    rw [Spine,lastLine]
    intro j l
    change j<1 at l
    have : j=0 := by omega
    subst j
    change (line (s.raw++[two s.tip (s.raw.length+1)]) (s.raw.length+1)).father=s.tip
    rw [lastIn];rfl) (fun _ => feedsEqual''')
replace(9879,'elim⟩ big','''elim⟩ (by
      rw [Spine,lastLine]
      intro j l
      change j<2 at l
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
      · change (line (s.raw++[three a s.tip (s.raw.length+1)]) s.tip).father=a
        rw [lineInitial (List.prefix_append _ _) (s.bounded e.right) (Nat.lt_of_le_of_lt (Nat.zero_le _) e.lt)]
        exact e.qeq
      · change (line (s.raw++[three a s.tip (s.raw.length+1)]) (s.raw.length+1)).father=s.tip
        rw [lastIn];rfl) big''')
replace(11602,'⟨d.parent,d.refs⟩','''⟨d.parent,d.refs⟩ (by
    rw [Spine,lastLine]
    intro j l
    have e : s.edge (r.atN j) (r.atN (j+1)) := by
      rcases Nat.eq_or_lt_of_le (show j+1≤r.count from l) with eq|q
      · rw [show j=r.count-1 by omega, Nat.sub_add_cancel d.shape.posCount]
        exact d.central
      · exact d.edge (Cell.atIndex q)
    rw [lineInitial (List.prefix_append _ _) (s.bounded e.right) (Nat.lt_of_le_of_lt (Nat.zero_le _) e.lt)]
    exact e.qeq)''')
replace(14336,'    (fun _ m _ =>','''    (by
      intro j l
      change j<2 at l
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> rfl)
    (fun _ m _ =>''')
replace(14356,'#print axioms activeCopy030','''
theorem oldEdges030 {X : Diagram} (p : Path D X) (i : Nat) (hi : i<X.length)
    (j : Nat) (l : j<(line X (i+1)).count) :
    (line X ((line X (i+1)).atN (j+1))).father=(line X (i+1)).atN j := by
  have s := sound030.ofPath p
  have q := (s.prefix (List.take_prefix (i+1) X)).spine
  rw [Spine,List.take_succ_eq_append_getElem hi,lastLine] at q
  have h := s.rows (i+1) (Nat.zero_lt_succ _) hi
  have E : line X (i+1)=X[i] := by
    rw [line,Nat.add_sub_cancel,List.getElem?_eq_getElem hi,Option.getD_some]
  rw [E] at h l ⊢
  have within := h.within
  have cap : X[i].atN (j+1) ≤ i+1 :=
    Nat.le_trans (h.mono (j:=X[i].pts.length-1) (by omega) (by omega)) (Nat.le_of_eq h.final)
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) (h.strictly (Nat.lt_succ_self j) (by omega))
  rw [lineInitial (List.take_prefix (i+1) X)
      (by rw [List.length_take,Nat.min_eq_left hi];exact cap) pos,List.take_succ_eq_append_getElem hi]
  exact q j l

#print axioms oldEdges030
#print axioms activeCopy030''')
replace(3096,'structure Pull (k : Block)', '''  centralSteps : (k.row i).period≠1 → ∀ j, j≤(k.pad i).length →
    let p := pathAt (k.φ (k.row i).pivot) (k.pad i) (k.φ (k.row i).center)
    p j<p (j+1) ∧ p (j+1)≤(k.front i).length ∧ (line (k.front i) (p (j+1))).father=p j

structure Pull (k : Block)''')
lines[10577]+='  · exact fun neq => (neq small).elim\n'
lines[11502]+='''  · rw [p.row,p.align a sub g]
    intro _ j l
    have edge := g.step l
    have lt := edge.lt
    have cap := t.bounded edge.right
    exact ⟨lt, Nat.le_trans cap sub.length_le, by
      rw [lineInitial sub cap (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)]
      exact edge.qeq⟩
'''
replace(10557,'(pad : k.pad','(small : (k.row i).period=1) (pad : k.pad')
replace(10590,'p.emptyHit a h marks z','p.emptyHit a h marks small z')
lines[10567]='    rw [if_pos small]\n'
cut(10568,10569)
replace(10558,'(gap :', '(_gap :')
replace(3096,'structure Pull (k : Block)', '''  lowFix : ∀ b t, b∈(k.row i).marks → Strand (line k.X) ((k.row i).paired b) t b →
    t<k.P → (k.row i).paired b<k.A → k.C.marks≠[] → (k.row i).afterPaired b<k.A

structure Pull (k : Block)''')
lines[6779]+='  startMark : k.A<k.P → k.C.marks≠[] → s.slot k.A=0\n'
replace(6845,') : k.Gate d where',')\n    (slot : ∀ i, i<k.P → d.on i → d.slot i=s.slot i) : k.Gate d where')
lines[6853]+='  startMark := fun l h => (slot _ l ((on _ a.le).mpr a.first)).trans (a.startMark l h)\n'
lines[6858]=lines[6858].rstrip()+' (fun i _ _ => p.slot i)\n'
lines[8330]+='  · intro i l n; exact (p.common.slot n (by omega)).symm\n'
lines[10055]+='  · exact fun _ _ n => (p.earlier.slot n (below n)).symm\n'
lines[8878]+='  startMark : r.minPt<r.pivot → r.marks≠[] → s.slot r.minPt=0\n'
replace(8942,',?_,?_,?_⟩',',?_,?_,?_,?_⟩') # fix inner
replace(8942,',z⟩,?_,?_,?_,?_⟩',',z⟩,?_,?_,?_⟩')
lines[8948]+='  · simp only [block_A,block_P,block_C];exact a.startMark\n'
replace(9375,'d.shutL,?_⟩','d.shutL,?_,fun _ _=>d.zero⟩')
for a in [9648,9678]: replace(a,',?_⟩',',?_,fun _ h=>(h rfl).elim⟩')
lines[11812]+='  markFirst : k.A<k.P → k.C.marks≠[] → s.on k.A ∧ s.slot k.A=0\n'
replace(11818,'⟨d,q,a,?_⟩','''⟨d,q,a,?_,?_⟩
  case refine_2 =>
    intro l m
    have p := (tack a.src.toStem d.parent (tail:=l) (v:=v)).earlier
    have g := a.cap
    have on : s.on k.A := (p.on (show k.A<s.nxt from Nat.lt_of_lt_of_le l g)).mp h.first
    exact ⟨on,(p.slot on (below on)).symm.trans (h.startMark l m)⟩''')
replace(11818,'intro l m','intro lt m')
replace(11818,'of_le l g','of_le lt g')
replace(11818,'h.startMark l m','h.startMark lt m')
lines[10577]+='  · rw [blank];simp\n'
replace(11493,') : k.Hit n :=', ''')
    (low : ∀ b t, b∈r.marks → Strand (line k.X) (r.paired b) t b →
      t<k.P → r.paired b<k.A → k.C.marks≠[] → r.afterPaired b<k.A) : k.Hit n :=''')
lines[11502]+='  · rw [p.row];exact low\n'
lines[11898]=lines[11898].rstrip()+''' (by
    intro b v mb st lt xa mark
    have cv := d.work.ink.window b mb
    have c := Cell.mark d.work.shape.toShape cv
    have e := d.work.edge c
    have sub := d.got.sub.trans (List.dropLast_prefix _)
    have m := cv.data d.work.shape.toShape
    have cap : b ≤ s.raw.length := Nat.le_of_lt_succ m.2.1
    have real : Strand (line s.raw) (r.paired b) v b :=
      st.move (fun i u le => (lineInitial sub (by omega) (by omega)).symm)
    obtain ⟨z,prior,cen,per⟩ := d.work.ink.exact b mb
    have eq : z=v := Option.some.inj ((prior.chaseLast (Nat.le_refl _)).symm.trans
      (real.chaseLast (Nat.le_refl _)))
    subst z
    have ends := real.ends
    have sh := d.got.src.rows v (by omega) (by omega)
    have yv : r.afterPaired b < v := by
      rw [←cen,Line.center]
      exact sh.beforeEnd (by have := sh.sum;omega)
    apply Nat.lt_of_not_ge
    intro ay
    obtain ⟨on,slot⟩ := d.markFirst (by omega) mark
    have eq : r.afterPaired b=k.A :=
      Nat.le_antisymm (Nat.le_of_not_gt (fun l => (Nat.not_le_of_lt xa) (d.got.src.tight e on l))) ay
    have red := (d.work.red c (by rw [eq];exact slot)).2
    obtain ⟨u,ray,ce,on,hot⟩ := red.bottom d.got.src.toRoute
    rw [e.qeq] at ray
    have same : u=v := Option.some.inj ((ray.chaseLast (Nat.le_refl _)).symm.trans
      (real.chaseLast (Nat.le_refl _)))
    subst u
    have := (d.got.hotBelow on hot lt).1
    omega)
'''
lines[13554]=lines[13554].rstrip()+''' (by
      intro b v mb st lt _ _
      rw [d.marks le] at mb
      have z := List.mem_range'_1.mp mb
      obtain ⟨l,q,rfl⟩ : ∃ l, l<i ∧ b=s.nxt+l := ⟨b-s.nxt,by omega,by omega⟩
      have direct := (d.direct le q).2
      rw [d.row le] at direct
      have eq : s.nxt+l=v := Option.some.inj ((direct.chaseLast (Nat.le_refl _)).symm.trans
        (st.chaseLast (Nat.le_refl _)))
      have := d.high l
      omega)
'''
lines[14287]=lines[14287].rstrip()+''' (by
    intro b t mb
    change b∈([]:List Nat) at mb
    simp at mb)
'''

st=1
prev=''
for name,j in [('Raw',3074),('Worlds',6187),('Block',9016),('Gate',10531),('Plain',10744),
               ('Band',11504),('Work',11994),('Stair',13426),('Survey',13591),
               ('Pool',14252),('Start',14356),('Proof',len(lines)-1)]:
    h='import '+prev+'\nset_option autoImplicit false\n' if prev else ''
    path=pathlib.Path('Pull'+name+'.lean')
    content=h+''.join(lines[st:j+1])
    if not path.exists() or path.read_text()!=content: path.write_text(content)
    st=j+1
    prev='Pull'+name

