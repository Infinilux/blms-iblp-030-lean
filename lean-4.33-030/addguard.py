#!/usr/bin/env python3
"""Only augment the proof of the local cell invariant; no source operation changes.
Run this AFTER strengthen.py and validation of PULL-SHA256SUMS in a fresh build."""
from pathlib import Path
def rewrite(module,*edits):
    f = Path(module+'.lean')
    z = f.read_text()
    for a,b in edits:
        assert z.count(a)==1,(module,a,z.count(a))
        z = z.replace(a,b)
    f.write_text(z)
rewrite("PullWorlds",
    ("structure Block where", '''
/-- An inclusive pivot chase where every intermediate pivot has its
immediate successor in the previous row. -/
inductive Busy (X : Diagram) (stop : Nat) : Nat → Prop where
  | last {m} : stop<m → m≤X.length → (line X m).pivot=stop → Busy X stop m
  | step {u m} : u<m → m≤X.length → (line X m).pivot=u →
    (u+1)∈(line X m).pts → Busy X stop u → Busy X stop m

structure Block where'''),
    ("  width : k.fill i b≠[] → k.P≤b ∧ (k.fill i b).length=(k.pad b).length",
     """  width : k.fill i b≠[] → k.P≤b ∧ (k.fill i b).length=(k.pad b).length
  busy : k.fill i b≠[] → Busy (k.front i) (k.φ x) (k.φ b)"""))
rewrite("PullPlain",
    ("(width : k.fill i b≠[] → k.P≤b ∧ (k.fill i b).length=(k.pad b).length) :",
     """(go : k.fill i b≠[] → Busy (k.front i) (k.φ x) (k.φ b))
    (width : k.fill i b≠[] → k.P≤b ∧ (k.fill i b).length=(k.pad b).length) :"""),
    ("refine ⟨?_,?_,?_,width⟩","refine ⟨?_,?_,?_,width,go⟩"),
    ("      exact fun w => (w empty).elim)","      · exact fun w => (w empty).elim\n      exact fun w => (w empty).elim)"))
rewrite("PullWork",
    ("theorem Block.Reply.precise",'''
theorem Block.Reply.busy (p : Reply s k t) (r : s.Ray y y b g) (l : k.A≤y)
    (h : k.mid s t y≠[]) : Busy t.raw (k.φ (s.q y)) (k.φ b) := by
  have one : 1≤(k.mid s t y).length := List.length_pos_iff.mpr h
  induction r with
  | @one b m a w d =>
    have ray := Ray.one m a w d
    have e := p.src.link m a
    have z := (p.rayWidth ray l).1
    have cap : k.φ b ≤ t.raw.length := t.bounded (p.rayOn ray l (Nat.zero_le _))
    have eq := p.pivot z (s.bounded m)
    rw [←e.fromSource.qeq,d] at eq
    have less := p.gate.toFits.strict e.fromSource.left m e.pLt
    rw [←e.fromSource.qeq,d] at less
    exact .last less cap eq
  | @more b f m a w q ih =>
    have ray := Ray.more m a w q
    have z := (p.rayWidth ray l).1
    have q0 := p.rayWidth q l
    have e := p.src.link m a
    have cap : k.φ b ≤ t.raw.length := t.bounded (p.rayOn ray l (Nat.zero_le _))
    have lt := p.gate.toFits.strict e.fromSource.left m e.pLt
    have sh := p.out.rows _ (Nat.lt_of_le_of_lt (Nat.zero_le _) lt) cap
    have val := p.center z (s.bounded m) (Nat.zero_le _)
    rw [p.toSide m z a,p.partEq e.fromSource q0.1 (by rw [q0.2];exact one)] at val
    refine .step lt cap (p.pivot z (s.bounded m)) ?_ ih
    rw [←val]
    exact (line t.raw (k.φ b)).idxMem sh.within

theorem Block.Reply.precise'''),
    ("    · rw [d.fill c];exact d.got.path (d.work.edge c)",'''    · rw [d.fill c];exact d.got.path (d.work.edge c)
    ·
      rw [d.fill c]
      intro h
      obtain ⟨a,b,e⟩ := d.wide c h
      have p := d.got.old e
      have q := (d.work.red c a).2
      rw [←d.got.raw,←(d.work.edge c).qeq]
      exact p.busy q b h'''))
rewrite("PullSurvey",
    ("      intro n\n      rcases (d.cell le).mp cell",'''      ·
        intro non
        rcases (d.cell le).mp cell with ⟨rfl,rfl,rfl⟩|⟨j,q,rfl,rfl,rfl⟩
        · exact (non (d.startEmpty le)).elim
        have direct := d.direct le q
        have z := (p.probe p.lo p.hi prev (by rw [p.row];exact direct.1)
          (d.retained le q) direct.2).1
        have cell' := (d.cell le).mpr (.inr ⟨j,q,rfl,rfl,rfl⟩)
        have mk := p.window direct.1
        have kv := p.map.star p.shape.toShape p.base.toShape mk
        rw [if_pos (d.high _),kv.2.1,cell'.paired p.shape.toShape] at z
        have cap := (kv.1.data p.base.toShape).2.1
        rw [←p.frontLength p.lo] at cap
        exact .last z.ends.1 (Nat.le_of_lt_succ cap) z.ends.2.2
      intro n
      rcases (d.cell le).mp cell'''))
rewrite("PullStart",
    ("fun w => (w empty).elim⟩","fun w => (w empty).elim,fun w => (w empty).elim⟩"))
