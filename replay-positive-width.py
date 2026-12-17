#!/usr/bin/env python3
"""Trace pinned native central and star completions and compare original BLMS."""
import hashlib, importlib.util, json, pathlib, subprocess, sys

P = pathlib.Path(sys.argv[1]).resolve()
iblp=P/"iblp_original.py"
blms=P/"BLMS-v0.4.ne-rewritten.js"
spec=importlib.util.spec_from_file_location("iblp_original", iblp)
I=importlib.util.module_from_spec(spec); spec.loader.exec_module(I)

native = I._native_completion
star = I._mark_completion
events=[]; marked=[]
def complete(b,r,record):
    stride=b.rows[0][r-1]
    points=b.rows[r][:]
    t=native(b,r,record)
    if t:
        result=[(b.rows[0][s-1],b.rows[s][:]) for s in range(r,r+t+1)]
        events.append((r,stride,points,t,result))
    return t
def stars(b,r,record):
    stride=b.rows[0][r-1]
    points=b.rows[r][:]
    star(b,r,record)
    if points != b.rows[r]:
        marked.append((r,stride,points,b.rows[r][:]))
I._native_completion=complete; I._mark_completion=stars

def project(P):
    H=[0]; raw=[]
    for i,r in enumerate(P.rows[1:],1):
        anc=I._row_key(P,i)[1:]
        H.append(H[anc[0]]+1)
        raw.append([H[anc[0]]] + [H[j]+1 for j in anc[1:]])
    return raw

routes=[(1,), (1,2,2,0,0,1,5)]
node="""
const j = require(process.argv[1]), routes = JSON.parse(process.argv[2]);
const root = j.parse('I030');
const outputs=routes.map(route=>{
  let X=root;
  for (const n of route) X=j.FS(X,n);
  return Array.from({length:6},(_,n)=>j.trace(X,n));
});
console.log(JSON.stringify(outputs));
"""
outputs=json.loads(subprocess.check_output(['node','-e',node,str(blms),json.dumps(routes)],text=True))
print("iBLP sha256", hashlib.sha256(iblp.read_bytes()).hexdigest())
print("BLMS sha256", hashlib.sha256(blms.read_bytes()).hexdigest())
seen=set(); expected={}
for route, targets in zip(routes,outputs,strict=True):
    p=I.reconstruct_pattern_list([0,3,0,*route],silent=True)[1][-1]
    for n,target in enumerate(targets):
        events.clear(); marked.clear()
        q=I._apply_number(p,n,silent=True)[0]
        assert project(q)==target["result"], (route,n)
        byFirst={r['first']:r for r in target['log']}
        assert all(r['spill']==r['discard']==0 for r in byFirst.values())
        for start,L,bare,t,result in events:
            middle=len(bare)==2*L
            case='middle' if middle else 'strict'
            assert len(bare) <= 2*L
            # Check all point and stride operations in the Lean local model.
            step,pts=result[-1]
            model=[(step,pts)]
            for z in range(t):
                j=len(pts)-step
                pts=pts[:-1]
                if not (middle and z==0):
                    pts=pts[:j]+pts[j+1:]
                    step-=1
                model.append((step,pts))
            assert model[::-1]==result
            w=byFirst[start]
            assert w['regular']==len(result), (w,result)
            seen.add(case)
            if case not in expected:
                expected[case]=(route,n,start,L,len(bare),t,result)
        if marked:
            seen.add('marks')
            if 'marks' not in expected:
                expected['marks']=(route,n,marked[0][0],marked[0][1],len(marked[0][2]),len(marked[0][3]))
assert seen=={'middle','strict','marks'}, seen
print("12 exact ordinary root expansions (2 genuinely reachable non-root controllers, n=0..5)")
for case,v in expected.items(): print(case, v)

