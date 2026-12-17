#!/usr/bin/env python3
"""Finite independent checks of two non-root families; not the Lean theorem."""
import ast, importlib.util, json, os, pathlib, re, subprocess, sys
lean, sources = sys.argv[1:3]; n = int(sys.argv[3]) if len(sys.argv)>3 else 40
cwd=pathlib.Path(__file__).resolve().parent
source=pathlib.Path(sources).resolve()
spec=importlib.util.spec_from_file_location("orig", source/"iblp_original.py")
p=importlib.util.module_from_spec(spec);spec.loader.exec_module(p)
js=r"""
const b=require(process.argv[1]);const max=+process.argv[2],d=b.parse('I030');
let a=b.FS(b.FS(d,1),1), c=b.FS(a,1);
console.log(JSON.stringify(Array.from({length:max+1},(_,i)=>[b.FS(c,i),b.FS(a,i)])));
"""
b=source/"BLMS-v0.4.ne-rewritten.js"
want=json.loads(subprocess.check_output(["node","-e",js,str(b),str(n)],text=True))
r=subprocess.check_output([lean,"--run","ReplayOrdinary030.lean",str(n)],cwd=cwd,
    env={**os.environ,"LEAN_PATH":str(cwd)},text=True)
rows=ast.literal_eval("["+re.sub(r"\)\s*\(", "),(", r.strip())+"]")
def check(base,i,raw,mat,target):
    orig=p.reconstruct_pattern_list(base,silent=True)[1][-1]
    x=p._apply_number(orig,i,silent=True)[0]
    assert raw==list(zip(x.rows[0],x.rows[1:],[sorted(a) for a in x.mask[1:]])),(base,i)
    assert mat==target,(base,i,mat,target)
assert len(rows)==n+1
for i,(a,b,c,d) in enumerate(rows):
    check([0,3,0,1,1,1],i,a,b,want[i][0])
    check([0,3,0,1,1],i,c,d,want[i][1])
print(f"030[1][1] and 030[1][1][1], each index 0..{n}: {2*(n+1)} cross-engine exact checks.")

