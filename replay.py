#!/usr/bin/env python3
"""Finite cross-check only. Run: python3 replay.py LEAN SOURCE_DIR [N]."""
import ast, importlib.util, hashlib, json, pathlib, re, subprocess, sys
lean, source = sys.argv[1:3]
n = int(sys.argv[3]) if len(sys.argv)>3 else 24
source = pathlib.Path(source).resolve()
iblp = source / 'iblp_original.py'
blms = source / 'BLMS-v0.4.ne-rewritten.js'
spec = importlib.util.spec_from_file_location("iblp_original", iblp)
I = importlib.util.module_from_spec(spec)
spec.loader.exec_module(I)
P = I.reconstruct_pattern_list([0,3,0], silent=True)[1][-1]
node = """
const fs=require(process.argv[1]);
const n=+process.argv[2];
const X=fs.parse('(0)(1,1)(2,1)(3,3)(4,3)(5,5)');
console.log(JSON.stringify(Array.from({length:n+1},(_,i)=>fs.FS(X,i))));
"""
matrix = json.loads(subprocess.check_output(["node","-e",node,str(blms),str(n)],text=True))
contract = subprocess.check_output([lean,"--run",str(pathlib.Path(__file__).with_name('Concrete030.lean')),str(n)],text=True)
tables = ast.literal_eval("[" + re.sub(r"\)\s*\(", "),(", contract[contract.index("\n(")+1:]) + "]")
assert len(tables) == n+1
total = 0
for i,(stride,points,stars,cols) in enumerate(tables):
    row = I._apply_number(P, i, silent=True)[0]
    assert (stride,points,stars)==(row.rows[0],row.rows[1:],[sorted(m) for m in row.mask[1:]]), i
    assert cols==matrix[i], i
    total += len(cols)
print("iBLP sha256", hashlib.sha256(iblp.read_bytes()).hexdigest())
print("BLMS sha256", hashlib.sha256(blms.read_bytes()).hexdigest())
print(f"indices 0..{n}: {len(tables)} exact cross-checks of raw iBLP steps, rows, marks and BLMS outputs; {total} final columns")

