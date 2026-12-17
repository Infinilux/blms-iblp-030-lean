#!/usr/bin/env python3
"""Differential smoke test of both Lean operations against pinned executables."""
import hashlib, importlib.util, itertools, json, pathlib, subprocess, sys, tempfile

lean, entry, native, blms = sys.argv[1:]
for filename, digest in [
    (native, 'b8ffa27818ba6104dbb8fd110581c9898930ebf29e00b2c50065b0bbf7a137a3'),
    (blms, 'a0998a7824e906344579cf103c38d9c5c9b13f2c393456a949defe7872d8c7f9')
]:
    if hashlib.sha256(pathlib.Path(filename).read_bytes()).hexdigest() != digest:
        raise ValueError(f'wrong executable: {filename}')
spec=importlib.util.spec_from_file_location('original030', native)
p=importlib.util.module_from_spec(spec)
spec.loader.exec_module(p)
paths=[list(t) for n in range(4) for t in itertools.product(range(4), repeat=n)]
paths += [[i] for i in range(4,10)]
paths += [[1,2,0,0,1,3,2]+[0]*9+[i,0,2] for i in (2,3,5,9)]
expected={}
for path in paths:
    raw=p.reconstruct_pattern_list([0,3,0]+path,silent=True)[1][-1]
    expected[tuple(path)]=[[[r],raw.rows[i],sorted(raw.mask[i])] for i,r in enumerate(raw.rows[0],1)]
node = r"""
const A=require(process.argv[1]), fs=require('node:fs');
const testCases=JSON.parse(fs.readFileSync(0,'utf8'));
const X=A.parse('Limit[3][2][2][3][0]');
const matrices=testCases.map(path=>path.reduce((m,i)=>A.FS(m,i),X));
process.stdout.write(JSON.stringify(matrices));
"""
cases=json.loads(subprocess.run(['node','-e',node,str(pathlib.Path(blms).resolve())],
    input=json.dumps(paths),text=True,capture_output=True,check=True).stdout)
with tempfile.TemporaryDirectory() as d:
    src=pathlib.Path(d)/'paths.txt'
    src.write_text(''.join(':'+' '.join(map(str,z))+'\n' for z in paths))
    test=subprocess.run([lean,'--run',entry,str(src)],text=True,capture_output=True,check=True)
rows=[json.loads(line) for line in test.stdout.splitlines() if line.startswith('[[')]
if len(rows)!=len(paths): raise AssertionError(test.stdout)
for (op,act,proj,full),key,js in zip(rows,paths,cases):
    if not (op==key and act==proj==js and full==expected[tuple(key)]):
        raise AssertionError((key,act,proj,js,full,expected[tuple(key)]))
print('PASS:',len(rows),'fixed paths: numeric Lean FS = actual BLMS v0.4 JS; full Lean rows = Python including marks; JS output = projection.')
print('Covers paths of length 0–3 with each index in 0–3, indices 4–9, and four small instances of the deep traceback family.')
print('Finite tests only: no assertion of agreement with a capped runtime beyond these calls.')
