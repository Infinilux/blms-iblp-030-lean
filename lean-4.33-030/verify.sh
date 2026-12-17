#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
LEAN=${LEAN:-lean}
if [[ "$LEAN" = */* ]]; then LEAN=$(realpath "$LEAN"); fi
"$LEAN" --version | grep 'version 4\.33\.1'
source_file=${IBLP030_SOURCE:-"$here/IBLP030.lean"}
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
if [ -f "$source_file" ]; then
  cp "$source_file" "$work/IBLP030.lean"
else
  curl -fsSL --retry 3 'https://raw.githubusercontent.com/hzyhhzy/laver-table-results/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean' -o "$work/IBLP030.lean"
fi
cp "$here"/*.lean "$here/strengthen.py" "$here/addguard.py" "$work/"
cd "$work"
echo '28b8869f9dbaaa5b11a345910c929b152cf422ac64396d96023313d407ccc146  IBLP030.lean' | sha256sum -c -
python3 strengthen.py
# The raw operations and the root are a byte-for-byte upstream prefix.
cmp -n "$(wc -c < PullRaw.lean)" PullRaw.lean IBLP030.lean
sha256sum -c "$here/PULL-SHA256SUMS"
python3 addguard.py
sha256sum -c "$here/GUARD-SHA256SUMS"
export LEAN_PATH=.
modules=(PullRaw PullWorlds PullBlock PullGate PullPlain PullBand PullWork PullStair PullSurvey PullPool PullStart PullProof
 RawStackBridge PairWalk PullStackBridge ControllerSites RawColumnBridge JsOrdinary030 IndexBridge MatrixBase030 MatrixCodec030
 TreeCodec030 OrderCodec030 InverseCodec030 EvalCodec030 MatrixProgram030 MatrixStep030 MatrixClosed030 MatrixOperation030 MatrixInitial030 JsIndexSchedule030 Translator030
 Productive030 UncappedFilter030 NativePython030 StarPass030 PythonOne030 PythonRecord030 PythonCopyChecks030 PythonOp030
 PythonSet030 CappedPython030 GreedyProbe030 BinaryProbe030 FastTranslator030 FastPython030)
for name in "${modules[@]}"; do
  echo "=== $name ==="
  "$LEAN" -DwarningAsError=true -j2 -M4096 -o "$name.olean" "$name.lean" 2>&1 | tee "$name.log"
  if grep -Eq "sorryAx|declaration uses .sorry.|^.*: error:|admitAx|Lean\.ofReduceBool" "$name.log"; then exit 1; fi
done
for decl in forward_step backward_step strict_isomorphism endpoint closed_unique matrix_wellFounded; do
  grep -Fxq "'Translator030.$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" Translator030.log
done
for decl in PythonOp030.pyOp_eq PythonOp030.same_paths PythonOp030.strict_isomorphism CappedPython030.capped_same_paths FastPython030.strict_isomorphism; do
  grep -Fxq "'$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" "${decl%%.*}.log"
done
echo "PASS: ${#modules[@]} modules built from source; DEN2, uncapped Python, conditional capped Python and binary inverse axioms checked."
if [ "${RUN_REPLAY:-0}" = 1 ]; then
  python3 "$here/replay.py" "$LEAN" "$here/ReplayPython030.lean" "$PYTHON_IBLP" "$BLMS_JS"
fi
