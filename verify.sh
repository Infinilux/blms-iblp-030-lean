#!/bin/sh
set -eu
cd "$(dirname "$0")"
LEAN="${LEAN:-lean}"
OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT HUP INT TERM
export LEAN_PATH="$OUT${LEAN_PATH:+:$LEAN_PATH}"
"$LEAN" --version
for f in Bridge030 NativeScan030 NativePairs030 Concrete030 OrderTrace030 OrdinaryTail030 RawTransport030 NativeAddress030 OrdinaryCentral030 NativeStar030 SupportBridge030 NonRoot030 OrdinaryLong030 ReplayOrdinary030; do
  printf '\n=== %s.lean ===\n' "$f"
  "$LEAN" -o "$OUT/$f.olean" "$f.lean"
done
printf '\n全部 Lean 源文件编译通过（exit 0）。\n'
