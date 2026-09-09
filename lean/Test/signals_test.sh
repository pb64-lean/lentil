#!/usr/bin/env bash
set -euo pipefail
fixture="$1"
signal_test_dir="$(mktemp -d)"
signal_test_pid=""
cleanup() {
  if [[ -n "$signal_test_pid" ]]; then kill -KILL "$signal_test_pid" 2>/dev/null || true; fi
  rm -f "$signal_test_dir/output"
  rmdir "$signal_test_dir"
}
trap cleanup EXIT
for signal_name in TERM INT; do
  "$fixture" >"$signal_test_dir/output" 2>&1 &
  signal_test_pid=$!
  ready=false
  for ((attempt=0; attempt<500; attempt++)); do
    if grep -q READY "$signal_test_dir/output"; then ready=true; break; fi
    sleep 0.01
  done
  [[ "$ready" == true ]]
  kill -"$signal_name" "$signal_test_pid"
  finished=false
  for ((attempt=0; attempt<500; attempt++)); do
    if ! kill -0 "$signal_test_pid" 2>/dev/null; then finished=true; break; fi
    sleep 0.01
  done
  [[ "$finished" == true ]]
  wait "$signal_test_pid"
  signal_test_pid=""
  grep -q CLOSED "$signal_test_dir/output"
done
