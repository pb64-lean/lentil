#!/usr/bin/env bash
set -euo pipefail
fixture="$1"
signal_test_dir="$(mktemp -d)"
signal_test_pid=""
cleanup() {
  if [[ -n "$signal_test_pid" ]]; then kill -KILL "$signal_test_pid" 2>/dev/null || true; fi
  rm -f "$signal_test_dir/output" "$signal_test_dir/input"
  rmdir "$signal_test_dir"
}
trap cleanup EXIT
wait_for_marker() {
  local marker="$1"
  local attempt
  for ((attempt=0; attempt<500; attempt++)); do
    if grep -Fxq "$marker" "$signal_test_dir/output"; then return 0; fi
    if ! kill -0 "$signal_test_pid" 2>/dev/null; then break; fi
    sleep 0.01
  done
  echo "fixture did not report '$marker' for SIG$signal_name" >&2
  cat "$signal_test_dir/output" >&2
  return 1
}
mkfifo "$signal_test_dir/input"
exec 3<>"$signal_test_dir/input"
for signal_name in TERM INT; do
  # Clear the previous READY marker before the background process can be signalled.
  : >"$signal_test_dir/output"
  "$fixture" <&3 3>&- >>"$signal_test_dir/output" 2>&1 &
  signal_test_pid=$!
  wait_for_marker READY
  signal_number=$(kill -l "$signal_name")
  kill -"$signal_name" "$signal_test_pid"
  wait_for_marker "RECEIVED $signal_number"
  # Linux exposes the installed handlers in SigCgt, with signal 1 in bit 0.
  read -r _ caught < <(grep '^SigCgt:' "/proc/$signal_test_pid/status")
  if [[ ! $caught =~ ^[[:xdigit:]]+$ ]] || (( (16#$caught & (1 << (signal_number - 1))) == 0 )); then
    echo "fixture lost its SIG$signal_name handler before cleanup (SigCgt='$caught')" >&2
    exit 1
  fi
  printf '\n' >&3
  finished=false
  for ((attempt=0; attempt<500; attempt++)); do
    if ! kill -0 "$signal_test_pid" 2>/dev/null; then finished=true; break; fi
    sleep 0.01
  done
  if [[ "$finished" != true ]]; then
    echo "fixture did not exit after SIG$signal_name" >&2
    cat "$signal_test_dir/output" >&2
    exit 1
  fi
  status=0
  wait "$signal_test_pid" || status=$?
  signal_test_pid=""
  if ((status != 0)); then
    echo "fixture exited with status $status after SIG$signal_name" >&2
    cat "$signal_test_dir/output" >&2
    exit 1
  fi
  grep -Fxq CLOSED "$signal_test_dir/output"
done
