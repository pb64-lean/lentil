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
# Linux exposes the installed handlers in SigCgt, with signal 1 in bit 0.
term_number=$(kill -l TERM)
term_mask=$((1 << (term_number - 1)))
int_mask=$((1 << ($(kill -l INT) - 1)))
handler_mask=$((int_mask | term_mask))
check_handlers() {
  local marker="$1" expected="$2" caught ignored signal_masks
  wait_for_marker "$marker"
  signal_masks=$(grep -E '^Sig(Blk|Ign|Cgt):' "/proc/$signal_test_pid/status")
  read -r _ caught < <(grep '^SigCgt:' <<<"$signal_masks")
  if [[ ! $caught =~ ^[[:xdigit:]]+$ ]] || (( (16#$caught & handler_mask) != expected )); then
    echo "unexpected SIGINT/SIGTERM handlers at '$marker' (SigCgt='$caught')" >&2
    exit 1
  fi
  if [[ "$marker" == BASELINE ]]; then
    baseline="$signal_masks"
    if [[ "$test_case" == ignored ]]; then
      read -r _ ignored < <(grep '^SigIgn:' <<<"$baseline")
      if (( (16#$ignored & handler_mask) != handler_mask )); then
        echo "fixture did not inherit SIG_IGN for SIGINT and SIGTERM" >&2
        exit 1
      fi
    fi
  elif [[ "${3:-}" == default-term ]]; then
    # Neither caught nor ignored means SIG_DFL. SIGINT must still be ignored.
    read -r _ ignored < <(grep '^SigIgn:' <<<"$signal_masks")
    if (( (16#$ignored & handler_mask) != int_mask )); then
      echo "expected SIGTERM default and SIGINT ignored at '$marker' (SigIgn='$ignored')" >&2
      exit 1
    fi
  elif (( expected == 0 )) && [[ "$signal_masks" != "$baseline" ]]; then
    printf "signal masks changed at '%s'\nbefore\n%s\nafter\n%s\n" \
      "$marker" "$baseline" "$signal_masks" >&2
    exit 1
  elif (( expected == 0 )) && [[ "$test_case" == ignored ]]; then
    # Exercise the restored actions while the fixture is still at the checkpoint.
    kill -INT "$signal_test_pid"
    kill -TERM "$signal_test_pid"
  fi
  printf '\n' >&3
}
wait_for_exit() {
  local expected="$1" finished=false attempt status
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
  if ((status != expected)); then
    echo "fixture exited with status $status after SIG$signal_name, expected $expected" >&2
    cat "$signal_test_dir/output" >&2
    exit 1
  fi
}
mkfifo "$signal_test_dir/input"
exec 3<>"$signal_test_dir/input"
for test_case in TERM INT ignored external-first external-rollback; do
  # Clear the previous READY marker before the background process can be signalled.
  : >"$signal_test_dir/output"
  signal_name=TERM
  if [[ "$test_case" == INT ]]; then signal_name=INT; fi
  (
    if [[ "$test_case" == ignored ]]; then trap '' INT TERM; fi
    exec "$fixture" "$test_case"
  ) <&3 3>&- >>"$signal_test_dir/output" 2>&1 &
  signal_test_pid=$!
  check_handlers BASELINE 0
  if [[ "$test_case" == external-* ]]; then
    check_handlers "EXTERNAL FIRST" "$term_mask"
    if [[ "$test_case" == external-first ]]; then
      check_handlers "LENTIL ONLY" "$handler_mask"
    fi
    # Leave the fixture blocked on stdin. A stale handler would swallow SIGTERM.
    wait_for_marker "BOTH CLOSED"
    kill -TERM "$signal_test_pid"
    wait_for_exit "$((128 + term_number))"
    continue
  fi
  check_handlers "SECOND WAIT" "$handler_mask"
  check_handlers "ROLLED BACK" 0
  check_handlers "MIXED OPEN" "$handler_mask"
  check_handlers "MIXED ROLLED BACK" 0
  check_handlers STARTING "$handler_mask"
  check_handlers "CONCURRENT CLOSED" 0
  wait_for_marker READY
  signal_number=$(kill -l "$signal_name")
  kill -"$signal_name" "$signal_test_pid"
  check_handlers "RECEIVED $signal_number" "$handler_mask"
  check_handlers CLOSED 0
  check_handlers "EXTERNAL READY" "$term_mask"
  kill -TERM "$signal_test_pid"
  check_handlers "EXTERNAL RECEIVED $term_number" "$term_mask"
  if [[ "$test_case" == ignored ]]; then
    check_handlers "EXTERNAL STOPPED" 0 default-term
    check_handlers "EXTERNAL RESTARTED" "$term_mask"
    check_handlers "EXTERNAL CLOSED" 0 default-term
  else
    check_handlers "EXTERNAL CLOSED" 0
  fi
  wait_for_exit 0
done
