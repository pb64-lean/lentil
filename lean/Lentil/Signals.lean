import Lentil.Managed
import Std.Async.Signal

namespace Lentil

/-- Optional libuv-backed SIGINT/SIGTERM adapter. Polling creates no unjoinable
continuation tasks. Ownership retains each waiter until release. SIGTERM
delivery is a POSIX contract (Windows does not deliver it to libuv). -/
structure TerminationSignals where
  private mk ::
  private waiters : Array Std.Async.Signal.Waiter
  private pending : Array (Std.Async.AsyncTask Int)

namespace TerminationSignals

private def stopAll (waiters : Array Std.Async.Signal.Waiter) : IO (Array String) := do
  let mut errors := #[]
  for waiter in waiters do
    try waiter.stop catch error => errors := errors.push error.toString
  return errors

def Internal.acquireWith
    (start : Std.Async.Signal → Std.Async.Signal.Waiter → IO (Std.Async.AsyncTask Int)) :
    IO (Resource TerminationSignals) := do
  -- A catch sees the pre-try values of mutable locals. Keep ownership in a
  -- reference so even a start that installs a handler and then throws is covered.
  let waiters ← IO.mkRef #[]
  let mut pending := #[]
  try
    for signal in #[Std.Async.Signal.sigint, .sigterm] do
      -- Keep the watcher active until release. A one-shot watcher can stop in
      -- its native callback while the release hook is stopping the same handle.
      -- The single wait below still records just the first delivery.
      let waiter ← Std.Async.Signal.Waiter.mk signal true
      waiters.modify (·.push waiter)
      pending := pending.push (← start signal waiter)
    let value := TerminationSignals.mk (← waiters.get) pending
    return { value, hooks := { release := do
      let errors ← stopAll value.waiters
      unless errors.isEmpty do throw <| IO.userError s!"signal cleanup: {errors}" } }
  catch error =>
    let errors ← stopAll (← waiters.get)
    unless errors.isEmpty do
      throw <| IO.userError s!"{error}; signal rollback: {errors}"
    throw error

def acquire : IO (Resource TerminationSignals) :=
  Internal.acquireWith fun _ waiter => waiter.wait

/-- First observed signal in registration order, or none. Simultaneous signals
have no ordering guarantee. -/
def poll (signals : TerminationSignals) : IO (Option Int) := do
  for pending in signals.pending do
    if ← IO.hasFinished pending then
      return some (← IO.ofExcept pending.get)
  return none

end TerminationSignals
end Lentil
