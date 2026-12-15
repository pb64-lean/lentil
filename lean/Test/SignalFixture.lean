import Lentil.Signals

-- Let the shell inspect this process's live handlers at each boundary.
private def checkpoint (marker : String) : IO Unit := do
  IO.println marker
  (← IO.getStdout).flush
  discard (← IO.getStdin).getLine

private def testRollback : IO Unit := do
  let action := Lentil.TerminationSignals.Internal.acquireWith fun signal waiter => do
    let task ← waiter.wait
    if signal == .sigterm then
      checkpoint "SECOND WAIT"
      throw <| IO.userError "injected wait failure"
    return task
  match ← action.toBaseIO with
  | .error (.userError "injected wait failure") => checkpoint "ROLLED BACK"
  | .error error => throw error
  | .ok _ => throw <| IO.userError "expected signal acquisition to fail"

def main : IO Unit := do
  testRollback
  let app ← Lentil.buildManaged fun scope =>
    scope.acquire "termination signals" Lentil.TerminationSignals.acquire
  app.use fun signals => do
    IO.println "READY"
    (← IO.getStdout).flush
    repeat
      if let some signal ← signals.poll then
        checkpoint s!"RECEIVED {signal}"
        break
      IO.sleep 5
  checkpoint "CLOSED"
