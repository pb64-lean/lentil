import Lentil.Signals

def main : IO Unit := do
  let app ← Lentil.buildManaged fun scope =>
    scope.acquire "termination signals" Lentil.TerminationSignals.acquire
  app.use fun signals => do
    IO.println "READY"
    (← IO.getStdout).flush
    repeat
      if let some signal ← signals.poll then
        IO.println s!"RECEIVED {signal}"
        (← IO.getStdout).flush
        break
      IO.sleep 5
    -- Hold the listeners until the test checks the handler and releases us.
    discard (← IO.getStdin).getLine
  IO.println "CLOSED"
