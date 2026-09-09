import Lentil.Signals

def main : IO Unit := do
  let app ← Lentil.buildManaged fun scope =>
    scope.acquire "termination signals" Lentil.TerminationSignals.acquire
  app.use fun signals => do
    IO.println "READY"
    (← IO.getStdout).flush
    while (← signals.poll).isNone do IO.sleep 5
  IO.println "CLOSED"
