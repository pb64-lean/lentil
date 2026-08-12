import Lentil

def main : IO Unit := do
  let actual := Lentil.greet "Lean"
  let expected := "Hello, Lean!"
  if actual != expected then
    throw <| IO.userError s!"expected {expected}, got {actual}"

