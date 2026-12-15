import Lentil

-- The two importing modules register this same factory independently.
def sharedFactory : IO (Lentil.Resource (IO.Ref Bool)) := do
  let released ← IO.mkRef false
  return { value := released, hooks := { release := released.set true } }
