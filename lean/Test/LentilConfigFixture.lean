import Lentil

@[lentil_config "FOOBAR_"]
structure FoobarConfig where
  baz : Nat := 8
  qux : String
  maxRetries : Nat := 3

/-! The prefix is deliberately a priority word to exercise structural parsing. -/
@[lentil_config "high" 1200]
structure PriorityConfig where
  value : Nat := 11

@[lentil 1100] def priorityFallback : PriorityConfig := ⟨22⟩
