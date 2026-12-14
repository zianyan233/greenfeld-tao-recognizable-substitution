module

public import GTCarryCore
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace GTCarry

theorem state_finite (q n : Nat) : Finite (State q n) := inferInstance

end GTCarry

#print axioms GTCarry.state_finite
