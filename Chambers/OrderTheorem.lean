import Chambers.OrderWitness
import Chambers.Trim
import Chambers.PartyLine

namespace Chambers

variable {n : ℕ}

/-- The order theorem (PartyLine.lean): an order good at `c` gives a sweepout of length `c` with no retreat. -/
theorem Net.orderTheorem (N : Net n) : OrderTheorem N := fun _ _ h => (Net.orderSweep_noRetreatPoint h).trim

end Chambers
