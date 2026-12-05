import Chambers.OrderSweep
import Chambers.Examples.Orders

namespace Chambers

namespace Examples

/-- The order `0, 1, 2, 3` of the tetrahedron at `c = 2`: 5 steps. -/
theorem tetra_orderSweep_T : (tetra.orderSweep tetraOrder 2).T = 5 := by decide +kernel

/-- The movie of that order is a valid family. -/
theorem tetra_orderSweep_validFamily : (tetra.orderSweep tetraOrder 2).ValidFamily := by decide +kernel

/-- The movie of that order covers each face once, all with sign `-1`. -/
theorem tetra_orderSweep_foldFreeSign : (tetra.orderSweep tetraOrder 2).FoldFreeSign (-1) := by decide +kernel

end Examples

end Chambers
