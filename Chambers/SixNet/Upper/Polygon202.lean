import Chambers.SixNet.Upper.Bridge196
import Chambers.Examples.Nets
import Chambers.Examples.Sweeps
import Chambers.SixNet.Upper.Facts200
import Chambers.SixNet.Upper.Leaf194
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Real.Sqrt
import Chambers.SixNet.Upper.Simple194
import Chambers.SixNet.Upper.Simple194o

namespace Chambers.R202
open Matrix PC
variable {n : ℕ}

/-- The label at a corner of a supplied face, in its supplied order. -/
def corner (f : Tri n) (j : Fin 3) : Fin n := ![f.1,f.2.1,f.2.2] j

namespace SideCode
variable {N : Net n} {L : ℕ}

end SideCode

namespace PolygonCode
variable {N : Net n} {L : ℕ}
end PolygonCode

end Chambers.R202
