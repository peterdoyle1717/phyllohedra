import Chambers.SixNet.Upper.Screw225o
import Chambers.SixNet.Upper.Spike225o

/-! Round 225 (Opus seat). `LeftPeels` from the first-contour states alone. Add-only. -/

namespace Chambers.R225o
open R224o
variable {n : ℕ} {N : Net n}

/-- PROVED: `LeftPeels` from `FirstStates`; the screw, the ear, the occupied diamond and the spike are proved. -/
theorem leftPeels_of_firstStates (hF : FirstStates N) : R205.LeftPeels N :=
  leftPeels_of_open screwDescends earResidual diamondOccupiedState spikeResidual hF

end Chambers.R225o
