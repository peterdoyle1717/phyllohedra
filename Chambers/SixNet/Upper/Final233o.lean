import Chambers.SixNet.Upper.Bridge233o
import Chambers.SixNet.Upper.Compose232c

/-! Round 233, Opus seat: what `bridgePushSite` closes. `BridgeDescent` and `BridgeNormal` hold on every net;
`SixNetUpper` and the 6-net theorem (`cNR = cDisc = balLen`) are left on `RingPushSite` alone. -/

namespace Chambers.R233o
open Classical
variable {n : ℕ}

theorem sixNetUpper_of_ring {N : Net n} (hR : R232s.RingPushSite N) : SixNetUpper N :=
  R232c.sixNetUpper_of_sites' (bridgePushSite N) hR

/-- The 6-net theorem, discrete half, on `RingPushSite` alone. -/
theorem sixNet_theorem_of_ring (N : Net n) (h6 : N.SixNet) (hR : R232s.RingPushSite N) :
    cNR N = cDisc N ∧ cDisc N = N.balLen :=
  sixNet_discreteHalf_of_upper N h6 (sixNetUpper_of_ring hR)

end Chambers.R233o
