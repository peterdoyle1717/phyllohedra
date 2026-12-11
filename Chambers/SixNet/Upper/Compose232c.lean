import Chambers.SixNet.Upper.Compose232o
import Chambers.SixNet.Upper.Descent232s
import Chambers.SixNet.Upper.Edge232s

/-! Round 232, the chair: Opus's sixNetUpper_of_three with Sol's edgeDrop discharged, and
Sol's two descent reductions applied. Composition only. -/

namespace Chambers.R232c
open Classical Chambers.R229o Chambers.R230o Chambers.R231o
variable {n : ℕ} {N : Net n}

/-- The six-net upper bound from the two last named statements. -/
theorem sixNetUpper_of_two (hB : R231s.BridgeDescent N) (hL : R231s.NoShortestPairRow N) : SixNetUpper N :=
  R232o.sixNetUpper_of_three hB hL (R232s.edgeDrop N)

/-- The same, from Sol's two push-site selection targets. -/
theorem sixNetUpper_of_sites' (hBS : R232s.BridgePushSite N) (hRS : R232s.RingPushSite N) : SixNetUpper N :=
  sixNetUpper_of_two (R232s.bridgeDescent_of_site hBS)
    (R232s.noShortestPairRow_of_bridge_and_ring (R232s.bridgeDescent_of_site hBS) hRS)

end Chambers.R232c
