import Chambers.SixNet.Upper.Compose232c
import Chambers.SixNet.Upper.Final233o
import Chambers.SixNet.Upper.Ring233s

/-! Round 233, the chair (388(f)): Opus's bridgePushSite and Sol's ringPushSite composed.
Composition only. -/

namespace Chambers.R233c
open Classical
variable {n : ℕ}

/-- The six-net upper bound, for every net. -/
theorem sixNetUpper (N : Net n) : SixNetUpper N :=
  R232c.sixNetUpper_of_sites' (R233o.bridgePushSite N) (R233s.ringPushSite N)

/-- The 6-net theorem with the lower bound, through Opus's composition. -/
theorem sixNet_theorem (N : Net n) (h6 : N.SixNet) : cNR N = cDisc N ∧ cDisc N = N.balLen :=
  R233o.sixNet_theorem_of_ring N h6 (R233s.ringPushSite N)

end Chambers.R233c
