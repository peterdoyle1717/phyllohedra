import Chambers.SixNet.Upper.Items231o
import Chambers.SixNet.Upper.Pair230s
import Chambers.SixNet.Upper.PieceTurn230o
import Chambers.SixNet.Upper.Tour231o

/-! Round 231, Opus seat: the six-net upper bound from the named statements. `TwoNonCut` and
`ItemsConnected` are PROVED (NonCut231o, Items231o), `RestNoFF` follows from `EdgeDrop` and `GoodPairCostItems`
(Tour231o), `SignedTour` is replaced by the weaker `SignedTourG`, and Sol's `GoodPairOfShortest` by
`RegionDartsConnected` and `PairRealization` (the chair's Compose230). -/

namespace Chambers.R231o
open Classical Chambers.R229o Chambers.R230o
variable {n : ℕ} {N : Net n}

/-- PROVED (composition): the six-net upper bound from eight named statements: Sol's `RegionDartsConnected`,
`PairRealization`, `BridgeNormal`, `LowF`, and Opus's `GoodPairCostItems`, `SignedTourG`, `EdgeDrop`,
`SignedStrip`. -/
theorem sixNetUpper_of_split231 (hRC : R229s.RegionDartsConnected N) (hPR : R230s.PairRealization N)
    (hB : BridgeNormal N) (hL : LowF N) (hC : GoodPairCostItems N) (hT : SignedTourG N) (hE : EdgeDrop N)
    (hS : SignedStrip N) : SixNetUpper N :=
  R229o.sixNetUpper_of (R230s.goodPairOfShortest_of_connected_and_realization hRC hPR)
    (noConeOnPair_of hB (removablePieces_of (twoNonCut n) itemsConnected hC hL)
      (signedRowItems_ofG hT (restNoFF_of hE hC) hS hC hL))

end Chambers.R231o
