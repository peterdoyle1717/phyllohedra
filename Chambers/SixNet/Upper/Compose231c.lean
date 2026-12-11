import Chambers.SixNet.Upper.Compose231o
import Chambers.SixNet.Upper.Descent231s
import Chambers.SixNet.Upper.Pair231s
import Chambers.SixNet.Upper.Region231s

/-! Round 231, the chair: Opus's sixNetUpper_of_split231 with Sol's two proved premises,
regionDartsConnected and pairRealization, discharged. Composition only. -/

namespace Chambers.R231c
open Classical Chambers.R229o Chambers.R230o Chambers.R231o
variable {n : ℕ} {N : Net n}

/-- The six-net upper bound from six named statements. -/
theorem sixNetUpper_of_six (hB : BridgeNormal N) (hL : LowF N) (hC : GoodPairCostItems N)
    (hT : SignedTourG N) (hE : EdgeDrop N) (hS : SignedStrip N) : SixNetUpper N :=
  sixNetUpper_of_split231 (R231s.regionDartsConnected N) (R231s.pairRealization N) hB hL hC hT hE hS

/-- The same, with LowF and BridgeNormal by Sol's reductions to NoShortestPairRow and BridgeDescent. -/
theorem sixNetUpper_of_six' (hB : R231s.BridgeDescent N) (hL : R231s.NoShortestPairRow N)
    (hC : GoodPairCostItems N) (hT : SignedTourG N) (hE : EdgeDrop N) (hS : SignedStrip N) : SixNetUpper N :=
  sixNetUpper_of_six (R231s.bridgeNormal_of_descent hB) (R231s.lowF_of_noShortestPairRow hL) hC hT hE hS

end Chambers.R231c
