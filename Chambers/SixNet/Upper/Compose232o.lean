import Chambers.SixNet.Upper.Compose231c
import Chambers.SixNet.Upper.Cost232o
import Chambers.SixNet.Upper.Final232o
import Chambers.SixNet.Upper.Strip232o

/-! Round 232, opus-high: SignedTourG, SignedStrip and GoodPairCostItems discharged in `sixNetUpper_of_six'`.
Composition only. -/

namespace Chambers.R232o
open Classical Chambers.R229o Chambers.R230o Chambers.R231o
variable {n : ℕ} {N : Net n}

/-- The six-net upper bound from Sol's three named statements. -/
theorem sixNetUpper_of_three (hB : R231s.BridgeDescent N) (hL : R231s.NoShortestPairRow N) (hE : EdgeDrop N) :
    SixNetUpper N :=
  R231c.sixNetUpper_of_six' hB hL goodPairCostItems signedTourG hE signedStrip

end Chambers.R232o
