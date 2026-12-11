import Chambers.SixNet.Upper.Assembly224o
import Chambers.SixNet.Upper.Preserve224

/-! Round 225 (Opus seat). `ScrewDescends` from Sol's `R224.screw_preserves` and `R186.peel_cons`. Add-only. -/

namespace Chambers.R225o
open PC Classical
variable {n : ℕ} {N : Net n}

/-- PROVED: the screw descends. The residual state, the strip and the strict face decrease are Sol's
`screw_preserves`; peels of the residual lift through the strip by `R186.peel_cons`. -/
theorem screwDescends : R224o.ScrewDescends N := by
  intro hsix d s G σ k hd h hσ hk
  obtain ⟨C, hCG, -, hst, hlt, hcnt, hres⟩ := R224.screw_preserves h hsix hσ hk hd
  right
  refine ⟨d, R182.screwRow N s, G \ C, _, _, hd, hres, by omega, fun a ha => ?_⟩
  exact R186.peel_cons G C hCG hst hcnt ha

end Chambers.R225o
