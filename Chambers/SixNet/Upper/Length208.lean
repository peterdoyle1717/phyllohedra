import Chambers.SixNet.Upper.Glue207
import Chambers.SixNet.Upper.List206
import Mathlib.Data.List.ChainOfFn
import Mathlib.Topology.LocallyFinite
import Chambers.SixNet.Upper.Proof206

namespace Chambers.R208
open R202 R206 PC Classical
variable {n : ℕ} {N : Net n}

/-- A genuine supplied face has three distinct corner labels. -/
theorem corner_injective (f : Tri n) (hf : f∈N.faces) : Function.Injective (corner f) := by
  have hd := N.distinct f hf
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [corner]

end Chambers.R208

namespace Chambers.R208
open R202
variable {n : ℕ} {N : Net n}

end Chambers.R208
