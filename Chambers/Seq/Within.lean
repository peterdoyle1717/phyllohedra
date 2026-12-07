import Chambers.Existence
import Chambers.Seq.Corollary

/-! # Within one step from the edge-loop theorem and sequential sphere normalization -/

namespace Chambers

variable {n : ℕ}

/-- With the edge-loop theorem and sequential sphere normalization, some sweepout with no retreat is at most one step
longer than the hex circumference (serialization and peak compression proved; a sweepout exists on every Net). -/
theorem withinOneStep_of_edgeLoop_ssn (N : Net n) (hE : EdgeLoopTheorem N)
    (hssn : SequentialSphereNormalization N) : WithinOneStep N :=
  withinOneStep_of_ssn N hE (cDisc_ne_top N) hssn

end Chambers
