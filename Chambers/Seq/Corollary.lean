import Chambers.Seq.PC.Main
import Chambers.Seq.OneSlot

/-! # Corollaries: serialization and peak compression proved, so `cNR ≤ cDisc + 1` needs only sequential sphere
normalization -/

namespace Chambers

variable {n : ℕ}

/-- With sequential sphere normalization, `cNR N ≤ cDisc N + 1` (serialization and peak compression proved). -/
theorem cNR_le_cDisc_add_one_of_ssn (N : Net n) (hssn : SequentialSphereNormalization N) :
    cNR N ≤ cDisc N + 1 :=
  cNR_le_cDisc_add_one N (serialization N) hssn (peakCompression N)

/-- With sequential sphere normalization, a one-slot sweepout of length `c` gives `cNR N ≤ c`. -/
theorem cNR_le_of_oneSlot_of_ssn (N : Net n) (hssn : SequentialSphereNormalization N) {c : ℕ}
    (S : EdgeSweep N c) (hS : S.IsSweep) (hO : S.OneSlot) : cNR N ≤ c :=
  cNR_le_of_oneSlot N (oneSlotSerialization N) hssn (peakCompression N) S hS hO

/-- With the edge-loop theorem, a finite discrete circumference and sequential sphere normalization, some sweepout
with no retreat is at most one step longer than the hex circumference (serialization and peak compression proved). -/
theorem withinOneStep_of_ssn (N : Net n) (hE : EdgeLoopTheorem N) (hfin : cDisc N ≠ ⊤)
    (hssn : SequentialSphereNormalization N) : WithinOneStep N :=
  withinOneStep_of N hE hfin (serialization N) hssn (peakCompression N)

end Chambers
