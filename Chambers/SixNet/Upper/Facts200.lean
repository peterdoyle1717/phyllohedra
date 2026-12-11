import Chambers.SixNet.Upper.Bridge196
import Chambers.Examples.Nets
import Chambers.Examples.Sweeps
import Chambers.SixNet.Upper.Leaf194
import Chambers.SixNet.Upper.Simple194
import Chambers.SixNet.Upper.Simple194o

namespace Chambers.R200
open R196
variable {n c : ℕ} {N : Net n}

/-- Every visited label of a nonconstant cyclic row has a departure along a moving edge, with pauses allowed. -/
theorem visited_departure (R : Fin c → Fin n) (hm : ∃ i,R i≠R (next i))
    (v : Fin n) (hv : ∃ i,R i=v) : ∃ i,R i=v ∧ R (next i)≠v := by
  by_contra hn
  push Not at hn
  obtain ⟨i,hi⟩ := hv
  have hall : ∀ j,R j=v := by
    intro j
    obtain ⟨k,hk⟩ := R194.next_reaches i j
    rw [← hk]
    clear hk
    induction k with
    | zero => exact hi
    | succ k ih => rw [Function.iterate_succ_apply']; exact hn _ ih
  obtain ⟨j,hj⟩ := hm
  exact hj ((hall j).trans (hall (next j)).symm)

end Chambers.R200

namespace Chambers.R200
open Matrix
set_option maxRecDepth 200000
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 100000

end Chambers.R200
