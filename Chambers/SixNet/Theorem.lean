import Chambers.SixNet.Upper.Compose233c
import Chambers.Existence

/-!
# The 6-net theorem

On a net with every degree at most 6, the least length of a sweepout by edge loops, the least length of one with no
retreat, and the least length of a balanced row are equal (`Net.sixNet`). The lower bound is in
`Chambers/SixNet/Lower.lean`, the upper bound in `Chambers/SixNet/Upper/`: some shortest balanced row bounds a region
(`R203.RouteContour`), and the two sides of such a row peel without retreat. That the hex circumference is `cDisc`
is `edgeLoopTheorem` (Chambers/Hex/EdgeLoop.lean); the 6-net theorem of the party line follows
(`sixNetAttained_of_edgeLoop`).
-/

open scoped ENNReal

namespace Chambers

variable {n : ℕ}

/-- The upper bound of the 6-net theorem: on a net with every degree at most 6, some fold-free sweepout by edge loops
is no longer than the least length of a balanced row. -/
theorem Net.sixNetUpper (N : Net n) : SixNetUpper N := R233c.sixNetUpper N

/-- The 6-net theorem, discrete half. On a net with every degree at most 6, the least length of a sweepout by edge
loops with no retreat, the least length of a sweepout by edge loops, and the least length of a balanced row are
equal. -/
theorem Net.sixNet (N : Net n) (h6 : N.SixNet) : cNR N = cDisc N ∧ cDisc N = N.balLen :=
  sixNet_discreteHalf_of_upper N h6 N.sixNetUpper

/-- On a net with every degree at most 6, some sweepout by edge loops with no retreat has the least length of all
sweepouts by edge loops. -/
theorem Net.sixNet_attained (N : Net n) (h6 : N.SixNet) :
    ∃ c : ℕ, (c : ℕ∞) = cDisc N ∧ ∃ S : EdgeSweep N c, S.NoRetreat := by
  classical
  have hcNR : cNR N ≠ ⊤ := by rw [(N.sixNet h6).1]; exact cDisc_ne_top N
  have hex : ∃ c : ℕ, ∃ S : EdgeSweep N c, S.NoRetreat := by
    by_contra hcon
    push Not at hcon
    apply hcNR
    unfold cNR
    exact le_antisymm le_top (le_iInf₂ fun c ⟨S, hS⟩ => (hcon c S hS).elim)
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rw [← (N.sixNet h6).1]
  unfold cNR
  exact le_antisymm (le_iInf₂ fun c hc => by exact_mod_cast Nat.find_min' hex hc)
    (iInf₂_le (Nat.find hex) (Nat.find_spec hex))

/-- The 6-net theorem of the party line, from the edge-loop theorem: on a net with every degree at most 6, a sweepout
with no retreat attains the hex circumference. -/
theorem sixNetAttained_of_edgeLoop (N : Net n) (hE : EdgeLoopTheorem N) : SixNetAttained N := by
  intro h6
  obtain ⟨c, hc, S, hS⟩ := N.sixNet_attained h6
  refine ⟨c, ?_, S, hS⟩
  rw [hE, ← hc]
  rfl

end Chambers
