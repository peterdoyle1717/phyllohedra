import Chambers.SixNet.Theorem
import Chambers.Hex.EdgeLoop
import Chambers.Examples.Sweeps

/-!
# The 6-net package

On a net with every degree at most 6 (`Net.SixNet`), four numbers agree:

* `hexC N`, the circumference: the least, over sweepouts of the surface by closed curves, of the longest curve,
  lengths measured in the hex metric (each triangle a unit equilateral triangle);
* `cDisc N`, the least length of a sweepout by edge loops;
* `cNR N`, the least length of a sweepout by edge loops with no retreat;
* `N.balLen`, the least length of a balanced closed walk;

and some sweepout with no retreat has length exactly `cDisc N`. The first equality holds on every net
(`edgeLoopTheorem`); the others are `Net.sixNet` and `Net.sixNet_attained`.

So on 6-nets the circumference is `cDisc N`, and it can be computed as `N.balLen`.
-/

open scoped ENNReal

namespace Chambers

variable {n : ℕ}

/-- **The 6-net package.** On a net with every degree at most 6, the hex circumference is the least length of a
sweepout by edge loops, which equals the least length of one with no retreat and the least length of a balanced closed
walk; and a sweepout with no retreat attains it. -/
theorem Net.sixNetPackage (N : Net n) (h6 : N.SixNet) :
    hexC N = ((cDisc N : ℕ∞) : ℝ≥0∞) ∧ cNR N = cDisc N ∧ cDisc N = N.balLen ∧
      ∃ c : ℕ, (c : ℕ∞) = cDisc N ∧ ∃ S : EdgeSweep N c, S.NoRetreat :=
  ⟨edgeLoopTheorem N, (N.sixNet h6).1, (N.sixNet h6).2, N.sixNet_attained h6⟩

/-! ## Checks: the package applies, and is not vacuous, on the tetrahedron and the octahedron -/

theorem Examples.tetra_sixNet : Examples.tetra.SixNet := by unfold Net.SixNet; decide +kernel

theorem Examples.octa_sixNet : Examples.octa.SixNet := by unfold Net.SixNet; decide +kernel

/-- On the tetrahedron every one of the four numbers is 2. -/
theorem Examples.tetra_package :
    hexC Examples.tetra = 2 ∧ cNR Examples.tetra = 2 ∧ Examples.tetra.balLen = 2 := by
  obtain ⟨h1, h2, h3, -⟩ := Examples.tetra.sixNetPackage Examples.tetra_sixNet
  rw [Examples.cDisc_tetra] at h1 h2 h3
  exact ⟨by simpa using h1, h2, h3.symm⟩

end Chambers
