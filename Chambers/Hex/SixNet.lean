import Chambers.Hex.Lower.EqualTargetSol242

/-!
# The 6-net theorem in the hex metric

On a net with every degree at most 6 the hex circumference is the least length of a sweepout by edge loops
(`edgeLoopTheorem_of_sixNet`), and a sweepout with no retreat attains it (`sixNetAttained`). The new inequality is
`balLen N ≤ hexC N`: every sweepout by curves has a curve at least as long as the shortest balanced row.

The proof (Chambers/Hex/Lower): a sweepout by curves shorter than `m` gives a movie of closed polygons on the
surface, each shorter than `m`, that change near one point at a time. Each polygon rounds to loops of at most `m - 1`
edges. If `m ≤ balLen N` these loops are unbalanced, so each has a heavy level, and the heavy level is the same all
through the movie; but it starts at `0` and ends at `±1`.
-/

namespace Chambers

variable {n : ℕ}

open scoped ENNReal

/-- On a 6-net no sweepout by curves is shorter than the shortest balanced row. -/
theorem balLen_le_hexC (N : Net n) (h6 : N.SixNet) : ((N.balLen : ℕ∞) : ℝ≥0∞) ≤ hexC N :=
  R242Sol.balLen_le_hexC N h6

/-- On a 6-net the hex circumference is the least length of a sweepout by edge loops. -/
theorem edgeLoopTheorem_of_sixNet (N : Net n) (h6 : N.SixNet) : EdgeLoopTheorem N :=
  R242Sol.edgeLoop_sixNet N h6

/-- **The 6-net theorem**: on a 6-net a sweepout with no retreat attains the hex circumference. -/
theorem sixNetAttained (N : Net n) : SixNetAttained N :=
  R242Sol.sixNetAttained N

end Chambers
