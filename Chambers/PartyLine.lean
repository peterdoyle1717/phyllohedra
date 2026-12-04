import Chambers.Hex.Sweepout
import Chambers.Examples.Nets
import Mathlib.Data.Real.ENatENNReal

/-!
# The party line, continuous half

The statements of the report (version 53) on the hex circumference, and the targets their proofs need, as named
propositions. None is assumed: each is a `def … : Prop`, and none appears as a hypothesis or a structure field.
-/

open scoped ENNReal

/-- The unit interval (the scoped notation of `unitInterval` would also make `σ` a token). -/
local notation "I" => unitInterval

namespace Chambers

variable {n : ℕ}

/-! ## The party line -/

/-- The edge-loop theorem: the hex circumference is the discrete circumference, the least length of a sweepout by
edge loops.

PROVED in the report, version 53, accepted by two of the five readers; not proved here. -/
def EdgeLoopTheorem (N : Net n) : Prop := hexC N = ((cDisc N : ℕ∞) : ℝ≥0∞)

/-- Simple, monotone, side-parallel sweepouts come within every `ε > 0` of the hex circumference.

PROVED in the report, version 53, accepted by two of the five readers; not proved here. -/
def SideParallelBelow (N : Net n) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ S : HexSweepout N, S.Simple ∧ S.Monotone ∧ S.SideParallel ∧ S.maxLen < hexC N + ε

/-- Every simple monotone sweepout of the tetrahedron has a curve of hex length more than `2`.

PROVED in the report, version 53, accepted by two of the five readers; not proved here. -/
def TetraAboveTwo : Prop :=
  ∀ S : HexSweepout Examples.tetra, S.Simple → S.Monotone → ∃ t, 2 < hexLen (S.curve t)

/-! ## Targets -/

/-- `hexLen` is the length for the hex path metric: for every continuous curve `γ` it is the supremum, over finite
monotone sequences `t_0 ≤ … ≤ t_k` in `I`, of `Σ hexDist (γ t_i) (γ t_{i+1})` (Burago–Burago–Ivanov, Prop. 2.3.12).
No finite partition into arcs inside faces is assumed.

TARGET; not proved here. -/
def HexLenIntrinsic (N : Net n) : Prop :=
  ∀ γ : C(I, N.Pt), hexLen ⇑γ =
    ⨆ p : ℕ × {u : ℕ → I // Monotone u}, ∑ i ∈ Finset.range p.1, hexDist (γ (p.2.1 i)) (γ (p.2.1 (i + 1)))

/-- No constant map from the sphere to the surface is homotopic to a homeomorphism.

TARGET; not proved here. -/
def ConstNotCovering (N : Net n) : Prop :=
  ∀ (p : N.Pt) (h : S2 ≃ₜ N.Pt), ¬ (ContinuousMap.const S2 p).Homotopic (h : C(S2, N.Pt))

/-- No map covering twice, a homeomorphism after `z ↦ z²` on the latitude circles (`sphereSq`), is homotopic to a
homeomorphism.

TARGET; not proved here. -/
def DoubleNotCovering (N : Net n) : Prop :=
  ∀ h h' : S2 ≃ₜ N.Pt, ¬ ((h : C(S2, N.Pt)).comp sphereSq).Homotopic (h' : C(S2, N.Pt))

/-- The surface of a net is a 2-sphere.

TARGET (from the combinatorial conditions on a net); not proved here. -/
def SurfaceIsSphere (N : Net n) : Prop := Nonempty (S2 ≃ₜ N.Pt)

/-- The filled-in map of a sweepout by edge loops gives a sweepout in the hex metric: for every sweepout `W` by edge
loops of length `c > 0` there is a `HexSweepout` with no curve longer than `c` whose curve at each time `k / T` is
the row curve of row `k`. Stated as existence; the filled-in map itself is not constructed here.

TARGET; not proved here. -/
def FilledInIsSweepout (N : Net n) : Prop :=
  ∀ (c : ℕ) (hc : 0 < c) (W : EdgeSweep N c) (hW : W.IsSweep),
    ∃ S : HexSweepout N, S.maxLen ≤ c ∧
      ∀ (k : Fin (W.T + 1)) (t : I), (t : ℝ) = ((k : ℕ) : ℝ) / W.T → S.curve t = N.rowCurve hc (hW.1.1 k)

end Chambers
