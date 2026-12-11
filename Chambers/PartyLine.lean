import Chambers.Hex.Sweepout
import Chambers.Hex.Fill
import Chambers.NoRetreat
import Chambers.Orders
import Chambers.Examples.Nets
import Mathlib.Data.Real.ENatENNReal

/-!
# The party line

The statements of the report (version 54) on the hex circumference and on sweepouts with no retreat, and the targets
their proofs need, as named propositions. None is assumed: each is a `def … : Prop`, and none appears as a hypothesis
or a structure field.
-/

open scoped ENNReal

/-- The unit interval (the scoped notation of `unitInterval` would also make `σ` a token). -/
local notation "I" => unitInterval

namespace Chambers

variable {n : ℕ}

/-! ## The party line -/

/-- The edge-loop theorem: the hex circumference is the discrete circumference, the least length of a sweepout by
edge loops.

PROVED in the report, version 54, accepted by two of the five readers; in Lean only `≤` is proved
(`Filled.hexC_le_cDisc`, Chambers/Hex/Filled.lean). -/
def EdgeLoopTheorem (N : Net n) : Prop := hexC N = ((cDisc N : ℕ∞) : ℝ≥0∞)

/-- Simple, monotone, side-parallel sweepouts come within every `ε > 0` of the hex circumference.

PROVED in the report, version 54, accepted by two of the five readers; not proved here. -/
def SideParallelBelow (N : Net n) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ S : HexSweepout N, S.Simple ∧ S.Monotone ∧ S.SideParallel ∧ S.maxLen < hexC N + ε

/-- Every simple monotone sweepout of the tetrahedron has a curve of hex length more than `2`.

PROVED in the report, version 54, accepted by two of the five readers; not proved here. -/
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

/-- A map covers the surface once exactly when it is homotopic to a homeomorphism (Hopf's theorem).

TARGET; not proved here. -/
def CoversOnceIffHomotopic (N : Net n) : Prop :=
  ∀ G : C(S2, N.Pt), CoversOnce G ↔ ∃ h : S2 ≃ₜ N.Pt, G.Homotopic (h : C(S2, N.Pt))

/-- No constant map from the sphere to the surface covers it once.

Proved in Lean as `Filled.not_coversOnce_const` (Chambers/Hex/Filled.lean). -/
def ConstNotCovering (N : Net n) : Prop := ∀ p : N.Pt, ¬ CoversOnce (ContinuousMap.const S2 p)

/-- No map covering twice, a homeomorphism after `z ↦ z²` on the latitude circles (`sphereSq`), covers once.

TARGET; not proved here. -/
def DoubleNotCovering (N : Net n) : Prop := ∀ h : S2 ≃ₜ N.Pt, ¬ CoversOnce ((h : C(S2, N.Pt)).comp sphereSq)

/-- The surface of a net is a 2-sphere.

TARGET (from the combinatorial conditions on a net); not proved here. -/
def SurfaceIsSphere (N : Net n) : Prop := Nonempty (S2 ≃ₜ N.Pt)

/-- A sweepout by edge loops gives a sweepout in the hex metric: for every sweepout `W` by edge loops of length
`c > 0` there is a `HexSweepout` with no curve longer than `c` whose curve at each time `k / T` is the row curve of
row `k`. Stated as existence; `FilledInIsSweepout` names the map.

TARGET; not proved here. -/
def FilledInExists (N : Net n) : Prop :=
  ∀ (c : ℕ) (hc : 0 < c) (W : EdgeSweep N c) (hW : W.IsSweep),
    ∃ S : HexSweepout N, S.maxLen ≤ c ∧
      ∀ (k : Fin (W.T + 1)) (t : I), (t : ℝ) = ((k : ℕ) : ℝ) / W.T → S.curve t = N.rowCurve hc (hW.1.1 k)

/-- The filled-in map of a sweepout by edge loops is a sweepout in the hex metric: for every sweepout `W` by edge
loops of length `c > 0` there is a side-parallel `HexSweepout` with no curve longer than `c` whose map, in polar
coordinates, is `fillPath W`.

TARGET; not proved here. -/
def FilledInIsSweepout (N : Net n) : Prop :=
  ∀ (c : ℕ) (hc : 0 < c) (W : EdgeSweep N c) (hW : W.IsSweep), ∃ S : HexSweepout N,
    (∀ t s : I, (S.G (polar (t, s)) : Fin n → ℝ) = fillPath W hc hW.T_pos t s) ∧ S.maxLen ≤ c ∧ S.SideParallel

/-! ## The party line, discrete half -/

/-- `x` is the length of a sweepout with no retreat (so `x` is finite). -/
def NRAttains (N : Net n) (x : ℝ≥0∞) : Prop := ∃ c : ℕ, (c : ℝ≥0∞) = x ∧ ∃ S : EdgeSweep N c, S.NoRetreat

/-- The order theorem: an order good at `c` gives a sweepout of length `c` with no retreat. (Its converse half,
`c_α` as an infimum over monotone sweepouts by tight curves, is not stated here.)

PROVED in the report, version 54, accepted by two of the five readers; proved in Lean as `Net.orderTheorem`
(Chambers/OrderTheorem.lean). -/
def OrderTheorem (N : Net n) : Prop :=
  ∀ (c : ℕ) (σ : Order n), N.GoodAt σ c → ∃ S : EdgeSweep N c, S.NoRetreat

/-- Some sweepout with no retreat is at most one step longer than the hex circumference.

PROVED in the report, version 54; not proved here. -/
def WithinOneStep (N : Net n) : Prop := ∃ c : ℕ, (c : ℝ≥0∞) ≤ hexC N + 1 ∧ ∃ S : EdgeSweep N c, S.NoRetreat

/-- On a net with every degree at most 6, a sweepout with no retreat attains the hex circumference.

PROVED in the report, version 54; proved in Lean from `EdgeLoopTheorem` (`sixNetAttained_of_edgeLoop` in
Chambers/SixNet/Theorem.lean). -/
def SixNetAttained (N : Net n) : Prop := N.SixNet → NRAttains N (hexC N)

/-- On every net with at most 14 vertices, a sweepout with no retreat attains the hex circumference.

MEASURED: an order good at the hex circumference found on each of the 398,438 nets, and the order theorem. -/
def SmallNetsAttained : Prop := ∀ (n : ℕ) (N : Net n), n ≤ 14 → NRAttains N (hexC N)

/-- The brief's question: on every net, a sweepout with no retreat attains the hex circumference.

OPEN. -/
def NoRetreatQuestion : Prop := ∀ (n : ℕ) (N : Net n), NRAttains N (hexC N)

/-- NC suffices, constant rows read as points: a fold-free sweepout with NC has no retreat.

Stated as a GUESS; NC and `NoRetreatPoint` agree on the 2,456 movies (MEASURED). REFUTED in Lean by
`not_NCSufficesPoint` (in `Chambers.Examples.NCInsufficient`): on `Examples.tetra`, the six-slot sweepout with rows
`000000`, `020301`, `021120`, `222222` and every diagonal A–C is fold-free of degree +1 and satisfies NC, yet every
lane map meeting the witness's time conditions crosses at vertex 0, so it has no witness
(`Examples.sixSlotSweep_not_noRetreatPoint`). An eight-slot sweepout of degree −1 on the same net does the same
(`Examples.eightSlotSweep_not_noRetreatPoint`), but only under the signed reading of rows used here: two of its rows
run against its sign, and with those two reversed it has a witness (MEASURED). -/
def NCSufficesPoint : Prop :=
  ∀ (n : ℕ) (N : Net n) (c : ℕ) (S : EdgeSweep N c), S.FoldFree → S.NC → S.NoRetreatPoint

/-- NC suffices: a fold-free sweepout with NC that keeps its constant rows at their vertices has no retreat.

Stated as a GUESS; NC with `KeepsVertices` and `NoRetreat` agree on the 2,456 movies (MEASURED). Equivalent to
`NCSufficesPoint` by trimming (a hand proof; not in Lean). REFUTED in Lean by `not_NCSuffices` (in
`Chambers.Examples.NCInsufficient`): the same six-slot sweepout also keeps its constant rows at their vertices
(`Examples.sixSlotSweep_keepsVertices`). -/
def NCSuffices : Prop :=
  ∀ (n : ℕ) (N : Net n) (c : ℕ) (S : EdgeSweep N c), S.FoldFree → S.NC → S.KeepsVertices → S.NoRetreat

end Chambers
