import Chambers.Hex.Fill
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Homotopy.Basic

/-!
# Sweepouts in the hex metric

A sweepout is a map `G` from the round 2-sphere to the surface that covers it once: some sweepout by edge loops
approximates it simplicially (this is degree `±1`, by simplicial approximation, not formalized here). Read in polar
coordinates `(t, s)`, `t` the time and `s` the parameter of the curve, it is a family of closed curves, constant at
`t = 0` and `t = 1`, each of finite hex length, the length varying continuously with `t`. The hex circumference
`hexC` is the least longest curve over all sweepouts.

A sweepout is simple when its curves at interior times are simple closed curves, monotone when they bound nested
closed regions, and side-parallel when every curve is a finite chain of straight pieces, each inside a face and
parallel to a side of it.
-/

open scoped ENNReal
open Real

/-- The unit interval (the scoped notation of `unitInterval` would also make `σ` a token). -/
local notation "I" => unitInterval

noncomputable section

namespace Chambers

variable {n : ℕ}

/-! ## The sphere -/

/-- The round unit 2-sphere in Euclidean `ℝ³`. -/
abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

theorem polar_mem (t s : ℝ) :
    !₂[sin (π * t) * cos (2 * π * s), sin (π * t) * sin (2 * π * s), cos (π * t)] ∈ S2 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Real.norm_eq_abs, sq_abs,
    Matrix.head_cons, Matrix.tail_cons]
  have h1 := sin_sq_add_cos_sq (π * t)
  have h2 := sin_sq_add_cos_sq (2 * π * s)
  linear_combination (sin (π * t) ^ 2) * h2 + h1

/-- Polar coordinates on the sphere: `t` runs from the north pole (`t = 0`) to the south pole (`t = 1`), `s` once
around the circle of latitude. -/
def polar : I × I → S2 := fun (t, s) =>
  ⟨!₂[sin (π * t) * cos (2 * π * s), sin (π * t) * sin (2 * π * s), cos (π * t)], polar_mem t s⟩

/-! ### `polar` is continuous and onto, with the expected fibres (V7) -/

/-- The coordinates of `polar`. -/
theorem coe_polar (t s : I) :
    (polar (t, s) : EuclideanSpace ℝ (Fin 3)) =
      !₂[sin (π * t) * cos (2 * π * s), sin (π * t) * sin (2 * π * s), cos (π * t)] :=
  rfl

theorem continuous_polar : Continuous polar := by
  show Continuous fun p : I × I => (⟨!₂[sin (π * p.1) * cos (2 * π * p.2), sin (π * p.1) * sin (2 * π * p.2),
    cos (π * p.1)], polar_mem p.1 p.2⟩ : S2)
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 _).comp
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

/-- Equality of two values of `polar`, coordinate by coordinate. -/
theorem polar_eq_polar_iff_coords {t s t' s' : I} :
    polar (t, s) = polar (t', s') ↔
      sin (π * t) * cos (2 * π * s) = sin (π * t') * cos (2 * π * s') ∧
      sin (π * t) * sin (2 * π * s) = sin (π * t') * sin (2 * π * s') ∧
      cos (π * t) = cos (π * t') := by
  rw [← Subtype.coe_inj, coe_polar, coe_polar, (WithLp.toLp_injective 2).eq_iff]
  simp [Matrix.vecCons_inj]

/-- The fibres of `polar`: it identifies each pole's circle to a point and the seam `s = 0` with `s = 1`, and is
otherwise injective. -/
theorem polar_eq_polar_iff {t s t' s' : I} :
    polar (t, s) = polar (t', s') ↔
      t = t' ∧ (t = 0 ∨ t = 1 ∨ s = s' ∨ (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 0)) := by
  rw [polar_eq_polar_iff_coords]
  have hpi := Real.pi_pos
  constructor
  · rintro ⟨h0, h1, h2⟩
    have ht : t = t' := by
      have hmem : ∀ u : I, π * (u : ℝ) ∈ Set.Icc 0 π := fun u =>
        ⟨mul_nonneg hpi.le u.2.1, mul_le_of_le_one_right hpi.le u.2.2⟩
      exact Subtype.ext (mul_left_cancel₀ hpi.ne' (Real.injOn_cos (hmem t) (hmem t') h2))
    subst ht
    refine ⟨rfl, ?_⟩
    by_cases ht0 : t = 0
    · exact Or.inl ht0
    by_cases ht1 : t = 1
    · exact Or.inr (Or.inl ht1)
    right; right
    have ht0' : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 (fun h => ht0 (Subtype.ext h.symm))
    have ht1' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h => ht1 (Subtype.ext h))
    have hsin : 0 < sin (π * t) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi ht0') (by nlinarith)
    have hc := mul_left_cancel₀ hsin.ne' h0
    have hs := mul_left_cancel₀ hsin.ne' h1
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hc hs)
    have hk' : (s : ℝ) - s' = k := by
      have : 2 * π * ((s : ℝ) - s') = 2 * π * k := by linarith
      exact mul_left_cancel₀ (by positivity) this
    have hs0 := s.2.1
    have hs1 := s.2.2
    have hs0' := s'.2.1
    have hs1' := s'.2.2
    have hkle : k ≤ 1 := by exact_mod_cast (show (k : ℝ) ≤ 1 by linarith)
    have hkge : -1 ≤ k := by exact_mod_cast (show (-1 : ℝ) ≤ k by linarith)
    interval_cases k <;> push_cast at hk'
    · exact Or.inr (Or.inl ⟨Subtype.ext (by rw [Set.Icc.coe_zero]; linarith),
        Subtype.ext (by rw [Set.Icc.coe_one]; linarith)⟩)
    · exact Or.inl (Subtype.ext (by linarith))
    · exact Or.inr (Or.inr ⟨Subtype.ext (by rw [Set.Icc.coe_one]; linarith),
        Subtype.ext (by rw [Set.Icc.coe_zero]; linarith)⟩)
  · rintro ⟨rfl, h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · subst h; simp
    · subst h; simp
    · subst h; simp
    · subst h1; subst h2; simp
    · subst h1; subst h2; simp

/-- `polar` is onto: `t` from `arccos` of the third coordinate, `s` from the argument of the first two. -/
theorem polar_surjective : Function.Surjective polar := by
  rintro ⟨x, hx⟩
  have hnorm : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at hx
    simpa [Real.norm_eq_abs, sq_abs] using hx
  have hz1 : -1 ≤ x 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2 + 1)]
  have hz2 : x 2 ≤ 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2 - 1)]
  have hpi := Real.pi_pos
  set w : ℂ := ⟨x 0, x 1⟩ with hw
  have hwn : ‖w‖ = √(1 - x 2 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]
    congr 1
    linear_combination hnorm
  let t : I := ⟨arccos (x 2) / π, div_nonneg (Real.arccos_nonneg _) hpi.le,
    (div_le_one hpi).mpr (Real.arccos_le_pi _)⟩
  let s : I := ⟨Int.fract (Complex.arg w / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine ⟨(t, s), Subtype.ext ?_⟩
  have hπt : π * (arccos (x 2) / π) = arccos (x 2) := by field_simp
  have h2πs : 2 * π * Int.fract (Complex.arg w / (2 * π)) =
      Complex.arg w - (⌊Complex.arg w / (2 * π)⌋ : ℝ) * (2 * π) := by
    rw [Int.fract]
    field_simp
  rw [coe_polar]
  ext i
  fin_cases i
  · simp only [t, s, hπt, h2πs, Real.sin_arccos, Real.cos_sub_int_mul_two_pi, ← hwn, Complex.norm_mul_cos_arg]
    simp [hw]
  · simp only [t, s, hπt, h2πs, Real.sin_arccos, Real.sin_sub_int_mul_two_pi, ← hwn, Complex.norm_mul_sin_arg]
    simp [hw]
  · simp [t, hπt, Real.cos_arccos hz1 hz2]

/-- `polar` is a quotient map: a continuous surjection from a compact space onto a Hausdorff one. -/
theorem isQuotientMap_polar : Topology.IsQuotientMap polar :=
  IsQuotientMap.of_surjective_continuous polar_surjective continuous_polar

/-! ### The squaring map on the latitude circles -/

/-- `polar` as a continuous map. -/
def polarMap : C(I × I, S2) := ⟨polar, continuous_polar⟩

theorem isQuotientMap_polarMap : Topology.IsQuotientMap polarMap := isQuotientMap_polar

/-- The formula of `polar` at the doubled angle `2 s`. -/
def polarDouble : I × I → S2 := fun (t, s) =>
  ⟨!₂[sin (π * t) * cos (2 * π * (2 * s)), sin (π * t) * sin (2 * π * (2 * s)), cos (π * t)], polar_mem t (2 * s)⟩

theorem continuous_polarDouble : Continuous polarDouble := by
  show Continuous fun p : I × I => (⟨!₂[sin (π * p.1) * cos (2 * π * (2 * p.2)),
    sin (π * p.1) * sin (2 * π * (2 * p.2)), cos (π * p.1)], polar_mem p.1 (2 * p.2)⟩ : S2)
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 _).comp
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

/-- `polarDouble` is constant on the fibres of `polar`. -/
theorem polarDouble_factorsThrough : Function.FactorsThrough polarDouble polar := by
  have hseam : ∀ t : I, polarDouble (t, 0) = polarDouble (t, 1) := by
    intro t
    apply Subtype.ext
    have h4 : 2 * π * (2 * ((1 : I) : ℝ)) = ((2 : ℕ) : ℝ) * (2 * π) := by simp; ring
    have hc : cos (2 * π * (2 * ((1 : I) : ℝ))) = 1 := by rw [h4, cos_nat_mul_two_pi]
    have hs : sin (2 * π * (2 * ((1 : I) : ℝ))) = 0 := by
      rw [h4, show ((2 : ℕ) : ℝ) * (2 * π) = ((4 : ℕ) : ℝ) * π by push_cast; ring, sin_nat_mul_pi]
    simp only [polarDouble, hc, hs]
    simp
  rintro ⟨t, s⟩ ⟨t', s'⟩ h
  obtain ⟨rfl, h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := polar_eq_polar_iff.mp h
  · subst h; apply Subtype.ext; simp [polarDouble]
  · subst h; apply Subtype.ext; simp [polarDouble]
  · rw [h]
  · rw [h1, h2]; exact hseam t
  · rw [h1, h2]; exact (hseam t).symm

/-- `z ↦ z²` on the latitude circles: on each circle of latitude the angle `2π s` doubles (`z ↦ z² / |z|` in the
coordinate `z = x + i y`), so the sphere is covered twice. -/
def sphereSq : C(S2, S2) :=
  isQuotientMap_polarMap.lift ⟨polarDouble, continuous_polarDouble⟩ polarDouble_factorsThrough

theorem sphereSq_polar (t s : I) : sphereSq (polar (t, s)) = polarDouble (t, s) :=
  DFunLike.congr_fun
    (isQuotientMap_polarMap.lift_comp ⟨polarDouble, continuous_polarDouble⟩ polarDouble_factorsThrough) (t, s)

/-! ## Sweepouts -/

/-- `G` covers the surface once, with either sign: some sweepout `W` by edge loops (signed count `1` on every face, or
`-1` on every face) approximates it simplicially: at every point of the sphere, the vertices of the face, edge or vertex
that carries the filled-in map's value are among those that carry `G`'s. -/
def CoversOnce {N : Net n} (G : C(S2, N.Pt)) : Prop :=
  ∃ (c : ℕ) (hc : 0 < c) (W : EdgeSweep N c) (hT : 0 < W.T), W.IsSweep ∧
    ∀ (t s : I) (v : Fin n), 0 < fillPath W hc hT t s v → 0 < (G (polar (t, s)) : Fin n → ℝ) v

/-- A sweepout of the surface of `N` in the hex metric. -/
structure HexSweepout (N : Net n) where
  /-- The map from the sphere. -/
  G : C(S2, N.Pt)
  /-- `G` covers the surface once, with either sign. -/
  coversOnce : CoversOnce G
  /-- Every curve of the sweepout has finite hex length. -/
  lengthFinite : ∀ t : I, hexLen (fun s => G (polar (t, s))) ≠ ⊤
  /-- The hex length of the curve varies continuously with the time. -/
  lengthCont : Continuous (fun t : I => hexLen (fun s => G (polar (t, s))))

namespace HexSweepout

variable {N : Net n} (S : HexSweepout N)

/-- The curve at time `t`. -/
def curve (t : I) : I → N.Pt := fun s => S.G (polar (t, s))

/-- The hex length of the longest curve. -/
def maxLen : ℝ≥0∞ := ⨆ t, hexLen (S.curve t)

end HexSweepout

/-- The hex circumference: the least longest curve of a sweepout. -/
def hexC (N : Net n) : ℝ≥0∞ := ⨅ S : HexSweepout N, S.maxLen

/-! ## Simple, monotone and side-parallel sweepouts -/

namespace HexSweepout

variable {N : Net n} (S : HexSweepout N)

/-- The curves at interior times are simple closed curves: injective on `[0, 1)`. -/
def Simple : Prop :=
  ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → ∀ s s' : I, (s : ℝ) < 1 → (s' : ℝ) < 1 →
    S.curve t s = S.curve t s' → s = s'

/-- The curves bound nested closed regions `R t`, growing from the starting point to the whole surface. -/
def Monotone : Prop :=
  ∃ R : I → Set N.Pt, _root_.Monotone R ∧ (∀ t, IsClosed (R t)) ∧
    (∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → frontier (R t) = Set.range (S.curve t)) ∧
    R 0 = {S.curve 0 0} ∧ R 1 = Set.univ

end HexSweepout

/-- The point `a + u (b - a)` of `I`. -/
def lerpI (a b u : I) : I :=
  ⟨a + u * (b - a), by
    have ha := a.2; have hb := b.2; have hu := u.2
    simp only [Set.mem_Icc] at ha hb hu ⊢
    constructor <;> nlinarith⟩

/-- A side-parallel piece of the curve `γ` from `a` to `b`: a straight segment inside a face, parallel to a side of
it (at most two coordinates change), run monotonically at any speed. -/
def SideParallelPiece {N : Net n} (γ : I → N.Pt) (a b : I) : Prop :=
  ∃ f ∈ N.faces, InFace f (γ a) ∧ InFace f (γ b) ∧
    (Finset.univ.filter (fun v => (γ a : Fin n → ℝ) v ≠ (γ b : Fin n → ℝ) v)).card ≤ 2 ∧
    ∃ ρ : C(I, I), Monotone ρ ∧ ρ 0 = 0 ∧ ρ 1 = 1 ∧
      ∀ u : I, (γ (lerpI a b u) : Fin n → ℝ) = (1 - (ρ u : ℝ)) • (γ a : Fin n → ℝ) + (ρ u : ℝ) • (γ b : Fin n → ℝ)

/-- A side-parallel curve: a finite chain of side-parallel pieces. -/
def SideParallelCurve {N : Net n} (γ : I → N.Pt) : Prop :=
  ∃ (k : ℕ) (σ : Fin (k + 1) → I), StrictMono σ ∧ σ 0 = 0 ∧ σ (Fin.last k) = 1 ∧
    ∀ i : Fin k, SideParallelPiece γ (σ i.castSucc) (σ i.succ)

/-- Every curve of the sweepout is side-parallel. -/
def HexSweepout.SideParallel {N : Net n} (S : HexSweepout N) : Prop := ∀ t, SideParallelCurve (S.curve t)

end Chambers
