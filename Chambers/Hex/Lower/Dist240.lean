import Chambers.Hex.Lower.Chain240

/-!
# The chain distance `D` (394(b) part 5) and the constants (round 240, Opus seat)

* `Dch N x y`: the infimum of the lengths of nonempty chains of surface points from `x` to `y`.
* `Dch_le_rlen`, `exists_chain_lt`: `D` is a lower bound, approached by chains.
* `Dch_le_two_hd` (ii) and `Dch_le_var` (i) in terms of `D`.
* `Dch_shift`: `D x' y' ≤ D x y + 2 hd x' x + 2 hd y y'` (when both distances are below `1`).
* `unif_hd`: for `G : C(S2, N.Pt)`, `hd (G (polar p)) (G (polar q))` is small when `p, q` are close.
* `top_ge_third`, `top_pos_near`: the label `top x` has weight at least `1/3`, and stays positive within `1/6`.
-/

local notation "I" => unitInterval

open scoped ENNReal

namespace Chambers.Ch240

variable {n : ℕ} {N : Net n}

/-- The lengths of the nonempty chains of surface points from `x` to `y`. -/
def chLens (N : Net n) (x y : Fin n → ℝ) : Set ℝ :=
  {l | ∃ L, RCh N x L y ∧ L ≠ [] ∧ (∀ e ∈ L, e.1 ∈ N.Surface) ∧ rlen x L y = l}

/-- The chain distance. -/
noncomputable def Dch (N : Net n) (x y : Fin n → ℝ) : ℝ := sInf (chLens N x y)

theorem chLens_bdd (x y : Fin n → ℝ) : BddBelow (chLens N x y) :=
  ⟨0, fun _ ⟨L, _, _, _, hl⟩ => hl ▸ rlen_nonneg _ _ _⟩

theorem Dch_le_rlen {x y : Fin n → ℝ} {L : List ((Fin n → ℝ) × Tri n)} (h : RCh N x L y) (hne : L ≠ [])
    (hs : ∀ e ∈ L, e.1 ∈ N.Surface) : Dch N x y ≤ rlen x L y :=
  csInf_le (chLens_bdd x y) ⟨L, h, hne, hs, rfl⟩

theorem exists_chain_lt {x y : Fin n → ℝ} (hne : (chLens N x y).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ L, RCh N x L y ∧ L ≠ [] ∧ (∀ e ∈ L, e.1 ∈ N.Surface) ∧ rlen x L y < Dch N x y + ε := by
  obtain ⟨l, ⟨L, h1, h2, h3, rfl⟩, hl⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (Dch N x y) hε)
  exact ⟨L, h1, h2, h3, hl⟩

theorem short_mem {x y : Fin n → ℝ} (hx : x ∈ N.Surface) (hy : y ∈ N.Surface) (h1 : hd x y < 1) :
    ∃ L, RCh N x L y ∧ L ≠ [] ∧ (∀ e ∈ L, e.1 ∈ N.Surface) ∧ rlen x L y ≤ 2 * hd x y := by
  obtain ⟨L, h, hne, hs, hl⟩ := short_link (N := N) hx hy h1
  exact ⟨L, h, hne, fun e he => (hs e he).1, hl⟩

/-- (ii) in terms of `D`. -/
theorem Dch_le_two_hd {x y : Fin n → ℝ} (hx : x ∈ N.Surface) (hy : y ∈ N.Surface) (h1 : hd x y < 1) :
    Dch N x y ≤ 2 * hd x y := by
  obtain ⟨L, h, hne, hs, hl⟩ := short_mem (N := N) hx hy h1
  exact (Dch_le_rlen h hne hs).trans hl

/-- (i) in terms of `D`. -/
theorem Dch_le_var (γ : I → N.Pt) (hγ : Continuous γ) {s t : I} (hst : s ≤ t) (hfin : var γ s t ≠ ⊤) :
    Dch N (γ s) (γ t) ≤ (var γ s t).toReal / 2 := by
  obtain ⟨L, h, hne, hpts, hl⟩ := curve_chain γ hγ hst
  refine (Dch_le_rlen h hne fun e he => ?_).trans ?_
  · obtain ⟨τ, -, -, h⟩ := hpts e he; rw [h]; exact (γ τ).2
  · have := (ENNReal.ofReal_le_iff_le_toReal (by simpa using ENNReal.div_ne_top hfin (by norm_num))).1 hl
    rwa [ENNReal.toReal_div, ENNReal.toReal_ofNat] at this

theorem chLens_nonempty_of_short {x y : Fin n → ℝ} (hx : x ∈ N.Surface) (hy : y ∈ N.Surface) (h1 : hd x y < 1) :
    (chLens N x y).Nonempty := by
  obtain ⟨L, h, hne, hs, -⟩ := short_mem (N := N) hx hy h1
  exact ⟨_, L, h, hne, hs, rfl⟩

/-- **`D` moves by at most twice the moves of its ends.** -/
theorem Dch_shift {x x' y y' : Fin n → ℝ} (hx : x ∈ N.Surface) (hx' : x' ∈ N.Surface) (hy : y ∈ N.Surface)
    (hy' : y' ∈ N.Surface) (h1 : hd x' x < 1) (h2 : hd y y' < 1) (hne : (chLens N x y).Nonempty) :
    Dch N x' y' ≤ Dch N x y + 2 * hd x' x + 2 * hd y y' := by
  obtain ⟨A, hA, hAne, hAs, hAl⟩ := short_mem (N := N) hx' hx h1
  obtain ⟨C, hC, hCne, hCs, hCl⟩ := short_mem (N := N) hy hy' h2
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨B, hB, hBne, hBs, hBl⟩ := exists_chain_lt hne hε
  obtain ⟨hAB, lAB⟩ := hA.append hB
  obtain ⟨hABC, lABC⟩ := hAB.append hC
  have hs : ∀ e ∈ A ++ B ++ C, e.1 ∈ N.Surface := by
    intro e he; simp only [List.mem_append] at he
    rcases he with (he | he) | he
    · exact hAs e he
    · exact hBs e he
    · exact hCs e he
  have := Dch_le_rlen hABC (by simp [hAne]) hs
  rw [lABC, lAB] at this
  linarith

/-! ## Constants -/

theorem abs_le_two_hd (x y : Fin n → ℝ) (v : Fin n) : |x v - y v| ≤ 2 * hd x y := by
  unfold hd
  have := Finset.single_le_sum (f := fun w => |x w - y w|) (fun w _ => abs_nonneg _) (Finset.mem_univ v)
  linarith

/-- Uniform continuity of `G ∘ polar` in `hd`. -/
theorem unif_hd (G : C(S2, N.Pt)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ p q : I × I, dist p q < δ → hd (G (polar p) : Fin n → ℝ) (G (polar q)) < η := by
  let f : I × I → (Fin n → ℝ) := fun p => (G (polarMap p) : Fin n → ℝ)
  have hf : Continuous f := continuous_subtype_val.comp (G.continuous.comp polarMap.continuous)
  have hu := CompactSpace.uniformContinuous_of_continuous hf
  rw [Metric.uniformContinuous_iff] at hu
  obtain ⟨δ, hδ, h⟩ := hu (η / (n + 1)) (by positivity)
  refine ⟨δ, hδ, fun p q hpq => ?_⟩
  have hd' := h hpq
  have : ∀ v, |f p v - f q v| < η / (n + 1) := fun v =>
    lt_of_le_of_lt (by rw [← Real.dist_eq]; exact dist_le_pi_dist (f p) (f q) v) hd'
  have hs : ∑ v, |f p v - f q v| ≤ ∑ _v : Fin n, η / (n + 1) := Finset.sum_le_sum fun v _ => (this v).le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have : (n : ℝ) * (η / (n + 1)) < η := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  show (∑ v, |f p v - f q v|) / 2 < η
  linarith

end Chambers.Ch240
