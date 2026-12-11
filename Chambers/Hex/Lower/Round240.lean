import Chambers.Hex.Lower.Chain240
import Chambers.Hex.Lower.Lat236

/-!
# Rounding (394(b) part 5, last step; round 240, Opus seat)

`rnd k x`: the floors of `k x` off a largest coordinate `top x`, and the rest at `top x`. For a point of the simplex
with `k x v ≥ 1` at each positive coordinate: sum `k`, the same support, every coordinate at least `k x v - 1`, at most
`k x v + n`, and `l1` distance to `k x` at most `2 n`.
-/

namespace Chambers.Ch240

variable {n : ℕ}

/-- A largest coordinate (`n > 0`). -/
noncomputable def top (hn : 0 < n) (x : Fin n → ℝ) : Fin n :=
  (Finset.univ.exists_max_image x ⟨⟨0, hn⟩, Finset.mem_univ _⟩).choose

theorem top_max (hn : 0 < n) (x : Fin n → ℝ) (v : Fin n) : x v ≤ x (top hn x) :=
  (Finset.univ.exists_max_image x ⟨⟨0, hn⟩, Finset.mem_univ _⟩).choose_spec.2 v (Finset.mem_univ _)

/-- Floors of `k x` away from a largest coordinate, and the (truncated) remainder there: for `x ≥ 0` of sum `1`, weights
of sum `k`. -/
noncomputable def rnd (hn : 0 < n) (k : ℕ) (x : Fin n → ℝ) : Fin n → ℕ := fun v =>
  if v = top hn x then k - ∑ w ∈ Finset.univ.erase (top hn x), ⌊(k : ℝ) * x w⌋₊ else ⌊(k : ℝ) * x v⌋₊

section
variable (hn : 0 < n) (k : ℕ) {x : Fin n → ℝ} (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1)
include hx0 hx1

theorem floor_sum_le : (∑ w ∈ Finset.univ.erase (top hn x), ⌊(k : ℝ) * x w⌋₊ : ℝ) ≤ k * (1 - x (top hn x)) := by
  calc (∑ w ∈ Finset.univ.erase (top hn x), (⌊(k : ℝ) * x w⌋₊ : ℝ))
      ≤ ∑ w ∈ Finset.univ.erase (top hn x), (k : ℝ) * x w :=
        Finset.sum_le_sum fun w _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hx0 w))
    _ = k * (1 - x (top hn x)) := by
        rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ _), hx1]

theorem floor_sum_le_k : ∑ w ∈ Finset.univ.erase (top hn x), ⌊(k : ℝ) * x w⌋₊ ≤ k := by
  have h := floor_sum_le hn k hx0 hx1
  have : (k : ℝ) * (1 - x (top hn x)) ≤ k := by
    have := hx0 (top hn x); nlinarith [Nat.cast_nonneg (α := ℝ) k]
  exact_mod_cast h.trans this

theorem rnd_top_real : ((rnd hn k x (top hn x) : ℕ) : ℝ) =
    k - ∑ w ∈ Finset.univ.erase (top hn x), (⌊(k : ℝ) * x w⌋₊ : ℝ) := by
  have : rnd hn k x (top hn x) = k - ∑ w ∈ Finset.univ.erase (top hn x), ⌊(k : ℝ) * x w⌋₊ := if_pos rfl
  rw [this, Nat.cast_sub (floor_sum_le_k hn k hx0 hx1)]
  push_cast; rfl

theorem rnd_sum : ∑ v, rnd hn k x v = k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (top hn x))]
  have : ∑ v ∈ Finset.univ.erase (top hn x), rnd hn k x v =
      ∑ w ∈ Finset.univ.erase (top hn x), ⌊(k : ℝ) * x w⌋₊ :=
    Finset.sum_congr rfl fun v hv => by simp [rnd, Finset.ne_of_mem_erase hv]
  rw [this]
  have : rnd hn k x (top hn x) = k - ∑ w ∈ Finset.univ.erase (top hn x), ⌊(k : ℝ) * x w⌋₊ := if_pos rfl
  rw [this]
  exact Nat.sub_add_cancel (floor_sum_le_k hn k hx0 hx1)

/-- Every coordinate at least `k x v - 1`. -/
theorem rnd_ge (v : Fin n) : (k : ℝ) * x v - 1 ≤ rnd hn k x v := by
  by_cases hv : v = top hn x
  · subst hv
    rw [rnd_top_real hn k hx0 hx1]
    have := floor_sum_le hn k hx0 hx1
    nlinarith
  · simp only [rnd, if_neg hv]
    have := Nat.lt_floor_add_one ((k : ℝ) * x v)
    linarith

/-- The `l1` distance to `k x` is at most `2 n`. -/
theorem rnd_l1 : ∑ v, |(rnd hn k x v : ℝ) - k * x v| ≤ 2 * n := by
  have hoff : ∀ w ∈ Finset.univ.erase (top hn x), |(rnd hn k x w : ℝ) - k * x w| ≤ 1 := by
    intro w hw
    simp only [rnd, if_neg (Finset.ne_of_mem_erase hw)]
    have h0 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (hx0 w))
    have h1 := Nat.lt_floor_add_one ((k : ℝ) * x w)
    rw [abs_le]; constructor <;> linarith
  have htop : |(rnd hn k x (top hn x) : ℝ) - k * x (top hn x)| ≤ n := by
    rw [rnd_top_real hn k hx0 hx1]
    have e : (k : ℝ) - ∑ w ∈ Finset.univ.erase (top hn x), (⌊(k : ℝ) * x w⌋₊ : ℝ) - k * x (top hn x) =
        ∑ w ∈ Finset.univ.erase (top hn x), ((k : ℝ) * x w - ⌊(k : ℝ) * x w⌋₊) := by
      have hxe : ∑ w ∈ Finset.univ.erase (top hn x), x w = 1 - x (top hn x) := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), hx1]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hxe]; ring
    rw [e, abs_of_nonneg (Finset.sum_nonneg fun w _ => sub_nonneg.2
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hx0 w))))]
    calc _ ≤ ∑ w ∈ Finset.univ.erase (top hn x), (1 : ℝ) :=
          Finset.sum_le_sum fun w _ => by have := Nat.lt_floor_add_one ((k : ℝ) * x w); linarith
      _ ≤ n := by simp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (top hn x))]
  have := Finset.sum_le_sum hoff
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at this
  have hn1 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  linarith

/-- The same support, when `k x v ≥ 1` at every positive coordinate. -/
theorem rnd_pos_iff (hk : ∀ v, 0 < x v → 1 ≤ (k : ℝ) * x v) (v : Fin n) : 0 < rnd hn k x v ↔ 0 < x v := by
  constructor
  · intro h
    by_contra hx
    have hxv : x v = 0 := le_antisymm (not_lt.1 hx) (hx0 v)
    by_cases hv : v = top hn x
    · -- the largest coordinate is positive, as the sum is 1
      have : ∑ w, x w ≤ ∑ _w : Fin n, (0 : ℝ) := Finset.sum_le_sum fun w _ => by
        have := top_max hn x w; rw [← hv, hxv] at this; exact this
      simp [hx1] at this; linarith
    · simp only [rnd, if_neg hv, hxv, mul_zero, Nat.floor_zero] at h; exact lt_irrefl _ h
  · intro h
    have := rnd_ge hn k hx0 hx1 v
    have h1 := hk v h
    have : (0 : ℝ) < rnd hn k x v ∨ (rnd hn k x v : ℝ) = 0 := by
      rcases Nat.eq_zero_or_pos (rnd hn k x v) with h0 | h0
      · right; simp [h0]
      · left; exact_mod_cast h0
    rcases this with h2 | h2
    · exact_mod_cast h2
    · by_cases hv : v = top hn x
      · subst hv
        rw [rnd_top_real hn k hx0 hx1] at h2
        have := floor_sum_le hn k hx0 hx1
        nlinarith
      · simp only [rnd, if_neg hv] at h2 ⊢
        exact Nat.floor_pos.2 h1

end

/-- Lengths after rounding: `l1 (rnd x) (rnd y) ≤ 2 k hd x y + 4 n`. -/
theorem l1_rnd (hn : 0 < n) (k : ℕ) {x y : Fin n → ℝ} (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1)
    (hy0 : ∀ v, 0 ≤ y v) (hy1 : ∑ v, y v = 1) :
    (Lat.l1 (rnd hn k x) (rnd hn k y) : ℝ) ≤ 2 * k * hd x y + 4 * n := by
  unfold Lat.l1 hd
  push_cast
  have ex := rnd_l1 hn k hx0 hx1
  have ey := rnd_l1 hn k hy0 hy1
  have : ∀ v, |(rnd hn k x v : ℝ) - rnd hn k y v| ≤
      |(rnd hn k x v : ℝ) - k * x v| + k * |x v - y v| + |(rnd hn k y v : ℝ) - k * y v| := by
    intro v
    have e : (rnd hn k x v : ℝ) - rnd hn k y v =
        ((rnd hn k x v : ℝ) - k * x v) + k * (x v - y v) - ((rnd hn k y v : ℝ) - k * y v) := by ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (le_of_eq ?_)) le_rfl)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => this v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have : 2 * (k : ℝ) * ((∑ v, |x v - y v|) / 2) = k * ∑ v, |x v - y v| := by ring
  linarith

end Chambers.Ch240
