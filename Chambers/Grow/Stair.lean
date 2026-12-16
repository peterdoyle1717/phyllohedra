import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Periodic sequences without two descents in a row

Let `e : ℤ → ℤ` be periodic with period `c`, `e ≥ −1`, with sum at most 0 over a period, and suppose that between two
places where `e = −1`, at most `c` apart, `e` is not zero throughout. Then `e` is the second difference of a staircase:
a function `Y` that goes up by 0 or 1 at each step (`exists_stair`). In the application `e` is the number of faces on
one side of a closed walk at a visit, less three.
-/

namespace Chambers.Grow

/-- Every integer sequence has partial sums, forwards and backwards. -/
theorem exists_partial (e : ℤ → ℤ) : ∃ P : ℤ → ℤ, ∀ s, P (s + 1) = P s + e s := by
  refine ⟨fun s => ∑ i ∈ Finset.Ico 0 s, e i - ∑ i ∈ Finset.Ico s 0, e i, fun s => ?_⟩
  rcases le_or_gt 0 s with h | h
  · have h1 : Finset.Ico 0 (s + 1) = insert s (Finset.Ico 0 s) := by ext x; simp; omega
    have h2 : Finset.Ico (s + 1) 0 = ∅ := Finset.Ico_eq_empty (by omega)
    have h3 : Finset.Ico s 0 = ∅ := Finset.Ico_eq_empty (by omega)
    simp only [h1, h2, h3, Finset.sum_empty]
    rw [Finset.sum_insert (by simp)]
    ring
  · have h1 : Finset.Ico s 0 = insert s (Finset.Ico (s + 1) 0) := by ext x; simp; omega
    have h2 : Finset.Ico 0 (s + 1) = ∅ := Finset.Ico_eq_empty (by omega)
    have h3 : Finset.Ico 0 s = ∅ := Finset.Ico_eq_empty (by omega)
    simp only [h1, h2, h3, Finset.sum_empty]
    rw [Finset.sum_insert (by simp)]
    ring

variable {c : ℕ} {e P : ℤ → ℤ}

theorem partial_period (he : ∀ s, e (s + c) = e s) (hP : ∀ s, P (s + 1) = P s + e s) (s : ℤ) :
    P (s + c) - P s = P c - P 0 := by
  induction s using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have h1 := hP i
    have h2 := hP (i + c)
    have h3 := he i
    rw [show (i : ℤ) + 1 + c = i + c + 1 by ring]
    omega
  | pred i ih =>
    have h1 := hP (-i - 1)
    have h2 := hP (-i - 1 + c)
    have h3 := he (-i - 1)
    rw [show (-(i : ℤ) - 1) + 1 = -i by ring] at h1
    rw [show (-(i : ℤ) - 1) + c + 1 = -i + c by ring] at h2
    omega

theorem partial_period_mul (he : ∀ s, e (s + c) = e s) (hP : ∀ s, P (s + 1) = P s + e s) (s : ℤ) (k : ℕ) :
    P (s + k * c) - P s = k * (P c - P 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := partial_period he hP (s + k * c)
    rw [show s + ((k + 1 : ℕ) : ℤ) * c = s + k * c + c by push_cast; ring]
    push_cast
    linarith

/-- Under the hypothesis on descents, partial sums never drop by more than one. -/
theorem partial_ge (hc : 0 < c) (he : ∀ s, e (s + c) = e s) (hP : ∀ s, P (s + 1) = P s + e s) (hge : ∀ s, -1 ≤ e s)
    (hrun : ∀ (s : ℤ) (m : ℕ), 0 < m → m ≤ c → e s = -1 → (∀ j : ℕ, 0 < j → j < m → e (s + j) = 0) → e (s + m) ≠ -1) :
    ∀ (m : ℕ) (i : ℤ), -1 ≤ P (i + m) - P i := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i
    by_contra hlt
    have hmid : ∀ k : ℕ, 0 < k → k < m → P (i + k) - P i = -1 := by
      intro k h0 hk
      have h1 := ih k hk i
      have h2 := ih (m - k) (by omega) (i + k)
      rw [show i + (k : ℤ) + ((m - k : ℕ) : ℤ) = i + m by omega] at h2
      omega
    have hm2 : 2 ≤ m := by
      by_contra h
      obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
      · simp at hlt
      · have := hP i; have := hge i; push_cast at hlt; omega
    have h2 : P (i + m) - P i = -2 := by
      have h1 := hmid (m - 1) (by omega) (by omega)
      have h3 := hP (i + (m - 1 : ℕ))
      have h4 := hge (i + (m - 1 : ℕ))
      rw [show i + ((m - 1 : ℕ) : ℤ) + 1 = i + m by omega] at h3
      omega
    have hfirst : e i = -1 := by
      have h1 := hmid 1 (by omega) (by omega)
      have h3 := hP i
      push_cast at h1
      omega
    have hzero : ∀ j : ℕ, 0 < j → j < m - 1 → e (i + j) = 0 := by
      intro j h0 hj
      have h1 := hmid j h0 (by omega)
      have h3 := hmid (j + 1) (by omega) (by omega)
      have h4 := hP (i + j)
      push_cast at h3
      rw [show i + ((j : ℤ) + 1) = i + j + 1 by ring] at h3
      omega
    have hlast : e (i + (m - 1 : ℕ)) = -1 := by
      have h1 := hmid (m - 1) (by omega) (by omega)
      have h3 := hP (i + (m - 1 : ℕ))
      rw [show i + ((m - 1 : ℕ) : ℤ) + 1 = i + m by omega] at h3
      omega
    by_cases hmc : m - 1 ≤ c
    · exact hrun i (m - 1) (by omega) hmc hfirst hzero hlast
    · have h1 := hzero c hc (by omega)
      rw [he i] at h1
      omega

/-- **Staircase.** -/
theorem exists_stair (hc : 0 < c) (he : ∀ s, e (s + c) = e s) (hge : ∀ s, -1 ≤ e s)
    (hsum : ∑ i ∈ Finset.range c, e i ≤ 0)
    (hrun : ∀ (s : ℤ) (m : ℕ), 0 < m → m ≤ c → e s = -1 → (∀ j : ℕ, 0 < j → j < m → e (s + j) = 0) → e (s + m) ≠ -1) :
    ∃ (Y : ℤ → ℤ) (b : ℕ), b ≤ c ∧ (∀ s, Y (s + 1) = Y s ∨ Y (s + 1) = Y s + 1) ∧ (∀ s, Y (s + c) = Y s + b) ∧
      ∀ s, e s = (Y s - Y (s - 1)) - (Y (s + 1) - Y s) := by
  obtain ⟨P, hP⟩ := exists_partial e
  have hdrop := partial_ge hc he hP hge hrun
  have hS : P c - P 0 = ∑ i ∈ Finset.range c, e i := by
    have : ∀ k : ℕ, P k - P 0 = ∑ i ∈ Finset.range k, e i := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ← ih]; push_cast; rw [hP]; ring
    exact this c
  have hS0 : P c - P 0 = 0 := by
    have h1 := partial_period_mul he hP 0 2
    have h2 := hdrop (2 * c) 0
    push_cast at h1 h2
    omega
  have hper : ∀ s (k : ℕ), P (s + k * c) = P s := fun s k => by
    have := partial_period_mul he hP s k
    rw [hS0, mul_zero] at this
    omega
  have hall : ∀ i j, -1 ≤ P j - P i := by
    intro i j
    have h1 : i ≤ j + ((i - j).toNat : ℤ) * c := by
      have h2 := Int.self_le_toNat (i - j)
      have : ((i - j).toNat : ℤ) ≤ (i - j).toNat * c := le_mul_of_one_le_right (by omega) (by exact_mod_cast hc)
      omega
    have h3 := hdrop (j + ((i - j).toNat : ℤ) * c - i).toNat i
    rw [Int.toNat_of_nonneg (by omega), show i + (j + ((i - j).toNat : ℤ) * c - i) = j + (i - j).toNat * c by ring,
      hper] at h3
    exact h3
  obtain ⟨M, hM⟩ : ∃ M, ∀ s, M - P s = 0 ∨ M - P s = 1 := by
    by_cases h : ∃ j, P j = P 0 + 1
    · obtain ⟨j, hj⟩ := h
      exact ⟨P 0 + 1, fun s => by have := hall j s; have := hall s 0; omega⟩
    · push Not at h
      exact ⟨P 0, fun s => by have := hall 0 s; have := hall s 0; have := h s; omega⟩
  obtain ⟨Y, hY⟩ := exists_partial fun s => M - P (s + 1)
  have hYper := partial_period (c := c) (e := fun s => M - P (s + 1)) (P := Y)
    (fun s => by have := hper (s + 1) 1; simp only [Nat.cast_one, one_mul] at this ⊢
                 rw [show s + (c : ℤ) + 1 = s + 1 + c by ring, this]) hY
  have hstep : ∀ s, Y (s + 1) = Y s ∨ Y (s + 1) = Y s + 1 := fun s => by
    have h1 := hY s
    have h2 := hM (s + 1)
    simp only at h1
    omega
  have hb : ∀ k : ℕ, 0 ≤ Y k - Y 0 ∧ Y k - Y 0 ≤ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => have := hstep k; push_cast; omega
  refine ⟨Y, (Y c - Y 0).toNat, ?_, hstep, fun s => ?_, fun s => ?_⟩
  · have := hb c; omega
  · have := hb c; have := hYper s; omega
  · have h1 := hY s
    have h2 := hY (s - 1)
    have h3 := hP s
    simp only [sub_add_cancel] at h1 h2
    omega

end Chambers.Grow
