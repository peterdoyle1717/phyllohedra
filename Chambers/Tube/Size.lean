import Chambers.Tube.Grown

/-!
# The size theorem for circumference 3 to 6

A 6-net of circumference `g`, `3 ≤ g ≤ 6`, with at least `g² − 1 + g ⌊g / 2⌋` vertices (11, 23, 34, 53) is a phyllohedron
of a type `(a, b)` with `a + b = g` (`phyllohedron_of_size`). This is the size theorem of Appendix D of the report for
these circumferences. The strip has length at least `n − g² + g + 1`, or `n − g² + 2` when its period is a multiple of a
lattice edge (`Strip.length_ge`): the area bounds at the two ends, and the count of the lattice points between them. -/

namespace Chambers

open Classical Tube Grow

variable {n c b : ℕ} {N : Net n} {φ : ℤ → ℤ → Fin n} {l u : ℤ} {A B : Finset (Tri n)}

/-- The lattice translation by `(s, y)` moves the windows by the height of `(s, y)`. -/
theorem sum_win_add (hc : 0 < c) (hb : b ≤ c) (s y m : ℤ) : ∑ i ∈ Finset.Ico (0 : ℤ) c, win c b (ht c b s y + m) i =
    ∑ i ∈ Finset.Ico (0 : ℤ) c, win c b m i - ht c b s y := by
  have hc' : (c : ℤ) ≠ 0 := by omega
  have h1 : ∀ i, win c b (ht c b s y + m) i = win c b m (i + -s) + y := fun i => by
    unfold win ht
    rw [show (b : ℤ) * s - c * y + m - b * i = m - b * (i + -s) + c * -y by ring, Int.add_mul_ediv_left _ _ hc']
    ring
  have h2 := sum_Ico_shift (c := c) (g := fun i => c * win c b m i - b * i) (fun i => by
    simp only [(win_stair hc hb m).per]; ring) (-s)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Int.card_Ico,
    sub_zero, Int.toNat_natCast, nsmul_eq_mul] at h2
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast, nsmul_eq_mul]
  have h3 : (b : ℤ) * ∑ x ∈ Finset.Ico (0 : ℤ) c, x = ∑ x ∈ Finset.Ico (0 : ℤ) c, (b : ℤ) * x := Finset.mul_sum _ _ _
  refine mul_left_cancel₀ hc' ?_
  unfold ht
  linear_combination h2 + h3

/-- The number of lattice points, up to the period, at heights in `(l + c, u)` for two lattice heights `l` and `u`. -/
theorem sum_win_le (hc : 3 ≤ c) (hc6 : c ≤ 6) (hbc : b < c) {s y s' y' : ℤ} (hl : ht c b s y = l) (hu : ht c b s' y' = u) :
    ∑ i ∈ Finset.Ico (0 : ℤ) c, (win c b (l + c) i - win c b (u - 1) i) ≤
      if b = 0 then u - l - 2 * c else u - l - c - 1 := by
  have h1 := sum_win_add (by omega) hbc.le s y c
  have h2 := sum_win_add (by omega) hbc.le s' y' (-1)
  rw [hl] at h1
  rw [hu, ← sub_eq_add_neg] at h2
  rw [Finset.sum_sub_distrib, h1, h2]
  have h3 : ∑ i ∈ Finset.Ico (0 : ℤ) c, win c b c i - ∑ i ∈ Finset.Ico (0 : ℤ) c, win c b (-1) i ≤
      if b = 0 then -2 * (c : ℤ) else -c - 1 := by
    clear h1 h2 hl hu
    interval_cases c <;> interval_cases b <;> decide
  split_ifs at h3 ⊢ <;> omega

/-- **The length of the strip.** -/
theorem Grow.Strip.length_ge (h : Strip N c b φ l u A B) (hL : Strip.Long N c b) :
    (n : ℤ) - c ^ 2 + (if b = 0 then 2 else (c : ℤ) + 1) ≤ u - l := by
  obtain ⟨s, y, h1, -⟩ := h.cone0
  obtain ⟨s', y', h2, -⟩ := h.cone1
  have hW := sum_win_le hL.le hL.le' hL.lt h1 h2
  have hA := h.cardA
  have hB := h.cardB
  have ha := h.area
  have hc := hL.le
  have hsq : 9 ≤ c ^ 2 := by nlinarith
  have e : ((c ^ 2 : ℕ) : ℤ) = (c : ℤ) ^ 2 := by push_cast; ring
  rw [← e]
  split_ifs at hW hA hB ⊢ <;> omega

/-- **The size theorem**, for circumference 3 to 6. -/
theorem phyllohedron_of_size (N : Net n) (h6 : N.SixNet) {g : ℕ} (hg : N.balLen = g) (h3 : 3 ≤ g) (hg6 : g ≤ 6)
    (hn : g ^ 2 - 1 + g * (g / 2) ≤ n) : ∃ a b, a + b = g ∧ N.Phyllohedron a b := by
  have hn' : g ^ 2 ≤ n + 1 := by omega
  obtain ⟨b, Ψ, m, A₀, hbc, hC⟩ := exists_core h6 hg h3 hg6 hn'
  obtain ⟨φ, l, u, A, B, h⟩ := exists_strip hC h3 hbc h6 hg6 hg
  have hL : Strip.Long N g b := ⟨h6, hg, h3, hg6, hbc, by split_ifs with k <;> [(subst k; omega); omega]⟩
  obtain ⟨s₀, y₀, h0, hcone⟩ := h.cone0
  have hlong := h.length_ge hL
  -- the length is more than half the square of the circumference
  have hT : g ^ 2 < 2 * (u - l).toNat := by
    obtain ⟨s', y', h1, -⟩ := h.cone1
    have hlt := h.lt
    by_cases hb : b = 0
    · subst hb
      rw [if_pos rfl] at hlong
      unfold ht at h0 h1
      interval_cases g <;> norm_num at hn hlong h0 h1 ⊢ <;> omega
    · rw [if_neg hb] at hlong
      interval_cases g <;> norm_num at hn hlong ⊢ <;> omega
  by_cases hab : b ≤ g - b
  · refine ⟨g - b, b, by omega, h6, Strip.per g b, (u - l).toNat, 1, ⟨hab, fun z => (z.1, z.2), by simp [symmetries], ?_⟩,
      ⟨h.tube hL h0 hcone⟩, by rwa [show g - b + b = g by omega]⟩
    simp only [Strip.per]; rw [Nat.cast_sub hbc.le]
  · refine ⟨b, g - b, by omega, h6, Strip.per g b, (u - l).toNat, 1, ⟨by omega, fun z => (z.2, z.1), by simp [symmetries],
      ?_⟩, ⟨h.tube hL h0 hcone⟩, by rwa [show b + (g - b) = g by omega]⟩
    simp only [Strip.per]; rw [Nat.cast_sub hbc.le]

/-- The size theorem for the discrete circumference, the least length of a sweepout by edge loops. -/
theorem phyllohedron_of_cDisc (N : Net n) (h6 : N.SixNet) {g : ℕ} (hg : cDisc N = g) (h3 : 3 ≤ g) (hg6 : g ≤ 6)
    (hn : g ^ 2 - 1 + g * (g / 2) ≤ n) : ∃ a b, a + b = g ∧ N.Phyllohedron a b :=
  phyllohedron_of_size N h6 ((N.sixNet h6).2 ▸ hg) h3 hg6 hn

end Chambers
