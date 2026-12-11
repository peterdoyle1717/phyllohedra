import Chambers.Hex.Lower.Round240
import Chambers.Hex.Lower.Dist240

/-!
# The label `φ(x) = top x` (394(b) part 6; round 240, Opus seat)

`top_ge_third`: on the surface the largest coordinate is at least `1/3`. `top_pos_near`: it stays positive at every
point within `1/6` (in `hd`), so the hypothesis of Q2 holds once `g` varies by less than `1/6` on a cell.
-/

namespace Chambers.Ch240

variable {n : ℕ} {N : Net n}

theorem top_ge_third (hn : 0 < n) {x : Fin n → ℝ} (hx : x ∈ N.Surface) : 1 / 3 ≤ x (top hn x) := by
  obtain ⟨hx0, hx1, f, -, hf⟩ := hx
  have hsub : ∑ v ∈ f.verts, x v = ∑ v, x v :=
    Finset.sum_subset (Finset.subset_univ _) fun v _ hv => by
      by_contra h; exact hv (hf v h)
  have hc : f.verts.card ≤ 3 := by
    obtain ⟨a, b, c⟩ := f
    simp only [Tri.verts]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  have : ∑ v ∈ f.verts, x v ≤ f.verts.card * x (top hn x) := by
    have := Finset.sum_le_sum fun v (_ : v ∈ f.verts) => top_max hn x v
    simpa using this
  have h3 : (f.verts.card : ℝ) ≤ 3 := by exact_mod_cast hc
  have hpos : 0 ≤ x (top hn x) := hx0 _
  rw [hsub, hx1] at this
  nlinarith

theorem top_pos_near (hn : 0 < n) {x y : Fin n → ℝ} (hx : x ∈ N.Surface) (h : hd x y < 1 / 6) :
    0 < y (top hn x) := by
  have h1 := top_ge_third hn hx
  have h2 := abs_le_two_hd x y (top hn x)
  rw [abs_le] at h2
  linarith [h2.2]

end Chambers.Ch240
