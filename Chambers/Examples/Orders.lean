import Chambers.Orders
import Chambers.Examples.Nets
import Mathlib.Tactic.FinCases

/-!
# Example orders

On the tetrahedron `lam {0} = 0` and `mu {0} 1 = 2`; the order `0, 1, 2, 3` is good at 2 and no order is good at 1,
so `cAlpha = 2`. On the octahedron the order `0, 1, 4, 2, 3, 5` is good at 3 and no order is good at 2, so
`cAlpha = 3`. The negative facts come from the first passages: passing `v_2` on the tetrahedron costs at least 2
whatever `v_1, v_2` are, and passing `v_3` on the octahedron costs at least 3 whatever `v_1, v_2, v_3` are.
-/

namespace Chambers.Examples

/-! ## The tetrahedron -/

theorem tetra_lam : tetra.lam {0} = 0 :=
  Nat.le_zero.mp ((tetra.lam_le_steps {0} fun _ _ => false).trans_eq (by decide +kernel))

theorem tetra_mu : tetra.mu {0} 1 = 2 := by
  rw [Net.mu_eq_minSteps]
  decide +kernel

def tetraOrder : Order 4 := ⟨[0, 1, 2, 3], by decide +kernel⟩

theorem tetraOrder_goodAt : tetra.GoodAt tetraOrder 2 := tetra.goodAt_of_check (by decide +kernel)

/-- Passing a second vertex costs at least 2. -/
theorem tetra_two_le_minSteps : ∀ a b : Fin 4, a ≠ b → 2 ≤ tetra.minSteps {a} b := by decide +kernel

theorem tetra_not_goodAt_one (σ : Order 4) : ¬ tetra.GoodAt σ 1 := by
  intro h
  have h2 : tetra.mu (σ.X 1) (σ.val[1]'(by rw [σ.length_eq]; omega)) ≤ 1 := h.2 2 ⟨by omega, by omega⟩
  have hX : σ.X 1 = {σ.val[0]'(by rw [σ.length_eq]; omega)} := by
    rw [σ.X_succ (by omega), σ.X_zero, Finset.insert_empty]
  have hne := σ.getElem_not_mem_X (j := 1) (by omega)
  rw [hX, Finset.mem_singleton] at hne
  rw [hX, Net.mu_eq_minSteps] at h2
  have := tetra_two_le_minSteps _ _ (Ne.symm hne)
  omega

theorem cAlpha_tetra : cAlpha tetra = 2 := by
  apply le_antisymm
  · have : cAlpha tetra ≤ ((2 : ℕ) : ℕ∞) := iInf₂_le 2 ⟨tetraOrder, tetraOrder_goodAt⟩
    exact_mod_cast this
  · refine le_iInf₂ fun c ⟨σ, hσ⟩ => ?_
    by_contra hlt
    have : c < 2 := by exact_mod_cast not_le.mp hlt
    exact tetra_not_goodAt_one σ (hσ.mono (by omega))

/-! ## The octahedron -/

def octaOrder : Order 6 := ⟨[0, 1, 4, 2, 3, 5], by decide +kernel⟩

theorem octaOrder_goodAt : octa.GoodAt octaOrder 3 := octa.goodAt_of_check (by decide +kernel)

/-! Passing a third vertex costs at least 3, checked for each first vertex `a` and second vertex `b > a`. -/

theorem octa_three_le_minSteps_0 : ∀ b w : Fin 6, 0 < b → w ≠ 0 → w ≠ b → 3 ≤ octa.minSteps {0, b} w := by
  decide +kernel

theorem octa_three_le_minSteps_1 : ∀ b w : Fin 6, 1 < b → w ≠ 1 → w ≠ b → 3 ≤ octa.minSteps {1, b} w := by
  decide +kernel

theorem octa_three_le_minSteps_2 : ∀ b w : Fin 6, 2 < b → w ≠ 2 → w ≠ b → 3 ≤ octa.minSteps {2, b} w := by
  decide +kernel

theorem octa_three_le_minSteps_3 : ∀ b w : Fin 6, 3 < b → w ≠ 3 → w ≠ b → 3 ≤ octa.minSteps {3, b} w := by
  decide +kernel

theorem octa_three_le_minSteps_4 : ∀ b w : Fin 6, 4 < b → w ≠ 4 → w ≠ b → 3 ≤ octa.minSteps {4, b} w := by
  decide +kernel

theorem octa_three_le_minSteps_lt {a b w : Fin 6} (hab : a < b) (hwa : w ≠ a) (hwb : w ≠ b) :
    3 ≤ octa.minSteps {a, b} w := by
  fin_cases a
  · exact octa_three_le_minSteps_0 b w hab hwa hwb
  · exact octa_three_le_minSteps_1 b w hab hwa hwb
  · exact octa_three_le_minSteps_2 b w hab hwa hwb
  · exact octa_three_le_minSteps_3 b w hab hwa hwb
  · exact octa_three_le_minSteps_4 b w hab hwa hwb
  · exact absurd hab (not_lt.mpr (Fin.le_last b))

theorem octa_three_le_minSteps {a b w : Fin 6} (hab : a ≠ b) (hwa : w ≠ a) (hwb : w ≠ b) :
    3 ≤ octa.minSteps {a, b} w := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact octa_three_le_minSteps_lt h hwa hwb
  · rw [Finset.pair_comm]
    exact octa_three_le_minSteps_lt h hwb hwa

theorem octa_not_goodAt_two (σ : Order 6) : ¬ octa.GoodAt σ 2 := by
  intro h
  have h3 : octa.mu (σ.X 2) (σ.val[2]'(by rw [σ.length_eq]; omega)) ≤ 2 := h.2 3 ⟨by omega, by omega⟩
  have hX1 : σ.X 1 = {σ.val[0]'(by rw [σ.length_eq]; omega)} := by
    rw [σ.X_succ (by omega), σ.X_zero, Finset.insert_empty]
  have hX2 : σ.X 2 = {σ.val[1]'(by rw [σ.length_eq]; omega), σ.val[0]'(by rw [σ.length_eq]; omega)} := by
    rw [σ.X_succ (by omega), hX1]
  have hne1 := σ.getElem_not_mem_X (j := 1) (by omega)
  have hne2 := σ.getElem_not_mem_X (j := 2) (by omega)
  rw [hX1, Finset.mem_singleton] at hne1
  rw [hX2, Finset.mem_insert, Finset.mem_singleton, not_or] at hne2
  rw [hX2, Net.mu_eq_minSteps] at h3
  have := octa_three_le_minSteps hne1 hne2.1 hne2.2
  omega

theorem cAlpha_octa : cAlpha octa = 3 := by
  apply le_antisymm
  · have : cAlpha octa ≤ ((3 : ℕ) : ℕ∞) := iInf₂_le 3 ⟨octaOrder, octaOrder_goodAt⟩
    exact_mod_cast this
  · refine le_iInf₂ fun c ⟨σ, hσ⟩ => ?_
    by_contra hlt
    have : c < 3 := by exact_mod_cast not_le.mp hlt
    exact octa_not_goodAt_two σ (hσ.mono (by omega))

end Chambers.Examples
