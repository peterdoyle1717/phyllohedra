import Chambers.Tube.Sharp

/-!
# The size bound cannot be lowered (spec notes/g1-specs/2026-12-16-sharp-r0.md, r2)

For `g = 3, 4, 5, 6` there is a 6-net of circumference `g` with `g² − 2 + g ⌊g / 2⌋` vertices (10, 22, 33, 52), one fewer
than in `phyllohedron_of_cDisc`, that is not a phyllohedron of any type (`size_sharp`). -/

namespace Chambers

namespace Sharp

open Refute

-- one finite check at a time, for the memory
set_option Elab.async false

/-! ### 10 vertices, circumference 3 -/

/-- the net with 10 vertices -/
def three : Net 10 := netOf threeF 0 3 (by decide +kernel)

theorem three_sharp : three.SixNet ∧ cDisc three = (3 : ℕ) ∧ ∀ a b, ¬ three.Phyllohedron a b :=
  of_check (C := 4) (R := threeR) (W := threeW) (by unfold Net.SixNet; decide +kernel) (table_sound (by decide +kernel))
    (balLen_le_of 11 ![7, 5, 6] (by unfold Net.IsRow; decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num)
    (fun c hc => by by_contra k; have h : 5 ≤ c := by omega
                    have : 2 * (10 + c - 4) ≤ 2 * (10 + c) - 8 := by omega
                    have : 5 * c ≤ c ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right c h
                    omega) (by norm_num) (by decide +kernel)

/-! ### 22 vertices, circumference 4 -/

/-- the net with 22 vertices -/
def four : Net 22 := netOf fourF 0 3 (by decide +kernel)

theorem four_sharp : four.SixNet ∧ cDisc four = (4 : ℕ) ∧ ∀ a b, ¬ four.Phyllohedron a b :=
  of_check (C := 7) (R := fourR) (W := fourW) (by unfold Net.SixNet; decide +kernel) (table_sound (by decide +kernel))
    (balLen_le_of 20 ![12, 9, 10, 11] (by unfold Net.IsRow; decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num)
    (fun c hc => by by_contra k; have h : 8 ≤ c := by omega
                    have : 2 * (22 + c - 4) ≤ 2 * (22 + c) - 8 := by omega
                    have : 8 * c ≤ c ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right c h
                    omega) (by norm_num) (by decide +kernel)

/-! ### 33 vertices, circumference 5 -/

/-- the net with 33 vertices -/
def five : Net 33 := netOf fiveF 0 3 (by decide +kernel)

theorem five_sharp : five.SixNet ∧ cDisc five = (5 : ℕ) ∧ ∀ a b, ¬ five.Phyllohedron a b :=
  of_check (C := 8) (R := fiveR) (W := fiveW) (by unfold Net.SixNet; decide +kernel) (table_sound (by decide +kernel))
    (balLen_le_of 31 ![18, 14, 15, 16, 17] (by unfold Net.IsRow; decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num)
    (fun c hc => by by_contra k; have h : 9 ≤ c := by omega
                    have : 2 * (33 + c - 4) ≤ 2 * (33 + c) - 8 := by omega
                    have : 9 * c ≤ c ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right c h
                    omega) (by norm_num) (by decide +kernel)

/-! ### 52 vertices, circumference 6 -/

/-- the net with 52 vertices -/
def six : Net 52 := netOf sixF 0 3 (by decide +kernel)

theorem six_sharp : six.SixNet ∧ cDisc six = (6 : ℕ) ∧ ∀ a b, ¬ six.Phyllohedron a b :=
  of_check (C := 10) (R := sixR) (W := sixW) (by unfold Net.SixNet; decide +kernel) (table_sound (by decide +kernel))
    (balLen_le_of 44 ![25, 20, 21, 22, 23, 24] (by unfold Net.IsRow; decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num)
    (fun c hc => by by_contra k; have h : 11 ≤ c := by omega
                    have : 2 * (52 + c - 4) ≤ 2 * (52 + c) - 8 := by omega
                    have : 11 * c ≤ c ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right c h
                    omega) (by norm_num) (by decide +kernel)

end Sharp

/-- **The size bound cannot be lowered**: for `g` from 3 to 6 there is a 6-net of circumference `g` with one vertex fewer than
in `phyllohedron_of_cDisc`, and it is not a phyllohedron of any type. -/
theorem size_sharp {g : ℕ} (h3 : 3 ≤ g) (hg6 : g ≤ 6) : ∃ (n : ℕ) (N : Net n), n + 1 = g ^ 2 - 1 + g * (g / 2) ∧
    N.SixNet ∧ cDisc N = g ∧ ∀ a b, ¬ N.Phyllohedron a b := by
  interval_cases g
  exacts [⟨_, _, rfl, Sharp.three_sharp⟩, ⟨_, _, rfl, Sharp.four_sharp⟩, ⟨_, _, rfl, Sharp.five_sharp⟩,
    ⟨_, _, rfl, Sharp.six_sharp⟩]

end Chambers
