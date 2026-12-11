import Chambers.SixNet.Upper.Parity229
import Chambers.SixNet.Upper.RegionFrontier229

namespace Chambers.R229s
open Classical
variable {n : ℕ} {N : Net n}

/-- Assemble the proved pointwise parity bound into the finite item cost. -/
def ParityCost (N : Net n) : Prop :=
  ∀ {c : ℕ} (r : Fin c → Fin n), N.IsRow r → ∀ Q, N.IsWinding r Q →
  ∀ e : ℤ, (e = 0 ∨ e = 1) → pairCost N r (parityFaces N Q e) ≤ Net.rowLen r

/-- Step (1) from its two remaining explicit finite constructions. -/
theorem parityPair_of_region_and_cost (hRW : RegionWalk N) (hCost : ParityCost N) : ParityPair N := by
  intro h6 hns c r hb hl
  obtain ⟨Q, hQ, -⟩ := hb.2
  obtain ⟨e, he, hbudget⟩ := parity_colour_budget h6 r Q hQ
  let F := parityFaces N Q e
  have hg : GoodPair N r F := by
    refine ⟨hb.1, R205.exists_move_of_balanced hb, ?_, ?_, ?_, hbudget, ?_⟩
    · intro f hf
      exact (Finset.mem_filter.mp hf).1
    · intro f g hfg
      exact parity_region_constant r Q hQ e hfg
    · intro f hf
      exact light_regions_of_regionWalk hRW h6 hns r hb hl f
        (List.mem_toFinset.mp (Finset.mem_filter.mp hf).1)
    · calc
        (pairCost N r F : ℕ∞) ≤ (Net.rowLen r : ℕ∞) := by exact_mod_cast hCost r hb.1 Q hQ e he
        _ = N.balLen := hl
  refine ⟨F, hg, Q, hQ, ?_⟩
  rcases he with rfl | rfl
  · left
    intro f hf
    simp only [F, parityFaces, Finset.mem_filter, List.mem_toFinset, hf, true_and]
  · right
    intro f hf
    simp only [F, parityFaces, Finset.mem_filter, List.mem_toFinset, hf, true_and]

/-- The remaining Step (1) obligations are connectivity and the finite cost sum. -/
theorem parityPair_of_frontiers (hConn : RegionDartsConnected N) (hCost : ParityCost N) : ParityPair N :=
  parityPair_of_region_and_cost (regionWalk_of_connected hConn) hCost
end Chambers.R229s
