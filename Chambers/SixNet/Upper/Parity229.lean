import Chambers.SixNet.Upper.Assembly229

namespace Chambers.R229s
open Classical
variable {n c : ℕ} {N : Net n}

noncomputable def parityFaces (N : Net n) (Q : Tri n → ℤ) (e : ℤ) : Finset (Tri n) :=
  N.faces.toFinset.filter fun f => Q f % 2 = e

/-- Parity colours are constant on old support regions. -/
theorem parity_region_constant (r : Fin c → Fin n) (Q : Tri n → ℤ)
    (hQ : N.IsWinding r Q) (e : ℤ) {f g : Tri n} (hfg : N.RegionAdj r f g) :
    (f ∈ parityFaces N Q e ↔ g ∈ parityFaces N Q e) := by
  simp only [parityFaces, Finset.mem_filter, List.mem_toFinset, hfg.1, hfg.2.1, true_and]
  rw [R184.winding_region_adj hQ hfg]

/-- One parity has at most six units of open deficit, without assuming that
parity itself is a winding of any row. -/
theorem parity_colour_budget (h6 : N.SixNet) (r : Fin c → Fin n)
    (Q : Tri n → ℤ) (hQ : N.IsWinding r Q) :
    ∃ e : ℤ, (e = 0 ∨ e = 1) ∧
      R223.sideMass N r (N.faces.toFinset \ parityFaces N Q e) ≤ 6 := by
  let F0 := parityFaces N Q 0
  let F1 := parityFaces N Q 1
  have hmod (f : Tri n) : 0 ≤ Q f % 2 ∧ Q f % 2 < 2 :=
    ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hcomp0 : N.faces.toFinset \ F0 = F1 := by
    ext f
    by_cases hf : f ∈ N.faces.toFinset
    · simp only [F0, F1, parityFaces, Finset.mem_sdiff, Finset.mem_filter, hf, true_and]
      have := hmod f
      omega
    · simp [F0, F1, parityFaces, hf]
  have hcomp1 : N.faces.toFinset \ F1 = F0 := by
    ext f
    by_cases hf : f ∈ N.faces.toFinset
    · simp only [F0, F1, parityFaces, Finset.mem_sdiff, Finset.mem_filter, hf, true_and]
      have := hmod f
      omega
    · simp [F0, F1, parityFaces, hf]
  have hdis : Disjoint (R223.sideInterior r F0) (R223.sideInterior r F1) := by
    apply Finset.disjoint_left.mpr
    intro v hv0 hv1
    obtain ⟨hoff, f, hf, hvf⟩ := (Finset.mem_filter.mp hv0).2
    obtain ⟨-, g, hg, hvg⟩ := (Finset.mem_filter.mp hv1).2
    have hf' : f ∈ N.faces := List.mem_toFinset.mp (Finset.mem_filter.mp hf).1
    have hg' : g ∈ N.faces := List.mem_toFinset.mp (Finset.mem_filter.mp hg).1
    have heq := R180.winding_star_constant N r Q
      (fun a b he => R180.winding_differences hQ he) v hoff hf' hg' hvf hvg
    have h0 := (Finset.mem_filter.mp hf).2
    have h1 := (Finset.mem_filter.mp hg).2
    change Q f % 2 = 0 at h0
    change Q g % 2 = 1 at h1
    rw [heq] at h0
    omega
  have hsum : R223.sideMass N r F0 + R223.sideMass N r F1 ≤ 12 := by
    unfold R223.sideMass
    rw [← Finset.sum_union hdis]
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (R223.sideInterior r F0 ∪ R223.sideInterior r F1))
      (fun v _ _ => N.deficit_nonneg h6 v)
    simpa only [N.sum_deficit] using h
  by_cases h0 : R223.sideMass N r F0 ≤ 6
  · refine ⟨1, Or.inr rfl, ?_⟩
    change R223.sideMass N r (N.faces.toFinset \ F1) ≤ 6
    rw [hcomp1]; exact h0
  · refine ⟨0, Or.inl rfl, ?_⟩
    change R223.sideMass N r (N.faces.toFinset \ F0) ≤ 6
    rw [hcomp0]; omega
end Chambers.R229s
