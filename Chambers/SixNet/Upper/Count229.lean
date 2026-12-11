import Chambers.SixNet.Upper.RegionDarts229

set_option linter.unnecessarySeqFocus false

namespace Chambers.R229s
open Classical R205 R206
variable {n c d : ℕ} {N : Net n}

/-- Counting both orientations doubles the moving length. -/
theorem double_count_total (r : Fin c → Fin n) :
    (∑ a : Fin n, ∑ b : Fin n, if a ≠ b then
      ((Finset.univ.filter fun i => r i = a ∧ r (next i) = b).card +
       (Finset.univ.filter fun i => r i = b ∧ r (next i) = a).card) else 0) = 2 * Net.rowLen r := by
  simp only [ite_add_zero, Finset.sum_add_distrib]
  have hs : (∑ a : Fin n, ∑ b : Fin n, if a ≠ b then
      (Finset.univ.filter fun i => r i = b ∧ r (next i) = a).card else 0) = Net.rowLen r := by
    rw [Finset.sum_comm]
    simpa only [ne_comm] using R196.count_total r
  rw [R196.count_total r, hs]
  omega

/-- Two darts on an internal bridge cost two old traversals: the old current
there is zero because both incident faces are in the same region. -/
theorem region_dart_length (r : Fin c → Fin n) (hr : N.IsRow r)
    (f : Tri n) (s : Fin d → Fin n)
    (hD : DartCounts N r (N.faces.toFinset \ R188.regionFaces N r f) s) :
    Net.rowLen s ≤ Net.rowLen r := by
  obtain ⟨Q, hQ⟩ := R209.integer_winding N r hr
  let F := N.faces.toFinset \ R188.regionFaces N r f
  have hpoint (a b : Fin n) :
      (Finset.univ.filter fun i => s i = a ∧ s (next i) = b).card +
      (Finset.univ.filter fun i => s i = b ∧ s (next i) = a).card ≤
      (Finset.univ.filter fun i => r i = a ∧ r (next i) = b).card +
      (Finset.univ.filter fun i => r i = b ∧ r (next i) = a).card := by
    rw [hD.2 a b, hD.2 b a]
    change (if ContourDart N r F a b then 1 else 0) + (if ContourDart N r F b a then 1 else 0) ≤ _
    by_cases hab : Net.SuppEdge r a b
    · have hba := (R185.supp_symm r a b).mp hab
      have hcount := (R196.support_count r a b).mp hab
      have he := suppEdge_dir hr hab
      have he' := N.dirEdges_symm _ he
      have hpos : 1 ≤ (Finset.univ.filter fun i => r i = a ∧ r (next i) = b).card +
          (Finset.univ.filter fun i => r i = b ∧ r (next i) = a).card := by omega
      by_cases h1 : N.faceOf a b ∈ F
      · by_cases h2 : N.faceOf b a ∈ F <;> simp [ContourDart, hab, hba, h1, h2] <;> omega
      · by_cases h2 : N.faceOf b a ∈ F
        · simp [ContourDart, hab, hba, h1, h2]; exact hpos
        · have hR1 : N.faceOf a b ∈ R188.regionFaces N r f := by
            simpa only [F, Finset.mem_sdiff, List.mem_toFinset, (N.faceOf_spec he).1, true_and, not_not] using h1
          have hR2 : N.faceOf b a ∈ R188.regionFaces N r f := by
            simpa only [F, Finset.mem_sdiff, List.mem_toFinset, (N.faceOf_spec he').1, true_and, not_not] using h2
          have hq1 := R184.winding_region hQ (Finset.mem_filter.mp hR1).2
          have hq2 := R184.winding_region hQ (Finset.mem_filter.mp hR2).2
          have hz := R180.winding_differences hQ he
          rw [← hq1, ← hq2, sub_self, R194.chain_counts] at hz
          simp [ContourDart, hab, hba, h1, h2]
          omega
    · have hba : ¬ Net.SuppEdge r b a := fun h => hab ((R185.supp_symm r b a).mp h)
      simp [ContourDart, hab, hba]
  have hsum : 2 * Net.rowLen s ≤ 2 * Net.rowLen r := by
    rw [← double_count_total s, ← double_count_total r]
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro b _
    split_ifs with h
    · exact hpoint a b
    · rfl
  omega
end Chambers.R229s
