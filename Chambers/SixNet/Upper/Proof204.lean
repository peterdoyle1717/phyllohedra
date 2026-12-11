import Chambers.SixNet.Upper.Chain203
import Chambers.SixNet.Upper.Polygon202
import Chambers.SixNet.Upper.Step188

namespace Chambers.R204
open PC
variable {n c : ℕ} {N : Net n}

open Classical in
/-- Count the darts of the actual boundary of faces plus support wires.
A boundary dart costs one traversal, and a wire costs both directions.
This does not assert that the old traversal word is that boundary word. -/
theorem contour_dart_bound (R : Fin c → Fin n) (F : Finset (Tri n))
    (hr : N.IsRow R)
    (hw : N.IsWinding R (fun f => if f ∈ F then 1 else 0)) :
    (∑ a : Fin n, ∑ b : Fin n,
      if Net.SuppEdge R a b ∧ N.faceOf b a ∉ F then (1 : ℕ) else 0) ≤ Net.rowLen R := by
  classical
  rw [← R196.count_total R]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  by_cases h : Net.SuppEdge R a b ∧ N.faceOf b a ∉ F
  · rw [if_pos h]
    obtain ⟨hab,hpos⟩ := (R196.support_count R a b).mp h.1
    rw [if_pos hab]
    have he : (a,b) ∈ dirEdges N.faces := by
      obtain ⟨i,hi,⟨h₁,h₂⟩ | ⟨h₁,h₂⟩⟩ := h.1
      · simpa [h₁,h₂] using (hr i).resolve_left hi
      · have hh := N.dirEdges_symm _ ((hr i).resolve_left hi)
        simpa [h₁,h₂] using hh
    have hc := R180.winding_differences hw he
    rw [R194.chain_counts,if_neg h.2] at hc
    by_cases hl : N.faceOf a b ∈ F
    · rw [if_pos hl] at hc
      omega
    · rw [if_neg hl] at hc
      rcases hpos with hp | hp <;> omega
  · rw [if_neg h]
    exact Nat.zero_le _

end Chambers.R204
