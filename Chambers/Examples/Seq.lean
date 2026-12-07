import Chambers.Seq
import Chambers.Examples.Nets

namespace Chambers

/-! ## Non-vacuity: a face-once sequential sweepout of the tetrahedron, width 4 -/

namespace Examples

/-- `[0] → [0,2] → [0,3,2] → [3,2,0] → [3,1,2,0] → [1,2,0,3] → [1,0,3] → [3,1,0] → [3,0] → [3]`. -/
def tetraSeq : SeqMovie tetra where
  m := 9
  walk := ![[0], [0, 2], [0, 3, 2], [3, 2, 0], [3, 1, 2, 0], [1, 2, 0, 3], [1, 0, 3], [3, 1, 0], [3, 0], [3]]
  occ := ![[], [(0, 2, 3)], [], [(3, 2, 1)], [], [(1, 2, 0)], [], [(3, 1, 0)], []]

theorem tetraSeq_valid : tetraSeq.Valid := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun t => ?_⟩
  fin_cases t
  · exact SeqStep.spikePt 0 2
  · exact SeqStep.ins 0 3 2 [] ⟨(0, 2, 3), by decide +kernel, by decide +kernel⟩
  · exact SeqStep.rotate _ _ 1 (by decide +kernel)
  · exact SeqStep.ins 3 1 2 [0] ⟨(2, 1, 3), by decide +kernel, by decide +kernel⟩
  · exact SeqStep.rotate _ _ 1 (by decide +kernel)
  · exact SeqStep.del 1 2 0 [3] ⟨(2, 0, 1), by decide +kernel, by decide +kernel⟩
  · exact SeqStep.rotate _ _ 2 (by decide +kernel)
  · exact SeqStep.del 3 1 0 [] ⟨(0, 3, 1), by decide +kernel, by decide +kernel⟩
  · exact SeqStep.unspikePt 3 0

theorem tetraSeq_faceOnce : tetraSeq.FaceOnce :=
  ⟨⟨tetraSeq_valid, Or.inl (by decide +kernel)⟩, by decide +kernel⟩

theorem tetraSeq_width : tetraSeq.width = 4 := by decide +kernel

end Examples

/-! ## A face-once (indeed any degree-one) sequential sweepout has width at least 3 -/

namespace SeqMovie

variable {n : ℕ} {N : Net n}

/-- A move that records a triangle matching a face has a walk of length at least 3 at one of its ends. -/
theorem SeqStep.three_le {w w' : List (Fin n)} {xs : List (Tri n)} (h : SeqStep N w w' xs) {x : Tri n}
    (hx : x ∈ xs) : 3 ≤ walkLen w ∨ 3 ≤ walkLen w' := by
  cases h with
  | rotate => simp at hx
  | spikePt => simp at hx
  | unspikePt => simp at hx
  | spike => simp at hx
  | unspike => simp at hx
  | ins u v w p _ => right; simp [walkLen]
  | del u v w p _ => left; simp [walkLen]

theorem three_le_width (Q : SeqMovie N) (h : Q.IsSweep) : 3 ≤ Q.width := by
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ N.faces_ne_nil
  have hne : Q.signedCount f ≠ 0 := by
    rcases h.2 with h1 | h1 <;> rw [h1 f hf] <;> decide
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ Q.triangles.map (faceMatch · f), y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (List.sum_eq_zero hcon)
  obtain ⟨x, hx, -⟩ := List.mem_map.mp hy
  obtain ⟨t, -, hxt⟩ := List.mem_flatMap.mp hx
  rcases SeqStep.three_le (h.1.2.2.2 t) hxt with h3 | h3
  · exact h3.trans (Q.walkLen_le_width _)
  · exact h3.trans (Q.walkLen_le_width _)

end SeqMovie

end Chambers
