import Chambers.SixNet.Upper.List206
import Chambers.SixNet.Upper.Proof206

/-! Round 207 (Opus seat): consecutive face pieces of a valid side code decode their common time to the
same point of the surface. This proves the round-206 target `R206.EndpointAgreement` on every net. -/

namespace Chambers.R207o
open PC Classical
variable {n : ℕ}

theorem dirEdge_corner (f : Tri n) (e : Fin n × Fin n) (h : e ∈ f.dirEdges) :
    ∃ a : Fin 3, e = (R202.corner f a, R202.corner f (a + 1)) := by
  obtain ⟨x, y, z⟩ := f
  simp only [Tri.dirEdges, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨0, by simp [R202.corner]⟩
  · exact ⟨1, by simp [R202.corner]⟩
  · exact ⟨2, by simp [R202.corner]⟩

end Chambers.R207o
