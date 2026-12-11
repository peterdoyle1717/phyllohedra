import Chambers.SixNet.Upper.Simple194

namespace Chambers.R194
open PC
variable {n c : ℕ} {N : Net n}

/-- The actual spike cut is a valid strip and records no face at all. -/
theorem spike_cut_strip (R : Fin c → Fin n) (hr : N.IsRow R) (i : Fin c)
    (ha : R i≠R (next i)) (heq : R (next (next i))=R i) :
    let S := Function.update R (next i) (R i)
    let dg := fun j => if next j=next i then false else true
    GStep N R S dg ∧ ∀ f∈N.faces, sgn f (stepTris R S dg)=0 := by
  have hne : next (next i)≠next i := fun h => ha (heq.symm.trans (congrArg R h))
  have hs1 : N.Spans (R i) (R (next i)) (R i) :=
    Or.inr (Or.inr (Or.inl ⟨rfl,hr i⟩))
  have hs2 : N.Spans (R (next i)) (R (next (next i))) (R i) := by
    rw [heq]
    exact Or.inr (Or.inl ⟨rfl,hr i⟩)
  refine ⟨R182.corner_strip R i (R i) hr hne hs1 hs2,fun f hf => ?_⟩
  have hc := (R183.corner_strip_counts (N := N) R i (R i) hne f hf).1
  rw [hc]
  simp only [sgn,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,heq]
  rw [PC.faceMatch_degen hf (Or.inr (Or.inr rfl)),PC.faceMatch_degen hf (Or.inr (Or.inl rfl))]
  omega

end Chambers.R194

namespace Chambers.R194
open PC
variable {n c : ℕ} {N : Net n}

end Chambers.R194

namespace Chambers.R194

variable {n : ℕ} {N : Net n}

end Chambers.R194
