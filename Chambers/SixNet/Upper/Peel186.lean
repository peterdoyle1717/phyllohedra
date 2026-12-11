import Chambers.SixNet.Upper.Audit180
import Chambers.Examples.Nets
import Chambers.SixNet.Upper.Peel180
import Chambers.SixNet.Upper.Region185

namespace Chambers.R186
open PC
variable {n c : ℕ} {N : Net n}

/-- Assemble one actual face-once strip with a recursively supplied contraction
of its residual face set. The contour after the strip may repeat vertices.
The same fixed slots are retained and every face of F is consumed once. -/
theorem peel_cons (F C : Finset (Tri n)) (hCF : C ⊆ F)
    {R S : Fin c → Fin n} {dg : Fin c → Bool} {a : Fin n}
    (hst : GStep N R S dg)
    (hc : ∀ f∈N.faces,
      sgn f (stepTris R S dg)=(if f∈C then 1 else 0) ∧
      cov f (stepTris R S dg)=(if f∈C then 1 else 0))
    (ih : ∃ ys,GPath N S (fun _ => a) ys ∧
      ∀ f∈N.faces,sgn f ys=(if f∈F\C then 1 else 0) ∧
        cov f ys=(if f∈F\C then 1 else 0)) :
    ∃ xs,GPath N R (fun _ => a) xs ∧
      ∀ f∈N.faces,sgn f xs=(if f∈F then 1 else 0) ∧
        cov f xs=(if f∈F then 1 else 0) := by
  obtain ⟨ys,hys,hy⟩ := ih
  refine ⟨_,GPath.cons R S (fun _ => a) dg ys hst hys,fun f hf => ?_⟩
  rw [sgn_append,cov_append,(hc f hf).1,(hc f hf).2,
    (hy f hf).1,(hy f hf).2]
  by_cases hC : f∈C
  · simp [hC,hCF hC]
  · simp [hC]

end Chambers.R186

namespace Chambers.R186
open PC
end Chambers.R186
