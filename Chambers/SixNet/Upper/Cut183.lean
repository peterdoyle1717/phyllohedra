import Chambers.SixNet.Upper.Audit180
import Chambers.Existence
import Chambers.SixNet.Upper.Step188

namespace Chambers.R183
variable {n c d : ℕ} {N : Net n}

/-- The strip boundary convention is old chain minus new chain. Thus removing
its signed face counts from an old winding potential gives the new one. -/
theorem winding_after_subtraction {r : Fin c → Fin n} {s : Fin d → Fin n}
    {Q g : Tri n → ℤ} (hQ : N.IsWinding r Q)
    (hg : ∀ e,∑ f∈N.faces.toFinset,g f*f.bdry e=
      Net.walkChain r e-Net.walkChain s e) : N.IsWinding s (Q-g) := by
  intro e
  simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  rw [hQ e,hg e]
  ring
end Chambers.R183
