import Chambers.Hex.Lower.CancelSol242
import Chambers.Hex.Lower.CentreSol242
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R242Sol
open Lat R237 R238 R239 R240Sol R241Sol Chambers.Filled
variable {n : ℕ} {N : Net n}
local notation "I" => unitInterval

theorem cellPoint_nested {D ν : ℕ} (hD : 0 < D) (hν : 0 < ν)
    (a : Fin D) (t : Fin ν) (u : I) :
    cellPoint hD a (cellPoint hν t u) =
      cellPoint (Nat.mul_pos hD hν) (finProdFinEquiv (a,t)) u := by
  apply Subtype.ext
  simp only [cellPoint,finProdFinEquiv,Equiv.coe_fn_mk,Fin.val_mk,Nat.cast_add,Nat.cast_mul]
  field_simp
  ring

theorem Q2_equal {c ν : ℕ} (W : EdgeSweep N c) (hc : 0 < c) (hT : 0 < W.T)
    (hν : 0 < ν) (hW : W.IsSweep) {G : I × I → N.Pt}
    (hcover : ∀ t s v, 0 < fillPath W hc hT t s v → 0 < (G (t,s) : Fin n → ℝ) v)
    (r : Fin (W.T*ν+1) → Fin (c*ν+1) → Fin n)
    (hcell : CellSupport (Nat.mul_pos hT hν) (Nat.mul_pos hc hν) G r)
    (hrp : ∀ t, r t (Fin.last _) = r t 0)
    (hr0 : ∀ i, r 0 i = r 0 0) (hrT : ∀ i, r (Fin.last _) i = r (Fin.last _) 0)
    (diag : Fin (W.T*ν) → Fin (c*ν) → Bool) {g : Tri n} (hg : g ∈ N.faces) :
    gridCount r diag g = W.signedCount g := by
  rw [hcell.diagonal_independent diag (blockDiag hν W.diag) hg]
  rw [← unwrap_count W hc]
  apply grid_refinement_eq hν r (unwrap W hc) W.diag _ hrp (unwrap_periodic W hc) hr0 _ hrT _ hg
  · intro a b t i
    apply pairSquare_of_centres
    intro second
    let p := squareCentre (W.diag a b) second
    let u := cellPoint hν t p.1
    let x := cellPoint hν i p.2
    let y := (cellPoint hT a u,cellPoint hc b x)
    refine ⟨G y,?_,?_⟩
    · have hh := hcell (finProdFinEquiv (a,t)) (finProdFinEquiv (b,i)) p.1 p.2
      simpa only [y,u,x,← cellPoint_nested hT hν,← cellPoint_nested hc hν,
        block,blockNode_castSucc,blockNode_succ] using hh
    · intro v hv
      apply hcover y.1 y.2 v
      rw [fillPath_cell]
      apply mesh_centre_pos hν _ _ _ _ (W.diag a b) second t i v
      simpa only [unwrap,Fin.val_castSucc,Fin.val_succ,slotMod_val,← next_slotMod,squareTri] using hv
  · intro i
    exact hW.1.2.1 _ _
  · intro i
    exact hW.1.2.2.1 _ _
end Chambers.R242Sol
