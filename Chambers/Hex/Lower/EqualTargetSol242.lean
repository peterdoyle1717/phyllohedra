import Chambers.Hex.Lower.RefineSol242
import Chambers.Hex.Lower.PositiveQSol242
import Chambers.Hex.Lower.BridgeSol241
import Chambers.SixNet.Theorem

noncomputable section
namespace Chambers.R242Sol
open scoped ENNReal
open Lat R237 R238 R239 R240Sol R241Sol
variable {n : ℕ} {N : Net n}
local notation "I" => unitInterval

theorem equalRefinement (N : Net n) : EqualRefinementTarget N := by
  intro c hc W hT hW G hcover ν hν M hM r hrp hr0 hrT hs diag g hg
  subst M
  have hcell := (fullSupport_iff_cellSupport (Nat.mul_pos hν hT) (Nat.mul_pos hν hc)
    (fun p => G (polar p)) r).mp hs
  let P (T M : ℕ) : Prop :=
    ∀ (ht : 0 < T) (hm : 0 < M) (r : Fin (T+1) → Fin (M+1) → Fin n),
      CellSupport ht hm (fun p => G (polar p)) r →
      (∀ t, r t (Fin.last M) = r t 0) →
      (∀ i, r 0 i = r 0 0) → (∀ i, r (Fin.last T) i = r (Fin.last T) 0) →
      ∀ diag, ∀ g ∈ N.faces, gridCount r diag g = W.signedCount g
  have H : P (W.T*ν) (c*ν) := by
    intro ht hm r hcell hrp hr0 hrT diag g hg
    exact Q2_equal W hc hT hν hW hcover r hcell hrp hr0 hrT diag hg
  have H' : P (ν*W.T) (ν*c) := by
    rw [Nat.mul_comm ν W.T,Nat.mul_comm ν c]
    exact H
  exact H' (Nat.mul_pos hν hT) (Nat.mul_pos hν hc) r hcell hrp hr0 hrT diag g hg

theorem hypQ2Positive (N : Net n) : HypQ2Positive N :=
  hypQ2Positive_of_equalRefinement (equalRefinement N)

theorem stmtQ (N : Net n) : Lat.StmtQ' N :=
  Q241.stmtQ_of_hypQ2Positive242 (hypQ2Positive N)

theorem balLen_le_hexC (N : Net n) (h6 : N.SixNet) :
    ((N.balLen : ℕ∞) : ℝ≥0∞) ≤ hexC N :=
  R241Sol.balLen_le_hexC_of_Q N h6 (stmtQ N)

theorem edgeLoop_sixNet (N : Net n) (h6 : N.SixNet) : EdgeLoopTheorem N := by
  apply le_antisymm (Filled.hexC_le_cDisc N)
  change ((cDisc N : ℕ∞) : ℝ≥0∞) ≤ hexC N
  rw [(N.sixNet h6).2]
  exact balLen_le_hexC N h6

theorem sixNetAttained (N : Net n) : SixNetAttained N := by
  intro h6
  exact sixNetAttained_of_edgeLoop N (edgeLoop_sixNet N h6) h6
end Chambers.R242Sol
