import Chambers.Hex.Lower.StepQ241
import Chambers.Hex.Lower.InterfaceSol240

/-!
# The movie of a sweepout by curves, and its count

* `Cfg.movie`: a configuration and an end count `s = ±1` give an `LMovie` with every `lenP` below the bound.
* `Cfg.count`: the count at the end is the sum of `mcGrid` over the moves.

Theorem Q' itself (`StmtQ' N` for every net) is in `EqualTargetSol242`.
-/

local notation "I" => unitInterval

open scoped ENNReal

namespace Chambers.Q241

open Chambers.Lat Chambers.Ch240 Chambers.Net

variable {n : ℕ} {N : Net n}

namespace Cfg

variable (C : Cfg N)

/-- **The movie of a configuration.** -/
theorem movie (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hend : ∀ f ∈ N.faces, Qs C.K C.m C.P (C.T * (C.m + 3)) f = s) :
    ∃ Mv : LMovie N C.k C.ρ, ∀ t ≤ Mv.T, lenP ((Mv.w t).2.1.map Prod.fst) < C.Lb := by
  have h0 : ∀ i, C.P 0 i = C.X 0 0 := fun i => by unfold P; rw [Pt_zero]; exact xs_north _
  have h1 : ∀ i, C.P (C.T * (C.m + 3)) i = C.X C.T 0 := fun i => by
    unfold P; rw [Pt_end C.X C.hM]; exact xs_south C.hT _
  exact run_movie C.K C.m C.P (C.T * (C.m + 3)) C.ρ C.Lb (fun σ i => Pt_period _ _ _)
    (fun σ _ => C.P_succ_same σ) (fun σ _ => C.P_succ_head σ) (fun σ _ h => C.shape σ h)
    (fun σ _ Q => C.move_step σ Q) (fun σ _ => C.move_face σ) (C.X 0 0) (C.X C.T 0) h0 h1
    (chQ_self C.hn C.hη' _) (chQ_self C.hn C.hη' _) s hs hend

/-- The labels of the grid. -/
noncomputable def lab (a i : ℕ) : Fin n := top C.hn (C.X a i)

/-- **The count at the end, move by move.** -/
theorem count (S : ℕ) (f : Tri n) : Qs C.K C.m C.P S f =
    ∑ τ ∈ Finset.range S, mcGrid (C.m + 3) C.lab (τ / (C.m + 3)) (τ % (C.m + 3)) f := by
  unfold Qs
  refine Finset.sum_congr rfl fun τ _ => ?_
  obtain ⟨e1, e2, e3, e4⟩ := Pt_move C.X C.m τ
  unfold Kit.mc mcGrid P
  rw [e1, e2, e3, e4]
  simp only [lab, apply_ite (top C.hn), show C.m + 3 - 1 = C.m + 2 by omega]

end Cfg

theorem exists_pos_of_faces (N : Net n) : 0 < n := by
  obtain ⟨f, -⟩ := List.exists_mem_of_ne_nil _ N.faces_ne_nil
  exact Fin.pos f.1


end Chambers.Q241
