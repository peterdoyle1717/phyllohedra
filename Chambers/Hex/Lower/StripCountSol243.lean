import Chambers.Hex.Lower.StripJoinSol243
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R243Sol
open Lat R237 R238 R239 R240Sol R241Sol R242Sol
variable {n : ℕ} {N : Net n}

theorem fin_telescope {T : ℕ} (a : Fin (T+1) → ℤ) :
    (∑ t : Fin T, (a t.castSucc - a t.succ)) = a 0 - a (Fin.last T) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Fin.sum_univ_castSucc]
    have he : (∑ t : Fin T, (a t.castSucc.castSucc - a t.castSucc.succ)) =
        ∑ t : Fin T, (a t.castSucc.castSucc - a t.succ.castSucc) := by
      apply Finset.sum_congr rfl
      intro t _
      rfl
    rw [he,ih (fun t => a t.castSucc)]
    have hl : (Fin.last T).succ = Fin.last (T+1) := rfl
    rw [hl]
    change a 0 - _ + (_ - _) = _
    ring

/-- Boundary of the total strip count, without any constant-end-row conditions. -/
theorem strip_count_boundary {c : ℕ} (P : Strip N c) (e : Fin n × Fin n) :
    (∑ f ∈ N.faces.toFinset, P.sweep.signedCount f * f.bdry e) =
      Net.walkChain (P.sweep.row 0) e - Net.walkChain (P.sweep.row (Fin.last P.sweep.T)) e := by
  simp_rw [EdgeSweep.signedCount_eq_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hstep (t : Fin P.sweep.T) :
      (∑ f ∈ N.faces.toFinset,
        ((List.map (fun x => faceMatch x f)
          ((List.finRange c).flatMap (P.sweep.square t))).sum) * f.bdry e) =
        P.sweep.rowChain t.castSucc e - P.sweep.rowChain t.succ e := by
    rw [← SixNetLower.step_bdry]
    simp_rw [sum_map_flatMap,← Fin.sum_univ_def,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [← List.sum_map_mul_right]
    rw [← SixNetLower.list_sum_finset_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    exact (SixNetLower.bdry_eq_sum N (P.spans x (P.sweep.mem_triangles hx)) e).symm
  simp_rw [hstep]
  exact fin_telescope (fun t => P.sweep.rowChain t e)

/-- Every strip transports the accumulated count as a negative winding. -/
theorem strip_transport {c : ℕ} (P : Strip N c) {W : Tri n → ℤ}
    (hW : N.IsWinding (P.sweep.row 0) (fun f => -W f)) :
    N.IsWinding (P.sweep.row (Fin.last P.sweep.T))
      (fun f => -(W f + P.sweep.signedCount f)) := by
  intro e
  simp only [neg_add,add_mul,Finset.sum_add_distrib,neg_mul,Finset.sum_neg_distrib]
  have hh := strip_count_boundary P e
  have hw := hW e
  simp only [neg_mul,Finset.sum_neg_distrib] at hw
  omega

/-- One-face equality identifies the count change for any joining strip. -/
theorem strip_identify {c : ℕ} (P : Strip N c) {W W' : Tri n → ℤ}
    (hW : N.IsWinding (P.sweep.row 0) (fun f => -W f))
    (hW' : N.IsWinding (P.sweep.row (Fin.last P.sweep.T)) (fun f => -W' f))
    {f : Tri n} (hf : f ∈ N.faces) (heq : W f + P.sweep.signedCount f = W' f) :
    ∀ g ∈ N.faces, P.sweep.signedCount g = W' g - W g := by
  have hh := Track.equality_from_one_face (strip_transport P hW) hW' hf heq
  intro g hg
  have := hh g hg
  omega

end Chambers.R243Sol
