import Chambers.Hex.Lower.Prism239

namespace Chambers.R239
open R237
variable {n : ℕ} {N : Net n}

/-- An EdgeSweep row with its cyclic seam repeated as a final grid column. -/
def unwrap {M : ℕ} (S : EdgeSweep N M) (hM : 0 < M)
    (t : Fin (S.T+1)) (i : Fin (M+1)) : Fin n := S.row t (slotMod hM i.val)

theorem signedCount_squares {M : ℕ} (S : EdgeSweep N M) (g : Tri n) :
    S.signedCount g = ∑ t : Fin S.T, ∑ i : Fin M,
      squareCount (S.row t.castSucc i) (S.row t.castSucc (next i))
        (S.row t.succ (next i)) (S.row t.succ i) (S.diag t i) g := by
  rw [S.signedCount_eq_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [sum_map_flatMap,← Fin.sum_univ_def]
  rfl

theorem unwrap_count {M : ℕ} (S : EdgeSweep N M) (hM : 0 < M) (g : Tri n) :
    gridCount (unwrap S hM) S.diag g = S.signedCount g := by
  rw [signedCount_squares]
  unfold gridCount unwrap
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.val_castSucc,Fin.val_succ,slotMod_val,← next_slotMod]

theorem unwrap_periodic {M : ℕ} (S : EdgeSweep N M) (hM : 0 < M) (t : Fin (S.T+1)) :
    unwrap S hM t (Fin.last M) = unwrap S hM t 0 := by
  simp [unwrap,slotMod]

/-- A label grid cofacial with an unwrapped sweepout has the sweepout's count.
The hypotheses are exactly periodicity, constant poles, and triangle carriers. -/
theorem compare_to_sweep {M : ℕ} (S : EdgeSweep N M) (hM : 0 < M)
    (r : Fin (S.T+1) → Fin (M+1) → Fin n)
    (h : ∀ t i, PairSquare (N := N)
      (r t.castSucc i.castSucc) (r t.castSucc i.succ) (r t.succ i.succ) (r t.succ i.castSucc)
      (unwrap S hM t.castSucc i.castSucc) (unwrap S hM t.castSucc i.succ)
      (unwrap S hM t.succ i.succ) (unwrap S hM t.succ i.castSucc) (S.diag t i))
    (hrp : ∀ t, r t (Fin.last M) = r t 0)
    (hr0 : ∀ i, r 0 i = r 0 0)
    (hrT : ∀ i, r (Fin.last S.T) i = r (Fin.last S.T) 0)
    (hS0 : ∀ i, S.row 0 i = S.row 0 (slotMod hM 0))
    (hST : ∀ i, S.row (Fin.last S.T) i = S.row (Fin.last S.T) (slotMod hM 0))
    {g : Tri n} (hg : g ∈ N.faces) : gridCount r S.diag g = S.signedCount g := by
  rw [← unwrap_count S hM]
  apply grid_count_eq r (unwrap S hM) S.diag h hrp (unwrap_periodic S hM) hr0 _ hrT _ hg
  · intro i
    exact hS0 _
  · intro i
    exact hST _

end Chambers.R239
