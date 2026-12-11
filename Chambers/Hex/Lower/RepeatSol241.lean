import Chambers.Hex.Lower.Q2TargetSol240

set_option maxHeartbeats 4000000
namespace Chambers.R241Sol
open Lat R237 R238 R239 R240Sol
variable {n : ℕ} {N : Net n}

def slotIndex {M d : ℕ} (hd : 0 < d) (i : Fin (M*d+1)) : Fin (M+1) :=
  ⟨i.val / d, by
    apply Nat.lt_succ_of_le
    apply (Nat.div_le_iff_le_mul_add_pred hd).mpr
    have hi := i.isLt
    simpa only [Nat.mul_comm] using (show i.val ≤ M*d+(d-1) by omega)⟩

def repeatSlots {T M d : ℕ} (hd : 0 < d) (r : Fin (T+1) → Fin (M+1) → Fin n) :
    Fin (T+1) → Fin (M*d+1) → Fin n := fun t i => r t (slotIndex hd i)

def repeatDiag {T M d : ℕ} (hd : 0 < d) (diag : Fin T → Fin M → Bool) :
    Fin T → Fin (M*d) → Bool :=
  fun t i => diag t ⟨i.val / d,(Nat.div_lt_iff_lt_mul hd).mpr i.isLt⟩

@[simp] theorem slotIndex_zero {M d : ℕ} (hd : 0 < d) : slotIndex (M := M) hd 0 = 0 := by
  ext; simp [slotIndex]

@[simp] theorem slotIndex_last {M d : ℕ} (hd : 0 < d) :
    slotIndex hd (Fin.last (M*d)) = Fin.last M := by
  ext; simp [slotIndex,Nat.mul_div_cancel _ hd]

theorem slotIndex_castSucc {M d : ℕ} (hd : 0 < d) (q : Fin M) (l : Fin d) :
    slotIndex hd (finProdFinEquiv (q,l)).castSucc = q.castSucc := by
  ext
  change (l.val+d*q.val)/d=q.val
  rw [Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt l.isLt,zero_add]

theorem slotIndex_succ {M d : ℕ} (hd : 0 < d) (q : Fin M) (l : Fin d) :
    slotIndex hd (finProdFinEquiv (q,l)).succ =
      if l.val + 1 = d then q.succ else q.castSucc := by
  split_ifs with h
  · ext
    change (l.val+d*q.val+1)/d=q.val+1
    rw [show l.val + d*q.val+1 = d*(q.val+1) by rw [Nat.mul_add,Nat.mul_one]; omega]
    exact Nat.mul_div_cancel_left _ hd
  · ext
    change (l.val+d*q.val+1)/d=q.val
    rw [show l.val+d*q.val+1 = (l.val+1)+d*q.val by omega,
      Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt (by omega),zero_add]

theorem squareCount_repeat_column {g : Tri n} (hg : g ∈ N.faces) (a b : Fin n) (diag : Bool) :
    squareCount a a b b diag g = 0 := by
  cases diag <;> simp [squareCount,squareTriangles,
    faceMatch_eq_zero_of_degenerate (N.distinct g hg) (Or.inl (rfl : a = a)),
    faceMatch_eq_zero_of_degenerate (N.distinct g hg) (Or.inr (Or.inl (rfl : b = b)))]

theorem repeat_cell {T M d : ℕ} (hd : 0 < d) (r : Fin (T+1) → Fin (M+1) → Fin n)
    (diag : Fin T → Fin M → Bool) {g : Tri n} (hg : g ∈ N.faces)
    (t : Fin T) (q : Fin M) (l : Fin d) :
    squareCount (repeatSlots hd r t.castSucc (finProdFinEquiv (q,l)).castSucc)
      (repeatSlots hd r t.castSucc (finProdFinEquiv (q,l)).succ)
      (repeatSlots hd r t.succ (finProdFinEquiv (q,l)).succ)
      (repeatSlots hd r t.succ (finProdFinEquiv (q,l)).castSucc)
      (repeatDiag hd diag t (finProdFinEquiv (q,l))) g =
    if l.val+1=d then
      squareCount (r t.castSucc q.castSucc) (r t.castSucc q.succ)
        (r t.succ q.succ) (r t.succ q.castSucc) (diag t q) g else 0 := by
  have he : repeatDiag hd diag t (finProdFinEquiv (q,l)) = diag t q := by
    unfold repeatDiag
    congr 1
    ext
    change (l.val+d*q.val)/d=q.val
    rw [Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt l.isLt,zero_add]
  simp only [repeatSlots,slotIndex_castSucc hd,slotIndex_succ hd,he]
  split_ifs
  · rfl
  · exact squareCount_repeat_column hg _ _ _

/-- Repeating each slot d times preserves the grid's count. -/
theorem gridCount_repeatSlots {T M d : ℕ} (hd : 0 < d)
    (r : Fin (T+1) → Fin (M+1) → Fin n) (diag : Fin T → Fin M → Bool)
    {g : Tri n} (hg : g ∈ N.faces) :
    gridCount (repeatSlots hd r) (repeatDiag hd diag) g = gridCount r diag g := by
  unfold gridCount
  apply Finset.sum_congr rfl
  intro t _
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin M × Fin d ≃ Fin (M*d)),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro q _
  simp_rw [repeat_cell hd r diag hg]
  let last : Fin d := ⟨d-1,by omega⟩
  have he (l : Fin d) : l.val+1=d ↔ l=last := by
    constructor
    · intro h; apply Fin.ext; dsimp [last]; omega
    · rintro rfl; dsimp [last]; omega
  simp_rw [he]
  simp

end Chambers.R241Sol
