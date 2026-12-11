import Chambers.SixNet.Upper.Tour196

set_option maxHeartbeats 3000000
namespace Chambers.R196
open EdgeSweep Classical
variable {n : ℕ} {N : Net n}

/-- Summing directed nonpause traversal counts recovers moving length. -/
theorem count_total {c : ℕ} (R : Fin c → Fin n) :
    (∑ a : Fin n, ∑ b : Fin n, if a≠b then
      (Finset.univ.filter fun i => R i=a ∧ R (next i)=b).card else 0) = Net.rowLen R := by
  classical
  have h : ∀ a b, (if a≠b then
      (Finset.univ.filter fun i => R i=a ∧ R (next i)=b).card else 0) =
      ∑ i : Fin c, if a=R i then if b=R (next i) then if a≠b then 1 else 0 else 0 else 0 := by
    intro a b
    by_cases hab : a=b
    · subst b
      simp
    · rw [if_pos hab]
      have hs : (∑ i : Fin c, if R i=a ∧ R (next i)=b then (1:ℕ) else 0) =
          (Finset.univ.filter fun i => R i=a ∧ R (next i)=b).card := by
        simpa only [Nat.cast_id] using (Finset.sum_boole (R := ℕ) (fun i : Fin c => R i=a ∧ R (next i)=b) Finset.univ)
      rw [← hs]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> grind
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (α := Fin c)]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [Finset.sum_boole,Nat.cast_id]
  rfl

end Chambers.R196
