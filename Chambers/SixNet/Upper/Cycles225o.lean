import Chambers.SixNet.Upper.Occupied224o

/-! Round 225 (Opus seat). The two cycle counts: `NumCyclesSplice` and `NumCyclesRestrict`. Add-only. -/

set_option linter.unusedSimpArgs false

namespace Chambers.R225o
open Equiv Equiv.Perm Classical

/-- PROVED: inserting a point `c` after `p` in a cycle of a cycle `κ` (`κ c = c`, `κ p ≠ p`) gives a cycle. -/
theorem isCycle_mul_swap {α : Type*} [DecidableEq α] [Fintype α] {κ : Perm α} (hκ : κ.IsCycle) {p c : α}
    (hp : κ p ≠ p) (hc : κ c = c) : (κ * swap p c).IsCycle := by
  have hpc : p ≠ c := fun h => hp (h ▸ hc)
  set κ' := κ * swap p c with hκ'
  have h1 : κ' p = c := by simp [hκ', hc]
  have h2 : κ' c = κ p := by simp [hκ']
  have h3 : ∀ z, z ≠ p → z ≠ c → κ' z = κ z := by
    intro z hzp hzc; simp [hκ', swap_apply_of_ne_of_ne hzp hzc]
  -- every `κ^m p` is in the `κ'`-cycle of `p`
  have hpow : ∀ m : ℕ, κ'.SameCycle p ((κ ^ m) p) := by
    intro m
    induction m with
    | zero => exact SameCycle.refl _ _
    | succ m ih =>
      rw [pow_succ', mul_apply]
      by_cases hz : (κ ^ m) p = p
      · rw [hz, ← h2, ← h1]
        exact (SameCycle.refl _ _).apply_right.apply_right
      · have hzc : (κ ^ m) p ≠ c := by
          intro h
          have : (κ ^ m) p = (κ ^ m) c := by
            rw [h]; exact (pow_apply_eq_self_of_apply_eq_self hc m).symm
          exact hpc ((κ ^ m).injective this)
        rw [← h3 _ hz hzc]
        exact ih.apply_right
  refine ⟨c, by rw [h2]; intro h; exact hpc (κ.injective (h.trans hc.symm)), fun y hy => ?_⟩
  have hcp : κ'.SameCycle c p := by
    have := (SameCycle.refl κ' p).apply_right; rw [h1] at this; exact this.symm
  by_cases hyc : y = c
  · rw [hyc]
  by_cases hyp : y = p
  · rw [hyp]; exact hcp
  have hky : κ y ≠ y := by rwa [← h3 y hyp hyc]
  obtain ⟨m, -, -, hm⟩ := (hκ.sameCycle hp hky).exists_pow_eq''
  exact hcp.trans (hm ▸ hpow m)

theorem card_filter_insert {α : Type*} [Fintype α] [DecidableEq α] (P Q : α → Prop) [DecidablePred P]
    [DecidablePred Q] (c : α) (h : ∀ x, P x ↔ (x = c ∨ Q x)) (hc : ¬ Q c) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card + 1 := by
  have : Finset.univ.filter P = insert c (Finset.univ.filter Q) := by
    ext x; simp [h x]
  rw [this, Finset.card_insert_of_notMem (by simpa using hc)]

/-- PROVED: `NumCyclesSplice`. -/
theorem numCyclesSplice : R224o.NumCyclesSplice := by
  intro d σ p c hc hpc
  set τ := σ * swap p c with hτ
  have hτp : τ p = c := by simp [hτ, hc]
  have hτc : τ c = σ p := by simp [hτ]
  have hτz : ∀ z, z ≠ p → z ≠ c → τ z = σ z := by
    intro z hzp hzc; simp [hτ, swap_apply_of_ne_of_ne hzp hzc]
  unfold R223o.numCycles
  by_cases hp : σ p = p
  · -- `p` fixed too: `τ` is `σ` times a disjoint transposition
    have hdis : Disjoint σ (swap p c) := by
      intro x
      by_cases hx : x = p
      · left; rw [hx, hp]
      by_cases hx' : x = c
      · left; rw [hx', hc]
      · right; exact swap_apply_of_ne_of_ne hx hx'
    have hct : τ.cycleType = σ.cycleType + (swap p c).cycleType := Equiv.Perm.Disjoint.cycleType_mul hdis
    rw [hct, Multiset.card_add, card_cycleType_eq_one.mpr (isCycle_swap hpc)]
    have hfix := card_filter_insert (fun x => σ x = x) (fun x => x = p ∨ τ x = x) c
      (by
        intro x
        by_cases hx : x = c
        · simp [hx, hc]
        by_cases hx' : x = p
        · simp [hx', hp]
        · simp [hx, hx', hτz x hx' hx])
      (by simp [hτc, hp, Ne.symm hpc, hpc])
    have hfix2 := card_filter_insert (fun x => x = p ∨ τ x = x) (fun x => τ x = x) p
      (by intro x; simp) (by simp [hτp, Ne.symm hpc])
    simp only at hfix hfix2
    omega
  · -- `p` moved: insert `c` into the cycle of `p`
    set κ := σ.cycleOf p with hκdef
    have hmem : κ ∈ σ.cycleFactorsFinset :=
      cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hp)
    have hκc : κ c = c := by
      rw [hκdef, cycleOf_apply]; split_ifs <;> simp [hc]
    have hκp : κ p ≠ p := by rw [hκdef, cycleOf_apply_self]; exact hp
    have hκcyc : κ.IsCycle := mem_cycleFactorsFinset_iff.mp hmem |>.1
    set ρ := σ * κ⁻¹ with hρ
    have hdis : Disjoint ρ κ := disjoint_mul_inv_of_mem_cycleFactorsFinset hmem
    have hσ : σ = ρ * κ := by simp [hρ]
    have hρc : ρ c = c := by
      have hk' : κ.symm c = c := (Equiv.symm_apply_eq _).mpr hκc.symm
      simp [hρ, hk', hc]
    have hτ' : τ = ρ * (κ * swap p c) := by rw [hτ, hσ, mul_assoc]
    have hdis' : Disjoint ρ (κ * swap p c) := by
      intro x
      rcases hdis x with h | h
      · left; exact h
      · by_cases hx : x = c
        · left; rw [hx]; exact hρc
        by_cases hx' : x = p
        · exact absurd (hx' ▸ h) hκp
        · right; simp [swap_apply_of_ne_of_ne hx' hx, h]
    have hc1 : τ.cycleType = ρ.cycleType + (κ * swap p c).cycleType := by rw [hτ']; exact Equiv.Perm.Disjoint.cycleType_mul hdis'
    have hc2 : σ.cycleType = ρ.cycleType + κ.cycleType := by rw [hσ]; exact Equiv.Perm.Disjoint.cycleType_mul hdis
    rw [hc1, hc2, Multiset.card_add, Multiset.card_add,
      card_cycleType_eq_one.mpr (isCycle_mul_swap hκcyc hκp hκc), card_cycleType_eq_one.mpr hκcyc]
    have hσpc : σ p ≠ c := fun h => hpc (σ.injective (h.trans hc.symm))
    have hfix := card_filter_insert (fun x => σ x = x) (fun x => τ x = x) c
      (by
        intro x
        by_cases hx : x = c
        · simp [hx, hc]
        by_cases hx' : x = p
        · simp [hx', hp, hτp, hpc, Ne.symm hpc]
        · simp [hx, hx', hτz x hx' hx])
      (by simp [hτc, hσpc])
    simp only at hfix
    omega

end Chambers.R225o
