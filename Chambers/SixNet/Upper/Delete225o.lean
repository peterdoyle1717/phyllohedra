import Chambers.SixNet.Upper.Cycles225o

/-! Round 225 (Opus seat). Deleting one slot `c` of a cyclic row on `d' + 1` slots: the slots after `c` in cyclic
order (`skipEmb`), the restricted permutation (`restrictPerm`) and its cycle count, the padding map that sends `c`
to the slot after it (`skipPad`), and the chain of a row with a pause at `c`. Add-only. -/

set_option linter.unusedSimpArgs false

namespace Chambers.R225o
open Equiv Equiv.Perm Classical R223o R224o

theorem next_val {m : ℕ} (x : Fin m) : (next x).val = if x.val + 1 < m then x.val + 1 else 0 := by
  simp only [next]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : x.val + 1 = m := by have := x.isLt; omega
    rw [this, Nat.mod_self]

/-- The `y`-th slot after `c`, cyclically (`y < d'`): every slot but `c`, once. -/
def skipEmb {d' : ℕ} (c : Fin (d' + 1)) (y : Fin d') : Fin (d' + 1) :=
  ⟨if c.val + 1 + y.val < d' + 1 then c.val + 1 + y.val else c.val + 1 + y.val - (d' + 1), by
    have := c.isLt; have := y.isLt; split_ifs <;> omega⟩

theorem skipEmb_val {d' : ℕ} (c : Fin (d' + 1)) (y : Fin d') : (skipEmb c y).val =
    if c.val + 1 + y.val < d' + 1 then c.val + 1 + y.val else c.val + 1 + y.val - (d' + 1) := rfl

theorem skipEmb_ne {d' : ℕ} (c : Fin (d' + 1)) (y : Fin d') : skipEmb c y ≠ c := by
  intro h
  have h' := congrArg Fin.val h
  rw [skipEmb_val] at h'
  have := c.isLt; have := y.isLt
  split_ifs at h' <;> omega

theorem skipEmb_injective {d' : ℕ} (c : Fin (d' + 1)) : Function.Injective (skipEmb c) := by
  intro y y' h
  have h' := congrArg Fin.val h
  rw [skipEmb_val, skipEmb_val] at h'
  apply Fin.ext
  have := c.isLt; have := y.isLt; have := y'.isLt
  split_ifs at h' <;> omega

theorem skipEmb_surj {d' : ℕ} (c : Fin (d' + 1)) (x : Fin (d' + 1)) (hx : x ≠ c) : ∃ y, skipEmb c y = x := by
  have hxv : x.val ≠ c.val := fun e => hx (Fin.ext e)
  have := x.isLt; have := c.isLt
  refine ⟨⟨if c.val < x.val then x.val - c.val - 1 else x.val + d' - c.val, by split_ifs <;> omega⟩, ?_⟩
  apply Fin.ext
  rw [skipEmb_val]
  simp only [Fin.val_mk]
  split_ifs <;> omega

theorem skipEmb_next {d' : ℕ} (c : Fin (d' + 1)) (y : Fin d') :
    skipEmb c (next y) = if next (skipEmb c y) = c then next c else next (skipEmb c y) := by
  have := c.isLt; have := y.isLt
  by_cases h : next (skipEmb c y) = c
  · rw [if_pos h]
    have h' := congrArg Fin.val h
    apply Fin.ext
    rw [next_val, skipEmb_val] at h'
    rw [skipEmb_val, next_val, next_val]
    split_ifs at h' ⊢ <;> omega
  · rw [if_neg h]
    have h' : (next (skipEmb c y)).val ≠ c.val := fun e => h (Fin.ext e)
    apply Fin.ext
    rw [next_val, skipEmb_val] at h'
    rw [skipEmb_val, next_val, next_val, skipEmb_val]
    split_ifs at h' ⊢ <;> omega

/-- The other slots as a subtype. -/
noncomputable def skipEquiv {d' : ℕ} (c : Fin (d' + 1)) : Fin d' ≃ {x : Fin (d' + 1) // x ≠ c} :=
  Equiv.ofBijective (fun y => ⟨skipEmb c y, skipEmb_ne c y⟩)
    ⟨fun y y' h => skipEmb_injective c (congrArg Subtype.val h),
     fun x => by obtain ⟨y, hy⟩ := skipEmb_surj c x.1 x.2; exact ⟨y, Subtype.ext hy⟩⟩

theorem skipEquiv_val {d' : ℕ} (c : Fin (d' + 1)) (y : Fin d') : (skipEquiv c y).1 = skipEmb c y := rfl

/-- A permutation fixing `c`, restricted to the other slots. -/
noncomputable def restrictPerm {d' : ℕ} (σ : Perm (Fin (d' + 1))) {c : Fin (d' + 1)} (hc : σ c = c) :
    Perm (Fin d') :=
  (skipEquiv c).symm.permCongr (σ.subtypePerm (p := fun x => x ≠ c)
    (fun x => ⟨fun h e => h (by rw [e, hc]), fun h e => h (σ.injective (e.trans hc.symm))⟩))

theorem restrictPerm_spec {d' : ℕ} (σ : Perm (Fin (d' + 1))) {c : Fin (d' + 1)} (hc : σ c = c) (y : Fin d') :
    skipEmb c (restrictPerm σ hc y) = σ (skipEmb c y) := by
  rw [← skipEquiv_val]
  simp [restrictPerm, skipEquiv_val]

/-- PROVED: deleting a fixed slot lowers the number of cycles by one. -/
theorem numCycles_restrict {d' : ℕ} (σ : Perm (Fin (d' + 1))) {c : Fin (d' + 1)} (hc : σ c = c) :
    numCycles σ = numCycles (restrictPerm σ hc) + 1 := by
  set σ' := restrictPerm σ hc
  have hext : σ = σ'.extendDomain (skipEquiv c) := by
    ext x
    by_cases hx : x = c
    · rw [hx, hc, extendDomain_apply_not_subtype _ _ (by simp)]
    · obtain ⟨y, rfl⟩ := skipEmb_surj c x hx
      have h2 := extendDomain_apply_image σ' (skipEquiv c) y
      rw [skipEquiv_val, skipEquiv_val] at h2
      rw [h2, restrictPerm_spec]
  unfold numCycles
  rw [hext, cycleType_extendDomain, ← hext]
  have hfix : Finset.univ.filter (fun x => σ x = x) =
      insert c ((Finset.univ.filter fun y => σ' y = y).map ⟨skipEmb c, skipEmb_injective c⟩) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hx
      by_cases hxc : x = c
      · exact Or.inl hxc
      · obtain ⟨y, rfl⟩ := skipEmb_surj c x hxc
        refine Or.inr ⟨y, skipEmb_injective c ?_, rfl⟩
        rw [restrictPerm_spec]; exact hx
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · exact hc
      · rw [← restrictPerm_spec σ hc, hy]
  rw [hfix, Finset.card_insert_of_notMem (by simp [skipEmb_ne]), Finset.card_map]
  omega

/-- A sum over the slots is the term at `c` plus the sum over the other slots. -/
theorem sum_skip {d' : ℕ} {M : Type*} [AddCommMonoid M] (c : Fin (d' + 1)) (F : Fin (d' + 1) → M) :
    ∑ x, F x = F c + ∑ y, F (skipEmb c y) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
  congr 1
  symm
  refine Finset.sum_bij (fun y _ => skipEmb c y) (fun y _ => by simp [skipEmb_ne])
    (fun a _ b _ h => skipEmb_injective c h) (fun x hx => ?_) (fun _ _ => rfl)
  obtain ⟨y, hy⟩ := skipEmb_surj c x (Finset.ne_of_mem_erase hx)
  exact ⟨y, Finset.mem_univ _, hy⟩

/-- A row with a pause at `c` has the chain of its deletion. -/
theorem walkChain_skip {n d' : ℕ} (S : Fin (d' + 1) → Fin n) (c : Fin (d' + 1)) (hp : S c = S (next c)) :
    Net.walkChain (S ∘ skipEmb c) = Net.walkChain S := by
  funext e
  unfold Net.walkChain
  have h0 : edgeVec (S c) (S (next c)) e = 0 := by rw [hp]; simp [edgeVec]
  have key : ∀ y, S (skipEmb c (next y)) = S (next (skipEmb c y)) := by
    intro y
    rw [skipEmb_next]
    split_ifs with h
    · rw [h]; exact hp.symm
    · rfl
  rw [sum_skip c, h0, zero_add]
  apply Finset.sum_congr rfl
  intro y _
  simp only [Function.comp, key]

/-- The padding map of a deletion: `c` goes where the slot after it goes. -/
noncomputable def skipPad {d' : ℕ} (c : Fin (d' + 1)) (hnc : next c ≠ c) (x : Fin (d' + 1)) : Fin d' :=
  (skipEquiv c).symm ⟨if x = c then next c else x, by split_ifs with h; exact hnc; exact h⟩

theorem skipEmb_skipPad {d' : ℕ} (c : Fin (d' + 1)) (hnc : next c ≠ c) (x : Fin (d' + 1)) :
    skipEmb c (skipPad c hnc x) = if x = c then next c else x := by
  rw [← skipEquiv_val, skipPad, Equiv.apply_symm_apply]

theorem next_ne_self {m : ℕ} (hm : 2 ≤ m) (y : Fin m) : next y ≠ y := by
  intro h
  have h' := congrArg Fin.val h
  rw [next_val] at h'
  split_ifs at h' <;> omega

/-- PROVED: the padding map of a deletion winds once. -/
theorem padMap_skipPad {d' : ℕ} (hd : 2 ≤ d') (c : Fin (d' + 1)) (hnc : next c ≠ c) :
    PadMap (skipPad c hnc) := by
  have hsp := skipEmb_skipPad c hnc
  -- every slot but `c` advances
  have hadv : ∀ l, l ≠ c → skipPad c hnc (next l) = next (skipPad c hnc l) := by
    intro l hl
    apply skipEmb_injective c
    rw [hsp, skipEmb_next, hsp, if_neg hl]
  have hstay : skipPad c hnc (next c) = skipPad c hnc c := by
    apply skipEmb_injective c
    rw [hsp, hsp, if_neg hnc, if_pos rfl]
  refine ⟨fun l => ?_, fun y => ?_⟩
  · by_cases hl : l = c
    · left; rw [hl, hstay]
    · right; exact hadv l hl
  · refine ⟨skipEmb c y, ⟨?_, ?_⟩, ?_⟩
    · apply skipEmb_injective c; rw [hsp, if_neg (skipEmb_ne c y)]
    · rw [hadv _ (skipEmb_ne c y)]
      congr 1
      apply skipEmb_injective c; rw [hsp, if_neg (skipEmb_ne c y)]
    · rintro l ⟨h1, h2⟩
      by_cases hl : l = c
      · rw [hl] at h1 h2
        rw [hstay, h1] at h2
        exact absurd h2.symm (next_ne_self hd y)
      · have := congrArg (skipEmb c) h1
        rw [hsp, if_neg hl] at this
        exact this

end Chambers.R225o
