import Chambers.SixNet.Upper.Ear225o

/-! Round 225 (Opus seat). The spike's residual state: `R224o.SpikeResidual`. Add-only.

Slot `c = next i` is fixed with `k c = 0`; then `s (next c) = s i`, `k i = 0` and `σ i = next c` (old (3')).
Slots `i` and `c` are deleted (`ε = skipEmb c ∘ skipEmb (last)`); every other slot keeps its label and its
corners, the slot `r` before `i` now runs to `next c` (same label as `i`). The permutation is
`τ = σ * swap q i` (`q = σ⁻¹ i`) restricted; `τ` fixes `i` and `c`; `σ = τ * swap q i` has one cycle fewer than `τ`
(`numCyclesSplice`), and `τ` has two more than its restriction. The new arrivals read `next (ε z) = σ (ε y)` on
the old slots, which carries (3') over unchanged. -/

set_option linter.unusedTactic false

namespace Chambers.R225o
open PC Classical R223o R224o
variable {n : ℕ} {N : Net n}

/-- The two-slot deletion. -/
def spikeEmb {d' : ℕ} (c : Fin (d' + 2)) (y : Fin d') : Fin (d' + 2) := skipEmb c (skipEmb (Fin.last d') y)

theorem spikeEmb_val {d' : ℕ} (c : Fin (d' + 2)) (y : Fin d') : (spikeEmb c y).val =
    if c.val + 1 + y.val < d' + 2 then c.val + 1 + y.val else c.val + 1 + y.val - (d' + 2) := by
  have := y.isLt
  have hw : (skipEmb (Fin.last d') y).val = y.val := by
    rw [skipEmb_val, Fin.val_last, if_neg (by omega)]; omega
  unfold spikeEmb
  rw [skipEmb_val, hw]

theorem skipEmb_last_next {d' : ℕ} (c : Fin (d' + 2)) : next (skipEmb c (Fin.last d')) = c := by
  apply Fin.ext
  rw [next_val, skipEmb_val]
  simp only [Fin.val_last]
  have := c.isLt
  by_cases h1 : c.val + 1 + d' < d' + 2
  · rw [if_pos h1]; split_ifs <;> omega
  · rw [if_neg h1]; split_ifs <;> omega

theorem spikeEmb_next {d' : ℕ} (c i : Fin (d' + 2)) (hic : next i = c) (y : Fin d') :
    spikeEmb c (next y) = if next (spikeEmb c y) = i then next c else next (spikeEmb c y) := by
  have hi : i = skipEmb c (Fin.last d') := SixNetLower.next_injective (hic.trans (skipEmb_last_next c).symm)
  have hiv : i.val = (skipEmb c (Fin.last d')).val := by rw [hi]
  rw [skipEmb_val] at hiv
  simp only [Fin.val_last] at hiv
  have := c.isLt; have := y.isLt
  by_cases h : next (spikeEmb c y) = i
  · rw [if_pos h]
    have h' := congrArg Fin.val h
    apply Fin.ext
    rw [next_val, spikeEmb_val] at h'
    rw [spikeEmb_val, next_val, next_val]
    split_ifs at h' hiv ⊢ <;> omega
  · rw [if_neg h]
    have h' : (next (spikeEmb c y)).val ≠ i.val := fun e => h (Fin.ext e)
    apply Fin.ext
    rw [next_val, spikeEmb_val] at h'
    rw [spikeEmb_val, next_val, next_val, spikeEmb_val]
    split_ifs at h' hiv ⊢ <;> omega

/-- PROVED: a composite of padding maps is a padding map. -/
theorem padMap_comp {L m d : ℕ} (hd : 2 ≤ d) {π₁ : Fin L → Fin m} {π₂ : Fin m → Fin d} (h1 : PadMap π₁)
    (h2 : PadMap π₂) : PadMap (π₂ ∘ π₁) := by
  refine ⟨fun l => ?_, fun j => ?_⟩
  · simp only [Function.comp]
    rcases h1.1 l with e | e
    · left; rw [e]
    · rw [e]; exact h2.1 _
  · obtain ⟨m0, ⟨hm1, hm2⟩, hmu⟩ := h2.2 j
    obtain ⟨l0, ⟨hl1, hl2⟩, hlu⟩ := h1.2 m0
    refine ⟨l0, ⟨by simp [hl1, hm1], by simp [hl2, hm2]⟩, ?_⟩
    rintro l ⟨e1, e2⟩
    simp only [Function.comp] at e1 e2
    rcases h1.1 l with e | e
    · rw [e, e1] at e2; exact absurd e2.symm (next_ne_self hd j)
    · rw [e] at e2
      have := hmu _ ⟨e1, e2⟩
      exact hlu l ⟨this, by rw [e, this]⟩

/-- PROVED: the spike's residual state on the slots other than `i` and `c`. -/
theorem spike_state {d' : ℕ} (hd : 2 ≤ d') {s : Fin (d' + 2) → Fin n} {G : Finset (Tri n)}
    {σ : Equiv.Perm (Fin (d' + 2))} {k : Fin (d' + 2) → ℕ} (h : SectorState N s G σ k) (i c : Fin (d' + 2))
    (hic : next i = c) (hc : σ c = c) (hk : k c = 0) :
    ∃ σ' : Equiv.Perm (Fin d'), SectorState N (s ∘ spikeEmb c) G σ' (k ∘ spikeEmb c) := by
  obtain ⟨i', hi', hsp, -, -⟩ := spike_move h c hc hk
  have hii : i' = i := SixNetLower.next_injective (hi'.trans hic.symm)
  rw [hii] at hsp
  obtain ⟨hrow, hmov, hGf, hσs, hend, hsec, huniq, hcov, hplan, hinv, hwind, h4, h5⟩ := h
  have hninj : ∀ x y : Fin (d' + 2), next x = next y → x = y := fun x y e => SixNetLower.next_injective e
  obtain ⟨hki, hback⟩ := hinv c hk i (by rw [hic, hc])
  have hσi : σ i = next c := by
    obtain ⟨y, hy⟩ := exists_prev (σ i); rw [← hback y hy, hy]
  have hic' : i ≠ c := by intro e; rw [e] at hic; exact hmov c (by rw [hic])
  have hncc : next c ≠ c := fun e => hmov c (by rw [e])
  have hnci : next c ≠ i := by
    intro e
    have h1 := congrArg Fin.val e; have h2 := congrArg Fin.val hic
    rw [next_val] at h1 h2
    have := c.isLt; have := i.isLt
    split_ifs at h1 h2 <;> omega
  have hnnc : next (next c) ≠ c := fun e => hnci (hninj _ _ (e.trans hic.symm))
  -- the deletion
  set ε := spikeEmb c with hεdef
  have hilast : skipEmb c (Fin.last d') = i := hninj _ _ ((skipEmb_last_next c).trans hic.symm)
  have hεc : ∀ y, ε y ≠ c := fun y => skipEmb_ne c _
  have hεi : ∀ y, ε y ≠ i := by
    intro y e
    rw [← hilast] at e
    exact skipEmb_ne _ y (skipEmb_injective c e)
  have hεinj : ∀ y y', ε y = ε y' → y = y' :=
    fun y y' e => skipEmb_injective _ (skipEmb_injective c e)
  have hεsurj : ∀ x, x ≠ c → x ≠ i → ∃ y, ε y = x := by
    intro x hxc hxi
    obtain ⟨w, hw⟩ := skipEmb_surj c x hxc
    have hwl : w ≠ Fin.last d' := by intro e; rw [e, hilast] at hw; exact hxi hw.symm
    obtain ⟨y, hy⟩ := skipEmb_surj _ w hwl
    exact ⟨y, by rw [hεdef, spikeEmb, hy, hw]⟩
  have hεnext : ∀ y, ε (next y) = if next (ε y) = i then next c else next (ε y) := spikeEmb_next c i hic
  obtain ⟨ncy, hncy⟩ := hεsurj (next c) hncc hnci
  -- the permutation
  set q := σ.symm i with hq
  have hσq : σ q = i := by simp [hq]
  have hqc : q ≠ c := by intro e; rw [e, hc] at hσq; exact hic' hσq.symm
  have hqi : q ≠ i := by intro e; rw [e, hσi] at hσq; exact hnci hσq
  set τ := σ * Equiv.swap q i with hτ
  have hτc : τ c = c := by simp [hτ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hqc) (Ne.symm hic'), hc]
  have hτi : τ i = i := by simp [hτ, hσq]
  have hτq : τ q = next c := by simp [hτ, hσi]
  have hτo : ∀ x, x ≠ q → x ≠ i → τ x = σ x := by
    intro x h1 h2; simp [hτ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  set τ' := restrictPerm τ hτc with hτ'
  have hlast : τ' (Fin.last d') = Fin.last d' := by
    apply skipEmb_injective c
    rw [restrictPerm_spec, hilast, hτi]
  set σ' := restrictPerm τ' hlast with hσ'def
  have hσ' : ∀ y, ε (σ' y) = τ (ε y) := by
    intro y
    show skipEmb c (skipEmb (Fin.last d') (σ' y)) = τ (skipEmb c (skipEmb (Fin.last d') y))
    rw [hσ'def, restrictPerm_spec τ' hlast, hτ', restrictPerm_spec τ hτc]
  refine ⟨σ', ?_⟩
  set s' := s ∘ ε with hs'
  set k' := k ∘ ε with hk'
  have hs'y : ∀ y, s' y = s (ε y) := fun _ => rfl
  have hk'y : ∀ y, k' y = k (ε y) := fun _ => rfl
  have hs'n : ∀ y, s' (next y) = s (next (ε y)) := by
    intro y
    rw [hs'y, hεnext]
    split_ifs with h
    · rw [h, hsp]
    · rfl
  -- arrivals
  have harr : ∀ y z, next z = σ' y → next (ε z) = σ (ε y) := by
    intro y z hz
    have := congrArg ε hz
    rw [hσ', hεnext] at this
    by_cases hy : ε y = q
    · rw [hy, hσq]
      split_ifs at this with h
      · exact h
      · rw [hy, hτq] at this; exact absurd (hninj _ _ this) (hεc z)
    · rw [hτo _ hy (hεi y)] at this
      split_ifs at this with h
      · rw [this] at hσi; exact absurd (σ.injective hσi).symm (hεi y)
      · exact this
  -- (0)
  have hrow' : N.IsRow s' := by intro y; rw [hs'n, hs'y]; exact hrow _
  have hmov' : ∀ y, s' y ≠ s' (next y) := by intro y; rw [hs'n, hs'y]; exact hmov _
  have hσs' : ∀ y, s' (σ' y) = s' y := by
    intro y
    rw [hs'y, hs'y, hσ']
    by_cases hy : ε y = q
    · rw [hy, hτq, hsp, ← hσq, hσs]
    · rw [hτo _ hy (hεi y), hσs]
  have hend' : ∀ y z, next z = σ' y → (N.succAt (s' y))^[k' y] (s' (next y)) = s' z := by
    intro y z hz
    rw [hs'n, hs'y, hs'y, hk'y]
    exact hend _ _ (harr y z hz)
  have hsec' : ∀ y u, u < k' y → N.faceOf (s' y) ((N.succAt (s' y))^[u] (s' (next y))) ∈ G := by
    intro y u hu; rw [hs'n, hs'y]; exact hsec _ _ hu
  have huniq' : ∀ y y' u u', u < k' y → u' < k' y' → s' y = s' y' →
      (N.succAt (s' y))^[u] (s' (next y)) = (N.succAt (s' y'))^[u'] (s' (next y')) → y = y' ∧ u = u' := by
    intro y y' u u' hu hu' hyy heq
    rw [hs'n, hs'n, hs'y, hs'y] at heq
    obtain ⟨h1, h2⟩ := huniq _ _ _ _ hu hu' hyy heq
    exact ⟨hεinj _ _ h1, h2⟩
  have hcov' : ∀ u0 y0, (u0, y0) ∈ dirEdges N.faces → (∃ z, s' z = u0) → N.faceOf u0 y0 ∈ G →
      ∃ y u, u < k' y ∧ s' y = u0 ∧ (N.succAt u0)^[u] (s' (next y)) = y0 := by
    intro u0 y0 hy hex hG
    obtain ⟨z0, hz0⟩ := hex
    obtain ⟨X, U, hU, hsX, hUy⟩ := hcov u0 y0 hy ⟨ε z0, hz0⟩ hG
    have hXc : X ≠ c := by intro e; rw [e, hk] at hU; omega
    have hXi : X ≠ i := by intro e; rw [e, hki] at hU; omega
    obtain ⟨y, rfl⟩ := hεsurj X hXc hXi
    exact ⟨y, U, hU, hsX, by rw [hs'n]; exact hUy⟩
  have hplan' : ∀ y u, 0 < u → u < k' y → ∀ z, s' z = s' y →
      (N.succAt (s' y))^[u] (s' (next y)) ≠ s' (next z) ∧
      ∀ z', next z' = z → (N.succAt (s' y))^[u] (s' (next y)) ≠ s' z' := by
    intro y u hu0 hu z hzy
    rw [hs'n, hs'y]
    rw [hs'y, hs'y] at hzy
    have hold := hplan (ε y) u hu0 hu (ε z) hzy
    refine ⟨by rw [hs'n]; exact hold.1, fun z' hz' => ?_⟩
    rw [hs'y]
    have hz2 := congrArg ε hz'
    rw [hεnext] at hz2
    split_ifs at hz2 with hr
    · have hsi : s i = s (ε y) := by rw [← hsp, hz2, hzy]
      exact (hplan (ε y) u hu0 hu i hsi).2 _ hr
    · exact hold.2 _ hz2
  have hinv' : ∀ y, k' y = 0 → ∀ z, next z = σ' y → k' z = 0 ∧ ∀ z', next z' = σ' z → z' = y := by
    intro y hy0 z hz
    obtain ⟨hz0, hb⟩ := hinv _ hy0 _ (harr y z hz)
    exact ⟨hz0, fun z' hz' => hεinj _ _ (hb _ (harr z z' hz'))⟩
  -- the winding
  have hchain : Net.walkChain s' = Net.walkChain s := by
    funext e
    unfold Net.walkChain
    rw [sum_skip c, sum_skip (Fin.last d'), hilast, hic, hsp]
    have h0 : edgeVec (s c) (s i) e + edgeVec (s i) (s c) e = 0 := by unfold edgeVec; ring
    rw [← add_assoc, h0, zero_add]
    apply Finset.sum_congr rfl
    intro y _
    rw [hs'n]; rfl
  have hwind' : N.IsWinding s' (fun f => if f ∈ G then 1 else 0) := by
    intro e; rw [hwind e, hchain]
  -- (4), (5)
  have hoff : offMass N s' G = offMass N s G := by
    unfold offMass
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hoffu, h', hh'f, hh'G, hu'⟩
      have huv : u ≠ s c := by
        intro e'
        obtain ⟨y, hy⟩ := Tri.exists_mem_dirEdges_of_mem_verts hu'
        have hyd := N.mem_dirEdges_of_mem_face hh'f hy
        have hfe := N.faceOf_eq_of_mem hh'f hy
        rw [e'] at hyd hfe
        obtain ⟨x, t, ht, hsx, -⟩ := hcov (s c) y hyd ⟨c, rfl⟩ (by rw [hfe]; exact hh'G)
        have hxc : x ≠ c := by intro e; rw [e, hk] at ht; omega
        have hxi : x ≠ i := by intro e; rw [e, hki] at ht; omega
        obtain ⟨z, hz⟩ := hεsurj x hxc hxi
        exact hoffu z (by rw [hs'y, hz, hsx, e'])
      refine ⟨fun x => ?_, h', hh'f, hh'G, hu'⟩
      by_cases hx : x = c
      · rw [hx]; exact fun e' => huv e'.symm
      · by_cases hxi : x = i
        · rw [hxi, ← hsp, ← hncy]; exact hoffu ncy
        · obtain ⟨z, hz⟩ := hεsurj x hx hxi
          rw [← hz]; exact hoffu z
    · rintro ⟨hoffu, h', hh'f, hh'G, hu'⟩
      exact ⟨fun z => by rw [hs'y]; exact hoffu _, h', hh'f, hh'G, hu'⟩
  have hsumk : ∑ y, (3 + (k' y : ℤ)) = ∑ x, (3 + (k x : ℤ)) - 6 := by
    rw [sum_skip c (fun x => (3 + (k x : ℤ))), sum_skip (Fin.last d'), hilast, hk, hki]
    simp only [hk'y, hεdef, spikeEmb]
    push_cast; ring
  have hcyc1 : numCycles τ = numCycles τ' + 1 := numCycles_restrict τ hτc
  have hcyc2 : numCycles τ' = numCycles σ' + 1 := numCycles_restrict τ' hlast
  have hcyc3 := numCyclesSplice τ q i hτi hqi
  have hσσ : τ * Equiv.swap q i = σ := by rw [hτ, mul_assoc, Equiv.swap_mul_self, mul_one]
  rw [hσσ] at hcyc3
  have h4' : offMass N s' G ≤ 6 := by rw [hoff]; exact h4
  have h5' : offMass N s' G + 6 * (numCycles σ' : ℤ) = 6 + ∑ y, (3 + (k' y : ℤ)) := by
    rw [hoff, hsumk]
    have : (numCycles σ : ℤ) = numCycles σ' + 1 := by
      have := hcyc3; rw [hcyc1, hcyc2] at this; push_cast; omega
    rw [this] at h5; linarith
  exact ⟨hrow', hmov', hGf, hσs', hend', hsec', huniq', hcov', hplan', hinv', hwind', h4', h5'⟩

/-- PROVED: `SpikeResidual`. -/
theorem spikeResidual : SpikeResidual N := by
  intro d s G σ k i h hc hk hd3
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  obtain ⟨i', hi', hsp, -, -⟩ := spike_move h (next i) hc hk
  have hii : i' = i := SixNetLower.next_injective hi'
  rw [hii] at hsp
  have hmov := h.2.1
  have hncc : next (next i) ≠ next i := next_next_ne hmov i
  have hd2 : 2 ≤ d' := by
    by_contra hlt
    have hd1 : d' = 1 := by omega
    subst hd1
    -- on three slots the slot after the tip is `i`, a pause
    have h3 : next (next (next i)) = i := by
      apply Fin.ext
      have := i.isLt
      rw [next_val, next_val, next_val]
      by_cases h1 : (i : ℕ) + 1 < 3
      · rw [if_pos h1]
        by_cases h2 : (i : ℕ) + 1 + 1 < 3
        · rw [if_pos h2]; split_ifs <;> omega
        · rw [if_neg h2]; split_ifs <;> omega
      · rw [if_neg h1]; split_ifs <;> omega
    exact hmov (next (next i)) (by rw [h3, hsp])
  obtain ⟨σ', hs'⟩ := spike_state hd2 h i (next i) rfl hc hk
  have hnl : next (Fin.last d') ≠ Fin.last d' := next_ne_self (by omega) _
  refine ⟨d', _, σ', _, skipPad (Fin.last d') hnl ∘ skipPad (next i) hncc, rfl, hd2,
    padMap_comp hd2 (padMap_skipPad (by omega) _ hncc) (padMap_skipPad hd2 _ hnl), ?_, hs'⟩
  have hilast : skipEmb (next i) (Fin.last d') = i :=
    SixNetLower.next_injective (skipEmb_last_next (next i))
  have hnl' : skipEmb (next i) (next (Fin.last d')) = next (next i) := by
    rw [skipEmb_next, if_pos (skipEmb_last_next _)]
  have hnci : next (next i) ≠ i := by
    intro e
    have h1 := congrArg Fin.val e
    have := i.isLt
    rw [next_val, next_val] at h1
    by_cases h2 : (i : ℕ) + 1 < d' + 2
    · rw [if_pos h2] at h1; split_ifs at h1 <;> omega
    · rw [if_neg h2] at h1; split_ifs at h1 <;> omega
  funext x
  simp only [Function.comp, spikeEmb, skipEmb_skipPad]
  have hx' := skipEmb_skipPad (next i) hncc x
  by_cases hxc : x = next i
  · rw [if_pos hxc] at hx'
    have hnot : skipPad (next i) hncc x ≠ Fin.last d' := by
      intro e; rw [e, hilast] at hx'; exact hnci hx'.symm
    rw [if_neg hnot, hx', hxc, Function.update_self, hsp]
  · rw [if_neg hxc] at hx'
    by_cases hl : skipPad (next i) hncc x = Fin.last d'
    · rw [if_pos hl, hnl']
      rw [hl, hilast] at hx'
      subst hx'
      rw [Function.update_of_ne hxc, hsp]
    · rw [if_neg hl, hx', Function.update_of_ne hxc]

end Chambers.R225o
