import Chambers.SixNet.Upper.Cycles225o
import Chambers.SixNet.Upper.State224

/-! Round 225 (Opus seat). The diamond with an occupied apex preserves the state: `R224o.DiamondOccupiedState`.
Add-only.

Notation: slot `c = next i` is fixed with `k c = 2`, `v = s c`, `b = s (next c)`, `w = succ_v b` (the apex),
`a = s i = succ_v w`; the removed faces are `f = (v, w, a)` and `g = (v, b, w)`; `j = σ⁻¹ (next c)`. The apex is
the label of a slot `p`, and corners `t`, `t + 1` of the sector of `p` are the darts `w → a` (face `f`) and
`w → v` (face `g`). After the move every new corner `(x, u)` is the old corner `(hat x, u + sh x)`, with
`hat c = p`, `sh c = t + 2`, `sh i = 1` and `hat x = x`, `sh x = 0` otherwise; (2a) to (2d) are read off this
transfer. (3') uses four facts: `t = 0 → k i = 1` and `k j = 1 → k p = t + 2` (both from (2d)), and
`k i = 1 → prev (σ i) = p ∧ t = 0`, `k p = t + 2 → prev (σ p) = j ∧ k j = 1` (both from (2b) and the old (3')).
(4) and (5): the interior mass is unchanged, the sector sizes drop by `6` and `σ * swap p c` has one cycle fewer. -/

set_option linter.unusedVariables false

namespace Chambers.R225o
open PC Classical R223o R224o
variable {n : ℕ} {N : Net n}

theorem dart_ne {u w : Fin n} (h : (u, w) ∈ dirEdges N.faces) : u ≠ w :=
  Tri.ne_of_mem_dirEdges (N.distinct _ (N.faceOf_spec h).1) (N.faceOf_spec h).2

/-- PROVED: the diamond with an occupied apex preserves the state. -/
theorem diamond_occupied (hsix : N.SixNet) {d : ℕ} {s : Fin d → Fin n} {G : Finset (Tri n)}
    {σ : Equiv.Perm (Fin d)} {k : Fin d → ℕ} (h : SectorState N s G σ k) (i c p : Fin d) (t : ℕ)
    (hic : next i = c) (hc : σ c = c) (hk : k c = 2) (htp : t + 2 ≤ k p)
    (hsp : s p = N.succAt (s c) (s (next c))) (hpt : (N.succAt (s p))^[t] (s (next p)) = s i) :
    SectorState N (Function.update s c (N.succAt (s c) (s (next c))))
      ((G.erase (N.faceOf (s c) (N.succAt (s c) (s (next c))))).erase (N.faceOf (s c) (s (next c))))
      (σ * Equiv.swap p c)
      (fun x => if x = c then k p - t - 2 else if x = p then t else if x = i then k x - 1
        else if x = σ.symm (next c) then k x - 1 else k x) := by
  obtain ⟨hvb, hvw, hsw, hbw, hab, hwa, hic', hnci, hncc, hwa_d, hav_d, hbw_d, hwv_d, hf1, hf2, hg1, hg2,
    hwv, hwa', hav, hbw', hD2, hD1, hσj, hjc, hji, hsj, hki, hkj, hjend⟩ := diamond_setup h i c hic hc hk
  have hwind' : N.IsWinding (Function.update s c (N.succAt (s c) (s (next c))))
      (fun t => if t ∈ (G.erase (N.faceOf (s c) (N.succAt (s c) (s (next c))))).erase
        (N.faceOf (s c) (s (next c))) then 1 else 0) := by
    obtain ⟨hrow, hmov, -, -, hend, hsec, -, -, -, -, hwind, -, -⟩ := h
    subst hic
    have h2 : (N.succAt (s (next i)))^[2] (s (next (next i))) = s i := by
      have := hend (next i) i (by rw [hc]); rwa [hk] at this
    have hf : N.faceOf (s (next i)) (N.succAt (s (next i)) (s (next (next i)))) ∈ G := by
      have := hsec (next i) 1 (by omega); simpa using this
    have hg : N.faceOf (s (next i)) (s (next (next i))) ∈ G := by
      have := hsec (next i) 0 (by omega); simpa using this
    exact (R183.diamond_residual s i hrow (next_next_ne hmov i) (dart_mem hrow hmov _) h2 G hwind hf hg).2.1
  have hbdp := R224.state_bound h p
  have hbdj := R224.state_bound h (σ.symm (next c))
  have hbdi := R224.state_bound h i
  obtain ⟨hrow, hmov, hGf, hσs, hend, hsec, huniq, hcov, hplan, hinv, hwind, h4, h5⟩ := h
  have hfG : N.faceOf (s c) (N.succAt (s c) (s (next c))) ∈ G := by
    have := hsec c 1 (by omega); simpa using this
  have hgG : N.faceOf (s c) (s (next c)) ∈ G := by
    have := hsec c 0 (by omega); simpa using this
  set w := N.succAt (s c) (s (next c)) with hw
  set j := σ.symm (next c) with hj
  set D := (linkOf N.faces w).length with hD
  set f := N.faceOf (s c) w with hfdef
  set g := N.faceOf (s c) (s (next c)) with hgdef
  set k' := (fun x => if x = c then k p - t - 2 else if x = p then t else if x = i then k x - 1
    else if x = j then k x - 1 else k x) with hk'
  set s' := Function.update s c w with hs'
  set σ' := σ * Equiv.swap p c with hσ'
  rw [hsp] at hbdp hpt
  have hninj : ∀ x y : Fin d, next x = next y → x = y := fun x y e => SixNetLower.next_injective e
  have hnx : ∀ x, x ≠ i → next x ≠ c := fun x hx e => hx (hninj _ _ (e.trans hic.symm))
  have hs'c : s' c = w := by simp [hs']
  have hs'x : ∀ x, x ≠ c → s' x = s x := fun x hx => Function.update_of_ne hx _ _
  have hdw : 3 ≤ D := deg_ge_three w
  -- the slot `p`
  have hvw_ne : s c ≠ w := dart_ne hvw
  have hpc : p ≠ c := by intro e; rw [e] at hsp; exact hvw_ne hsp
  have hpi : p ≠ i := by intro e; rw [e] at hsp; exact hwa hsp.symm
  have hpj : p ≠ j := by intro e; rw [e, hsj] at hsp; exact hbw hsp
  have hnp : next p ≠ c := hnx p hpi
  have hpd : (w, s (next p)) ∈ dirEdges N.faces := by rw [← hsp]; exact dart_mem hrow hmov p
  have hpt1 : (N.succAt w)^[t + 1] (s (next p)) = s c := by
    rw [Function.iterate_succ_apply', hpt, hwa']
  have hpt2 : (N.succAt w)^[t + 2] (s (next p)) = s (next c) := by
    rw [Function.iterate_succ_apply', hpt1, hwv]
  have hkp2 : 2 ≤ k p := by omega
  -- the new sector sizes
  have hk'c : k' c = k p - t - 2 := by simp [hk']
  have hk'p : k' p = t := by simp [hk', hpc]
  have hk'i : k' i = k i - 1 := by simp [hk', hic', Ne.symm hpi]
  have hk'j : k' j = k j - 1 := by simp [hk', hjc, Ne.symm hpj, hji]
  have hk'o : ∀ x, x ≠ c → x ≠ p → x ≠ i → x ≠ j → k' x = k x := by
    intro x h1 h2 h3 h4; simp [hk', h1, h2, h3, h4]
  -- the new permutation
  have hσ'p : σ' p = c := by simp [hσ', hc]
  have hσ'c : σ' c = σ p := by simp [hσ']
  have hσ'o : ∀ x, x ≠ p → x ≠ c → σ' x = σ x := by
    intro x h1 h2; simp [hσ', Equiv.swap_apply_of_ne_of_ne h1 h2]
  -- the transfer of corners
  obtain ⟨hat, hhat⟩ : ∃ hat : Fin d → Fin d, ∀ x, hat x = if x = c then p else x := ⟨_, fun _ => rfl⟩
  obtain ⟨sh, hsh⟩ : ∃ sh : Fin d → ℕ, ∀ x, sh x = if x = c then t + 2 else if x = i then 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have hhc : hat c = p := by rw [hhat, if_pos rfl]
  have hho : ∀ x, x ≠ c → hat x = x := fun x hx => by rw [hhat, if_neg hx]
  have hshc : sh c = t + 2 := by rw [hsh, if_pos rfl]
  have hshi : sh i = 1 := by rw [hsh, if_neg hic', if_pos rfl]
  have hsho : ∀ x, x ≠ c → x ≠ i → sh x = 0 := fun x h1 h2 => by rw [hsh, if_neg h1, if_neg h2]
  have hhatc : ∀ x, hat x ≠ c := by
    intro x; by_cases hx : x = c
    · rw [hx, hhc]; exact hpc
    · rw [hho x hx]; exact hx
  have hs'X : ∀ x, s' x = s (hat x) := by
    intro x; by_cases hx : x = c
    · rw [hx, hs'c, hhc, hsp]
    · rw [hs'x x hx, hho x hx]
  have hspoke : ∀ x u, (N.succAt (s' x))^[u] (s' (next x)) =
      (N.succAt (s (hat x)))^[u + sh x] (s (next (hat x))) := by
    intro x u
    by_cases hx : x = c
    · rw [hx, hs'c, hhc, hshc, hs'x _ hncc, hsp, Function.iterate_add_apply, hpt2]
    · by_cases hxi : x = i
      · rw [hxi, hs'x _ hic', hho _ hic', hshi, hic, hs'c, Function.iterate_add_apply,
          Function.iterate_one, hav]
      · rw [hs'x _ hx, hho _ hx, hsho _ hx hxi, Nat.add_zero, hs'x _ (hnx x hxi)]
  have hbound : ∀ x u, u < k' x → u + sh x < k (hat x) := by
    intro x u hu
    by_cases hx : x = c
    · rw [hx, hk'c] at hu; rw [hx, hhc, hshc]; omega
    · rw [hho x hx]
      by_cases hxp : x = p
      · rw [hxp, hk'p] at hu; rw [hxp, hsho _ hpc hpi]; omega
      · by_cases hxi : x = i
        · rw [hxi, hk'i] at hu; rw [hxi, hshi]; omega
        · rw [hsho _ hx hxi]
          by_cases hxj : x = j
          · rw [hxj, hk'j] at hu; rw [hxj]; omega
          · rw [hk'o x hx hxp hxi hxj] at hu; omega
  have hinjhat : ∀ x x' u u', u < k' x → u' < k' x' → hat x = hat x' → u + sh x = u' + sh x' →
      x = x' ∧ u = u' := by
    intro x x' u u' hu hu' hh he
    by_cases hx : x = c
    · by_cases hx' : x' = c
      · rw [hx, hx'] at he; exact ⟨hx.trans hx'.symm, by omega⟩
      · rw [hx, hhc, hho _ hx'] at hh
        rw [← hh] at hu' he hx'
        rw [hk'p] at hu'
        rw [hx, hshc, hsho _ hpc hpi] at he; omega
    · by_cases hx' : x' = c
      · rw [hx', hhc, hho _ hx] at hh
        rw [hh] at hu he hx
        rw [hk'p] at hu
        rw [hx', hshc, hsho _ hpc hpi] at he; omega
      · rw [hho _ hx, hho _ hx'] at hh
        subst hh
        exact ⟨rfl, by omega⟩
  have hhat_cases : ∀ x y, hat x = y → (x = c ∧ y = p) ∨ (x ≠ c ∧ x = y) := by
    intro x y hxy
    by_cases hx : x = c
    · left; rw [hx, hhc] at hxy; exact ⟨hx, hxy.symm⟩
    · right; rw [hho _ hx] at hxy; exact ⟨hx, hxy⟩
  -- old corners carrying `f` or `g`
  have hcornerf : ∀ x u, u < k x → x ≠ c →
      N.faceOf (s x) ((N.succAt (s x))^[u] (s (next x))) = f → (x = i ∧ u = 0) ∨ (x = p ∧ u = t) := by
    intro x u hu hx heq
    have hd := R182.iterate_neighbour (dart_mem hrow hmov x) u
    rcases face_dart_cases hvw hd heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (huniq x c u 1 hu (by omega) h1 (by rw [h2]; rfl)).1 hx
    · right
      exact huniq x p u t hu (by omega) (h1.trans hsp.symm) (by rw [h2, hsp, hpt, hsw])
    · left
      rw [hsw] at h1
      exact huniq x i u 0 hu (by omega) h1 (by rw [h2, hic]; rfl)
  have hcornerg : ∀ x u, u < k x → x ≠ c →
      N.faceOf (s x) ((N.succAt (s x))^[u] (s (next x))) = g →
        (x = j ∧ u = k j - 1) ∨ (x = p ∧ u = t + 1) := by
    intro x u hu hx heq
    have hd := R182.iterate_neighbour (dart_mem hrow hmov x) u
    rcases face_dart_cases hvb hd heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (huniq x c u 0 hu (by omega) h1 (by rw [h2]; rfl)).1 hx
    · left
      exact huniq x j u (k j - 1) hu (by omega) (h1.trans hsj.symm) (by rw [h2, hsj, hjend])
    · right
      exact huniq x p u (t + 1) hu (by omega) (h1.trans hsp.symm) (by rw [h2, hsp, hpt1])
  have hmemG' : ∀ t, t ∈ G → t ≠ f → t ≠ g → t ∈ (G.erase f).erase g := by
    intro t h1 h2 h3; exact Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, h1⟩⟩
  -- (0) the row
  have hrow' : N.IsRow s' := by
    intro x
    by_cases hx : x = c
    · subst hx; rw [hs'c, hs'x _ hncc]; exact Or.inr (N.dirEdges_symm _ hbw_d)
    · by_cases hxi : x = i
      · subst hxi; rw [hs'x _ hx, hic, hs'c]; exact Or.inr (N.dirEdges_symm _ hwa_d)
      · rw [hs'x _ hx, hs'x _ (hnx x hxi)]; exact hrow x
  have hmov' : ∀ x, s' x ≠ s' (next x) := by
    intro x
    by_cases hx : x = c
    · subst hx; rw [hs'c, hs'x _ hncc]; exact hbw.symm
    · by_cases hxi : x = i
      · subst hxi; rw [hs'x _ hx, hic, hs'c]; exact hwa.symm
      · rw [hs'x _ hx, hs'x _ (hnx x hxi)]; exact hmov x
  have hGf' : ∀ t ∈ (G.erase f).erase g, t ∈ N.faces :=
    fun t ht => hGf t (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht))
  have hσpc : σ p ≠ c := fun e => hpc (σ.injective (e.trans hc.symm))
  have hσs' : ∀ x, s' (σ' x) = s' x := by
    intro x
    by_cases hx : x = c
    · rw [hx, hσ'c, hs'x _ hσpc, hσs, hs'c, hsp]
    · by_cases hxp : x = p
      · rw [hxp, hσ'p, hs'c, hs'x _ hpc, hsp]
      · rw [hσ'o x hxp hx, hs'x _ hx, hs'x _ (fun e => hx (σ.injective (e.trans hc.symm))), hσs]
  -- (0) the sector ends
  have hend' : ∀ x y, next y = σ' x → (N.succAt (s' x))^[k' x] (s' (next x)) = s' y := by
    intro x y hy
    by_cases hx : x = c
    · rw [hx, hσ'c] at hy
      have hyc : y ≠ c := by
        intro e; rw [e] at hy; apply hpj; rw [hj, hy]; simp
      rw [hx, hk'c, hspoke, hhc, hshc, Nat.sub_sub, Nat.sub_add_cancel htp, hs'x _ hyc, hsp]
      have := hend p y hy; rwa [hsp] at this
    · by_cases hxp : x = p
      · rw [hxp, hσ'p, ← hic] at hy
        rw [hninj _ _ hy, hxp, hk'p, hspoke, hho _ hpc, hsho _ hpc hpi, Nat.add_zero, hs'x _ hic', hsp]
        exact hpt
      · rw [hσ'o x hxp hx] at hy
        by_cases hxi : x = i
        · rw [hxi] at hy hx ⊢
          have hyc : y ≠ c := by
            intro e; rw [e] at hy; apply hab; rw [← hσs i, ← hy]
          rw [hspoke, hho _ hx, hshi, hk'i, Nat.sub_add_cancel hki, hs'x _ hyc]
          exact hend i y hy
        · by_cases hxj : x = j
          · rw [hxj] at hy hx hxi hxp ⊢
            rw [hσj, ← hic] at hy
            have hyc : y = c := by rw [hninj _ _ hy, hic]
            rw [hyc, hspoke, hho _ hx, hsho _ hx hxi, Nat.add_zero, hk'j, hs'c, hsj]
            exact hjend
          · have hyc : y ≠ c := by
              intro e; rw [e] at hy
              apply hxj
              rw [hj, hy]; simp
            rw [hspoke, hho _ hx, hsho _ hx hxi, Nat.add_zero, hk'o x hx hxp hxi hxj, hs'x _ hyc]
            exact hend x y hy
  -- (2a) sectors hold faces of the residual
  have hsec' : ∀ x u, u < k' x →
      N.faceOf (s' x) ((N.succAt (s' x))^[u] (s' (next x))) ∈ (G.erase f).erase g := by
    intro x u hu
    rw [hspoke, hs'X]
    have hb := hbound x u hu
    apply hmemG' _ (hsec _ _ hb)
    · intro e
      rcases hcornerf _ _ hb (hhatc x) e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hhat_cases x i h1 with ⟨-, h3⟩ | ⟨-, h3⟩
        · exact hpi h3.symm
        · rw [h3, hshi] at h2; omega
      · rcases hhat_cases x p h1 with ⟨h3, -⟩ | ⟨h3, h4⟩
        · rw [h3, hshc] at h2; omega
        · rw [h4, hsho _ hpc hpi] at h2; rw [h4, hk'p] at hu; omega
    · intro e
      rcases hcornerg _ _ hb (hhatc x) e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hhat_cases x j h1 with ⟨-, h3⟩ | ⟨h3, h4⟩
        · exact hpj h3.symm
        · rw [h4, hsho _ hjc hji] at h2; rw [h4, hk'j] at hu; omega
      · rcases hhat_cases x p h1 with ⟨h3, -⟩ | ⟨h3, h4⟩
        · rw [h3, hshc] at h2; omega
        · rw [h4, hsho _ hpc hpi] at h2; rw [h4, hk'p] at hu; omega
  -- (2b) no corner in two sectors
  have huniq' : ∀ x x' u u', u < k' x → u' < k' x' → s' x = s' x' →
      (N.succAt (s' x))^[u] (s' (next x)) = (N.succAt (s' x'))^[u'] (s' (next x')) → x = x' ∧ u = u' := by
    intro x x' u u' hu hu' hxx heq
    rw [hspoke, hspoke] at heq
    rw [hs'X, hs'X] at hxx
    obtain ⟨h1, h2⟩ := huniq _ _ _ _ (hbound x u hu) (hbound x' u' hu') hxx heq
    exact hinjhat x x' u u' hu hu' h1 h2
  -- (2c) every residual corner at a row vertex is in a sector
  have hcov' : ∀ u0 y, (u0, y) ∈ dirEdges N.faces → (∃ x, s' x = u0) → N.faceOf u0 y ∈ (G.erase f).erase g →
      ∃ x u, u < k' x ∧ s' x = u0 ∧ (N.succAt u0)^[u] (s' (next x)) = y := by
    intro u0 y hy hex hG'
    have hGy := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hG')
    have hnf : N.faceOf u0 y ≠ f := fun e => by rw [e] at hG'; simp at hG'
    have hng : N.faceOf u0 y ≠ g := fun e => by rw [e] at hG'; simp at hG'
    obtain ⟨x0, hx0⟩ := hex
    obtain ⟨X, U, hU, hsX, hUy⟩ := hcov u0 y hy ⟨hat x0, by rw [← hx0, hs'X]⟩ hGy
    subst hsX
    have hfind : ∀ x u, u < k' x → hat x = X → u + sh x = U →
        ∃ x u, u < k' x ∧ s' x = s X ∧ (N.succAt (s X))^[u] (s' (next x)) = y := by
      intro x u hu hxX hxU
      refine ⟨x, u, hu, by rw [hs'X, hxX], ?_⟩
      have := hspoke x u
      rw [hs'X, hxX, hxU] at this
      rw [this]; exact hUy
    by_cases hX : X = c
    · rw [hX] at hU hUy hnf hng
      rcases (show U = 0 ∨ U = 1 by omega) with h0 | h0
      · rw [h0] at hUy; exact absurd (by rw [← hUy]; rfl) hng
      · rw [h0] at hUy; exact absurd (by rw [← hUy]; rfl) hnf
    · by_cases hXp : X = p
      · subst X
        rcases (show U < t ∨ U = t ∨ U = t + 1 ∨ t + 2 ≤ U by omega) with h0 | h0 | h0 | h0
        · exact hfind p U (by rw [hk'p]; exact h0) (hho _ hpc) (by simp [hsho _ hpc hpi])
        · exact absurd (by rw [← hUy, h0, hsp, hpt, hf1]) hnf
        · exact absurd (by rw [← hUy, h0, hsp, hpt1, hg2]) hng
        · exact hfind c (U - (t + 2)) (by rw [hk'c]; omega) hhc (by rw [hshc]; omega)
      · by_cases hXi : X = i
        · subst X
          rcases Nat.eq_zero_or_pos U with h0 | h0
          · exact absurd (by rw [← hUy, h0, hic]; simp [hf2, hfdef]) hnf
          · exact hfind i (U - 1) (by rw [hk'i]; omega) (hho _ hic') (by rw [hshi]; omega)
        · by_cases hXj : X = j
          · subst X
            have hUj : U ≠ k j - 1 := by
              intro e; apply hng; rw [← hUy, e, hsj, hjend, hg1]
            exact hfind j U (by rw [hk'j]; omega) (hho _ hjc) (by simp [hsho _ hjc hji])
          · exact hfind X U (by rw [hk'o X hX hXp hXi hXj]; exact hU) (hho _ hX) (by simp [hsho _ hX hXi])
  -- (2d) no row edge strictly inside a sector
  have hplan' : ∀ x u, 0 < u → u < k' x → ∀ y, s' y = s' x →
      (N.succAt (s' x))^[u] (s' (next x)) ≠ s' (next y) ∧
      ∀ y', next y' = y → (N.succAt (s' x))^[u] (s' (next x)) ≠ s' y' := by
    intro x u hu0 hu y hyx
    have hb := hbound x u hu
    rw [hspoke]
    have hpos : 0 < u + sh x := by omega
    have hXd := R182.iterate_neighbour (dart_mem hrow hmov (hat x)) (u + sh x - 1)
    -- a corner equal to `succ z` of a dart `z` at the same vertex follows the corner `z`
    have hpred : ∀ z, (s (hat x), z) ∈ dirEdges N.faces →
        (N.succAt (s (hat x)))^[u + sh x] (s (next (hat x))) = N.succAt (s (hat x)) z →
        (N.succAt (s (hat x)))^[u + sh x - 1] (s (next (hat x))) = z := by
      intro z hz e
      apply R206.iterate_inj (N := N) (k := 1) hXd hz (by have := deg_ge_three (N := N) (s (hat x)); omega)
      rw [show u + sh x = (u + sh x - 1) + 1 by omega, Function.iterate_succ_apply'] at e
      simpa using e
    by_cases hyc : y = c
    · rw [hyc, hs'c, hs'X] at hyx
      rw [hyc, hs'x _ hncc]
      have hlab : s (hat x) = s p := by rw [← hyx, hsp]
      refine ⟨fun e => ?_, fun y' hy' e => ?_⟩
      · have hz := hpred (s c) (by rw [← hyx]; exact hwv_d) (by rw [e, ← hyx, hwv])
        have := huniq (hat x) p (u + sh x - 1) (t + 1) (by omega) (by omega) hlab (by rw [hz, hsp, hpt1])
        rcases hhat_cases x p this.1 with ⟨h3, -⟩ | ⟨h3, h4⟩
        · rw [h3, hshc] at this; omega
        · rw [h4, hsho _ hpc hpi] at this; rw [h4, hk'p] at hu; omega
      · have hy'i : y' = i := hninj _ _ (hy'.trans hic.symm)
        rw [hy'i, hs'x _ hic'] at e
        have := huniq (hat x) p _ t hb (by omega) hlab (by rw [e, hsp, hpt])
        rcases hhat_cases x p this.1 with ⟨h3, -⟩ | ⟨h3, h4⟩
        · rw [h3, hshc] at this; omega
        · rw [h4, hsho _ hpc hpi] at this; rw [h4, hk'p] at hu; omega
    · rw [hs'x _ hyc, hs'X] at hyx
      have hold := hplan (hat x) _ hpos hb y hyx
      refine ⟨?_, fun y' hy' => ?_⟩
      · by_cases hyi : y = i
        · rw [hyi, hic, hs'c]
          intro e
          have hxa : s (hat x) = s i := by rw [← hyx, hyi]
          have hz := hpred (s c) (by rw [hxa]; exact hav_d) (by rw [e, hxa, hav])
          have := huniq (hat x) i (u + sh x - 1) 0 (by omega) (by omega) hxa (by rw [hz, hic]; rfl)
          rcases hhat_cases x i this.1 with ⟨-, h3⟩ | ⟨h3, h4⟩
          · exact hpi h3.symm
          · rw [h4, hshi] at this; omega
        · rw [hs'x _ (hnx y hyi)]; exact hold.1
      · by_cases hy'c : y' = c
        · rw [hy'c, hs'c]
          intro e
          have hyn : y = next c := by rw [← hy', hy'c]
          have hsx : s (hat x) = s j := by rw [← hyx, hyn, hsj]
          have := huniq (hat x) j _ (k j - 1) hb (by omega) hsx (by rw [e, hsj, hjend])
          rcases hhat_cases x j this.1 with ⟨-, h3⟩ | ⟨h3, h4⟩
          · exact hpj h3.symm
          · rw [h4, hsho _ hjc hji] at this; rw [h4, hk'j] at hu; omega
        · rw [hs'x _ hy'c]; exact hold.2 y' hy'
  -- (3') the wire involution
  have hsnp : t = 0 → s (next p) = s i := by intro h0; rw [← hpt, h0]; rfl
  have Fp : t = 0 → k i = 1 := by
    intro h0
    by_contra hne
    have := (hplan i 1 (by omega) (by omega) (next p) (hsnp h0)).2 p rfl
    apply this
    rw [Function.iterate_one, hic, hav, hsp]
  have Fi : k i = 1 → (∀ y, next y = σ i → y = p) ∧ t = 0 := by
    intro h1
    have key : ∀ y, next y = σ i → y = p := by
      intro y hy
      have he := hend i y hy
      rw [h1, Function.iterate_one, hic, hav] at he
      have hny : s (next y) = s i := by rw [hy, hσs]
      by_contra hyp
      rcases Nat.eq_zero_or_pos (k y) with h0 | h0
      · obtain ⟨y2, hy2⟩ := exists_prev (σ y)
        obtain ⟨hk2, hback⟩ := hinv y h0 y2 hy2
        obtain ⟨y3, hy3⟩ := exists_prev (σ y2)
        have hy3y := hback y3 hy3
        rw [hy3y, hy] at hy3
        have : y2 = i := σ.injective hy3.symm
        rw [this] at hk2; omega
      · exact hyp (huniq y p 0 t h0 (by omega) (by rw [← he, hsp])
          (by rw [Function.iterate_zero, id, hny, hsp, hpt])).1
    refine ⟨key, ?_⟩
    obtain ⟨y, hy⟩ := exists_prev (σ i)
    have hyp := key y hy
    have hny : s (next p) = s i := by rw [← hyp, hy, hσs]
    have : (N.succAt w)^[t] (s (next p)) = (N.succAt w)^[0] (s (next p)) := by rw [hpt, ← hny]; rfl
    exact iter_inj_lt hpd (by omega) (by omega) this
  have Fj : k j = 1 → k p = t + 2 := by
    intro h1
    by_contra hne
    have hsnj : s (next j) = s p := by
      have := hjend; rw [h1, Nat.sub_self, Function.iterate_zero, id] at this; rw [this, hsp]
    have := (hplan p (t + 2) (by omega) (by omega) (next j) hsnj).2 j rfl
    apply this
    rw [hsp, hpt2, hsj]
  have Fc : k p = t + 2 → (∀ y, next y = σ p → y = j) ∧ k j = 1 := by
    intro h2
    have hjd : (s j, s (next j)) ∈ dirEdges N.faces := dart_mem hrow hmov j
    have key : ∀ y, next y = σ p → y = j := by
      intro y hy
      have he := hend p y hy
      rw [h2, hsp, hpt2] at he
      have hny : s (next y) = w := by rw [hy, hσs, hsp]
      by_contra hyj
      rcases Nat.eq_zero_or_pos (k y) with h0 | h0
      · obtain ⟨y2, hy2⟩ := exists_prev (σ y)
        obtain ⟨hk2, hback⟩ := hinv y h0 y2 hy2
        obtain ⟨y3, hy3⟩ := exists_prev (σ y2)
        have hy3y := hback y3 hy3
        rw [hy3y, hy] at hy3
        have : y2 = p := σ.injective hy3.symm
        rw [this] at hk2; omega
      · exact hyj (huniq y j 0 (k j - 1) h0 (by omega) (by rw [← he, hsj])
          (by rw [Function.iterate_zero, id, hny, hsj, hjend])).1
    refine ⟨key, ?_⟩
    obtain ⟨y, hy⟩ := exists_prev (σ p)
    have hyj := key y hy
    have hnj : s (next j) = w := by rw [← hyj, hy, hσs, hsp]
    have : (N.succAt (s j))^[k j - 1] (s (next j)) = (N.succAt (s j))^[0] (s (next j)) := by
      rw [hsj, hjend, ← hnj]; rfl
    have := iter_inj_lt hjd (by omega) (by have := deg_ge_three (N := N) (s j); omega) this
    omega
  have hinv' : ∀ x, k' x = 0 → ∀ y, next y = σ' x → k' y = 0 ∧ ∀ y', next y' = σ' y → y' = x := by
    intro x hx0 y hy
    by_cases hx : x = c
    · rw [hx, hk'c] at hx0
      rw [hx, hσ'c] at hy
      obtain ⟨key, hj1⟩ := Fc (by omega)
      have hyj := key y hy
      rw [hyj, hk'j, hj1, hx]
      refine ⟨rfl, fun y' hy' => ?_⟩
      rw [hσ'o _ (Ne.symm hpj) hjc, hσj] at hy'
      exact hninj _ _ hy'
    · by_cases hxp : x = p
      · rw [hxp, hk'p] at hx0
        rw [hxp, hσ'p, ← hic] at hy
        have hyi := hninj _ _ hy
        have hi1 := Fp hx0
        rw [hyi, hk'i, hi1, hxp]
        refine ⟨rfl, fun y' hy' => ?_⟩
        rw [hσ'o _ hpi.symm hic'] at hy'
        exact (Fi hi1).1 y' hy'
      · by_cases hxi : x = i
        · rw [hxi, hk'i] at hx0
          have hi1 : k i = 1 := by omega
          rw [hxi, hσ'o _ hpi.symm hic'] at hy
          obtain ⟨key, ht0⟩ := Fi hi1
          have hyp := key y hy
          rw [hyp, hk'p, ht0, hxi]
          refine ⟨rfl, fun y' hy' => ?_⟩
          rw [hσ'p, ← hic] at hy'
          exact hninj _ _ hy'
        · by_cases hxj : x = j
          · rw [hxj, hk'j] at hx0
            have hj1 : k j = 1 := by omega
            rw [hxj, hσ'o _ (Ne.symm hpj) hjc, hσj] at hy
            have hyc := hninj _ _ hy
            have hp2 := Fj hj1
            rw [hyc, hk'c, hp2, hxj]
            refine ⟨by omega, fun y' hy' => ?_⟩
            rw [hσ'c] at hy'
            exact (Fc hp2).1 y' hy'
          · rw [hk'o x hx hxp hxi hxj] at hx0
            rw [hσ'o x hxp hx] at hy
            obtain ⟨hy0, hy2⟩ := hinv x hx0 y hy
            have hyc : y ≠ c := by intro e; rw [e, hk] at hy0; omega
            have hyp : y ≠ p := by intro e; rw [e] at hy0; omega
            have hyi : y ≠ i := by intro e; rw [e] at hy0; omega
            have hyj : y ≠ j := by intro e; rw [e] at hy0; omega
            refine ⟨by rw [hk'o y hyc hyp hyi hyj]; exact hy0, fun y' hy' => ?_⟩
            rw [hσ'o y hyp hyc] at hy'
            exact hy2 y' hy'
  -- (4) and (5): the interior mass is unchanged
  have hoff : offMass N s' ((G.erase f).erase g) = offMass N s G := by
    unfold offMass
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hoffu, h', hh'f, hh'G', hu'⟩
      have hh'G0 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hh'G')
      have hng' : h' ≠ g := fun e => by rw [e] at hh'G'; simp at hh'G'
      have hnf' : h' ≠ f := fun e => by rw [e] at hh'G'; simp at hh'G'
      have huv : u ≠ s c := by
        intro e
        obtain ⟨y, hy⟩ := Tri.exists_mem_dirEdges_of_mem_verts hu'
        have hyd := N.mem_dirEdges_of_mem_face hh'f hy
        have hfe := N.faceOf_eq_of_mem hh'f hy
        rw [e] at hyd hfe
        obtain ⟨x, t, ht, hsx, hty⟩ := hcov (s c) y hyd ⟨c, rfl⟩ (by rw [hfe]; exact hh'G0)
        by_cases hx : x = c
        · rw [hx] at ht hty
          rcases (show t = 0 ∨ t = 1 by omega) with h0 | h0
          · rw [h0] at hty; apply hng'; rw [← hfe, ← hty]; rfl
          · rw [h0] at hty; apply hnf'; rw [← hfe, ← hty]; rfl
        · exact hoffu x (by rw [hs'x _ hx, hsx, e])
      refine ⟨fun x => ?_, h', hh'f, hh'G0, hu'⟩
      by_cases hx : x = c
      · rw [hx]; exact fun e => huv e.symm
      · rw [← hs'x _ hx]; exact hoffu x
    · rintro ⟨hoffu, h', hh'f, hh'G, hu'⟩
      obtain ⟨y, hy⟩ := Tri.exists_mem_dirEdges_of_mem_verts hu'
      have hyd := N.mem_dirEdges_of_mem_face hh'f hy
      have hfe := N.faceOf_eq_of_mem hh'f hy
      refine ⟨fun x => ?_, h', hh'f, ?_, hu'⟩
      · by_cases hx : x = c
        · rw [hx, hs'c, ← hsp]; exact hoffu p
        · rw [hs'x _ hx]; exact hoffu x
      · refine hmemG' _ hh'G ?_ ?_
        · intro e
          rcases face_vertex_cases hvw hyd (hfe.trans e) with h1 | h1 | h1
          · exact hoffu c h1.symm
          · exact hoffu p (by rw [hsp, h1])
          · rw [hsw] at h1; exact hoffu i h1.symm
        · intro e
          rcases face_vertex_cases hvb hyd (hfe.trans e) with h1 | h1 | h1
          · exact hoffu c h1.symm
          · exact hoffu (next c) h1.symm
          · exact hoffu p (by rw [hsp, h1])
  have hsumk : ∑ x, (3 + (k' x : ℤ)) = ∑ x, (3 + (k x : ℤ)) - 6 := by
    have hpt' : ∀ x, (3 + (k' x : ℤ)) = (3 + (k x : ℤ)) + ((if x = c then ((k p : ℤ) - t - 4) else 0) +
        (if x = p then ((t : ℤ) - k p) else 0) + (if x = i then -1 else 0) + (if x = j then -1 else 0)) := by
      intro x
      by_cases hx : x = c
      · rw [hx, hk'c, if_pos rfl, if_neg (Ne.symm hpc), if_neg (Ne.symm hic'), if_neg (Ne.symm hjc), hk,
          Nat.sub_sub, Nat.cast_sub htp]
        push_cast; ring
      · by_cases hxp : x = p
        · rw [hxp, hk'p, if_neg hpc, if_pos rfl, if_neg hpi, if_neg hpj]; ring
        · by_cases hxi : x = i
          · rw [hxi, hk'i, if_neg hic', if_neg (Ne.symm hpi), if_pos rfl, if_neg (Ne.symm hji), Nat.cast_sub hki]
            push_cast; ring
          · by_cases hxj : x = j
            · rw [hxj, hk'j, if_neg hjc, if_neg (Ne.symm hpj), if_neg hji, if_pos rfl, Nat.cast_sub hkj]
              push_cast; ring
            · rw [hk'o x hx hxp hxi hxj, if_neg hx, if_neg hxp, if_neg hxi, if_neg hxj]; ring
    rw [Finset.sum_congr rfl (fun x _ => hpt' x)]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hcyc := numCyclesSplice σ p c hc hpc
  have h4' : offMass N s' ((G.erase f).erase g) ≤ 6 := by rw [hoff]; exact h4
  have h5' : offMass N s' ((G.erase f).erase g) + 6 * (numCycles σ' : ℤ) = 6 + ∑ x, (3 + (k' x : ℤ)) := by
    rw [hoff, hsumk]
    have : (numCycles σ : ℤ) = numCycles σ' + 1 := by rw [← hcyc]; push_cast; ring
    rw [this] at h5; linarith
  exact ⟨hrow', hmov', hGf', hσs', hend', hsec', huniq', hcov', hplan', hinv', hwind', h4', h5'⟩

/-- PROVED: `DiamondOccupiedState`. -/
theorem diamondOccupiedState : DiamondOccupiedState N := by
  intro hsix d s G σ k i c p t h hic hc hk htp hsp hpt
  exact diamond_occupied hsix h i c p t hic hc hk htp hsp hpt

end Chambers.R225o
