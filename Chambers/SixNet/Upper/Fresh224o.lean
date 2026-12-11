import Chambers.SixNet.Upper.Link224o

/-! Round 224 (Opus seat). The diamond with a fresh apex: `R223o.SectorState` before implies `R223o.SectorState`
after, with the same slots and the same `σ`. Slot `c` (fixed, `k c = 2`) moves to the apex `w`, which is on no slot;
its new sector is the rest of the star of `w` (`deg w - 2` faces); the sectors of `i = prev c` and of
`j = σ⁻¹ (next c)` each lose one face. Add-only. -/

namespace Chambers.R224o
open PC Classical R223o
variable {n : ℕ} {N : Net n}

/-- The data of a diamond at the fixed slot `c = next i` (`k c = 2`), read off the state. -/
theorem diamond_setup {d : ℕ} {s : Fin d → Fin n} {G : Finset (Tri n)} {σ : Equiv.Perm (Fin d)}
    {k : Fin d → ℕ} (h : SectorState N s G σ k) (i c : Fin d) (hic : next i = c) (hc : σ c = c)
    (hk : k c = 2) :
    let w := N.succAt (s c) (s (next c))
    (s c, s (next c)) ∈ dirEdges N.faces ∧ (s c, w) ∈ dirEdges N.faces ∧ N.succAt (s c) w = s i ∧
    s (next c) ≠ w ∧ s i ≠ s (next c) ∧ w ≠ s i ∧ i ≠ c ∧ next c ≠ i ∧ next c ≠ c ∧
    (w, s i) ∈ dirEdges N.faces ∧ (s i, s c) ∈ dirEdges N.faces ∧ (s (next c), w) ∈ dirEdges N.faces ∧
    (w, s c) ∈ dirEdges N.faces ∧
    N.faceOf w (s i) = N.faceOf (s c) w ∧ N.faceOf (s i) (s c) = N.faceOf (s c) w ∧
    N.faceOf (s (next c)) w = N.faceOf (s c) (s (next c)) ∧ N.faceOf w (s c) = N.faceOf (s c) (s (next c)) ∧
    N.succAt w (s c) = s (next c) ∧ N.succAt w (s i) = s c ∧ N.succAt (s i) (s c) = w ∧
    N.succAt (s (next c)) w = s c ∧
    (N.succAt w)^[(linkOf N.faces w).length - 2] (s (next c)) = s i ∧
    (N.succAt w)^[(linkOf N.faces w).length - 1] (s (next c)) = s c ∧
    σ (σ.symm (next c)) = next c ∧ σ.symm (next c) ≠ c ∧ σ.symm (next c) ≠ i ∧
    s (σ.symm (next c)) = s (next c) ∧ 1 ≤ k i ∧ 1 ≤ k (σ.symm (next c)) ∧
    (N.succAt (s (next c)))^[k (σ.symm (next c)) - 1] (s (next (σ.symm (next c)))) = w := by
  intro w
  obtain ⟨hrow, hmov, hGf, hσs, hend, hsec, huniq, hcov, hplan, hinv, hwind, h4, h5⟩ := h
  have hvb := dart_mem hrow hmov c
  have h2 : (N.succAt (s c))^[2] (s (next c)) = s i := by
    have := hend c i (by rw [hic, hc]); rwa [hk] at this
  have hsw : N.succAt (s c) w = s i := by
    rw [← h2]; simp [w, Function.iterate_succ_apply']
  have hvw : (s c, w) ∈ dirEdges N.faces := N.succAt_mem hvb
  have hdv := deg_ge_three (N := N) (s c)
  have hbw : s (next c) ≠ w := fun e => iter_ne_self hvb (t := 1) (by omega) (by omega) e.symm
  have hab : s i ≠ s (next c) := fun e => iter_ne_self hvb (t := 2) (by omega) (by omega) (h2.trans e)
  have hwa : w ≠ s i := by
    intro e
    have := iter_inj_lt hvb (t := 1) (t' := 2) (by omega) (by omega) (by rw [h2]; exact e)
    omega
  have hic' : i ≠ c := by
    intro e; subst e; exact hmov i (by rw [hic])
  have hnci : next c ≠ i := fun e => hab (by rw [e])
  have hncc : next c ≠ c := fun e => hmov c (by rw [e])
  have hwa_d : (w, s i) ∈ dirEdges N.faces := by rw [← hsw]; exact dart_rot2 hvw
  have hav_d : (s i, s c) ∈ dirEdges N.faces := by rw [← hsw]; exact dart_rot3 hvw
  have hbw_d : (s (next c), w) ∈ dirEdges N.faces := dart_rot2 hvb
  have hwv_d : (w, s c) ∈ dirEdges N.faces := dart_rot3 hvb
  have hf1 : N.faceOf w (s i) = N.faceOf (s c) w := by rw [← hsw]; exact faceOf_rot2 hvw
  have hf2 : N.faceOf (s i) (s c) = N.faceOf (s c) w := by rw [← hsw]; exact N.faceOf_succAt hvw
  have hg1 : N.faceOf (s (next c)) w = N.faceOf (s c) (s (next c)) := faceOf_rot2 hvb
  have hg2 : N.faceOf w (s c) = N.faceOf (s c) (s (next c)) := N.faceOf_succAt hvb
  have hwv : N.succAt w (s c) = s (next c) :=
    R222.face_spoke_injective _ _ _ (dart_rot2 hwv_d) hvb ((faceOf_rot2 hwv_d).trans hg2)
  have hwa' : N.succAt w (s i) = s c :=
    R222.face_spoke_injective _ _ _ (dart_rot2 hwa_d) hav_d ((faceOf_rot2 hwa_d).trans (hf1.trans hf2.symm))
  have hav : N.succAt (s i) (s c) = w :=
    R222.face_spoke_injective _ _ _ (dart_rot2 hav_d) hvw ((faceOf_rot2 hav_d).trans hf2)
  have hbw' : N.succAt (s (next c)) w = s c :=
    R222.face_spoke_injective _ _ _ (dart_rot2 hbw_d) hwv_d ((faceOf_rot2 hbw_d).trans (hg1.trans hg2.symm))
  have hwb_d : (w, s (next c)) ∈ dirEdges N.faces := N.dirEdges_symm _ hbw_d
  have hdw := deg_ge_three (N := N) w
  have hD2 : (N.succAt w)^[(linkOf N.faces w).length - 2] (s (next c)) = s i := by
    apply R206.iterate_inj (N := N) (k := 2) (R182.iterate_neighbour hwb_d _) hwa_d (by omega)
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (by omega), R206.link_period hwb_d]
    simp [hwa', hwv]
  have hD1 : (N.succAt w)^[(linkOf N.faces w).length - 1] (s (next c)) = s c := by
    have : (linkOf N.faces w).length - 1 = ((linkOf N.faces w).length - 2) + 1 := by omega
    rw [this, Function.iterate_succ_apply', hD2, hwa']
  set j := σ.symm (next c) with hj
  have hσj : σ j = next c := by simp [hj]
  have hjc : j ≠ c := by intro e; rw [e, hc] at hσj; exact hncc hσj.symm
  have hsj : s j = s (next c) := by rw [← hσs j, hσj]
  have hji : j ≠ i := by intro e; rw [e] at hsj; exact hab hsj
  have hki : 1 ≤ k i := by
    by_contra h0
    obtain ⟨j', hj'⟩ := exists_prev (σ i)
    obtain ⟨j'', hj''⟩ := exists_prev (σ j')
    have hii := (hinv i (by omega) j' hj').2 j'' hj''
    rw [hii, hic, ← hc] at hj''
    have hjc' : j' = c := σ.injective hj''.symm
    rw [hjc'] at hj'
    apply hab
    rw [← hσs i, ← hj']
  have hkj : 1 ≤ k j := by
    by_contra h0
    have := (hinv j (by omega) c (by rw [hσj])).1
    omega
  have hjend : (N.succAt (s (next c)))^[k j - 1] (s (next j)) = w := by
    have he := hend j c (by rw [hσj])
    rw [hsj] at he
    have hx : (s (next c), (N.succAt (s (next c)))^[k j - 1] (s (next j))) ∈ dirEdges N.faces := by
      have := R182.iterate_neighbour (dart_mem hrow hmov j) (k j - 1); rwa [hsj] at this
    have hdb := deg_ge_three (N := N) (s (next c))
    apply R206.iterate_inj (N := N) (k := 1) hx hbw_d (by omega)
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hkj]
    simpa [hbw'] using he
  exact ⟨hvb, hvw, hsw, hbw, hab, hwa, hic', hnci, hncc, hwa_d, hav_d, hbw_d, hwv_d, hf1, hf2, hg1, hg2,
    hwv, hwa', hav, hbw', hD2, hD1, hσj, hjc, hji, hsj, hki, hkj, hjend⟩

/-- PROVED: the diamond with a fresh apex preserves the state. -/
theorem diamond_fresh (hsix : N.SixNet) {d : ℕ} {s : Fin d → Fin n} {G : Finset (Tri n)}
    {σ : Equiv.Perm (Fin d)} {k : Fin d → ℕ} (h : SectorState N s G σ k) (i c : Fin d) (hic : next i = c)
    (hc : σ c = c) (hk : k c = 2) (hfresh : ∀ x, s x ≠ N.succAt (s c) (s (next c))) :
    SectorState N (Function.update s c (N.succAt (s c) (s (next c))))
      ((G.erase (N.faceOf (s c) (N.succAt (s c) (s (next c))))).erase (N.faceOf (s c) (s (next c)))) σ
      (fun x => if x = c then (linkOf N.faces (N.succAt (s c) (s (next c)))).length - 2
        else if x = i then k x - 1 else if x = σ.symm (next c) then k x - 1 else k x) := by
  obtain ⟨hvb, hvw, hsw, hbw, hab, hwa, hic', hnci, hncc, hwa_d, hav_d, hbw_d, hwv_d, hf1, hf2, hg1, hg2,
    hwv, hwa', hav, hbw', hD2, hD1, hσj, hjc, hji, hsj, hki, hkj, hjend⟩ := diamond_setup h i c hic hc hk
  -- the winding, read off the stack's diamond residual before abbreviating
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
  obtain ⟨hrow, hmov, hGf, hσs, hend, hsec, huniq, hcov, hplan, hinv, hwind, h4, h5⟩ := h
  have hfG : N.faceOf (s c) (N.succAt (s c) (s (next c))) ∈ G := by
    have := hsec c 1 (by omega); simpa using this
  have hgG : N.faceOf (s c) (s (next c)) ∈ G := by
    have := hsec c 0 (by omega); simpa using this
  set w := N.succAt (s c) (s (next c)) with hw
  have hwb_d : (w, s (next c)) ∈ dirEdges N.faces := N.dirEdges_symm _ hbw_d
  set j := σ.symm (next c) with hj
  set D := (linkOf N.faces w).length with hD
  set f := N.faceOf (s c) w with hfdef
  set g := N.faceOf (s c) (s (next c)) with hgdef
  set k' := (fun x => if x = c then D - 2 else if x = i then k x - 1 else if x = j then k x - 1 else k x)
    with hk'
  have hninj : ∀ x y : Fin d, next x = next y → x = y := fun x y e => SixNetLower.next_injective e
  have hnx : ∀ x, x ≠ i → next x ≠ c := fun x hx e => hx (hninj _ _ (e.trans hic.symm))
  have hs'c : Function.update s c w c = w := by simp
  have hs'x : ∀ x, x ≠ c → Function.update s c w x = s x := fun x hx => Function.update_of_ne hx _ _
  have hdw : 3 ≤ D := deg_ge_three w
  have hk'c : k' c = D - 2 := by simp [hk']
  have hk'i : k' i = k i - 1 := by simp [hk', hic']
  have hk'j : k' j = k j - 1 := by simp [hk', hjc, hji]
  have hk'o : ∀ x, x ≠ c → x ≠ i → x ≠ j → k' x = k x := by
    intro x h1 h2 h3; simp [hk', h1, h2, h3]
  -- freshness forces both neighbouring sectors to keep a face
  have hki2 : 2 ≤ k i := by
    by_contra hlt
    obtain ⟨y, hy⟩ := exists_prev (σ i)
    have he := hend i y hy
    rw [show k i = 1 by omega, hic] at he
    simp only [Function.iterate_one] at he
    exact hfresh y (he.symm.trans hav)
  have hkj2 : 2 ≤ k j := by
    by_contra hlt
    rw [show k j = 1 by omega] at hjend
    exact hfresh (next j) hjend
  -- the star of the apex lies in `G`
  have hstar : ∀ y, (w, y) ∈ dirEdges N.faces → N.faceOf w y ∈ G := by
    intro y hy
    have hc0 := R180.winding_star_constant N s (fun f => if f ∈ G then 1 else 0)
      (fun a b hab => R180.winding_differences hwind hab) w (fun x => hfresh x)
      (N.faceOf_spec hy).1 (N.faceOf_spec hwa_d).1 (Tri.mem_verts_of_mem_dirEdges (N.faceOf_spec hy).2).1
      (Tri.mem_verts_of_mem_dirEdges (N.faceOf_spec hwa_d).2).1
    rw [hf1] at hc0
    simp only [hfG, if_true] at hc0
    by_contra hn
    simp [hn] at hc0
  -- old corners carrying `f` or `g`
  have hcornerf : ∀ x t, t < k x → x ≠ c →
      N.faceOf (s x) ((N.succAt (s x))^[t] (s (next x))) = f → x = i ∧ t = 0 := by
    intro x t ht hx heq
    have hd := R182.iterate_neighbour (dart_mem hrow hmov x) t
    rcases face_dart_cases hvw hd heq with ⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact absurd (huniq x c t 1 ht (by omega) h1 (by rw [h2]; rfl)).1 hx
    · exact absurd h1 (hfresh x)
    · rw [hsw] at h1
      exact huniq x i t 0 ht (by omega) h1 (by rw [h2, hic]; rfl)
  have hcornerg : ∀ x t, t < k x → x ≠ c →
      N.faceOf (s x) ((N.succAt (s x))^[t] (s (next x))) = g → x = j ∧ t = k j - 1 := by
    intro x t ht hx heq
    have hd := R182.iterate_neighbour (dart_mem hrow hmov x) t
    rcases face_dart_cases hvb hd heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact absurd (huniq x c t 0 ht (by omega) h1 (by rw [h2]; rfl)).1 hx
    · exact huniq x j t (k j - 1) ht (by omega) (h1.trans hsj.symm) (by rw [h2, hsj, hjend])
    · exact absurd h1 (hfresh x)
  -- new spokes of the old slots are old spokes, shifted by one at `i`
  have hspoke : ∀ x, x ≠ c → ∀ t, (N.succAt (s x))^[t] (Function.update s c w (next x)) =
      (N.succAt (s x))^[t + (if x = i then 1 else 0)] (s (next x)) := by
    intro x hx t
    by_cases hxi : x = i
    · subst hxi
      rw [hic, hs'c, if_pos rfl, Function.iterate_add_apply, Function.iterate_one, hav]
    · rw [hs'x _ (hnx x hxi), if_neg hxi, Nat.add_zero]
  have hbound : ∀ x, x ≠ c → ∀ t, t < k' x → t + (if x = i then 1 else 0) < k x := by
    intro x hx t ht
    by_cases hxi : x = i
    · subst hxi; rw [hk'i] at ht; simp; omega
    · rw [if_neg hxi]
      by_cases hxj : x = j
      · subst hxj; rw [hk'j] at ht; omega
      · rw [hk'o x hx hxi hxj] at ht; omega
  have hmemG' : ∀ t, t ∈ G → t ≠ f → t ≠ g → t ∈ (G.erase f).erase g := by
    intro t h1 h2 h3; exact Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, h1⟩⟩
  -- (0) the row
  have hrow' : N.IsRow (Function.update s c w) := by
    intro x
    by_cases hx : x = c
    · subst hx; rw [hs'c, hs'x _ hncc]; exact Or.inr (N.dirEdges_symm _ hbw_d)
    · by_cases hxi : x = i
      · subst hxi; rw [hs'x _ hx, hic, hs'c]; exact Or.inr (N.dirEdges_symm _ hwa_d)
      · rw [hs'x _ hx, hs'x _ (hnx x hxi)]; exact hrow x
  have hmov' : ∀ x, Function.update s c w x ≠ Function.update s c w (next x) := by
    intro x
    by_cases hx : x = c
    · subst hx; rw [hs'c, hs'x _ hncc]; exact hbw.symm
    · by_cases hxi : x = i
      · subst hxi; rw [hs'x _ hx, hic, hs'c]; exact hwa.symm
      · rw [hs'x _ hx, hs'x _ (hnx x hxi)]; exact hmov x
  have hGf' : ∀ t ∈ (G.erase f).erase g, t ∈ N.faces :=
    fun t ht => hGf t (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht))
  have hσc : ∀ x, σ x = c → x = c := fun x e => σ.injective (e.trans hc.symm)
  have hσs' : ∀ x, Function.update s c w (σ x) = Function.update s c w x := by
    intro x
    by_cases hx : x = c
    · rw [hx, hc]
    · rw [hs'x _ hx, hs'x _ (fun e => hx (hσc x e)), hσs]
  -- (0) the sector ends
  have hend' : ∀ x y, next y = σ x →
      (N.succAt (Function.update s c w x))^[k' x] (Function.update s c w (next x)) =
        Function.update s c w y := by
    intro x y hy
    by_cases hx : x = c
    · rw [hx, hc, ← hic] at hy
      rw [hx, hninj _ _ hy, hs'c, hs'x _ hncc, hs'x _ hic', hk'c, hD2]
    · by_cases hxi : x = i
      · rw [hxi] at hy hx ⊢
        have hyc : y ≠ c := by
          intro e; rw [e] at hy; apply hab; rw [← hσs i, ← hy]
        rw [hs'x _ hx, hs'x _ hyc, hspoke i hx, if_pos rfl, hk'i, Nat.sub_add_cancel hki]
        exact hend i y hy
      · by_cases hxj : x = j
        · rw [hxj] at hy hx hxi ⊢
          rw [hσj, ← hic] at hy
          have hyc : y = c := by rw [hninj _ _ hy, hic]
          rw [hyc, hs'x _ hx, hspoke j hx, if_neg hxi, Nat.add_zero, hk'j, hs'c, hsj]
          exact hjend
        · have hyc : y ≠ c := by
            intro e; rw [e] at hy
            apply hxj
            rw [hj, hy]; simp
          rw [hs'x _ hx, hs'x _ hyc, hspoke x hx, if_neg hxi, Nat.add_zero, hk'o x hx hxi hxj]
          exact hend x y hy
  -- (2a) sectors hold faces of the residual
  have hsec' : ∀ x t, t < k' x →
      N.faceOf (Function.update s c w x) ((N.succAt (Function.update s c w x))^[t]
        (Function.update s c w (next x))) ∈ (G.erase f).erase g := by
    intro x t ht
    by_cases hx : x = c
    · rw [hx] at ht ⊢
      rw [hk'c] at ht
      rw [hs'c, hs'x _ hncc]
      have hdart := R182.iterate_neighbour hwb_d t
      apply hmemG' _ (hstar _ hdart)
      · intro e
        have := R222.face_spoke_injective _ _ _ hdart hwa_d (e.trans hf1.symm)
        rw [← hD2] at this
        have := iter_inj_lt hwb_d (by omega) (by omega) this
        omega
      · intro e
        have := R222.face_spoke_injective _ _ _ hdart hwv_d (e.trans hg2.symm)
        rw [← hD1] at this
        have := iter_inj_lt hwb_d (by omega) (by omega) this
        omega
    · rw [hs'x _ hx, hspoke x hx]
      have hb := hbound x hx t ht
      apply hmemG' _ (hsec x _ hb)
      · intro e
        have := hcornerf x _ hb hx e
        rw [this.1, if_pos rfl] at this
        omega
      · intro e
        obtain ⟨hxj, h2⟩ := hcornerg x _ hb hx e
        rw [hxj] at h2 ht
        rw [if_neg hji, Nat.add_zero] at h2
        rw [hk'j] at ht
        omega
  -- (2b) no corner in two sectors
  have huniq' : ∀ x x' t t', t < k' x → t' < k' x' → Function.update s c w x = Function.update s c w x' →
      (N.succAt (Function.update s c w x))^[t] (Function.update s c w (next x)) =
        (N.succAt (Function.update s c w x'))^[t'] (Function.update s c w (next x')) → x = x' ∧ t = t' := by
    intro x x' t t' ht ht' hxx heq
    by_cases hx : x = c
    · by_cases hx' : x' = c
      · rw [hx] at ht heq; rw [hx'] at ht' heq
        rw [hk'c] at ht ht'
        rw [hs'c, hs'x _ hncc] at heq
        exact ⟨hx.trans hx'.symm, iter_inj_lt hwb_d (by omega) (by omega) heq⟩
      · rw [hx, hs'c, hs'x _ hx'] at hxx
        exact absurd hxx.symm (hfresh x')
    · by_cases hx' : x' = c
      · rw [hx', hs'c, hs'x _ hx] at hxx
        exact absurd hxx (hfresh x)
      · rw [hs'x _ hx, hs'x _ hx'] at hxx
        rw [hs'x _ hx, hs'x _ hx', hspoke x hx, hspoke x' hx'] at heq
        obtain ⟨hxx', h2⟩ := huniq x x' _ _ (hbound x hx t ht) (hbound x' hx' t' ht') hxx heq
        rw [← hxx'] at h2
        exact ⟨hxx', by omega⟩
  -- (2c) every residual corner at a row vertex is in a sector
  have hcov' : ∀ u y, (u, y) ∈ dirEdges N.faces → (∃ x, Function.update s c w x = u) →
      N.faceOf u y ∈ (G.erase f).erase g →
      ∃ x t, t < k' x ∧ Function.update s c w x = u ∧ (N.succAt u)^[t] (Function.update s c w (next x)) = y := by
    intro u y hy hex hG'
    have hGy := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hG')
    have hnf : N.faceOf u y ≠ f := fun e => by rw [e] at hG'; simp at hG'
    have hng : N.faceOf u y ≠ g := fun e => by rw [e] at hG'; simp at hG'
    by_cases hu : u = w
    · rw [hu] at hy hnf hng ⊢
      obtain ⟨t, ht, hty⟩ := (link_orbit_spec hwb_d).2.2 y hy
      have ht2 : t ≠ D - 2 := by
        intro e; apply hnf; rw [← hty, e, hD2, hfdef, hf1]
      have ht1 : t ≠ D - 1 := by
        intro e; apply hng; rw [← hty, e, hD1, hgdef, hg2]
      refine ⟨c, t, by rw [hk'c]; omega, hs'c, ?_⟩
      rw [hs'x _ hncc]; exact hty
    · obtain ⟨x0, hx0⟩ := hex
      have hx0c : x0 ≠ c := by intro e; rw [e, hs'c] at hx0; exact hu hx0.symm
      obtain ⟨x, t, ht, hsx, hty⟩ := hcov u y hy ⟨x0, by rw [← hx0, hs'x _ hx0c]⟩ hGy
      by_cases hx : x = c
      · rw [hx] at ht hsx hty
        rcases (show t = 0 ∨ t = 1 by omega) with h0 | h0
        · rw [h0] at hty
          exact absurd (by rw [← hty, ← hsx]; rfl) hng
        · rw [h0] at hty
          exact absurd (by rw [← hty, ← hsx]; rfl) hnf
      · by_cases hxi : x = i
        · rw [hxi] at ht hsx hty hx
          rcases Nat.eq_zero_or_pos t with h0 | hpos
          · rw [h0] at hty
            exact absurd (by rw [← hty, ← hsx]; simp [hic, hf2, hfdef]) hnf
          · refine ⟨i, t - 1, by rw [hk'i]; omega, by rw [hs'x _ hx, hsx], ?_⟩
            rw [← hsx, hspoke i hx, if_pos rfl, Nat.sub_add_cancel hpos, hsx]; exact hty
        · by_cases hxj : x = j
          · rw [hxj] at ht hsx hty hx hxi
            have htj : t ≠ k j - 1 := by
              intro e; apply hng
              rw [← hty, e, ← hsx, hsj, hjend, hg1]
            refine ⟨j, t, by rw [hk'j]; omega, by rw [hs'x _ hx, hsx], ?_⟩
            rw [← hsx, hspoke j hx, if_neg hxi, Nat.add_zero, hsx]; exact hty
          · refine ⟨x, t, by rw [hk'o x hx hxi hxj]; exact ht, by rw [hs'x _ hx, hsx], ?_⟩
            rw [← hsx, hspoke x hx, if_neg hxi, Nat.add_zero, hsx]; exact hty
  -- (2d) no row edge strictly inside a sector
  have hplan' : ∀ x t, 0 < t → t < k' x → ∀ y, Function.update s c w y = Function.update s c w x →
      (N.succAt (Function.update s c w x))^[t] (Function.update s c w (next x)) ≠
        Function.update s c w (next y) ∧
      ∀ y', next y' = y → (N.succAt (Function.update s c w x))^[t] (Function.update s c w (next x)) ≠
        Function.update s c w y' := by
    intro x t ht0 ht y hyx
    by_cases hx : x = c
    · rw [hx] at ht hyx ⊢
      rw [hk'c] at ht
      rw [hs'c] at hyx
      have hyc : y = c := by
        by_contra hyc; rw [hs'x _ hyc] at hyx; exact hfresh y hyx
      rw [hyc, hs'c, hs'x _ hncc]
      refine ⟨iter_ne_self hwb_d ht0 (by omega), fun y' hy' => ?_⟩
      have hy'i : y' = i := hninj _ _ (hy'.trans hic.symm)
      rw [hy'i, hs'x _ hic', ← hD2]
      intro e
      have := iter_inj_lt hwb_d (by omega) (by omega) e
      omega
    · have hb := hbound x hx t ht
      have hyc : y ≠ c := by
        intro e; rw [e, hs'c, hs'x _ hx] at hyx; exact hfresh x hyx.symm
      rw [hs'x _ hyc, hs'x _ hx] at hyx
      rw [hs'x _ hx, hspoke x hx]
      have hpos : 0 < t + (if x = i then 1 else 0) := by omega
      have hold := hplan x _ hpos hb y hyx
      refine ⟨?_, fun y' hy' => ?_⟩
      · by_cases hyi : y = i
        · rw [hyi, hic, hs'c]
          intro e
          have h1 : (N.succAt (s i))^[1] (s (next i)) = w := by rw [hic]; exact hav
          have hsxi : s x = s i := by rw [← hyx, hyi]
          obtain ⟨hxi, ht1⟩ := huniq x i _ 1 hb (by omega) hsxi (e.trans h1.symm)
          rw [hxi, if_pos rfl] at ht1
          omega
        · rw [hs'x _ (hnx y hyi)]; exact hold.1
      · by_cases hy'c : y' = c
        · rw [hy'c, hs'c]
          intro e
          have hyn : y = next c := by rw [← hy', hy'c]
          have hsx : s x = s j := by rw [← hyx, hyn, hsj]
          obtain ⟨hxj, ht1⟩ := huniq x j _ (k j - 1) hb (by omega) hsx
            (e.trans (by rw [hsj]; exact hjend.symm))
          rw [hxj] at ht1 ht
          rw [if_neg hji, Nat.add_zero] at ht1
          rw [hk'j] at ht
          omega
        · rw [hs'x _ hy'c]; exact hold.2 y' hy'
  -- (3') the wire involution
  have hinv' : ∀ x, k' x = 0 → ∀ y, next y = σ x → k' y = 0 ∧ ∀ y', next y' = σ y → y' = x := by
    intro x hx0 y hy
    have hxc : x ≠ c := by intro e; rw [e, hk'c] at hx0; omega
    have hxi : x ≠ i := by intro e; rw [e, hk'i] at hx0; omega
    have hxj : x ≠ j := by intro e; rw [e, hk'j] at hx0; omega
    rw [hk'o x hxc hxi hxj] at hx0
    obtain ⟨hy0, hy2⟩ := hinv x hx0 y hy
    have hyc : y ≠ c := by intro e; rw [e, hk] at hy0; omega
    have hyi : y ≠ i := by intro e; rw [e] at hy0; omega
    have hyj : y ≠ j := by intro e; rw [e] at hy0; omega
    exact ⟨by rw [hk'o y hyc hyi hyj]; exact hy0, hy2⟩
  -- (4) and (5): the apex leaves the interior mass
  have hoff : offMass N (Function.update s c w) ((G.erase f).erase g) = offMass N s G - N.deficit w := by
    unfold offMass
    have hmemw : w ∈ Finset.univ.filter (fun v => (∀ i, s i ≠ v) ∧ ∃ f ∈ N.faces, f ∈ G ∧ v ∈ f.verts) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hfresh, f, hGf f hfG, hfG, (Tri.mem_verts_of_mem_dirEdges (N.faceOf_spec hvw).2).2⟩
    rw [← Finset.sum_erase_eq_sub hmemw]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext u
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hoffu, h', hh'f, ⟨hng', hnf', hh'G0⟩, hu'⟩
      have huw : u ≠ w := fun e => hoffu c (by rw [hs'c, e])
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
      refine ⟨huw, fun x => ?_, h', hh'f, hh'G0, hu'⟩
      by_cases hx : x = c
      · rw [hx]; exact fun e => huv e.symm
      · rw [← hs'x _ hx]; exact hoffu x
    · rintro ⟨huw, hoffu, h', hh'f, hh'G, hu'⟩
      obtain ⟨y, hy⟩ := Tri.exists_mem_dirEdges_of_mem_verts hu'
      have hyd := N.mem_dirEdges_of_mem_face hh'f hy
      have hfe := N.faceOf_eq_of_mem hh'f hy
      refine ⟨fun x => ?_, h', hh'f, ⟨?_, ?_, hh'G⟩, hu'⟩
      · by_cases hx : x = c
        · rw [hx, hs'c]; exact fun e => huw e.symm
        · rw [hs'x _ hx]; exact hoffu x
      · intro e
        rcases face_vertex_cases hvb hyd (hfe.trans e) with h1 | h1 | h1
        · exact hoffu c h1.symm
        · exact hoffu (next c) h1.symm
        · exact huw h1
      · intro e
        rcases face_vertex_cases hvw hyd (hfe.trans e) with h1 | h1 | h1
        · exact hoffu c h1.symm
        · exact huw h1
        · rw [hsw] at h1; exact hoffu i h1.symm
  have hsumk : ∑ x, (3 + (k' x : ℤ)) = ∑ x, (3 + (k x : ℤ)) + ((D : ℤ) - 6) := by
    have hpt : ∀ x, (3 + (k' x : ℤ)) = (3 + (k x : ℤ)) + ((if x = c then (D : ℤ) - 4 else 0) +
        (if x = i then -1 else 0) + (if x = j then -1 else 0)) := by
      intro x
      by_cases hx : x = c
      · rw [hx, hk'c, if_pos rfl, if_neg (Ne.symm hic'), if_neg (Ne.symm hjc), hk]; omega
      · by_cases hxi : x = i
        · rw [hxi, hk'i, if_neg hic', if_pos rfl, if_neg (Ne.symm hji)]; omega
        · by_cases hxj : x = j
          · rw [hxj, hk'j, if_neg hjc, if_neg hji, if_pos rfl]; omega
          · rw [hk'o x hx hxi hxj, if_neg hx, if_neg hxi, if_neg hxj]; ring
    rw [Finset.sum_congr rfl (fun x _ => hpt x)]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hdefw : N.deficit w = 6 - (D : ℤ) := rfl
  have hD6 : (D : ℤ) ≤ 6 := by exact_mod_cast hsix w
  have h4' : offMass N (Function.update s c w) ((G.erase f).erase g) ≤ 6 := by
    rw [hoff, hdefw]; linarith
  have h5' : offMass N (Function.update s c w) ((G.erase f).erase g) + 6 * (numCycles σ : ℤ) =
      6 + ∑ x, (3 + (k' x : ℤ)) := by
    rw [hoff, hsumk, hdefw]; linarith
  exact ⟨hrow', hmov', hGf', hσs', hend', hsec', huniq', hcov', hplan', hinv', hwind', h4', h5'⟩

end Chambers.R224o
