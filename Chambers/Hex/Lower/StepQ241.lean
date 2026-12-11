import Chambers.Hex.Lower.CfgQ241

/-!
# Each move of the sampled movie is a step (round 241, Opus seat)

The move after `σ = a M + j` moves replaces the sample `x = X a j` by `x' = X (a + 1) j`. Every point of the four
segments it touches lies within `4 η` of `x`. If `x (top x) ≥ 1 - ρr/2` it is a vertex move at `top x`; otherwise an
edge move at `top x` and a second coordinate of weight at least `ρr/4`. PROVED.
-/

namespace Chambers.Q241

open Chambers.Lat Chambers.Ch240 Chambers.Net

variable {n : ℕ} {N : Net n}

theorem mod_ne {M σ d : ℕ} (hM : 0 < M) (h0 : 0 < d) (h1 : d < M) : (σ + d) % M ≠ σ % M := by
  rw [mod_shift hM σ d]
  have hs := Nat.mod_lt σ hM
  by_cases hc : σ % M + d < M
  · rw [Nat.mod_eq_of_lt hc]; omega
  · rw [mod_of_lt2 (by omega) (by omega)]; omega

/-- A point of the surface whose top coordinate is below `1 - ρr/2` has a second coordinate at least `ρr/4`. -/
theorem second_coord (hn : 0 < n) {x : Fin n → ℝ} (hx : x ∈ N.Surface) {ρr : ℝ}
    (h : x (top hn x) < 1 - ρr / 2) : ∃ v, v ≠ top hn x ∧ ρr / 4 ≤ x v := by
  obtain ⟨hx0, hx1, f, hf, hin⟩ := hx
  set u := top hn x
  by_contra H
  push Not at H
  have hd := N.distinct f hf
  obtain ⟨d1, d2, d3⟩ := hd
  have hsum : ∑ v, x v = x f.1 + x f.2.1 + x f.2.2 := by
    rw [← Finset.sum_subset (Finset.subset_univ f.verts) (fun v _ hv => by
      by_contra hne; exact hv (hin v hne))]
    unfold Tri.verts
    rw [Finset.sum_insert (by simp [d1, Ne.symm d3]), Finset.sum_insert (by simp [d2]), Finset.sum_singleton]
    ring
  have hu := top_max hn x
  have b : ∀ w, x w ≤ x u ∧ (w ≠ u → x w < ρr / 4) := fun w => ⟨hu w, fun hw => H w hw⟩
  rw [hsum] at hx1
  have u0 := hx0 u
  obtain ⟨b1, b1'⟩ := b f.1
  obtain ⟨b2, b2'⟩ := b f.2.1
  obtain ⟨b3, b3'⟩ := b f.2.2
  by_cases c1 : f.1 = u
  · have := b2' (fun h => d1 (c1.trans h.symm)); have := b3' (fun h => d3 (h.trans c1.symm))
    rw [c1] at hx1; linarith
  · by_cases c2 : f.2.1 = u
    · have := b1' c1; have := b3' (fun h => d2 (c2.trans h.symm))
      rw [c2] at hx1; linarith
    · by_cases c3 : f.2.2 = u
      · have := b1' c1; have := b2' c2
        rw [c3] at hx1; linarith
      · have := b1' c1; have := b2' c2; have := b3' c3
        linarith

namespace Cfg

variable (C : Cfg N)

theorem P_mem (σ i : ℕ) : C.P σ i ∈ N.Surface := by
  obtain ⟨r, -, e⟩ := Pt_row C.X C.hM σ i
  unfold P; rw [e]; exact C.X_mem _ _

theorem P_succ_same (σ : ℕ) : ∀ i, σ + C.m + 2 + 2 ≤ i → i ≤ σ + C.m + 2 + C.m + 3 → C.P (σ + 1) i = C.P σ i := by
  intro i h1 h2
  apply Pt_succ_of_ne C.X C.hM
  obtain ⟨d, rfl⟩ : ∃ d, i = σ + d + (C.m + 3) := ⟨i - σ - (C.m + 3), by omega⟩
  rw [Nat.add_mod_right]
  exact mod_ne C.hM (by omega) (by omega)

theorem P_succ_head (σ : ℕ) : C.P (σ + 1) (σ + C.m + 2) = C.P σ (σ + C.m + 2) := by
  apply Pt_succ_of_ne C.X C.hM
  rw [show σ + C.m + 2 = σ + (C.m + 2) by omega]
  exact mod_ne C.hM (by omega) (by omega)

/-- The points of a move and their closeness. -/
theorem move_close (σ : ℕ) :
    C.P σ (σ + C.m + 2 + 1) = C.X (σ / (C.m + 3)) (σ % (C.m + 3)) ∧
    C.P (σ + 1) (σ + C.m + 2 + 1) = C.X (σ / (C.m + 3) + 1) (σ % (C.m + 3)) ∧
    hd (C.X (σ / (C.m + 3)) (σ % (C.m + 3))) (C.P σ (σ + C.m + 2)) < C.η ∧
    hd (C.X (σ / (C.m + 3)) (σ % (C.m + 3))) (C.X (σ / (C.m + 3) + 1) (σ % (C.m + 3))) < C.η ∧
    hd (C.X (σ / (C.m + 3)) (σ % (C.m + 3))) (C.P σ (σ + C.m + 2 + 2)) < C.η ∧
    hd (C.P σ (σ + C.m + 2)) (C.X (σ / (C.m + 3) + 1) (σ % (C.m + 3))) < C.η ∧
    hd (C.X (σ / (C.m + 3) + 1) (σ % (C.m + 3))) (C.P σ (σ + C.m + 2 + 2)) < C.η := by
  obtain ⟨e1, e2, e3, e4⟩ := Pt_move C.X C.m σ
  have hj := Nat.mod_lt σ C.hM
  unfold P
  rw [e1, e2, e3, e4]
  set a := σ / (C.m + 3)
  set j := σ % (C.m + 3)
  have cl : ∀ a a' i i', a ≤ a' + 1 → a' ≤ a + 1 → i ≤ i' + 1 → i' ≤ i + 1 → hd (C.X a i) (C.X a' i') < C.η :=
    fun a a' i i' => C.close1'
  have sm : ∀ r, C.X r 0 = C.X r (C.m + 3) := fun r => (C.X_seam r).symm
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · split_ifs with h0
    · rw [h0, sm]; exact cl _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    · exact cl _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  · exact cl _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  · split_ifs with h0
    · rw [sm (a + 1)]; exact cl _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    · exact cl _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  · split_ifs with h0
    · rw [h0, sm]; exact cl _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    · exact cl _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  · split_ifs with h0
    · rw [sm (a + 1)]; exact cl _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    · exact cl _ _ _ _ (by omega) (by omega) (by omega) (by omega)

/-- Every point of the four segments of a move: on the surface, `k` large there, within `4 η` of `x`. -/
theorem stretch_pts (σ : ℕ) : ∀ e ∈ C.K.stretch (C.P σ) (C.P (σ + 1)) (σ + C.m + 2),
    e.1 ∈ N.Surface ∧ (∀ v, 0 < e.1 v → 1 ≤ (C.k : ℝ) * e.1 v) ∧
      hd (C.X (σ / (C.m + 3)) (σ % (C.m + 3))) e.1 < 4 * C.η := by
  obtain ⟨ex, ex', c1, c2, c3, c4, c5⟩ := C.move_close σ
  set h := σ + C.m + 2
  set x := C.X (σ / (C.m + 3)) (σ % (C.m + 3))
  set x' := C.X (σ / (C.m + 3) + 1) (σ % (C.m + 3))
  have s1 := C.seg_pt σ h
  have s2 := C.seg_pt σ (h + 1)
  have s3 := C.seg_pt (σ + 1) h
  have s4 := C.seg_pt (σ + 1) (h + 1)
  have hh : C.P (σ + 1) h = C.P σ h := C.P_succ_head σ
  have h2 : C.P (σ + 1) (h + 1 + 1) = C.P σ (h + 2) := C.P_succ_same σ (h + 2) (by omega) (by omega)
  rw [hh] at s3
  rw [h2] at s4
  have hpx : C.P σ (h + 1) = x := ex
  have hpx' : C.P (σ + 1) (h + 1) = x' := ex'
  have hxm : x ∈ N.Surface := C.X_mem _ _
  -- each of the four segments
  have gen : ∀ {u w : Fin n → ℝ}, C.K.SegOK N u w → hd u w < C.η → hd x u < C.η →
      ∀ e ∈ C.K.rseg u w, e.1 ∈ N.Surface ∧ (∀ v, 0 < e.1 v → 1 ≤ (C.k : ℝ) * e.1 v) ∧ hd x e.1 < 4 * C.η := by
    intro u w hs huw hxu e he
    refine ⟨hs.surf e he, hs.large e he, ?_⟩
    have := C.rseg_loc hs.start (hs.surf (w, C.K.Ff w) (by simp [Kit.rseg])) huw e he
    linarith [hd_triangle x u e.1]
  intro e he
  simp only [Kit.stretch, List.mem_append] at he
  rcases he with ((he | he) | he) | he
  · exact gen s1 (by rw [hpx, hd_comm]; exact c1) (by exact c1) e he
  · rw [hpx] at s2 he
    exact gen s2 c3 (by rw [hd_self]; exact C.η_pos) e he
  · rw [hpx'] at s3 he
    exact gen s3 c4 c1 e he
  · rw [hpx'] at s4 he
    exact gen s4 c5 c2 e he

/-- **The four labels of a move lie in one face.** -/
theorem move_face (σ : ℕ) : ∃ g ∈ N.faces, top C.K.hn (C.P σ (σ + C.m + 2)) ∈ g.verts ∧
    top C.K.hn (C.P σ (σ + C.m + 2 + 1)) ∈ g.verts ∧ top C.K.hn (C.P (σ + 1) (σ + C.m + 2 + 1)) ∈ g.verts ∧
    top C.K.hn (C.P σ (σ + C.m + 2 + 2)) ∈ g.verts := by
  obtain ⟨ex, ex', c1, c2, c3, c4, c5⟩ := C.move_close σ
  set x := C.X (σ / (C.m + 3)) (σ % (C.m + 3))
  have hxm : x ∈ N.Surface := C.X_mem _ _
  obtain ⟨hg, hin⟩ := FfQ_spec C.hn hxm
  have small := C.η_small
  have tp : ∀ {p : Fin n → ℝ}, p ∈ N.Surface → hd p x < C.η → top C.hn p ∈ (FfQ C.hn N x).verts := by
    intro p hp hpx
    exact hin _ (top_pos_near C.hn hp (by linarith)).ne'
  refine ⟨FfQ C.hn N x, hg, ?_, ?_, ?_, ?_⟩
  · exact tp (C.P_mem _ _) (by rw [hd_comm]; exact c1)
  · rw [ex]; exact tp hxm (by rw [hd_self]; exact C.η_pos)
  · rw [ex']; exact tp (C.X_mem _ _) (by rw [hd_comm]; exact c2)
  · exact tp (C.P_mem _ _) (by rw [hd_comm]; exact c3)

/-- **Each move is a step.** -/
theorem move_step (σ : ℕ) (Q : Tri n → ℤ) : ∃ κ, LStep N C.K.k C.ρ κ
    (C.K.state (C.m + 3) (C.P σ) (σ + C.m + 2) Q)
    (C.K.state (C.m + 3) (C.P (σ + 1)) (σ + C.m + 2)
      (fun f => Q f + C.K.mc (C.P σ) (C.P (σ + 1)) (σ + C.m + 2) f)) := by
  obtain ⟨ex, ex', c1, c2, c3, c4, c5⟩ := C.move_close σ
  set x := C.X (σ / (C.m + 3)) (σ % (C.m + 3))
  have hxm : x ∈ N.Surface := C.X_mem _ _
  have hst := C.stretch_pts σ
  have hsame := C.P_succ_same σ
  have hh := C.P_succ_head σ
  have small := C.η_small
  have hρ12 := C.hρr12
  have hηe := C.hη
  set z := top C.hn x
  by_cases hv : 1 - C.ρr / 2 ≤ x z
  · -- vertex move at `z`
    refine ⟨some z, Kit.lstep_vertex (K := C.K) (m := C.m) hsame hh C.ρ Q _ ?_ ?_⟩
    · intro e he
      obtain ⟨hs, -, hc⟩ := hst e he
      have h1 := abs_le_two_hd x e.1 z
      have h2 := rnd_ge C.hn C.k (fun v => hs.1 v) hs.2.1 z
      have hk0 : (0 : ℝ) ≤ C.k := Nat.cast_nonneg _
      have hkρ := C.hkρ
      have hkv := C.hkv
      have hez : x z - 8 * C.η ≤ e.1 z := by rw [abs_le] at h1; linarith
      have key : (C.k : ℝ) - C.ρ ≤ (rnd C.hn C.k e.1 z : ℝ) := by
        have : (C.k : ℝ) * (1 - 5 * C.ρr / 8) - 1 ≤ C.k * e.1 z - 1 := by
          have : 1 - 5 * C.ρr / 8 ≤ e.1 z := by linarith
          nlinarith
        nlinarith
      have : ((C.k - C.ρ : ℕ) : ℝ) ≤ (rnd C.hn C.k e.1 z : ℝ) := by
        rw [Nat.cast_sub C.hρk]; exact key
      exact_mod_cast this
    · intro f hf hzf
      show Q f + C.K.mc (C.P σ) (C.P (σ + 1)) (σ + C.m + 2) f = Q f
      have hr : top C.K.hn (C.P σ (σ + C.m + 2 + 1)) = z := by rw [ex]
      unfold Kit.mc moveChain
      rw [hr]
      have z1 : faceMatch (top C.K.hn (C.P σ (σ + C.m + 2)), top C.K.hn (C.P (σ + 1) (σ + C.m + 2 + 1)), z) f = 0 := by
        by_contra hne
        have := verts_eq_of_faceMatch hne
        apply hzf; rw [← this]; simp [Tri.verts]
      have z2 : faceMatch (top C.K.hn (C.P (σ + 1) (σ + C.m + 2 + 1)), top C.K.hn (C.P σ (σ + C.m + 2 + 2)), z) f = 0 := by
        by_contra hne
        have := verts_eq_of_faceMatch hne
        apply hzf; rw [← this]; simp [Tri.verts]
      rw [z1, z2, add_zero, add_zero]
  · -- edge move at `z` and a second coordinate `v`
    push Not at hv
    obtain ⟨v, hvz, hxv⟩ := second_coord C.hn hxm hv
    have hz3 := top_ge_third C.hn hxm
    refine ⟨none, Kit.lstep_edge (K := C.K) (m := C.m) hsame hh C.ρ Q _ (Ne.symm hvz) ?_ ?_⟩
    · intro e he
      obtain ⟨hs, hl, hc⟩ := hst e he
      have hz := abs_le_two_hd x e.1 z
      have hv' := abs_le_two_hd x e.1 v
      rw [abs_le] at hz hv'
      have pz : 0 < e.1 z := by linarith
      have pv : 0 < e.1 v := by linarith
      exact ⟨(rnd_pos_iff C.hn C.k (fun w => hs.1 w) hs.2.1 hl z).2 pz,
        (rnd_pos_iff C.hn C.k (fun w => hs.1 w) hs.2.1 hl v).2 pv⟩
    · intro f hf huv
      show Q f + C.K.mc (C.P σ) (C.P (σ + 1)) (σ + C.m + 2) f = Q f
      obtain ⟨g, hg, l1, l2, l3, l4⟩ := C.move_face σ
      -- the face of the labels is the face of `x`
      obtain ⟨hgx, hin⟩ := FfQ_spec C.hn hxm
      have tp : ∀ {p : Fin n → ℝ}, p ∈ N.Surface → hd p x < C.η → top C.hn p ∈ (FfQ C.hn N x).verts := by
        intro p hp hpx
        exact hin _ (top_pos_near C.hn hp (by linarith)).ne'
      have y1 : top C.K.hn (C.P σ (σ + C.m + 2)) ∈ (FfQ C.hn N x).verts :=
        tp (C.P_mem _ _) (by rw [hd_comm]; exact c1)
      have y2 : top C.K.hn (C.P σ (σ + C.m + 2 + 1)) ∈ (FfQ C.hn N x).verts := by
        rw [ex]; exact tp hxm (by rw [hd_self]; exact C.η_pos)
      have y3 : top C.K.hn (C.P (σ + 1) (σ + C.m + 2 + 1)) ∈ (FfQ C.hn N x).verts := by
        rw [ex']; exact tp (C.X_mem _ _) (by rw [hd_comm]; exact c2)
      have y4 : top C.K.hn (C.P σ (σ + C.m + 2 + 2)) ∈ (FfQ C.hn N x).verts :=
        tp (C.P_mem _ _) (by rw [hd_comm]; exact c3)
      have hu : z ∈ (FfQ C.hn N x).verts := hin _ (by linarith)
      have hvv : v ∈ (FfQ C.hn N x).verts := hin _ (by linarith [C.hρr])
      have := moveChain_off hgx y1 y2 y3 y4 hu hvv hf huv
      unfold Kit.mc
      rw [this, add_zero]

end Cfg

end Chambers.Q241
