import Chambers.Hex.Lower.TheoremQ241
import Chambers.Hex.Lower.SupportBridgeSol241

-- Theorem Q' from `HypQ2Positive`.
local notation "I" => unitInterval
open scoped ENNReal
namespace Chambers.Q241
open Chambers.Lat Chambers.Ch240 Chambers.Net
variable {n : ℕ} {N : Net n}
/-- `HypQ2Positive` at a slot count `M = μ c` given as a variable. -/
theorem hypQ2Positive_at242 (hQ2 : R241Sol.HypQ2Positive N) {c : ℕ} (hc : 0 < c) (W : EdgeSweep N c) (hT : 0 < W.T) (hW : W.IsSweep)
    (G : C(S2, N.Pt)) (hG : ∀ (t s : I) (v : Fin n), 0 < fillPath W hc hT t s v → 0 < (G (polar (t, s)) : Fin n → ℝ) v)
    (μ ν : ℕ) (hμ : 0 < μ) (hν : 0 < ν) (hμν : μ ∣ ν) (M : ℕ) (hM : M = μ * c)
    (φ : Fin (ν * W.T + 1) → Fin (M + 1) → Fin n)
    (h1 : ∀ a, φ a (Fin.last _) = φ a 0) (h2 : ∀ i, φ 0 i = φ 0 0) (h3 : ∀ i, φ (Fin.last _) i = φ (Fin.last _) 0)
    (h4 : ∀ (a : Fin (ν * W.T)) (i : Fin M) (t s : I),
       (a : ℝ) ≤ (ν * W.T : ℕ) * (t : ℝ) → (ν * W.T : ℕ) * (t : ℝ) ≤ a + 1 →
       (i : ℝ) ≤ (M : ℕ) * (s : ℝ) → (M : ℕ) * (s : ℝ) ≤ i + 1 →
       ∀ v ∈ [φ a.castSucc i.castSucc, φ a.castSucc i.succ, φ a.succ i.succ, φ a.succ i.castSucc],
         0 < (G (polar (t, s)) : Fin n → ℝ) v)
    (diag : Fin (ν * W.T) → Fin M → Bool) : ∀ f ∈ N.faces, R239.gridCount φ diag f = W.signedCount f := by
  subst hM
  exact hQ2 c hc W hT hW G hG μ ν hμ hν hμν φ h1 h2 h3 h4 diag

set_option maxHeartbeats 2000000 in
/-- **Theorem Q' from Q2.** -/
theorem stmtQ_of_hypQ2Positive242 (hQ2 : R241Sol.HypQ2Positive N) : StmtQ' N := by
  intro S len hlen
  obtain ⟨c, hc, W, hT0, hsw, hG⟩ := S.coversOnce
  have hn := exists_pos_of_faces N
  -- the longest curve
  have hne : S.maxLen ≠ ⊤ := ne_top_of_lt hlen
  set Lmax := S.maxLen.toReal with hLmax
  have hLlen : ∀ t, (hexLen (S.curve t)).toReal ≤ Lmax := fun t =>
    ENNReal.toReal_mono hne (le_iSup (fun t => hexLen (S.curve t)) t)
  have hL0 : 0 ≤ Lmax := ENNReal.toReal_nonneg
  have hLm : Lmax < len := by
    have := (ENNReal.toReal_lt_toReal hne (by simp)).2 hlen
    simpa using this
  set ε := (len : ℝ) - Lmax with hε
  have hεp : 0 < ε := by linarith
  have hlenp : (0 : ℝ) < len := by linarith
  -- ρr, η
  set ρr := min (ε / (8 * len)) (1 / 12) with hρrdef
  have hρr : 0 < ρr := lt_min (by positivity) (by norm_num)
  have hρr12 : ρr ≤ 1 / 12 := min_le_right _ _
  have hρrm : ρr * len ≤ ε / 8 := by
    have := min_le_left (ε / (8 * len)) (1 / 12)
    calc ρr * len ≤ ε / (8 * len) * len := by gcongr
      _ = ε / 8 := by field_simp
  set η := ρr / 64 with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨δ0, hδ0, hU0⟩ := unif_hd S.G hη
  -- the slots
  set μ := ⌈1 / δ0⌉₊ + 3 with hμ
  obtain ⟨M, hMdef⟩ : ∃ M, M = μ * c := ⟨_, rfl⟩
  have hcμ : μ ≤ M := by rw [hMdef]; exact Nat.le_mul_of_pos_right μ hc
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 3 := ⟨M - 3, by omega⟩
  have hMδ0 : 1 / ((m + 3 : ℕ) : ℝ) < δ0 := by
    have h1 : 1 / δ0 < (μ : ℝ) := by
      have := Nat.le_ceil (1 / δ0)
      have : ((⌈1 / δ0⌉₊ : ℕ) : ℝ) + 3 = (μ : ℝ) := by rw [hμ]; push_cast; ring
      linarith
    have h2 : (μ : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast hcμ
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ0] at h1
    have := mul_le_mul_of_nonneg_right h2 hδ0.le
    linarith
  -- η'
  set η' := min η (ε / (40 * ((m + 3 : ℕ) : ℝ))) with hη'def
  have hη' : 0 < η' := lt_min hη (by positivity)
  have hη'η : η' ≤ η := min_le_left _ _
  have hη'ε : ((m + 3 : ℕ) : ℝ) * η' ≤ ε / 40 := by
    have := min_le_right η (ε / (40 * ((m + 3 : ℕ) : ℝ)))
    have hM0 : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
    calc ((m + 3 : ℕ) : ℝ) * η' ≤ ((m + 3 : ℕ) : ℝ) * (ε / (40 * ((m + 3 : ℕ) : ℝ))) := by gcongr
      _ = ε / 40 := by field_simp
  obtain ⟨δ1, hδ1, hU1⟩ := unif_hd S.G hη'
  -- the rows
  set Lc := ⌈1 / δ0⌉₊ + ⌈1 / δ1⌉₊ + 1 with hLc
  set ν := μ * Lc with hν
  set T := ν * W.T with hTdef
  have hT : 0 < T := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hT0
  have hLcT : Lc ≤ T := by
    rw [hTdef, hν]
    calc Lc ≤ μ * Lc := Nat.le_mul_of_pos_left Lc (by omega)
      _ ≤ μ * Lc * W.T := Nat.le_mul_of_pos_right _ hT0
  have hTδ : ∀ δ : ℝ, 0 < δ → (⌈1 / δ⌉₊ : ℝ) < Lc → 1 / (T : ℝ) < δ := by
    intro δ hδ hlt
    have h1 : 1 / δ < (T : ℝ) := by
      have := Nat.le_ceil (1 / δ)
      have : (Lc : ℝ) ≤ T := by exact_mod_cast hLcT
      linarith
    rw [div_lt_iff₀ (by exact_mod_cast hT)]
    rw [div_lt_iff₀ hδ] at h1
    linarith
  have d0 : (0 : ℝ) ≤ ((⌈1 / δ0⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  have d1 : (0 : ℝ) ≤ ((⌈1 / δ1⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hLcR : (Lc : ℝ) = ((⌈1 / δ0⌉₊ : ℕ) : ℝ) + ((⌈1 / δ1⌉₊ : ℕ) : ℝ) + 1 := by rw [hLc]; push_cast; ring
  have hTδ0 : 1 / (T : ℝ) < δ0 := hTδ δ0 hδ0 (by linarith)
  have hTδ1 : 1 / (T : ℝ) < δ1 := hTδ δ1 hδ1 (by linarith)
  -- closeness
  have close1 : ∀ a a' i i' : ℕ, a ≤ a' + 1 → a' ≤ a + 1 → i ≤ i' + 1 → i' ≤ i + 1 →
      hd (xs S.G T (m + 3) a i) (xs S.G T (m + 3) a' i') < η := fun a a' i i' h1 h2 h3 h4 =>
    xs_close hU0 (lt_of_le_of_lt (dist_tI hT h1 h2) hTδ0) (lt_of_le_of_lt (dist_tI (by omega) h3 h4) hMδ0)
  have close2 : ∀ a a' i : ℕ, a ≤ a' + 1 → a' ≤ a + 1 →
      hd (xs S.G T (m + 3) a i) (xs S.G T (m + 3) a' i) < η' := fun a a' i h1 h2 =>
    xs_close hU1 (lt_of_le_of_lt (dist_tI hT h1 h2) hTδ1) (by rw [dist_self]; exact hδ1)
  -- the chains, `k` large, the segment lengths
  let L : Fin (T + 1) × Fin (T + 1) × Fin (m + 3) → List ((Fin n → ℝ) × Tri n) := fun r =>
    chQ hn N hη' (xs S.G T (m + 3) r.1 r.2.2) (xs S.G T (m + 3) r.2.1 (r.2.2 + 1)) ++
      [(xs S.G T (m + 3) r.2.1 (r.2.2 + 1), FfQ hn N (xs S.G T (m + 3) r.2.1 (r.2.2 + 1)))]
  obtain ⟨K0, hK0⟩ := exists_large L
  obtain ⟨E, hE⟩ := exists_len_bound L
  set X := 4 * (n : ℝ) * (((m + 3 : ℕ) : ℝ) * E) with hX
  have hX0 : 0 ≤ X := by positivity
  set k := K0 + ⌈8 / (3 * ρr)⌉₊ + ⌈(X + 4 * len) / ε⌉₊ + 3 with hk
  set ρ := ⌈ρr * k⌉₊ with hρdef
  have hK : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ (K0 : ℝ) := Nat.cast_nonneg _
  have c1 : (0 : ℝ) ≤ ((⌈8 / (3 * ρr)⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  have c2 : (0 : ℝ) ≤ ((⌈(X + 4 * len) / ε⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hkR : (k : ℝ) = K0 + ((⌈8 / (3 * ρr)⌉₊ : ℕ) : ℝ) + ((⌈(X + 4 * len) / ε⌉₊ : ℕ) : ℝ) + 3 := by
    rw [hk]; push_cast; ring
  have hk3 : (3 : ℝ) ≤ k := by linarith
  have hkρ : ρr * k ≤ ρ := Nat.le_ceil _
  have hρle : (ρ : ℝ) ≤ ρr * k + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hρk12 : ρr * k ≤ 1 / 12 * k := mul_le_mul_of_nonneg_right hρr12 hK
  have hρk : ρ ≤ k := by
    have : (ρ : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hρ1 : 1 ≤ ρ := Nat.one_le_iff_ne_zero.2 (by
    rw [hρdef]; exact (Nat.ceil_pos.2 (by positivity)).ne')
  have h2ρ : 2 * ρ < k := by
    have : (2 * ρ : ℝ) < k := by linarith
    exact_mod_cast this
  have hkv : 1 ≤ (k : ℝ) * (3 * ρr / 8) := by
    have h1 := Nat.le_ceil (8 / (3 * ρr))
    have h2 : (⌈8 / (3 * ρr)⌉₊ : ℝ) ≤ k := by linarith
    have h3 : 8 / (3 * ρr) ≤ k := le_trans h1 h2
    rw [div_le_iff₀ (by positivity)] at h3
    linarith
  have hkε : X + 4 * len < k * ε := by
    have h1 := Nat.le_ceil ((X + 4 * len) / ε)
    have h2 : (⌈(X + 4 * len) / ε⌉₊ : ℝ) + 3 ≤ k := by linarith
    have h3 : (X + 4 * len) / ε < k := by linarith
    rwa [div_lt_iff₀ hεp] at h3
  set Lb : ℤ := 2 * ((k - 2 * ρ : ℕ) : ℤ) * len with hLb
  have hbound : 2 * (k : ℝ) * (Lmax + 5 * ((m + 3 : ℕ) : ℝ) * η') + 4 * n * (((m + 3 : ℕ) : ℝ) * E) < (Lb : ℝ) := by
    have h2k : 2 * ρ ≤ k := by omega
    have hLbR : (Lb : ℝ) = 2 * ((k : ℝ) - 2 * ρ) * len := by
      rw [hLb]; push_cast [Nat.cast_sub h2k]; ring
    rw [hLbR]
    have p1 : (ρ : ℝ) * len ≤ (ρr * k + 1) * len := mul_le_mul_of_nonneg_right hρle hlenp.le
    have p2 : (k : ℝ) * (ρr * len) ≤ k * (ε / 8) := mul_le_mul_of_nonneg_left hρrm hK
    have p3 : (k : ℝ) * (((m + 3 : ℕ) : ℝ) * η') ≤ k * (ε / 40) := mul_le_mul_of_nonneg_left hη'ε hK
    have p4 : (k : ℝ) * ε = k * len - k * Lmax := by rw [hε]; ring
    have p5 : (0 : ℝ) ≤ k * ε := mul_nonneg hK hεp.le
    linarith [p1, p2, p3, p4, p5, hkε]
  let C : Cfg N :=
    { S := S, hn := hn, T := T, m := m, k := k, ρ := ρ, E := E, ρr := ρr, η := η, η' := η', Lmax := Lmax,
      Lb := Lb, hT := hT, hη' := hη', hη'η := hη'η, hρr := hρr, hρr12 := hρr12, hη := rfl,
      close1 := close1, close2 := close2, hlen := hLlen,
      large := fun r1 r2 i h1 h2 h3 => hK0 k (by omega) ⟨⟨r1, by omega⟩, ⟨r2, by omega⟩, ⟨i, h3⟩⟩,
      lenb := fun r1 r2 i h1 h2 h3 => hE ⟨⟨r1, by omega⟩, ⟨r2, by omega⟩, ⟨i, h3⟩⟩,
      hρk := hρk, hkρ := hkρ, hkv := hkv, hbound := by push_cast at hbound ⊢; exact hbound }
  -- the count at the end: minus the grid count, by Q2 minus `W`'s count
  have hQ2' := hypQ2Positive_at242 hQ2 hc W hT0 hsw S.G hG μ ν (by omega) (by dsimp [ν]; exact Nat.mul_pos (by omega) (by omega)) (Dvd.intro Lc rfl) (m + 3) hMdef
  have hper : ∀ a, C.lab a (m + 3) = C.lab a 0 := fun a => by
    unfold Cfg.lab Cfg.X; rw [xs_seam (by omega)]
  have hcell : ∀ (a : Fin T) (i : Fin (m + 3)) (t s : I),
      (a : ℝ) ≤ (T : ℕ) * (t : ℝ) → (T : ℕ) * (t : ℝ) ≤ a + 1 →
      (i : ℝ) ≤ (m + 3 : ℕ) * (s : ℝ) → (m + 3 : ℕ) * (s : ℝ) ≤ i + 1 →
      ∀ v ∈ [C.lab a.castSucc i.castSucc, C.lab a.castSucc i.succ, C.lab a.succ i.succ, C.lab a.succ i.castSucc],
        0 < (S.G (polar (t, s)) : Fin n → ℝ) v := by
    intro a i t s h1 h2 h3 h4 v hv
    have corner : ∀ a' i' : ℕ, a' ≤ T → i' ≤ m + 3 → (a' : ℝ) ≤ T * t + 1 → (T : ℝ) * t ≤ a' + 1 →
        (i' : ℝ) ≤ (m + 3 : ℕ) * s + 1 → ((m + 3 : ℕ) : ℝ) * s ≤ i' + 1 →
        0 < (S.G (polar (t, s)) : Fin n → ℝ) (C.lab a' i') := by
      intro a' i' ha hi e1 e2 e3 e4
      have d1 := dist_tI_cell hT ha t e1 e2
      have d2 := dist_tI_cell (show 0 < m + 3 by omega) hi s e3 e4
      have hh := hU0 (tI T a', tI (m + 3) i') (t, s) (by
        rw [Prod.dist_eq]; exact max_lt (lt_of_le_of_lt d1 hTδ0) (lt_of_le_of_lt d2 hMδ0))
      have hηs : η < 1 / 6 := by rw [hηdef]; linarith
      exact top_pos_near hn (xs_mem (G := S.G) (T := T) (M := m + 3) a' i') (by
        change hd (xs S.G T (m + 3) a' i') _ < 1 / 6; unfold xs; linarith)
    have ha := a.isLt
    have hi := i.isLt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    simp only [Fin.val_castSucc, Fin.val_succ] at hv
    push_cast at h1 h2 h3 h4
    rcases hv with rfl | rfl | rfl | rfl
    · exact corner _ _ (by omega) (by omega) (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
    · exact corner _ _ (by omega) (by omega) (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
    · exact corner _ _ (by omega) (by omega) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith)
    · exact corner _ _ (by omega) (by omega) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith)
  have hrow0 : ∀ i : Fin (m + 3 + 1), C.lab (0 : Fin (T + 1)) i = C.lab (0 : Fin (T + 1)) (0 : Fin (m + 3 + 1)) := by
    intro i; unfold Cfg.lab Cfg.X; simp only [Fin.val_zero]; rw [xs_north]
  have hrowT : ∀ i : Fin (m + 3 + 1), C.lab (Fin.last T) i = C.lab (Fin.last T) (0 : Fin (m + 3 + 1)) := by
    intro i; unfold Cfg.lab Cfg.X; simp only [Fin.val_last, Fin.val_zero]; rw [xs_south hT]
  have hgrid : ∀ f ∈ N.faces, Qs C.K C.m C.P (C.T * (C.m + 3)) f = -W.signedCount f := by
    intro f hf
    rw [C.count, total_count (by omega) C.lab hper C.T hf]
    congr 1
    exact hQ2' (fun t i => C.lab t i) (fun a => hper a) hrow0 hrowT hcell _ f hf
  have hdeg := hsw.2
  have hend : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ f ∈ N.faces, Qs C.K C.m C.P (C.T * (C.m + 3)) f = s := by
    rcases hdeg with h | h
    · exact ⟨-1, Or.inr rfl, fun f hf => by rw [hgrid f hf, h f hf]⟩
    · exact ⟨1, Or.inl rfl, fun f hf => by rw [hgrid f hf, h f hf]; rfl⟩
  obtain ⟨s, hs, hend⟩ := hend
  obtain ⟨Mv, hMv⟩ := C.movie s hs hend
  exact ⟨k, ρ, hρ1, h2ρ, Mv, hMv⟩

end Chambers.Q241
