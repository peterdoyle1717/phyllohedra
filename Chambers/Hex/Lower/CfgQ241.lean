import Chambers.Hex.Lower.AnaQ241

/-!
# The constants of Theorem Q' and the states of the sampled movie (round 241, Opus seat)

A `Cfg` is a sweepout with all the constants of the construction and the facts about them that the movie uses.
PROVED: every segment of every state is good (`seg_pt`); every state is a polygon with positive labels and `lenP` below
the bound (`shape`).
-/

local notation "I" => unitInterval

open scoped ENNReal

namespace Chambers.Q241

open Chambers.Lat Chambers.Ch240 Chambers.Net

variable {n : ℕ} {N : Net n}

/-- The constants of the construction and what is known about them. -/
structure Cfg (N : Net n) where
  S : HexSweepout N
  hn : 0 < n
  T : ℕ
  m : ℕ
  k : ℕ
  ρ : ℕ
  E : ℕ
  ρr : ℝ
  η : ℝ
  η' : ℝ
  Lmax : ℝ
  Lb : ℤ
  hT : 0 < T
  hη' : 0 < η'
  hη'η : η' ≤ η
  hρr : 0 < ρr
  hρr12 : ρr ≤ 1 / 12
  hη : η = ρr / 64
  close1 : ∀ a a' i i' : ℕ, a ≤ a' + 1 → a' ≤ a + 1 → i ≤ i' + 1 → i' ≤ i + 1 →
    hd (xs S.G T (m + 3) a i) (xs S.G T (m + 3) a' i') < η
  close2 : ∀ a a' i : ℕ, a ≤ a' + 1 → a' ≤ a + 1 → hd (xs S.G T (m + 3) a i) (xs S.G T (m + 3) a' i) < η'
  hlen : ∀ t, (hexLen (S.curve t)).toReal ≤ Lmax
  large : ∀ r1 r2 i : ℕ, r1 ≤ T → r2 ≤ T → i < m + 3 →
    KLarge k (chQ hn N hη' (xs S.G T (m + 3) r1 i) (xs S.G T (m + 3) r2 (i + 1)) ++
      [(xs S.G T (m + 3) r2 (i + 1), FfQ hn N (xs S.G T (m + 3) r2 (i + 1)))])
  lenb : ∀ r1 r2 i : ℕ, r1 ≤ T → r2 ≤ T → i < m + 3 →
    (chQ hn N hη' (xs S.G T (m + 3) r1 i) (xs S.G T (m + 3) r2 (i + 1)) ++
      [(xs S.G T (m + 3) r2 (i + 1), FfQ hn N (xs S.G T (m + 3) r2 (i + 1)))]).length ≤ E
  hρk : ρ ≤ k
  hkρ : ρr * k ≤ ρ
  hkv : 1 ≤ (k : ℝ) * (3 * ρr / 8)
  hbound : 2 * (k : ℝ) * (Lmax + 5 * (m + 3) * η') + 4 * n * ((m + 3) * E) < (Lb : ℝ)

namespace Cfg

variable (C : Cfg N)

/-- The kit of a configuration. -/
noncomputable def K : Kit n := ⟨C.hn, C.k, chQ C.hn N C.hη', FfQ C.hn N⟩

/-- The sample points. -/
noncomputable def X : ℕ → ℕ → Fin n → ℝ := xs C.S.G C.T (C.m + 3)

/-- The point sequences. -/
noncomputable def P : ℕ → ℕ → Fin n → ℝ := Pt (C.m + 3) C.X

theorem hM : 0 < C.m + 3 := by omega

theorem η_pos : 0 < C.η := lt_of_lt_of_le C.hη' C.hη'η

theorem η_small : C.η ≤ 1 / 768 := by rw [C.hη]; linarith [C.hρr12]

theorem X_clamp (a i : ℕ) : C.X a i = C.X (min a C.T) i := by
  have : tI C.T a = tI C.T (min a C.T) :=
    Subtype.ext (by rw [tI_coe, tI_coe, min_eq_left (min_le_right a C.T)])
  unfold X xs
  rw [this]

theorem X_mem (a i : ℕ) : C.X a i ∈ N.Surface := xs_mem a i

theorem X_seam (a : ℕ) : C.X a (C.m + 3) = C.X a 0 := xs_seam C.hM a

theorem X_succ_mod (r i : ℕ) : C.X r ((i + 1) % (C.m + 3)) = C.X r (i % (C.m + 3) + 1) := by
  obtain ⟨h1, h2⟩ := succ_divmod (M := C.m + 3) C.hM i
  have hi := Nat.mod_lt i C.hM
  by_cases hc : i % (C.m + 3) + 1 < C.m + 3
  · rw [(h1 hc).2]
  · rw [(h2 (by omega)).2, show i % (C.m + 3) + 1 = C.m + 3 by omega, C.X_seam]

theorem close1' {a a' i i' : ℕ} (h1 : a ≤ a' + 1) (h2 : a' ≤ a + 1) (h3 : i ≤ i' + 1) (h4 : i' ≤ i + 1) :
    hd (C.X a i) (C.X a' i') < C.η := C.close1 a a' i i' h1 h2 h3 h4

/-- The real segments stay near their start. -/
theorem rseg_loc {u w : Fin n → ℝ} (hu : u ∈ N.Surface) (hw : w ∈ N.Surface) (huw : hd u w < C.η) :
    ∀ e ∈ C.K.rseg u w, hd u e.1 ≤ 3 * C.η := by
  have h1 : hd u w < 1 := by linarith [C.η_small]
  obtain ⟨-, -, -, hl⟩ := chQ_spec C.hn C.hη' hu hw h1
  intro e he
  simp only [Kit.rseg, List.mem_append, List.mem_singleton] at he
  rcases he with he | rfl
  · have := hl e he
    linarith [C.hη'η]
  · simp only; linarith [C.η_pos]

/-- **Every segment between neighbouring samples is good.** -/
theorem seg_adj {r1 r2 i : ℕ} (h1 : r1 ≤ r2 + 1) (h2 : r2 ≤ r1 + 1) (hi : i < C.m + 3) :
    C.K.SegOK N (C.X r1 i) (C.X r2 (i + 1)) := by
  rw [C.X_clamp r1, C.X_clamp r2]
  have hc := C.close1' (a := min r1 C.T) (a' := min r2 C.T) (i := i) (i' := i + 1) (by omega) (by omega)
    (by omega) (by omega)
  have hp := C.X_mem (min r1 C.T) i
  have hq := C.X_mem (min r2 C.T) (i + 1)
  have hs := chQ_spec C.hn C.hη' hp hq (by linarith [C.η_small])
  obtain ⟨hf, hin⟩ := FfQ_spec C.hn hq
  refine ⟨hs.1, ?_, hf, hin, C.large _ _ _ (min_le_right _ _) (min_le_right _ _) hi, ?_, hp⟩
  · intro e he
    simp only [Kit.rseg, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hs.2.1 e he
    · exact hq
  · intro e he
    have := C.rseg_loc hp hq hc e he
    linarith [C.η_small]

/-- **Every segment of every state is good.** -/
theorem seg_pt (σ i : ℕ) : C.K.SegOK N (C.P σ i) (C.P σ (i + 1)) := by
  obtain ⟨r1, hr1, e1⟩ := Pt_row C.X C.hM σ i
  obtain ⟨r2, hr2, e2⟩ := Pt_row C.X C.hM σ (i + 1)
  unfold P
  rw [e1, e2, C.X_succ_mod]
  exact C.seg_adj (by omega) (by omega) (Nat.mod_lt _ C.hM)

/-- The `D`-length of a state. -/
theorem rlen_sum (σ : ℕ) :
    ∑ i ∈ Finset.range (C.m + 3), rlen (C.P σ i) (C.K.ch (C.P σ i) (C.P σ (i + 1))) (C.P σ (i + 1)) ≤
      C.Lmax + 5 * (C.m + 3) * C.η' := by
  set a := σ / (C.m + 3)
  have key : ∀ i ∈ Finset.range (C.m + 3),
      rlen (C.P σ i) (C.K.ch (C.P σ i) (C.P σ (i + 1))) (C.P σ (i + 1)) ≤
        Dch N (C.X a i) (C.X a (i + 1)) + 5 * C.η' := by
    intro i hi
    simp only [Finset.mem_range] at hi
    obtain ⟨r1, hr1, e1⟩ := Pt_row C.X C.hM σ i
    obtain ⟨r2, hr2, e2⟩ := Pt_row C.X C.hM σ (i + 1)
    have em : C.P σ i = C.X r1 i := by unfold P; rw [e1, Nat.mod_eq_of_lt hi]
    have em2 : C.P σ (i + 1) = C.X r2 (i + 1) := by
      unfold P; rw [e2, C.X_succ_mod, Nat.mod_eq_of_lt hi]
    rw [em, em2]
    have hcl := C.close1' (a := r1) (a' := r2) (i := i) (i' := i + 1) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨-, -, hl, -⟩ := chQ_spec C.hn C.hη' (C.X_mem r1 i) (C.X_mem r2 (i + 1)) (by linarith [C.η_small])
    have d1 : hd (C.X r1 i) (C.X a i) < C.η' := C.close2 r1 a i (by omega) (by omega)
    have d2 : hd (C.X a (i + 1)) (C.X r2 (i + 1)) < C.η' := C.close2 a r2 (i + 1) (by omega) (by omega)
    have ha := C.close1' (a := a) (a' := a) (i := i) (i' := i + 1) (by omega) (by omega) (by omega) (by omega)
    have hsh := Dch_shift (N := N) (C.X_mem a i) (C.X_mem r1 i) (C.X_mem a (i + 1)) (C.X_mem r2 (i + 1))
      (by linarith [C.hη'η, C.η_small]) (by linarith [C.hη'η, C.η_small])
      (chLens_nonempty_of_short (C.X_mem a i) (C.X_mem a (i + 1)) (by linarith [C.η_small]))
    change rlen (C.X r1 i) (chQ C.hn N C.hη' (C.X r1 i) (C.X r2 (i + 1))) (C.X r2 (i + 1)) ≤ _
    linarith
  have hD := sum_Dch_le (M := C.m + 3) C.S (tI C.T a) C.hM
  have hD' : ∑ i ∈ Finset.range (C.m + 3), Dch N (C.X a i) (C.X a (i + 1)) ≤ C.Lmax :=
    le_trans hD (C.hlen _)
  calc _ ≤ ∑ i ∈ Finset.range (C.m + 3), (Dch N (C.X a i) (C.X a (i + 1)) + 5 * C.η') := Finset.sum_le_sum key
    _ = ∑ i ∈ Finset.range (C.m + 3), Dch N (C.X a i) (C.X a (i + 1)) + 5 * (C.m + 3) * C.η' := by
      rw [Finset.sum_add_distrib]; simp; ring
    _ ≤ _ := by linarith

/-- **Every state is a polygon with positive labels, shorter than the bound.** -/
theorem shape (σ h : ℕ) :
    IsPoly N C.k (C.K.Ff (C.P σ h)) ((C.K.lst (C.m + 3) (C.P σ) h).map Prod.fst) ∧
      (∀ e ∈ C.K.lst (C.m + 3) (C.P σ) h, 0 < e.1.1 e.2) ∧
      lenP ((C.K.lst (C.m + 3) (C.P σ) h).map Prod.fst) < C.Lb := by
  have hp : C.P σ (h + (C.m + 3)) = C.P σ h := Pt_period _ _ _
  have H : ∀ i, h ≤ i → i < h + (C.m + 3) → C.K.SegOK N (C.P σ i) (C.P σ (i + 1)) := fun i _ _ => C.seg_pt σ i
  refine ⟨Kit.isPoly_state C.hM hp H, Kit.label_state H, ?_⟩
  have hl := Kit.lenP_state C.hM hp H
  have hper : ∀ i, (fun i => rlen (C.P σ i) (C.K.ch (C.P σ i) (C.P σ (i + 1))) (C.P σ (i + 1))) (i + (C.m + 3)) =
      (fun i => rlen (C.P σ i) (C.K.ch (C.P σ i) (C.P σ (i + 1))) (C.P σ (i + 1))) i := by
    intro i
    simp only
    have e1 : C.P σ (i + (C.m + 3)) = C.P σ i := Pt_period _ _ _
    have e2 : C.P σ (i + (C.m + 3) + 1) = C.P σ (i + 1) := by
      rw [show i + (C.m + 3) + 1 = (i + 1) + (C.m + 3) by omega]; exact Pt_period _ _ _
    rw [e1, e2]
  have hs := sum_period (M := C.m + 3)
    (fun i => rlen (C.P σ i) (C.K.ch (C.P σ i) (C.P σ (i + 1))) (C.P σ (i + 1))) hper h
  simp only at hs
  rw [hs] at hl
  have hlen : (C.K.rst (C.m + 3) (C.P σ) h).length ≤ (C.m + 3) * C.E := by
    unfold Kit.rst
    rw [length_blocks]
    calc _ ≤ ∑ i ∈ Finset.range (C.m + 3), C.E := Finset.sum_le_sum fun i _ => by
          obtain ⟨r1, hr1, e1⟩ := Pt_row C.X C.hM σ (h + i)
          obtain ⟨r2, hr2, e2⟩ := Pt_row C.X C.hM σ (h + i + 1)
          unfold P
          rw [e1, e2, C.X_succ_mod, C.X_clamp r1, C.X_clamp r2]
          exact C.lenb _ _ _ (min_le_right _ _) (min_le_right _ _) (Nat.mod_lt _ C.hM)
      _ = _ := by simp
  have hr := C.rlen_sum σ
  have hk0 : (0 : ℝ) ≤ C.k := Nat.cast_nonneg _
  have hlenR : ((C.K.rst (C.m + 3) (C.P σ) h).length : ℝ) ≤ (C.m + 3) * C.E := by exact_mod_cast hlen
  have : (lenP ((C.K.lst (C.m + 3) (C.P σ) h).map Prod.fst) : ℝ) < C.Lb := by
    have hkk : (C.K.k : ℝ) = C.k := rfl
    rw [hkk] at hl
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    calc _ ≤ _ := hl
      _ ≤ 2 * (C.k : ℝ) * (C.Lmax + 5 * (C.m + 3) * C.η') + 4 * n * ((C.m + 3) * C.E) := by
        gcongr
      _ < _ := C.hbound
  exact_mod_cast this

end Cfg

end Chambers.Q241
