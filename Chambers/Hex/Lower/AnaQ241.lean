import Chambers.Hex.Lower.GridQ241

/-!
# The sample grid, chains and kits (round 241, Opus seat)

* `tI T a = min a T / T`; the sample point `xs G T M a i = G (polar (tI T a, tI M i))`; closeness of neighbours, the
  seam `xs a M = xs a 0`, the poles.
* `sum_Dch_le`: along one curve of the sweepout, the sum of `D` between consecutive samples is at most its hex length.
* `chQ`: a chain for each pair (trivial for equal points, within `η'` of `D` otherwise); `FfQ`: a face of each point.
* `exists_large`: one `k` large at every point of finitely many chains.
-/

local notation "I" => unitInterval

open scoped ENNReal

namespace Chambers.Q241

open Chambers.Lat Chambers.Ch240 Chambers.Net

variable {n : ℕ} {N : Net n}

/-! ## Sample parameters -/

/-- The parameter `min a T / T` of `I`. -/
noncomputable def tI (T a : ℕ) : I :=
  ⟨(min a T : ℕ) / (T : ℝ), div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), by
    rcases Nat.eq_zero_or_pos T with h | h
    · simp [h]
    · exact div_le_one_of_le₀ (by exact_mod_cast min_le_right a T) (Nat.cast_nonneg _)⟩

theorem tI_coe (T a : ℕ) : (tI T a : ℝ) = (min a T : ℕ) / (T : ℝ) := rfl

theorem tI_zero (T : ℕ) : tI T 0 = 0 := Subtype.ext (by simp [tI_coe])

theorem tI_self {T : ℕ} (hT : 0 < T) : tI T T = 1 := Subtype.ext (by
  rw [tI_coe, min_self]; simp [div_self (show (T : ℝ) ≠ 0 by exact_mod_cast hT.ne')])

theorem tI_mono (T : ℕ) {a b : ℕ} (h : a ≤ b) : tI T a ≤ tI T b := by
  show (tI T a : ℝ) ≤ tI T b
  rw [tI_coe, tI_coe]
  exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_min_right T h) (Nat.cast_nonneg _)

theorem dist_tI {T a a' : ℕ} (hT : 0 < T) (h1 : a ≤ a' + 1) (h2 : a' ≤ a + 1) : dist (tI T a) (tI T a') ≤ 1 / T := by
  rw [Subtype.dist_eq, Real.dist_eq, tI_coe, tI_coe, ← sub_div, abs_div,
    abs_of_pos (show (0 : ℝ) < (T : ℝ) by exact_mod_cast hT)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have e1 : min a T ≤ min a' T + 1 := by omega
  have e2 : min a' T ≤ min a T + 1 := by omega
  rw [abs_le]
  constructor
  · have : ((min a' T : ℕ) : ℝ) ≤ (min a T : ℕ) + 1 := by exact_mod_cast e2
    linarith
  · have : ((min a T : ℕ) : ℝ) ≤ (min a' T : ℕ) + 1 := by exact_mod_cast e1
    linarith

/-- A parameter `t` with `a ≤ T t ≤ a + 1` is within `1/T` of the corners `a` and `a + 1`. -/
theorem dist_tI_cell {T a' : ℕ} (hT : 0 < T) (ha' : a' ≤ T) (t : I)
    (h1 : (a' : ℝ) ≤ T * t + 1) (h2 : (T : ℝ) * t ≤ a' + 1) : dist (tI T a') t ≤ 1 / T := by
  rw [Subtype.dist_eq, Real.dist_eq, tI_coe, min_eq_left ha']
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  rw [show (a' : ℝ) / T - t = (a' - T * t) / T by field_simp, abs_div, abs_of_pos hT']
  apply div_le_div_of_nonneg_right _ hT'.le
  rw [abs_le]; constructor <;> linarith

/-! ## Sample points -/

variable (G : C(S2, N.Pt)) (T M : ℕ)

/-- The sample point at row `a`, slot `i`. -/
noncomputable def xs (a i : ℕ) : Fin n → ℝ := (G (polar (tI T a, tI M i)) : Fin n → ℝ)

variable {G T M}

theorem xs_mem (a i : ℕ) : xs G T M a i ∈ N.Surface := (G (polar (tI T a, tI M i))).2

theorem xs_seam (hM : 0 < M) (a : ℕ) : xs G T M a M = xs G T M a 0 := by
  unfold xs
  rw [tI_self hM, tI_zero]
  congr 2
  exact polar_eq_polar_iff.2 ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩

theorem xs_north (i : ℕ) : xs G T M 0 i = xs G T M 0 0 := by
  unfold xs
  rw [tI_zero]
  congr 2
  exact polar_eq_polar_iff.2 ⟨rfl, Or.inl rfl⟩

theorem xs_south (hT : 0 < T) (i : ℕ) : xs G T M T i = xs G T M T 0 := by
  unfold xs
  rw [tI_self hT]
  congr 2
  exact polar_eq_polar_iff.2 ⟨rfl, Or.inr (Or.inl rfl)⟩

theorem xs_close {δ η : ℝ} (hδ : ∀ p q : I × I, dist p q < δ → hd (G (polar p) : Fin n → ℝ) (G (polar q)) < η)
    {a a' i i' : ℕ} (ht : dist (tI T a) (tI T a') < δ) (hs : dist (tI M i) (tI M i') < δ) :
    hd (xs G T M a i) (xs G T M a' i') < η :=
  hδ _ _ (by rw [Prod.dist_eq]; exact max_lt ht hs)

/-! ## Lengths along one curve -/

theorem var_tot (S : HexSweepout N) (t : I) :
    var (S.curve t) 0 1 = 2 * hexLen (S.curve t) := by
  unfold var hexLen
  rw [Icc_zero_one_eq_univ, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

theorem sum_var (γ : I → N.Pt) (M : ℕ) : ∀ m ≤ M,
    ∑ i ∈ Finset.range m, var γ (tI M i) (tI M (i + 1)) = var γ (tI M 0) (tI M m)
  | 0, _ => by simp [var]
  | m + 1, hm => by
    rw [Finset.sum_range_succ, sum_var γ M m (by omega), var_add γ (tI_mono M (Nat.zero_le _)) (tI_mono M (by omega))]

theorem sum_Dch_le (S : HexSweepout N) (t : I) (hM : 0 < M) :
    ∑ i ∈ Finset.range M, Dch N (S.G (polar (t, tI M i))) (S.G (polar (t, tI M (i + 1)))) ≤
      (hexLen (S.curve t)).toReal := by
  set γ := S.curve t
  have hγ : Continuous γ := S.G.continuous.comp (continuous_polar.comp (Continuous.prodMk_right t))
  have htot : var γ 0 1 ≠ ⊤ := by
    rw [var_tot]; exact ENNReal.mul_ne_top (by norm_num) (S.lengthFinite t)
  have hs := sum_var γ M M le_rfl
  rw [tI_zero, tI_self hM] at hs
  have hfin : ∀ i ∈ Finset.range M, var γ (tI M i) (tI M (i + 1)) ≠ ⊤ := by
    intro i hi
    refine ne_top_of_le_ne_top htot ?_
    rw [← hs]
    exact Finset.single_le_sum (f := fun i => var γ (tI M i) (tI M (i + 1))) (fun _ _ => zero_le _) hi
  calc ∑ i ∈ Finset.range M, Dch N (S.G (polar (t, tI M i))) (S.G (polar (t, tI M (i + 1))))
      ≤ ∑ i ∈ Finset.range M, (var γ (tI M i) (tI M (i + 1))).toReal / 2 :=
        Finset.sum_le_sum fun i hi => Dch_le_var γ hγ (tI_mono M (by omega)) (hfin i hi)
    _ = (var γ 0 1).toReal / 2 := by
        rw [← Finset.sum_div, ← ENNReal.toReal_sum hfin, hs]
    _ = (hexLen γ).toReal := by
        rw [var_tot, ENNReal.toReal_mul]; simp; rfl

/-! ## Faces and chains -/

open Classical in
/-- A face holding `p` (when there is one). -/
noncomputable def FfQ (hn : 0 < n) (N : Net n) (p : Fin n → ℝ) : Tri n :=
  if h : ∃ f ∈ N.faces, InFace f p then h.choose else (⟨0, hn⟩, ⟨0, hn⟩, ⟨0, hn⟩)

theorem FfQ_spec (hn : 0 < n) {p : Fin n → ℝ} (hp : p ∈ N.Surface) : FfQ hn N p ∈ N.faces ∧ InFace (FfQ hn N p) p := by
  have h : ∃ f ∈ N.faces, InFace f p := hp.2.2
  rw [FfQ, dif_pos h]
  exact h.choose_spec

open Classical in
/-- A one-entry list if `p = q`; otherwise a chain from `p` to `q` within `η'` of `Dch` if there is a chain, and `[]` if
not. -/
noncomputable def chQ (hn : 0 < n) (N : Net n) {η' : ℝ} (hη' : 0 < η') (p q : Fin n → ℝ) :
    List ((Fin n → ℝ) × Tri n) :=
  if p = q then [(p, FfQ hn N p)] else
    if h : (chLens N p q).Nonempty then (exists_chain_lt h hη').choose else []

theorem chQ_self (hn : 0 < n) {η' : ℝ} (hη' : 0 < η') (p : Fin n → ℝ) :
    chQ hn N hη' p p = [(p, FfQ hn N p)] := by simp [chQ]

theorem Dch_nonneg (x y : Fin n → ℝ) : 0 ≤ Dch N x y := by
  apply Real.sInf_nonneg
  rintro l ⟨L, h, -, -, rfl⟩
  exact rlen_nonneg _ _ _

theorem chQ_spec (hn : 0 < n) {η' : ℝ} (hη' : 0 < η') {p q : Fin n → ℝ} (hp : p ∈ N.Surface) (hq : q ∈ N.Surface)
    (h1 : hd p q < 1) :
    RCh N p (chQ hn N hη' p q) q ∧ (∀ e ∈ chQ hn N hη' p q, e.1 ∈ N.Surface) ∧
      rlen p (chQ hn N hη' p q) q ≤ Dch N p q + η' ∧
      ∀ e ∈ chQ hn N hη' p q, hd p e.1 ≤ 2 * hd p q + η' := by
  by_cases hpq : p = q
  · subst hpq
    rw [chQ_self]
    obtain ⟨hf, hi⟩ := FfQ_spec hn hp
    have hs := RCh.single (N := N) hf hi hi
    refine ⟨hs.1, by simp [hp], ?_, by simp [hd_self, hη'.le]⟩
    rw [hs.2, hd_self]
    linarith [Dch_nonneg (N := N) p p]
  · have hne := chLens_nonempty_of_short hp hq h1
    have hspec := (exists_chain_lt hne hη').choose_spec
    have e : chQ hn N hη' p q = (exists_chain_lt hne hη').choose := by rw [chQ, if_neg hpq, dif_pos hne]
    rw [e]
    obtain ⟨hr, -, hs, hl⟩ := hspec
    refine ⟨hr, hs, hl.le, fun e he => ?_⟩
    have := (chain_near hr).1 e he
    have h2 := Dch_le_two_hd (N := N) hp hq h1
    linarith

/-! ## Large `k` -/

theorem exists_large_one (x : Fin n → ℝ) : ∃ K0 : ℕ, ∀ k : ℕ, K0 ≤ k → ∀ v, 0 < x v → 1 ≤ (k : ℝ) * x v := by
  refine ⟨∑ v, ⌈1 / x v⌉₊, fun k hk v hv => ?_⟩
  have h1 : ⌈1 / x v⌉₊ ≤ k := le_trans (Finset.single_le_sum (f := fun v => ⌈1 / x v⌉₊)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)) hk
  have h2 : 1 / x v ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast h1)
  rw [div_le_iff₀ hv] at h2
  linarith

theorem exists_large_list (L : List ((Fin n → ℝ) × Tri n)) : ∃ K0 : ℕ, ∀ k, K0 ≤ k → KLarge k L := by
  induction L with
  | nil => exact ⟨0, fun k _ e he => by simp at he⟩
  | cons e L ih =>
    obtain ⟨K1, h1⟩ := ih
    obtain ⟨K2, h2⟩ := exists_large_one e.1
    refine ⟨K1 + K2, fun k hk e' he' => ?_⟩
    rcases List.mem_cons.1 he' with rfl | he'
    · exact h2 k (by omega)
    · exact h1 k (by omega) e' he'

theorem exists_large {ι : Type*} [Fintype ι] (L : ι → List ((Fin n → ℝ) × Tri n)) :
    ∃ K0 : ℕ, ∀ k, K0 ≤ k → ∀ i, KLarge k (L i) := by
  choose K hK using fun i => exists_large_list (L i)
  refine ⟨∑ i, K i, fun k hk i => hK i k (le_trans ?_ hk)⟩
  exact Finset.single_le_sum (f := K) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem exists_len_bound {ι : Type*} [Fintype ι] (L : ι → List ((Fin n → ℝ) × Tri n)) :
    ∃ E : ℕ, ∀ i, (L i).length ≤ E :=
  ⟨∑ i, (L i).length, fun i => Finset.single_le_sum (f := fun i => (L i).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)⟩

end Chambers.Q241
