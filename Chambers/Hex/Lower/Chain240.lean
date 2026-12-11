import Chambers.Hex.Sweepout

/-!
# Chains on the surface (394(b) part 5 (i)–(iii)); round 240, Opus seat

A chain from `x` to `y` is a list of entries `(p, f)`: the first point is `x`, each face `f` is a face of `N` holding
its point and the next one (the last holds `y`). `rlen` is its length in the norm `hd` (half the `l1` distance).

* (i) `curve_chain`: a path `γ` in the surface has, from `γ s` to `γ t`, a nonempty chain of its own points
  with `rlen ≤` half the sum of the variations of `γ` on `[s, t]`.
* (ii) `short_link`: `hd x y < 1` gives a point `z` with `x, z` and `z, y` cofacial, `supp z ⊆ supp x ∩ supp y`, and
  `hd x z + hd z y ≤ 2 hd x y`.
* (iii) `chain_near`: every point of a chain lies within its length of the first point.
-/

local notation "I" => unitInterval

open scoped ENNReal
open Filter Topology

namespace Chambers.Ch240

variable {n : ℕ}

/-- Half the `l1` distance. -/
noncomputable def hd (x y : Fin n → ℝ) : ℝ := (∑ v, |x v - y v|) / 2

theorem hd_nonneg (x y : Fin n → ℝ) : 0 ≤ hd x y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_le_two

theorem hd_comm (x y : Fin n → ℝ) : hd x y = hd y x := by
  unfold hd; congr 1; exact Finset.sum_congr rfl fun v _ => abs_sub_comm _ _

theorem hd_self (x : Fin n → ℝ) : hd x x = 0 := by simp [hd]

theorem hd_triangle (x y z : Fin n → ℝ) : hd x z ≤ hd x y + hd y z := by
  unfold hd
  rw [← add_div, ← Finset.sum_add_distrib]
  gcongr with v
  exact abs_sub_le _ _ _

/-- The first point of a chain, or its end. -/
def headPt (L : List ((Fin n → ℝ) × Tri n)) (y : Fin n → ℝ) : Fin n → ℝ :=
  match L with
  | [] => y
  | q :: _ => q.1

/-- A chain from `x` to `y`. -/
def RCh (N : Net n) : (Fin n → ℝ) → List ((Fin n → ℝ) × Tri n) → (Fin n → ℝ) → Prop
  | x, [], y => x = y
  | x, e :: L, y => e.1 = x ∧ e.2 ∈ N.faces ∧ InFace e.2 x ∧ InFace e.2 (headPt L y) ∧ RCh N (headPt L y) L y

/-- The length of a chain. -/
noncomputable def rlen : (Fin n → ℝ) → List ((Fin n → ℝ) × Tri n) → (Fin n → ℝ) → ℝ
  | _, [], _ => 0
  | x, _ :: L, y => hd x (headPt L y) + rlen (headPt L y) L y

variable {N : Net n}

theorem rlen_nonneg : ∀ (x : Fin n → ℝ) (L : List ((Fin n → ℝ) × Tri n)) (y : Fin n → ℝ), 0 ≤ rlen x L y
  | _, [], _ => le_refl _
  | x, _ :: L, y => add_nonneg (hd_nonneg _ _) (rlen_nonneg _ L y)

theorem headPt_append (L₁ L₂ : List ((Fin n → ℝ) × Tri n)) (y z : Fin n → ℝ) (h : RCh N (headPt L₁ y) L₁ y)
    (hz : headPt L₂ z = y) : headPt (L₁ ++ L₂) z = headPt L₁ y := by
  cases L₁ with
  | nil => simpa [headPt] using hz
  | cons e L => rfl

theorem RCh.head {x y : Fin n → ℝ} : ∀ {L : List ((Fin n → ℝ) × Tri n)}, RCh N x L y → headPt L y = x
  | [], h => h.symm
  | _ :: _, h => h.1

theorem RCh.append {x y z : Fin n → ℝ} : ∀ {L₁ L₂ : List ((Fin n → ℝ) × Tri n)},
    RCh N x L₁ y → RCh N y L₂ z → RCh N x (L₁ ++ L₂) z ∧ rlen x (L₁ ++ L₂) z = rlen x L₁ y + rlen y L₂ z
  | [], L₂, h₁, h₂ => by
    have : x = y := h₁
    subst this; simp [rlen]; exact h₂
  | e :: L, L₂, h₁, h₂ => by
    obtain ⟨he, hf, hx, hy, hL⟩ := h₁
    have ih := RCh.append hL h₂
    have hh : headPt (L ++ L₂) z = headPt L y := by
      cases L with
      | nil => simpa [headPt] using h₂.head
      | cons _ _ => rfl
    refine ⟨?_, ?_⟩
    · show RCh N x (e :: (L ++ L₂)) z
      exact ⟨he, hf, hx, by rw [hh]; exact hy, by rw [hh]; exact ih.1⟩
    · simp only [List.cons_append, rlen, hh, ih.2]; ring

/-- The one-entry chain. -/
theorem RCh.single {x y : Fin n → ℝ} {f : Tri n} (hf : f ∈ N.faces) (hx : InFace f x) (hy : InFace f y) :
    RCh N x [(x, f)] y ∧ rlen x [(x, f)] y = hd x y :=
  ⟨⟨rfl, hf, hx, hy, rfl⟩, by simp [rlen, headPt]⟩

/-- (iii) Every point of a chain, and its end, lies within its length of the first point. -/
theorem chain_near : ∀ {x y : Fin n → ℝ} {L : List ((Fin n → ℝ) × Tri n)}, RCh N x L y →
    (∀ e ∈ L, hd x e.1 ≤ rlen x L y) ∧ hd x y ≤ rlen x L y
  | x, y, [], h => by
    have : x = y := h
    subst this; simp [hd_self, rlen]
  | x, y, e :: L, h => by
    obtain ⟨he, -, -, -, hL⟩ := h
    have ih := chain_near hL
    simp only [rlen]
    refine ⟨fun e' he' => ?_, ?_⟩
    · rcases List.mem_cons.1 he' with rfl | he'
      · rw [he, hd_self]; exact add_nonneg (hd_nonneg _ _) (rlen_nonneg _ _ _)
      · exact (hd_triangle _ _ _).trans (add_le_add le_rfl (ih.1 e' he'))
    · exact (hd_triangle _ _ _).trans (add_le_add le_rfl ih.2)

/-- Two points of the surface, the support of the first inside that of the second, are cofacial. -/
theorem coface_of_supp {x y : Fin n → ℝ} (hy : y ∈ N.Surface) (h : ∀ v, x v ≠ 0 → y v ≠ 0) :
    ∃ f ∈ N.faces, InFace f x ∧ InFace f y := by
  obtain ⟨-, -, f, hf, hyf⟩ := hy
  exact ⟨f, hf, fun v hv => hyf v (h v hv), hyf⟩

/-- The set of points whose support contains that of `x` is open. -/
theorem isOpen_supp (x : Fin n → ℝ) : IsOpen {y : Fin n → ℝ | ∀ v, x v ≠ 0 → y v ≠ 0} := by
  have : {y : Fin n → ℝ | ∀ v, x v ≠ 0 → y v ≠ 0} = ⋂ v ∈ Finset.univ.filter (fun v => x v ≠ 0), {y | y v ≠ 0} := by
    ext y; simp
  rw [this]
  refine isOpen_biInter_finset fun v _ => ?_
  exact isOpen_ne_fun (continuous_apply v) continuous_const

/-- The sum of the variations on `[a, b]`. -/
noncomputable def var (γ : I → N.Pt) (a b : I) : ℝ≥0∞ :=
  ∑ v, eVariationOn (fun τ => (γ τ : Fin n → ℝ) v) (Set.Icc a b)

theorem var_add (γ : I → N.Pt) {a b c : I} (hab : a ≤ b) (hbc : b ≤ c) :
    var γ a b + var γ b c = var γ a c := by
  unfold var
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := eVariationOn.Icc_add_Icc (fun τ => (γ τ : Fin n → ℝ) v) (s := Set.univ) hab hbc (Set.mem_univ b)
  simpa using this

theorem hd_le_var (γ : I → N.Pt) {a b : I} (hab : a ≤ b) :
    ENNReal.ofReal (hd (γ a : Fin n → ℝ) (γ b)) ≤ var γ a b / 2 := by
  unfold hd var
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_sum_of_nonneg fun v _ => abs_nonneg _]
  gcongr with v
  have := eVariationOn.edist_le (fun τ => (γ τ : Fin n → ℝ) v) (s := Set.Icc a b)
    (Set.left_mem_Icc.2 hab) (Set.right_mem_Icc.2 hab)
  rw [edist_dist, Real.dist_eq] at this
  exact this

/-- The property of the time `τ` in the proof of (i). -/
def Reach (N : Net n) (γ : I → N.Pt) (s τ : I) : Prop :=
  ∃ L, RCh N (γ s : Fin n → ℝ) L (γ τ) ∧ L ≠ [] ∧ (∀ e ∈ L, ∃ τ₀, s ≤ τ₀ ∧ τ₀ ≤ τ ∧ e.1 = γ τ₀) ∧
    ENNReal.ofReal (rlen (γ s : Fin n → ℝ) L (γ τ)) ≤ var γ s τ / 2

theorem reach_self (γ : I → N.Pt) (s : I) : Reach N γ s s := by
  obtain ⟨f, hf, hfx⟩ := coface_of_supp (N := N) (x := (γ s : Fin n → ℝ)) (γ s).2 (fun v h => h)
  obtain ⟨h1, h2⟩ := RCh.single (N := N) hf hfx.1 hfx.1
  refine ⟨_, h1, List.cons_ne_nil _ _, fun e he => ⟨s, le_rfl, le_rfl, ?_⟩, ?_⟩
  · simp at he; rw [he]
  · rw [h2, hd_self]; simp

theorem reach_ext (γ : I → N.Pt) {s τ τ' : I} (h : Reach N γ s τ) (hs : s ≤ τ) (hτ : τ ≤ τ')
    (hc : ∃ f ∈ N.faces, InFace f (γ τ : Fin n → ℝ) ∧ InFace f (γ τ' : Fin n → ℝ)) : Reach N γ s τ' := by
  obtain ⟨L, hL, hne, hpts, hlen⟩ := h
  obtain ⟨f, hf, h1, h2⟩ := hc
  obtain ⟨hs1, hs2⟩ := RCh.single (N := N) hf h1 h2
  obtain ⟨hA, hAl⟩ := hL.append hs1
  refine ⟨_, hA, by simp, fun e he => ?_, ?_⟩
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨τ₀, h0, h1, h2⟩ := hpts e he
      exact ⟨τ₀, h0, h1.trans hτ, h2⟩
    · simp at he; exact ⟨τ, hs, hτ, by rw [he]⟩
  · rw [hAl, hs2, ENNReal.ofReal_add (rlen_nonneg _ _ _) (hd_nonneg _ _), ← var_add γ hs hτ, ENNReal.add_div]
    exact add_le_add hlen (hd_le_var γ hτ)

/-- **(i)**: a path `γ` in the surface has a chain of its own points from `γ s` to `γ t`, of length at most
half the sum of the variations of `γ` on `[s, t]`. -/
theorem curve_chain (γ : I → N.Pt) (hγ : Continuous γ) {s t : I} (hst : s ≤ t) : Reach N γ s t := by
  set A : Set I := {τ | s ≤ τ ∧ τ ≤ t ∧ Reach N γ s τ}
  have hsA : s ∈ A := ⟨le_rfl, hst, reach_self γ s⟩
  set b := sSup A
  have hsb : s ≤ b := le_sSup hsA
  have hbt : b ≤ t := sSup_le fun τ hτ => hτ.2.1
  have hV : {τ : I | ∀ v, (γ b : Fin n → ℝ) v ≠ 0 → (γ τ : Fin n → ℝ) v ≠ 0} ∈ 𝓝 b := by
    refine IsOpen.mem_nhds ?_ (fun v h => h)
    exact (isOpen_supp _).preimage (continuous_subtype_val.comp hγ)
  have cof : ∀ τ, (∀ v, (γ b : Fin n → ℝ) v ≠ 0 → (γ τ : Fin n → ℝ) v ≠ 0) →
      (∃ f ∈ N.faces, InFace f (γ b : Fin n → ℝ) ∧ InFace f (γ τ : Fin n → ℝ)) := fun τ hτ =>
    coface_of_supp (γ τ).2 hτ
  -- `b` is reached
  have hb : Reach N γ s b := by
    by_cases hbA : b ∈ A
    · exact hbA.2.2
    have hlt : s < b := lt_of_le_of_ne hsb (fun h => hbA (h ▸ hsA))
    obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds hV ⟨s, hlt⟩
    obtain ⟨τ, hτA, hτ⟩ := exists_lt_of_lt_csSup ⟨s, hsA⟩ hl
    have hτb : τ ≤ b := le_sSup hτA
    obtain ⟨f, hf, h1, h2⟩ := cof τ (hsub ⟨hτ, hτb⟩)
    exact reach_ext γ hτA.2.2 hτA.1 hτb ⟨f, hf, h2, h1⟩
  rcases eq_or_lt_of_le hbt with hbt' | hlt
  · rw [← hbt']; exact hb
  · exfalso
    obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds hV ⟨t, hlt⟩
    obtain ⟨τ, hτ1, hτ⟩ := exists_between (lt_min hu hlt)
    have hτ2 : τ ≤ t := (lt_of_lt_of_le hτ (min_le_right _ _)).le
    have hτV := hsub ⟨hτ1.le, lt_of_lt_of_le hτ (min_le_left _ _)⟩
    have hτA : τ ∈ A := ⟨hsb.trans hτ1.le, hτ2, reach_ext γ hb hsb hτ1.le (cof τ hτV)⟩
    exact absurd (le_sSup hτA) (not_le.2 hτ1)


/-! ## (ii) the normalized minimum -/

theorem sum_min_eq {x y : Fin n → ℝ} (hx : ∑ v, x v = 1) (hy : ∑ v, y v = 1) :
    ∑ v, min (x v) (y v) = 1 - hd x y := by
  have : ∀ v, min (x v) (y v) = (x v + y v - |x v - y v|) / 2 := fun v => by
    rcases le_total (x v) (y v) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  simp only [this, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, hx, hy, hd]
  ring

/-- The coordinatewise minimum divided by `1 - hd x y`: for points of the simplex with `hd x y < 1`, it is normalized,
supported on their common support. -/
noncomputable def nmin (x y : Fin n → ℝ) : Fin n → ℝ := fun v => min (x v) (y v) / (1 - hd x y)

theorem hd_nmin {x y : Fin n → ℝ} (hx0 : ∀ v, 0 ≤ x v) (hy0 : ∀ v, 0 ≤ y v) (hx : ∑ v, x v = 1)
    (hy : ∑ v, y v = 1) (hd1 : hd x y < 1) : hd x (nmin x y) ≤ hd x y := by
  set d := hd x y with hdd
  have hpos : 0 < 1 - d := by linarith
  have hd0 : 0 ≤ d := hd_nonneg x y
  have key : ∀ v, |x v - nmin x y v| ≤ (x v - min (x v) (y v)) + min (x v) (y v) * (d / (1 - d)) := by
    intro v
    have e : x v - nmin x y v = (x v - min (x v) (y v)) - min (x v) (y v) * (d / (1 - d)) := by
      simp only [nmin, ← hdd]; field_simp; ring
    rw [e]
    have h1 : 0 ≤ x v - min (x v) (y v) := by linarith [min_le_left (x v) (y v)]
    have h2 : 0 ≤ min (x v) (y v) * (d / (1 - d)) :=
      mul_nonneg (le_min (hx0 v) (hy0 v)) (div_nonneg hd0 hpos.le)
    rw [abs_le]; constructor <;> linarith
  have hs : ∑ v, ((x v - min (x v) (y v)) + min (x v) (y v) * (d / (1 - d))) = 2 * d := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_min_eq hx hy, hx, ← hdd]
    field_simp; ring
  unfold hd
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => key v
  rw [hs] at this
  linarith

theorem nmin_mem {N : Net n} {x y : Fin n → ℝ} (hx : x ∈ N.Surface) (hy : y ∈ N.Surface) (hd1 : hd x y < 1) :
    nmin x y ∈ N.Surface ∧ (∀ v, nmin x y v ≠ 0 → x v ≠ 0 ∧ y v ≠ 0) := by
  obtain ⟨hx0, hx1, f, hf, hxf⟩ := hx
  obtain ⟨hy0, hy1, -, -, -⟩ := hy
  have hpos : 0 < 1 - hd x y := by linarith
  have hsupp : ∀ v, nmin x y v ≠ 0 → x v ≠ 0 ∧ y v ≠ 0 := by
    intro v hv
    constructor <;> intro h <;> apply hv <;> simp only [nmin]
    · rw [min_eq_left (h ▸ hy0 v), h, zero_div]
    · rw [min_eq_right (h ▸ hx0 v), h, zero_div]
  refine ⟨⟨fun v => div_nonneg (le_min (hx0 v) (hy0 v)) hpos.le, ?_, f, hf, fun v hv => hxf v (hsupp v hv).1⟩, hsupp⟩
  simp only [nmin, ← Finset.sum_div, sum_min_eq hx1 hy1]
  exact div_self hpos.ne'

/-- **(ii)**: two points of the surface at distance below `1` are joined through `nmin x y` by a chain of two
entries, of length at most twice their distance. -/
theorem short_link {N : Net n} {x y : Fin n → ℝ} (hx : x ∈ N.Surface) (hy : y ∈ N.Surface) (hd1 : hd x y < 1) :
    ∃ L, RCh N x L y ∧ L ≠ [] ∧ (∀ e ∈ L, e.1 ∈ N.Surface ∧ (e.1 = x ∨ e.1 = nmin x y)) ∧
      rlen x L y ≤ 2 * hd x y := by
  obtain ⟨hz, hsupp⟩ := nmin_mem hx hy hd1
  obtain ⟨f, hf, h1, h2⟩ := coface_of_supp (N := N) (x := nmin x y) hx fun v h => (hsupp v h).1
  obtain ⟨g, hg, h3, h4⟩ := coface_of_supp (N := N) (x := nmin x y) hy fun v h => (hsupp v h).2
  obtain ⟨c1, l1⟩ := RCh.single (N := N) hf h2 h1
  obtain ⟨c2, l2⟩ := RCh.single (N := N) hg h3 h4
  obtain ⟨c, l⟩ := c1.append c2
  refine ⟨_, c, by simp, fun e he => ?_, ?_⟩
  · simp at he
    rcases he with rfl | rfl
    · exact ⟨hx, Or.inl rfl⟩
    · exact ⟨hz, Or.inr rfl⟩
  · rw [l, l1, l2]
    have a := hd_nmin hx.1 hy.1 hx.2.1 hy.2.1 hd1
    have b := hd_nmin hy.1 hx.1 hy.2.1 hx.2.1 (by rwa [hd_comm])
    have e1 : nmin y x = nmin x y := by
      funext v; simp only [nmin, hd_comm y x, min_comm]
    rw [e1, hd_comm y x] at b
    rw [hd_comm (nmin x y) y]
    linarith

end Chambers.Ch240
