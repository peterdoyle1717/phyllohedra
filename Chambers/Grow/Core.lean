import Chambers.Grow.Dev

/-!
# The core row (spec notes/g1-specs/2026-12-16-strip-r1.md, C)

The bands on the two sides of the starting walk are joined to one map, and between the lower and the upper path there
is a whole row of rungs, those whose upper end has height in `(m, m + c]`. `Core N c b Φ m A`: the row goes to `2 c`
different faces of `A`, and `A` is on the left of the walk through its upper ends. The interior deficit of `A` is 6, and
so is that of the other side, seen from the walk through the lower ends (`Core.deficit`); every vertex of degree less
than 6 is interior to one of the two (`Core.cone`). -/

namespace Chambers.Grow

open Classical PC Chambers.Disc

variable {n c b : ℕ} {N : Net n} {Φ : ℤ → ℤ → Fin n} {m : ℤ} {A : Finset (Tri n)}

theorem per_mul₂ (h : ∀ s y, Φ (s + c) (y + b) = Φ s y) (k s y : ℤ) : Φ (s + k * c) (y + k * b) = Φ s y := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [← ih, ← h (s + k * c)]; congr 1 <;> ring
  | pred k ih => rw [← ih, ← h (s + (-(k : ℤ) - 1) * c)]; congr 1 <;> ring

theorem rungFace_per (h : ∀ s y, Φ (s + c) (y + b) = Φ s y) (k : ℤ) (t : Bool) (s y : ℤ) :
    rungFace N Φ (t, s + k * c, y + k * b) = rungFace N Φ (t, s, y) := by
  have e := per_mul₂ h k
  cases t
  · change N.faceOf (Φ (s + k * c - 1) (y + k * b)) (Φ (s + k * c) (y + k * b)) = N.faceOf (Φ (s - 1) y) (Φ s y)
    rw [show s + k * (c : ℤ) - 1 = s - 1 + k * c by ring, e, e]
  · change N.faceOf (Φ (s + k * c) (y + k * b)) (Φ (s + k * c + 1) (y + k * b + 1)) =
      N.faceOf (Φ s y) (Φ (s + 1) (y + 1))
    rw [show s + k * (c : ℤ) + 1 = s + 1 + k * c by ring, show y + k * (b : ℤ) + 1 = y + 1 + k * b by ring, e, e]

/-- The faces between two paths, without a choice of the period. -/
theorem mem_used {Y₁ Y₂ : ℤ → ℤ} (hc : 0 < c) (h₁ : Stair c b Y₁) (h₂ : Stair c b Y₂)
    (h : ∀ s y, Φ (s + c) (y + b) = Φ s y) {f : Tri n} :
    f ∈ used N c Φ Y₁ Y₂ ↔ ∃ t s y, Y₁ s ≤ y ∧ y < Y₂ s ∧ rungFace N Φ (t, s, y) = f := by
  constructor
  · intro hf
    obtain ⟨⟨t, s, y⟩, h1, h2⟩ := Finset.mem_image.mp hf
    obtain ⟨-, h3, h4⟩ := mem_between.mp h1
    exact ⟨t, s, y, h3, h4, h2⟩
  · rintro ⟨t, s, y, h3, h4, rfl⟩
    obtain ⟨i, k, rfl⟩ := exists_slot_mod hc s
    rw [h₁.per_mul] at h3
    rw [h₂.per_mul] at h4
    refine Finset.mem_image.mpr ⟨(t, i.val, y - k * b), mem_between.mpr ⟨⟨by omega, by have := i.isLt; omega⟩, by omega,
      by omega⟩, ?_⟩
    rw [← rungFace_per h k, sub_add_cancel]

theorem mem_used_win (hc : 0 < c) (hb : b ≤ c) {l u : ℤ} (h : ∀ s y, Φ (s + c) (y + b) = Φ s y) {f : Tri n} :
    f ∈ used N c Φ (win c b u) (win c b l) ↔ ∃ t s y, l < ht c b s y ∧ ht c b s y ≤ u ∧ rungFace N Φ (t, s, y) = f := by
  rw [mem_used hc (win_stair hc hb u) (win_stair hc hb l) h]
  simp only [win_le_iff hc, lt_win_iff hc]
  constructor <;> rintro ⟨t, s, y, h1, h2, h3⟩ <;> exact ⟨t, s, y, h2, h1, h3⟩

theorem sum_mul_period {g : ℤ → ℤ} (h : ∀ s, g (s + c) = g s) :
    ∑ s ∈ Finset.Ico (0 : ℤ) c, g (-s) = ∑ s ∈ Finset.Ico (0 : ℤ) c, g s := by
  rw [sum_Ico_eq (fun s => g (-s)), sum_Ico_eq g]; exact sum_period_neg h

/-- The row of rungs with upper ends at heights in `(m, m + c]` goes to different faces of `A`, and `A` is on the left
of the walk through the upper ends. -/
structure Core (N : Net n) (c b : ℕ) (Φ : ℤ → ℤ → Fin n) (m : ℤ) (A : Finset (Tri n)) : Prop where
  dev : Dev N c b Φ m (m + c)
  inj : Set.InjOn (rungFace N Φ) (between c (win c b (m + c)) (win c b m))
  sub : used N c Φ (win c b (m + c)) (win c b m) ⊆ A
  bounds : Bounds N c (path Φ (win c b (m + c))) A

/-- **The two bands joined.** -/
theorem exists_core (h6 : N.SixNet) (hl : N.balLen = c) (h3 : 3 ≤ c) (hc6 : c ≤ 6) (hn : c ^ 2 ≤ n + 1) :
    ∃ (b : ℕ) (Φ : ℤ → ℤ → Fin n) (m : ℤ) (A : Finset (Tri n)), b < c ∧ Core N c b Φ m A := by
  obtain ⟨b, ρ, Y₀, A₀, Φ, Y, A, Φ', Y', B, hbc, hL, hU, -, hgap⟩ := exists_gap h6 hl h3 hc6 hn
  have hc : 0 < c := by omega
  -- a level between the two paths
  obtain ⟨m, hm1, hm2⟩ : ∃ m, (∀ s, ht c b s (Y s) ≤ m) ∧ ∀ t, m < ht c b t (-Y' (-t)) := by
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.range c) (fun i : ℕ => ht c b i (Y i))
      ⟨0, Finset.mem_range.mpr hc⟩
    refine ⟨ht c b i (Y i), fun s => ?_, fun t => ?_⟩
    · obtain ⟨j, k, rfl⟩ := exists_slot_mod hc s
      have := hi j.val (Finset.mem_range.mpr j.isLt)
      rw [hL.stair.per_mul]
      unfold ht at this ⊢; linarith
    · have := hgap i (-t)
      unfold ht; linarith
  set Yu : ℤ → ℤ := fun s => -Y' (-s) with hYu
  have hsu : Stair c b Yu := hU.stair.reverse
  have hu0 : ∀ s, Yu s ≤ Y₀ s := fun s => by have := hU.ge (-s); rw [neg_neg] at this; simp only [hYu]; omega
  have h0l := hL.ge
  set Ψ : ℤ → ℤ → Fin n := fun s y => if Y₀ s ≤ y then Φ s y else Φ' (-s) (-y) with hΨ
  have hlow : ∀ {s y}, Y₀ s ≤ y → Ψ s y = Φ s y := fun h => if_pos h
  have hup : ∀ {s y}, y ≤ Y₀ s → Ψ s y = Φ' (-s) (-y) := by
    intro s y h
    rcases h.lt_or_eq with h | rfl
    · exact if_neg (by omega)
    · rw [hlow le_rfl, hL.anchor]
      have := hU.anchor (-s)
      rw [neg_neg] at this; exact this.symm
  have hΦ' : ∀ s y, Φ' (-(s + c)) (-(y + b)) = Φ' (-s) (-y) := fun s y => by
    rw [← hU.per (-(s + c)) (-(y + b))]; congr 1 <;> ring
  have hper : ∀ s y, Ψ (s + c) (y + b) = Ψ s y := fun s y => by
    simp only [hΨ, hL.stair₀.per, hL.per, hΦ', add_le_add_iff_right]
  have st := hL.stair₀.step
  have st' : ∀ s, Y₀ s = Y₀ (s - 1) ∨ Y₀ s = Y₀ (s - 1) + 1 := fun s => by
    have := st (s - 1); rwa [sub_add_cancel] at this
  have hrl : ∀ s y, Y₀ s ≤ y → y < Y s → Rung N Ψ s y ∧ ∀ t, rungFace N Ψ (t, s, y) ∈ A₀ \ A := by
    intro s y h1 h2
    obtain ⟨a1, a2, a3⟩ := hL.up s y h1 h2
    obtain ⟨b1, b2, b3⟩ := hL.down s y h1 h2
    have e1 : Ψ s y = Φ s y := hlow h1
    have e2 : Ψ (s + 1) (y + 1) = Φ (s + 1) (y + 1) := hlow (by have := st s; omega)
    have e3 : Ψ s (y + 1) = Φ s (y + 1) := hlow (by omega)
    have e4 : Ψ (s - 1) y = Φ (s - 1) y := hlow (by have := st' s; omega)
    refine ⟨⟨?_, ?_⟩, fun t => ?_⟩
    · rw [e1, e2, e3]; exact ⟨a1, a2⟩
    · rw [e1, e3, e4]; exact ⟨b1, b2⟩
    · cases t
      · change N.faceOf (Ψ (s - 1) y) (Ψ s y) ∈ _; rw [e1, e4]; exact b3
      · change N.faceOf (Ψ s y) (Ψ (s + 1) (y + 1)) ∈ _; rw [e1, e2]; exact a3
  have hru : ∀ s y, Yu s ≤ y → y < Y₀ s → Rung N Ψ s y ∧
      rungFace N Ψ (true, s, y) = N.faceOf (Φ' (-s - 1) (-y - 1)) (Φ' (-s) (-y - 1)) ∧
      rungFace N Ψ (false, s, y) = N.faceOf (Φ' (-s) (-y - 1)) (Φ' (-s + 1) (-y - 1 + 1)) ∧
      ∀ t, rungFace N Ψ (t, s, y) ∈ (N.faces.toFinset \ A₀) \ B := by
    intro s y h1 h2
    simp only [hYu] at h1
    obtain ⟨a1, a2, a3⟩ := hU.up (-s) (-y - 1) (by rw [neg_neg]; omega) (by omega)
    obtain ⟨b1, b2, b3⟩ := hU.down (-s) (-y - 1) (by rw [neg_neg]; omega) (by omega)
    have e1 : Ψ s y = Φ' (-s) (-y - 1 + 1) := by rw [hup h2.le, sub_add_cancel]
    have e2 : Ψ (s + 1) (y + 1) = Φ' (-s - 1) (-y - 1) := by
      rw [hup (by have := st s; omega)]; congr 1 <;> ring
    have e3 : Ψ s (y + 1) = Φ' (-s) (-y - 1) := by rw [hup (by omega)]; congr 1; ring
    have e4 : Ψ (s - 1) y = Φ' (-s + 1) (-y - 1 + 1) := by
      rw [hup (by have := st' s; omega)]; congr 1 <;> ring
    have c1 : Ccw N (Φ' (-s) (-y - 1)) (Φ' (-s + 1) (-y - 1 + 1)) (Φ' (-s) (-y - 1 + 1)) := ⟨a1, a2⟩
    have c2 : Ccw N (Φ' (-s - 1) (-y - 1)) (Φ' (-s) (-y - 1)) (Φ' (-s) (-y - 1 + 1)) := ⟨b1, b2⟩
    have f1 : rungFace N Ψ (true, s, y) = N.faceOf (Φ' (-s - 1) (-y - 1)) (Φ' (-s) (-y - 1)) := by
      change N.faceOf (Ψ s y) (Ψ (s + 1) (y + 1)) = _
      rw [e1, e2, c2.rot.faceOf_rot, c2.faceOf_rot]
    have f2 : rungFace N Ψ (false, s, y) = N.faceOf (Φ' (-s) (-y - 1)) (Φ' (-s + 1) (-y - 1 + 1)) := by
      change N.faceOf (Ψ (s - 1) y) (Ψ s y) = _
      rw [e1, e4, c1.faceOf_rot]
    refine ⟨⟨?_, ?_⟩, f1, f2, fun t => ?_⟩
    · rw [e1, e2, e3]; exact c2.rot.rot
    · rw [e1, e3, e4]; exact c1.rot
    · cases t
      · rw [f2]; exact a3
      · rw [f1]; exact b3
  have hrung : ∀ s y, Yu s ≤ y → y < Y s → Rung N Ψ s y := fun s y h1 h2 => by
    by_cases h : Y₀ s ≤ y
    · exact (hrl s y h h2).1
    · exact (hru s y h1 (by omega)).1
  have hle : ∀ s, Yu s ≤ Y s := fun s => (hu0 s).trans (h0l s)
  have hBs := hU.sub
  have hAs : A₀ ⊆ N.faces.toFinset := fun f hf => by
    by_cases hfA : f ∈ A
    · exact List.mem_toFinset.mpr (hL.bounds.sub f hfA)
    · obtain ⟨s, y, h1, h2, h | h⟩ := hL.onto f (Finset.mem_sdiff.mpr ⟨hf, hfA⟩)
      · rw [← h]; exact List.mem_toFinset.mpr (N.faceOf_spec (hL.up s y h1 h2).1).1
      · rw [← h]; exact List.mem_toFinset.mpr (N.faceOf_spec (hL.down s y h1 h2).1).1
  -- the image is everything between
  have hsubst : (A₀ \ A) ∪ ((N.faces.toFinset \ A₀) \ B) ⊆ used N c Ψ Yu Y := by
    intro f hf
    rw [mem_used hc hsu hL.stair hper]
    rcases Finset.mem_union.mp hf with hf | hf
    · obtain ⟨s, y, h1, h2, h⟩ := hL.onto f hf
      have e1 : Ψ s y = Φ s y := hlow h1
      rcases h with h | h
      · refine ⟨true, s, y, (hu0 s).trans h1, h2, ?_⟩
        change N.faceOf (Ψ s y) (Ψ (s + 1) (y + 1)) = f
        rw [e1, hlow (by have := st s; omega)]; exact h
      · refine ⟨false, s, y, (hu0 s).trans h1, h2, ?_⟩
        change N.faceOf (Ψ (s - 1) y) (Ψ s y) = f
        rw [e1, hlow (by have := st' s; omega)]; exact h
    · obtain ⟨s, y, h1, h2, h⟩ := hU.onto f hf
      have k1 : Yu (-s) ≤ -y - 1 := by simp only [hYu, neg_neg]; omega
      have k2 : -y - 1 < Y₀ (-s) := by omega
      obtain ⟨-, f1, f2, -⟩ := hru (-s) (-y - 1) k1 k2
      rw [show -(-y - 1) - 1 = y by ring, neg_neg] at f1 f2
      rcases h with h | h
      · exact ⟨false, -s, -y - 1, k1, k2.trans_le (h0l _), by rw [f2]; exact h⟩
      · exact ⟨true, -s, -y - 1, k1, k2.trans_le (h0l _), by rw [f1]; exact h⟩
  have hinj : Set.InjOn (rungFace N Ψ) (between c Yu Y) := by
    rw [← Finset.card_image_iff]
    refine le_antisymm Finset.card_image_le ?_
    refine le_trans ?_ (Finset.card_le_card hsubst)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun f h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 (Finset.mem_sdiff.mp h1).1)]
    have e1 := Finset.card_sdiff_add_card_eq_card hL.sub
    have e2 := Finset.card_sdiff_add_card_eq_card hBs
    have e3 := card_between (c := c) hle
    have e4 := hL.area
    have e5 := hU.area
    rw [← sum_Ico_eq fun s => Y s - Y₀ s] at e4
    rw [← sum_Ico_eq fun s => Y' s - -Y₀ (-s), ← sum_mul_period (g := fun s => Y' s - -Y₀ (-s)) (fun s => by
      have := hU.stair₀.per s
      have := hU.stair.per s
      simp only at *; omega)] at e5
    have e6 : ∑ s ∈ Finset.Ico (0 : ℤ) c, (Y s - Yu s) = ∑ s ∈ Finset.Ico (0 : ℤ) c, (Y s - Y₀ s) +
        ∑ s ∈ Finset.Ico (0 : ℤ) c, (Y' (-s) - -Y₀ (- -s)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by simp only [hYu, neg_neg]; ring
    rw [e6] at e3
    zify at e1 e2 ⊢
    linarith
  -- the side of the upper path
  have hC : Bounds N c (path Ψ Yu) (N.faces.toFinset \ B) := by
    have := hU.bounds.reverse
    have e : (fun t => path Φ' Y' (-t)) = path Ψ Yu := funext fun t => by
      simp only [path]
      rw [hup (hu0 t)]; simp only [hYu, neg_neg]
    rwa [e] at this
  have huC : used N c Ψ Yu Y ⊆ N.faces.toFinset \ B := by
    intro f hf
    obtain ⟨t, s, y, h1, h2, rfl⟩ := (mem_used hc hsu hL.stair hper).mp hf
    by_cases h : Y₀ s ≤ y
    · have := Finset.mem_sdiff.mp ((hrl s y h h2).2 t)
      exact Finset.mem_sdiff.mpr ⟨hAs this.1, fun h' => (Finset.mem_sdiff.mp (hBs h')).2 this.1⟩
    · have := Finset.mem_sdiff.mp ((hru s y h1 (by omega)).2.2.2 t)
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp this.1).1, this.2⟩
  -- the two windows lie in the band
  have w1 : ∀ s, Yu s ≤ win c b (m + c) s := fun s => by
    by_contra h
    have h1 := (win_le_iff (b := b) hc (m := m + c) (s := s) (y := Yu s - 1)).mp (by omega)
    have h2 := hm2 s
    rw [ht_pred] at h1
    simp only [hYu] at h1; omega
  have w2 : ∀ s, win c b m s ≤ Y s := fun s => (win_le_iff hc).mpr (hm1 s)
  have w3 : ∀ s, win c b (m + c) s ≤ win c b m s := win_mono hc (by omega)
  have b1 : ∀ i ∈ between c Yu (win c b (m + c)), i ∈ between c Yu Y := fun ⟨t, s, y⟩ h => by
    obtain ⟨h0, h1, h2⟩ := mem_between.mp h
    exact mem_between.mpr ⟨h0, h1, h2.trans_le ((w3 s).trans (w2 s))⟩
  have b2 : ∀ i ∈ between c (win c b (m + c)) (win c b m), i ∈ between c Yu Y := fun ⟨t, s, y⟩ h => by
    obtain ⟨h0, h1, h2⟩ := mem_between.mp h
    exact mem_between.mpr ⟨h0, (w1 s).trans h1, h2.trans_le (w2 s)⟩
  refine ⟨b, Ψ, m, (N.faces.toFinset \ B) \ used N c Ψ Yu (win c b (m + c)), hbc, ⟨hper, fun s y h1 h2 => ?_⟩,
    hinj.mono b2, fun f hf => ?_, ?_⟩
  · exact hrung s y ((w1 s).trans ((win_le_iff hc).mpr h2)) (((lt_win_iff hc).mpr h1).trans_le (w2 s))
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf
    refine Finset.mem_sdiff.mpr ⟨huC (Finset.mem_image_of_mem _ (b2 i hi)), fun h' => ?_⟩
    obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp h'
    have := hinj (b1 j hj) (b2 i hi) hij
    subst this
    obtain ⟨t, s, y⟩ := j
    have k1 := (mem_between.mp hj).2.2
    have k2 := (mem_between.mp hi).2.1
    omega
  · exact hC.sub_rungs hsu (win_stair hc hbc.le _) w1 hper
      (fun s y h1 h2 => hrung s y h1 (h2.trans_le ((w3 s).trans (w2 s)))) (hinj.mono b1)
      ((Finset.image_subset_image b1).trans huC)

end Chambers.Grow
