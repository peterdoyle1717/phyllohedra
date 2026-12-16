import Chambers.Grow.Strip
import Mathlib.Tactic.Linarith

/-!
# The open strip embeds (spec notes/g1-specs/2026-12-16-strip-r1.md, S9)

A point of a lattice triangle is given by weights on the vertices of its face: `Lift φ w i X Y` says that the point
`(X, Y)` has the weights `w` in the triangle `i` (a pair of a rung and a side). Two triangles with the same face and
points of the open strip with the same weights are equal up to the period (`Strip.unique`): for two triangles of the row
at the lower end this is `fringe_sum`, for two at the upper end its reversal, and for one of each the face is that of a
rung in both rows. If the face `f` has the vertices with non-zero weights, some triangle with the face `f` contains the
point (`Strip.star`). -/

namespace Chambers.Grow

open Classical PC Chambers.Disc

variable {n c b : ℕ} {N : Net n} {φ : ℤ → ℤ → Fin n} {l u : ℤ} {A B : Finset (Tri n)}

/-- The triangles of the rows of `rev φ` are those of `φ` upside down. -/
theorem pts_rev {t : Bool} {s y : ℤ} {z : ℤ × ℤ} (h : z ∈ pts (t, s, y)) : (-z.1, -z.2) ∈ pts (!t, -s, -y - 1) := by
  obtain ⟨p, q⟩ := z
  cases t <;> simp only [pts, Bool.not_true, Bool.not_false, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h ⊢ <;> omega

namespace Strip

/-- The hypotheses under which the strip is long. -/
structure Long (N : Net n) (c b : ℕ) : Prop where
  six : N.SixNet
  len : N.balLen = c
  le : 3 ≤ c
  le' : c ≤ 6
  lt : b < c
  card : (if c = 3 then 9 else c ^ 2 - 1) ≤ n

variable (h : Strip N c b φ l u A B) (hL : Long N c b)
include h hL

theorem long' : l + c ≤ u := h.long hL.le hL.lt hL.card

/-- The walk at the lower end. -/
theorem walk (hne : ¬ (b = 0 ∧ u = l + c)) : Walk N c (path φ (win c b (l + c))) A (turn (win c b (l + c))) := by
  have hc : 0 < c := by have := hL.le; omega
  have hb := hL.lt.le
  have hst : Stair c b (win c b (l + c)) := win_stair hc hb _
  have hu := h.long' hL
  have top : ∀ s, (linkOf N.faces (path φ (win c b (l + c)) s)).length ≠ 6 →
      ht c b s (win c b (l + c) s) = u ∧ u = l + c := fun s hs => by
    have := ht_win (b := b) hc (l + c) s
    by_contra h'
    exact hs (h.flat _ _ (by omega) (by omega))
  refine ⟨h.low, h.low.unblocked hL.six hc hL.le' hL.len h.defA, h.dev.leftTurn hc hb (by omega) (by omega),
    hst.two_le_turn, hst.turn_le, fun s => ?_, fun s t h1 h2 => ?_⟩
  · by_cases hs : (linkOf N.faces (path φ (win c b (l + c)) s)).length = 6
    · exact .inl hs
    · right
      obtain ⟨h1, h2⟩ := top s hs
      have hb0 : 0 < b := by omega
      have := hL.lt
      set y := win c b (l + c) s with hy
      have e1 : win c b (l + c) (s - 1) = y := win_eq hc (by rw [ht_left]; omega) (by rw [ht_left]; omega)
      have e2 : win c b (l + c) (s + 1) = y + 1 :=
        win_eq hc (by rw [ht_succ, ht_right]; omega) (by rw [ht_succ, ht_right]; omega)
      unfold turn; rw [e1, e2, ← hy]; simp
  · obtain ⟨h1, h3⟩ := top s h1
    obtain ⟨h2, -⟩ := top t h2
    obtain ⟨-, k, hk, -⟩ := h.close hL.le hL.lt hL.card (by omega) (s := s) (y := win c b (l + c) s) (s' := t)
      (y' := win c b (l + c) t) (by omega) (by omega) (by omega) (by omega)
    simp only at hk
    exact ⟨k, by rw [hk]; ring⟩

theorem axial (hb : b = 0 ∧ u = l + c) {s y : ℤ} (h1 : l < ht c b s y) (h2 : ht c b s y ≤ l + c) : ht c b s y = u := by
  obtain ⟨rfl, hu⟩ := hb
  obtain ⟨s', y', h3, -⟩ := h.cone0
  have hmul : ∀ s y, ht c 0 s y = c * -y := fun s y => by unfold ht; push_cast; ring
  have := hL.le
  rw [hmul] at h1 h2 h3 ⊢
  have h4 : (c : ℤ) * -y' < c * -y := by omega
  have h5 : (c : ℤ) * -y ≤ c * (-y' + 1) := by rw [mul_add]; omega
  have h6 := lt_of_mul_lt_mul_left h4 (by omega)
  have h7 := le_of_mul_le_mul_left h5 (by omega)
  have : -y = -y' + 1 := by omega
  rw [this, mul_add]; omega

/-- The row at the lower end goes to faces of `A`. -/
theorem low_mem {t : Bool} {s y : ℤ} (h1 : l < ht c b s y) (h2 : ht c b s y ≤ l + c) :
    rungFace N φ (t, s, y) ∈ A := by
  have hc : 0 < c := by have := hL.le; omega
  by_cases hb : b = 0 ∧ u = l + c
  · have := h.axial hL hb h1 h2
    exact (h.both t s y this.ge h2).1
  · have hu := h.lt
    have hd : Dev N c b φ (l + c - c) (l + c) := h.dev.mono (by omega) (by omega)
    exact fringe_sub hc hL.lt hd hL.le' (h.walk hL hb)
      ((mem_used_win hc hL.lt.le h.dev.per).mpr ⟨t, s, y, by omega, h2, rfl⟩)

/-- Two triangles of the row at the lower end with the same face are equal up to the period, or low. -/
theorem low_pair {t t' : Bool} {s y s' y' : ℤ} (h1 : l < ht c b s y) (h2 : ht c b s y ≤ l + c)
    (h1' : l < ht c b s' y') (h2' : ht c b s' y' ≤ l + c) (hf : rungFace N φ (t, s, y) = rungFace N φ (t', s', y')) :
    Same c b (t, s, y) (t', s', y') ∨ ∀ z ∈ pts (t, s, y), ∀ z' ∈ pts (t', s', y'),
      φ z.1 z.2 = φ z'.1 z'.2 → ht c b z.1 z.2 + ht c b z'.1 z'.2 ≤ 2 * l := by
  have hc : 0 < c := by have := hL.le; omega
  by_cases hb : b = 0 ∧ u = l + c
  · have e1 := h.axial hL hb h1 h2
    have e2 := h.axial hL hb h1' h2'
    exact .inl (h.inj _ _ _ _ _ _ hf (.inl (by omega)))
  · have hu := h.lt
    have hd : Dev N c b φ (l + c - c) (l + c) := h.dev.mono (by omega) (by omega)
    have := fringe_sum hc hL.lt hd hL.le' (h.walk hL hb) (by omega) h2 (by omega) h2' hf
    rwa [add_sub_cancel_right] at this

theorem high_mem {t : Bool} {s y : ℤ} (h1 : u ≤ ht c b s y) (h2 : ht c b s y < u + c) :
    rungFace N φ (t, s, y) ∈ B := by
  have hc : 0 < c := by have := hL.le; omega
  have hu := h.lt
  rw [← rungFace_rev (h.dev.rung s y (by omega) (by omega))]
  exact (h.reverse hc hL.lt.le).low_mem hL (by rw [ht_rev]; omega) (by rw [ht_rev]; omega)

theorem high_pair {t t' : Bool} {s y s' y' : ℤ} (h1 : u ≤ ht c b s y) (h2 : ht c b s y < u + c)
    (h1' : u ≤ ht c b s' y') (h2' : ht c b s' y' < u + c) (hf : rungFace N φ (t, s, y) = rungFace N φ (t', s', y')) :
    Same c b (t, s, y) (t', s', y') ∨ ∀ z ∈ pts (t, s, y), ∀ z' ∈ pts (t', s', y'),
      φ z.1 z.2 = φ z'.1 z'.2 → 2 * u ≤ ht c b z.1 z.2 + ht c b z'.1 z'.2 := by
  have hc : 0 < c := by have := hL.le; omega
  have hu := h.lt
  rw [← rungFace_rev (h.dev.rung s y (by omega) (by omega)), ← rungFace_rev (h.dev.rung s' y' (by omega) (by omega))] at hf
  rcases (h.reverse hc hL.lt.le).low_pair hL (by rw [ht_rev]; omega) (by rw [ht_rev]; omega) (by rw [ht_rev]; omega)
    (by rw [ht_rev]; omega) hf with k | k
  · exact .inl (same_rev k)
  · right
    intro z hz z' hz' he
    have := k _ (pts_rev hz) _ (pts_rev hz') (by simp only [rev, neg_neg]; exact he)
    simp only [ht_neg] at this
    omega

end Strip

/-! ## Points with weights -/

/-- The weighted sum of `g` over the corners of a triangle. -/
noncomputable def ave (φ : ℤ → ℤ → Fin n) (w : Fin n → ℝ) (i : Bool × ℤ × ℤ) (g : ℤ × ℤ → ℝ) : ℝ :=
  ∑ z ∈ (pts i).toFinset, w (φ z.1 z.2) * g z

/-- `(X, Y)` is the affine combination of the corners of the triangle `i` with the weights `w`, whose sum is 1. If the
weights are nonnegative, it is a point of the triangle. -/
structure Lift (φ : ℤ → ℤ → Fin n) (w : Fin n → ℝ) (i : Bool × ℤ × ℤ) (X Y : ℝ) : Prop where
  one : ave φ w i (fun _ => 1) = 1
  fst : ave φ w i (fun z => z.1) = X
  snd : ave φ w i (fun z => z.2) = Y

theorem ave_ht {w : Fin n → ℝ} {i : Bool × ℤ × ℤ} {X Y : ℝ} (h : Lift φ w i X Y) :
    ave φ w i (fun z => ht c b z.1 z.2) = b * X - c * Y := by
  rw [← h.fst, ← h.snd]
  simp only [ave, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold ht; push_cast; ring

/-- The corners of a triangle of a rung, counterclockwise. -/
theorem corners_ccw {s y : ℤ} (h : Rung N φ s y) (t : Bool) : ∃ p q r : ℤ × ℤ, pts (t, s, y) = [p, q, r] ∧
    Ccw N (φ p.1 p.2) (φ q.1 q.2) (φ r.1 r.2) ∧ rungFace N φ (t, s, y) = N.faceOf (φ p.1 p.2) (φ q.1 q.2) := by
  cases t
  · exact ⟨_, _, _, rfl, h.2, rfl⟩
  · exact ⟨_, _, _, rfl, h.1, rfl⟩

theorem ave_eq {w : Fin n → ℝ} {i : Bool × ℤ × ℤ} {g : ℤ × ℤ → ℝ} {p q r : ℤ × ℤ} (h : pts i = [p, q, r])
    (hN : Ccw N (φ p.1 p.2) (φ q.1 q.2) (φ r.1 r.2)) :
    ave φ w i g = w (φ p.1 p.2) * g p + w (φ q.1 q.2) * g q + w (φ r.1 r.2) * g r := by
  have h1 : p ≠ q := fun e => hN.ne (by rw [e])
  have h2 : q ≠ r := fun e => hN.rot.ne (by rw [e])
  have h3 : r ≠ p := fun e => hN.rot.rot.ne (by rw [e])
  have : (pts i).toFinset = {p, q, r} := by rw [h]; ext; simp
  rw [ave, this, Finset.sum_insert (by simp [h1, h3.symm]), Finset.sum_pair h2, add_assoc]

theorem wsum {a b d x y z x' y' z' M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (h1 : a * 1 + b * 1 + d * 1 = 1)
    (hx : x + x' ≤ M) (hy : y + y' ≤ M) (hz : z + z' ≤ M) : a * x + b * y + d * z + (a * x' + b * y' + d * z') ≤ M := by
  have h2 := mul_le_mul_of_nonneg_left hx ha
  have h3 := mul_le_mul_of_nonneg_left hy hb
  have h4 := mul_le_mul_of_nonneg_left hz hd
  have h5 : M = a * M + b * M + d * M := by linear_combination -M * h1
  linarith

theorem wsum' {a b d x y z x' y' z' M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (h1 : a * 1 + b * 1 + d * 1 = 1)
    (hx : M ≤ x + x') (hy : M ≤ y + y') (hz : M ≤ z + z') : M ≤ a * x + b * y + d * z + (a * x' + b * y' + d * z') := by
  have h2 := mul_le_mul_of_nonneg_left hx ha
  have h3 := mul_le_mul_of_nonneg_left hy hb
  have h4 := mul_le_mul_of_nonneg_left hz hd
  have h5 : M = a * M + b * M + d * M := by linear_combination -M * h1
  linarith

/-- The corners of two triangles with the same face correspond. -/
theorem ave_add {w : Fin n → ℝ} {t t' : Bool} {s y s' y' : ℤ} (h : Rung N φ s y) (h' : Rung N φ s' y')
    (hf : rungFace N φ (t, s, y) = rungFace N φ (t', s', y')) (hw : ∀ v, 0 ≤ w v) (g : ℤ × ℤ → ℝ) (M : ℝ)
    (h1 : ave φ w (t, s, y) (fun _ => 1) = 1) :
    ((∀ z ∈ pts (t, s, y), ∀ z' ∈ pts (t', s', y'), φ z.1 z.2 = φ z'.1 z'.2 → g z + g z' ≤ M) →
      ave φ w (t, s, y) g + ave φ w (t', s', y') g ≤ M) ∧
    ((∀ z ∈ pts (t, s, y), ∀ z' ∈ pts (t', s', y'), φ z.1 z.2 = φ z'.1 z'.2 → M ≤ g z + g z') →
      M ≤ ave φ w (t, s, y) g + ave φ w (t', s', y') g) ∧ ave φ w (t', s', y') (fun _ => 1) = 1 := by
  obtain ⟨p, q, r, e, hN, hF⟩ := corners_ccw h t
  obtain ⟨p', q', r', e', hN', hF'⟩ := corners_ccw h' t'
  rw [ave_eq e hN] at h1
  rw [ave_eq e hN, ave_eq e' hN', ave_eq e' hN', e, e']
  rw [hF, hF'] at hf
  have wp := hw (φ p.1 p.2)
  have wq := hw (φ q.1 q.2)
  have wr := hw (φ r.1 r.2)
  rcases hN.same hN' hf with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rw [a1, a2, a3] <;>
    refine ⟨fun k => ?_, fun k => ?_, by linarith⟩
  · have k1 := k p (by simp) p' (by simp) a1.symm
    have k2 := k q (by simp) q' (by simp) a2.symm
    have k3 := k r (by simp) r' (by simp) a3.symm
    have := wsum wp wq wr h1 k1 k2 k3
    linarith
  · have k1 := k p (by simp) p' (by simp) a1.symm
    have k2 := k q (by simp) q' (by simp) a2.symm
    have k3 := k r (by simp) r' (by simp) a3.symm
    have := wsum' wp wq wr h1 k1 k2 k3
    linarith
  · have k1 := k p (by simp) r' (by simp) a3.symm
    have k2 := k q (by simp) p' (by simp) a1.symm
    have k3 := k r (by simp) q' (by simp) a2.symm
    have := wsum wp wq wr h1 k1 k2 k3
    linarith
  · have k1 := k p (by simp) r' (by simp) a3.symm
    have k2 := k q (by simp) p' (by simp) a1.symm
    have k3 := k r (by simp) q' (by simp) a2.symm
    have := wsum' wp wq wr h1 k1 k2 k3
    linarith
  · have k1 := k p (by simp) q' (by simp) a2.symm
    have k2 := k q (by simp) r' (by simp) a3.symm
    have k3 := k r (by simp) p' (by simp) a1.symm
    have := wsum wp wq wr h1 k1 k2 k3
    linarith
  · have k1 := k p (by simp) q' (by simp) a2.symm
    have k2 := k q (by simp) r' (by simp) a3.symm
    have k3 := k r (by simp) p' (by simp) a1.symm
    have := wsum' wp wq wr h1 k1 k2 k3
    linarith

namespace Strip

variable (h : Strip N c b φ l u A B) (hL : Long N c b)
include h hL

/-- **Two triangles of the strip with the same face and points of the open strip with the same weights** are equal up to
the period. -/
theorem unique {w : Fin n → ℝ} (hw : ∀ v, 0 ≤ w v) {t t' : Bool} {s y s' y' : ℤ} {X Y X' Y' : ℝ}
    (hi : Lift φ w (t, s, y) X Y) (hi' : Lift φ w (t', s', y') X' Y')
    (h1 : l < ht c b s y) (h2 : ht c b s y < u + c) (h1' : l < ht c b s' y') (h2' : ht c b s' y' < u + c)
    (hP : (l : ℝ) < b * X - c * Y) (hP' : b * X - c * Y < u) (hQ : (l : ℝ) < b * X' - c * Y')
    (hQ' : b * X' - c * Y' < u) (hf : rungFace N φ (t, s, y) = rungFace N φ (t', s', y')) :
    Same c b (t, s, y) (t', s', y') := by
  have hu := h.long' hL
  have hR : ∀ s y, l < ht c b s y → ht c b s y < u + c → Rung N φ s y := fun s y k1 k2 =>
    h.dev.rung s y k1 (by omega)
  have hA := ave_ht (c := c) (b := b) hi
  have hB := ave_ht (c := c) (b := b) hi'
  have low2 : ht c b s y ≤ l + c → ht c b s' y' ≤ l + c → Same c b (t, s, y) (t', s', y') := fun k k' => by
    refine (h.low_pair hL h1 k h1' k' hf).resolve_right fun k2 => ?_
    have := (ave_add (hR _ _ h1 h2) (hR _ _ h1' h2') hf hw (fun z => ht c b z.1 z.2) (2 * l) hi.one).1
      fun z hz z' hz' he => by exact_mod_cast k2 z hz z' hz' he
    rw [hA, hB] at this; linarith
  have high2 : u ≤ ht c b s y → u ≤ ht c b s' y' → Same c b (t, s, y) (t', s', y') := fun k k' => by
    refine (h.high_pair hL k h2 k' h2' hf).resolve_right fun k2 => ?_
    have := (ave_add (hR _ _ h1 h2) (hR _ _ h1' h2') hf hw (fun z => ht c b z.1 z.2) (2 * u) hi.one).2.1
      fun z hz z' hz' he => by exact_mod_cast k2 z hz z' hz' he
    rw [hA, hB] at this; linarith
  -- one triangle in the lower row, the other in the upper row
  have mixed : ∀ {t t' : Bool} {s y s' y' : ℤ} {X Y X' Y' : ℝ}, Lift φ w (t, s, y) X Y → Lift φ w (t', s', y') X' Y' →
      (l : ℝ) < b * X - c * Y → b * X' - c * Y' < u → l < ht c b s y → ht c b s y ≤ l + c → u ≤ ht c b s' y' →
      ht c b s' y' < u + c → rungFace N φ (t, s, y) = rungFace N φ (t', s', y') →
      u ≤ ht c b s y ∨ ht c b s' y' ≤ l + c := by
    intro t t' s y s' y' X Y X' Y' hi hi' hP hQ' h1 h2 h1' h2' hf
    obtain ⟨t₀, s₀, y₀, k1, k2, k3⟩ := h.inter _ (h.low_mem hL (t := t) h1 h2) (hf ▸ h.high_mem hL h1' h2')
    have hA := ave_ht (c := c) (b := b) hi
    have hB := ave_ht (c := c) (b := b) hi'
    rcases h.low_pair hL h1 h2 (by omega) k2 k3.symm with k4 | k4
    · left; rw [← k4.ht_eq]; exact k1
    rcases h.high_pair hL h1' h2' k1 (by omega) (hf.symm.trans k3.symm) with k5 | k5
    · right; rw [← k5.ht_eq]; exact k2
    exfalso
    have r1 := (ave_add (hR s y h1 (by omega)) (hR s₀ y₀ (by omega) (by omega)) k3.symm hw (fun z => ht c b z.1 z.2) (2 * l)
      hi.one).1 fun z hz z' hz' he => by exact_mod_cast k4 z hz z' hz' he
    have r2 := (ave_add (hR s' y' (by omega) h2') (hR s₀ y₀ (by omega) (by omega)) (hf.symm.trans k3.symm) hw
      (fun z => ht c b z.1 z.2) (2 * u) hi'.one).2.1 fun z hz z' hz' he => by exact_mod_cast k5 z hz z' hz' he
    rw [hA] at r1
    rw [hB] at r2
    have : (l : ℝ) < u := by exact_mod_cast h.lt
    linarith
  by_cases a1 : ht c b s y ≤ l + c <;> by_cases a2 : ht c b s' y' ≤ l + c
  · exact low2 a1 a2
  · by_cases a3 : u ≤ ht c b s' y'
    · rcases mixed hi hi' hP hQ' h1 a1 a3 h2' hf with k | k
      · exact high2 k a3
      · exact low2 a1 k
    · exact absurd (hf ▸ h.low_mem hL (t := t) h1 a1) (h.mid t' s' y' (by omega) (by omega)).1
  · by_cases a3 : u ≤ ht c b s y
    · rcases mixed hi' hi hQ hP' h1' a2 a3 h2 hf.symm with k | k
      · exact high2 a3 k
      · exact low2 k a2
    · exact absurd (hf ▸ h.low_mem hL (t := t') h1' a2) (h.mid t s y (by omega) (by omega)).1
  · by_cases a3 : u ≤ ht c b s y <;> by_cases a4 : u ≤ ht c b s' y'
    · exact high2 a3 a4
    · exact absurd (hf ▸ h.high_mem hL (t := t) a3 h2) (h.mid t' s' y' (by omega) (by omega)).2
    · exact absurd (hf ▸ h.high_mem hL (t := t') a4 h2') (h.mid t s y (by omega) (by omega)).2
    · exact h.inj _ _ _ _ _ _ hf (.inr (by omega))

end Strip

end Chambers.Grow
