import Chambers.Grow.Rungs

/-!
# Heights, and a map developed down to a level (spec notes/g1-specs/2026-12-16-strip-r1.md, Section 2 and E)

The height of the lattice point `(s, y)` is `b s − c y`; the period `(c, b)` has height 0. `win c b m` is the path of
the highest lattice points of height at most `m`, one in each column. `Dev N c b Φ l u`: the periodic map `Φ` sends
both triangles of each rung whose upper end has height in `(l, u]` to faces. If all lattice points of height `l` go to
vertices of degree 6, the map can be extended by one level (`Dev.extend`). -/

namespace Chambers.Grow

open Classical PC Chambers.Disc

variable {n c b : ℕ} {N : Net n} {Φ : ℤ → ℤ → Fin n} {l u m : ℤ}

/-- The height of the lattice point `(s, y)`. -/
def ht (c b : ℕ) (s y : ℤ) : ℤ := b * s - c * y

/-- The depth of the highest lattice point of height at most `m` in the column `s`. -/
def win (c b : ℕ) (m s : ℤ) : ℤ := -((m - b * s) / c)

theorem win_le_iff (hc : 0 < c) {m s y : ℤ} : win c b m s ≤ y ↔ ht c b s y ≤ m := by
  unfold win ht
  rw [neg_le, Int.le_ediv_iff_mul_le (by omega)]
  constructor <;> intro h <;> linarith

theorem lt_win_iff (hc : 0 < c) {m s y : ℤ} : y < win c b m s ↔ m < ht c b s y := by
  rw [← not_le, win_le_iff hc, not_le]

theorem ht_succ (s y : ℤ) : ht c b s (y + 1) = ht c b s y - c := by unfold ht; ring

theorem ht_right (s y : ℤ) : ht c b (s + 1) y = ht c b s y + b := by unfold ht; ring

theorem ht_left (s y : ℤ) : ht c b (s - 1) y = ht c b s y - b := by unfold ht; ring

theorem ht_pred (s y : ℤ) : ht c b s (y - 1) = ht c b s y + c := by unfold ht; ring

theorem ht_per (s y : ℤ) : ht c b (s + c) (y + b) = ht c b s y := by unfold ht; ring

theorem ht_neg (s y : ℤ) : ht c b (-s) (-y) = -ht c b s y := by unfold ht; ring

theorem ht_win (hc : 0 < c) (m s : ℤ) : m - c < ht c b s (win c b m s) ∧ ht c b s (win c b m s) ≤ m := by
  refine ⟨?_, (win_le_iff hc).mp le_rfl⟩
  have := (lt_win_iff (b := b) hc (m := m) (s := s) (y := win c b m s - 1)).mp (by omega)
  rw [ht_pred] at this; omega

/-- A lattice point of height in `(m − c, m]` is on the path `win c b m`. -/
theorem win_eq (hc : 0 < c) {m s y : ℤ} (h1 : m - c < ht c b s y) (h2 : ht c b s y ≤ m) : win c b m s = y := by
  refine le_antisymm ((win_le_iff hc).mpr h2) ?_
  by_contra h
  have := (win_le_iff (b := b) hc (m := m) (s := s) (y := y - 1)).mp (by omega)
  rw [ht_pred] at this; omega

theorem win_stair (hc : 0 < c) (hb : b ≤ c) (m : ℤ) : Stair c b (win c b m) where
  step s := by
    obtain ⟨h1, h2⟩ := ht_win (b := b) hc m s
    by_cases h : ht c b (s + 1) (win c b m s) ≤ m
    · exact .inl (win_eq hc (by rw [ht_right]; omega) h)
    · exact .inr (win_eq hc (by rw [ht_succ, ht_right]; rw [ht_right] at h; omega)
        (by rw [ht_succ, ht_right]; omega))
  per s := by
    obtain ⟨h1, h2⟩ := ht_win (b := b) hc m s
    exact win_eq hc (by rw [ht_per]; exact h1) (by rw [ht_per]; exact h2)

theorem win_mono (hc : 0 < c) {m m' : ℤ} (h : m ≤ m') (s : ℤ) : win c b m' s ≤ win c b m s :=
  (win_le_iff hc).mpr ((ht_win hc m s).2.trans h)

theorem win_sub (hc : 0 < c) (m s : ℤ) : win c b (m - c) s = win c b m s + 1 := by
  obtain ⟨h1, h2⟩ := ht_win (b := b) hc m s
  exact win_eq hc (by rw [ht_succ]; omega) (by rw [ht_succ]; omega)

/-- The periodic map `Φ` sends both triangles of each rung whose upper end has height in `(l, u]` to faces. -/
structure Dev (N : Net n) (c b : ℕ) (Φ : ℤ → ℤ → Fin n) (l u : ℤ) : Prop where
  per : ∀ s y, Φ (s + c) (y + b) = Φ s y
  rung : ∀ s y, l < ht c b s y → ht c b s y ≤ u → Rung N Φ s y

namespace Dev

theorem mono (h : Dev N c b Φ l u) {l' u' : ℤ} (hl : l ≤ l') (hu : u' ≤ u) : Dev N c b Φ l' u' :=
  ⟨h.per, fun s y h1 h2 => h.rung s y (by omega) (by omega)⟩

/-- The map with the sides reversed. -/
theorem reverse (h : Dev N c b Φ l u) : Dev N c b (fun s y => Φ (-s) (-y)) (c - u - 1) (c - l - 1) where
  per s y := by
    rw [← h.per (-(s + c)) (-(y + b))]; congr 1 <;> ring
  rung s y h1 h2 := by
    have e : ht c b (-s) (-(y + 1)) = c - ht c b s y := by rw [ht_neg, ht_succ]; ring
    obtain ⟨k1, k2⟩ := h.rung (-s) (-(y + 1)) (by rw [e]; omega) (by rw [e]; omega)
    rw [show -(y + 1) + 1 = -y by ring] at k1 k2
    rw [show -s + 1 = -(s - 1) by ring] at k1
    rw [show -s - 1 = -(s + 1) by ring] at k2
    exact ⟨k2.rot.rot, k1.rot⟩

/-- The steps about a lattice point, in terms of the two rungs at its depth and the rungs beside it. -/
theorem about {s y : ℤ} (h : Rung N Φ s y) : Ccw N (Φ s y) (Φ (s + 1) (y + 1)) (Φ s (y + 1)) ∧
    Ccw N (Φ s y) (Φ s (y + 1)) (Φ (s - 1) y) ∧ Ccw N (Φ (s - 1) y) (Φ s y) (Φ s (y + 1)) :=
  ⟨h.1, h.2.rot, h.2⟩

theorem above {s y : ℤ} (h : Rung N Φ s (y - 1)) : Ccw N (Φ s y) (Φ (s - 1) (y - 1)) (Φ s (y - 1)) ∧
    Ccw N (Φ s y) (Φ s (y - 1)) (Φ (s + 1) y) := by
  obtain ⟨h1, h2⟩ := h
  rw [sub_add_cancel] at h1 h2
  exact ⟨h2.rot.rot, h1.rot.rot⟩

theorem right {s y : ℤ} (h : Rung N Φ (s + 1) y) : Ccw N (Φ s y) (Φ (s + 1) y) (Φ (s + 1) (y + 1)) := by
  have := h.2; rwa [add_sub_cancel_right] at this

theorem left {s y : ℤ} (h : Rung N Φ (s - 1) (y - 1)) : Ccw N (Φ s y) (Φ (s - 1) y) (Φ (s - 1) (y - 1)) := by
  have := h.1.rot; rwa [sub_add_cancel, sub_add_cancel] at this

/-- The map `Φ` with new values at heights at most `j − c`. -/
noncomputable def down (N : Net n) (c b : ℕ) (Φ : ℤ → ℤ → Fin n) (j : ℤ) : ℤ → ℤ → Fin n := fun s y =>
  if ht c b s y ≤ j - c then N.succAt (Φ (s - 1) (y - 1)) (Φ s (y - 1)) else Φ s y

theorem down_old {j s y : ℤ} (h : j - c < ht c b s y) : down N c b Φ j s y = Φ s y := if_neg (by omega)

theorem six {v x : Fin n} (h : (v, x) ∈ dirEdges N.faces) (h6 : (linkOf N.faces v).length = 6) :
    (N.succAt v)^[6] x = x := by rw [← h6]; exact iterate_length h

/-- **One level further.** -/
theorem extend {j : ℤ} (h : Dev N c b Φ j u) (hbc : b < c) (hu : j + c ≤ u)
    (h6 : ∀ s y, ht c b s y = j → (linkOf N.faces (Φ s y)).length = 6) :
    Dev N c b (down N c b Φ j) (j - 1) u where
  per s y := by
    unfold down
    rw [ht_per, h.per, show s + (c : ℤ) - 1 = s - 1 + c by ring, show y + (b : ℤ) - 1 = y - 1 + b by ring, h.per, h.per]
  rung s y h1 h2 := by
    rcases (show j ≤ ht c b s y by omega).lt_or_eq with h3 | h3
    · -- an old rung
      have := h.rung s y h3 h2
      unfold Rung at this ⊢
      rwa [down_old (by omega), down_old (by rw [ht_succ, ht_right]; omega), down_old (by rw [ht_succ]; omega),
        down_old (by rw [ht_left]; omega)]
    · have h4 := h6 s y h3.symm
      obtain ⟨a1, a2⟩ := above (h.rung s (y - 1) (by rw [ht_pred]; omega) (by rw [ht_pred]; omega))
      have a3 := left (h.rung (s - 1) (y - 1) (by rw [ht_pred, ht_left]; omega) (by rw [ht_pred, ht_left]; omega))
      have e0 : down N c b Φ j s y = Φ s y := down_old (by omega)
      have e1 : down N c b Φ j (s - 1) y = Φ (s - 1) y := down_old (by rw [ht_left]; omega)
      have e2 : down N c b Φ j s (y + 1) = N.succAt (Φ (s - 1) y) (Φ s y) := by
        unfold down
        rw [if_pos (by rw [ht_succ]; omega), add_sub_cancel_right]
      have k1 : Ccw N (Φ (s - 1) y) (Φ s y) (N.succAt (Φ (s - 1) y) (Φ s y)) := ⟨N.dirEdges_symm _ a3.1, rfl⟩
      have h3steps : (N.succAt (Φ s y))^[3] (Φ (s - 1) y) = Φ (s + 1) y := by
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
        rw [a3.2, a1.2, a2.2]
      have hsix := six a3.1 h4
      rw [show (6 : ℕ) = 3 + 3 from rfl, Function.iterate_add_apply, h3steps] at hsix
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id] at hsix
      have hright : (Φ s y, Φ (s + 1) y) ∈ dirEdges N.faces := a2.2 ▸ N.succAt_mem a2.1
      -- the corner below on the right
      have e3 : down N c b Φ j (s + 1) (y + 1) = N.succAt (Φ s y) (Φ (s + 1) y) := by
        rcases Nat.eq_zero_or_pos b with hb | hb
        · unfold down
          rw [if_pos (by rw [ht_succ, ht_right]; subst hb; push_cast; omega), add_sub_cancel_right, add_sub_cancel_right]
        · rw [down_old (by rw [ht_succ, ht_right]; omega)]
          exact (right (h.rung (s + 1) y (by rw [ht_right]; omega) (by rw [ht_right]; omega))).2.symm
      set x := N.succAt (Φ s y) (Φ (s + 1) y) with hx
      have hxe : (Φ s y, x) ∈ dirEdges N.faces := N.succAt_mem hright
      have hw : N.succAt (Φ s y) x = N.succAt (Φ (s - 1) y) (Φ s y) :=
        R229o.succAt_inj (N.succAt_mem hxe) k1.rot.1 (by rw [hsix, k1.rot.2])
      refine ⟨?_, ?_⟩
      · rw [e0, e2, e3]; exact ⟨hxe, hw⟩
      · rw [e0, e1, e2]; exact k1

/-! ## The walk along a window, and the faces below it -/

variable {s : ℤ}

theorem path_per (h : Dev N c b Φ l u) (hc : 0 < c) (hb : b ≤ c) (m s : ℤ) :
    path Φ (win c b m) (s + c) = path Φ (win c b m) s := by unfold path; rw [(win_stair hc hb m).per, h.per]

/-- Every slot of a window walk is turned through `turn` faces on the left, all of them on the rungs of the walk. -/
theorem leftTurn (h : Dev N c b Φ l u) (hc : 0 < c) (hb : b ≤ c) (h1 : l ≤ m - c) (h2 : m ≤ u) (s : ℤ) :
    LeftTurn N (path Φ (win c b m)) (turn (win c b m) s) s := by
  obtain ⟨k1, k2⟩ := ht_win (b := b) hc m s
  have hY := win_stair hc hb m
  have e1 := hY.step s
  have e2 := hY.step (s - 1)
  rw [sub_add_cancel] at e2
  obtain ⟨p1, p2⟩ := ht_win (b := b) hc m (s + 1)
  obtain ⟨q1, q2⟩ := ht_win (b := b) hc m (s - 1)
  set y := win c b m s with hy
  obtain ⟨r1, r2, -⟩ := about (h.rung s y (by omega) (by omega))
  have e2' : win c b m (s - 1) = y ∨ win c b m (s - 1) = y - 1 := by omega
  unfold LeftTurn path turn
  rcases e1 with e1 | e1 <;> rcases e2' with e2 | e2 <;> rw [← hy, e1, e2] <;> rw [e1] at p1 p2 <;> rw [e2] at q1 q2
  · have r3 := right (h.rung (s + 1) y (by omega) (by omega))
    rw [show (3 + (y - y) - (y - y)).toNat = 3 by simp]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [r3.2, r1.2, r2.2]
  · have r3 := right (h.rung (s + 1) y (by omega) (by omega))
    have r4 := left (h.rung (s - 1) (y - 1) (by omega) (by omega))
    rw [show (3 + (y - (y - 1)) - (y - y)).toNat = 4 by simp]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [r3.2, r1.2, r2.2, r4.2]
  · rw [show (3 + (y - y) - (y + 1 - y)).toNat = 2 by simp]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [r1.2, r2.2]
  · have r4 := left (h.rung (s - 1) (y - 1) (by omega) (by omega))
    rw [show (3 + (y - (y - 1)) - (y + 1 - y)).toNat = 3 by simp]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [r1.2, r2.2, r4.2]

end Dev

/-- The rungs between two windows are those whose upper end has height in the range between. -/
theorem mem_between_win (hc : 0 < c) {t : Bool} {s y : ℤ} : (t, s, y) ∈ between c (win c b u) (win c b l) ↔
    (0 ≤ s ∧ s < c) ∧ l < ht c b s y ∧ ht c b s y ≤ u := by
  rw [mem_between, win_le_iff hc, lt_win_iff hc]; tauto

/-- **Going down from one window to a lower one.** -/
theorem Bounds.down {A : Finset (Tri n)} (hA : Bounds N c (path Φ (win c b u)) A) (h : Dev N c b Φ l u) (hc : 0 < c)
    (hb : b ≤ c) (hlu : l ≤ u) (hinj : Set.InjOn (rungFace N Φ) (between c (win c b u) (win c b l)))
    (hsub : used N c Φ (win c b u) (win c b l) ⊆ A) :
    Bounds N c (path Φ (win c b l)) (A \ used N c Φ (win c b u) (win c b l)) :=
  hA.sub_rungs (win_stair hc hb u) (win_stair hc hb l) (win_mono hc hlu) h.per
    (fun s y h1 h2 => h.rung s y ((lt_win_iff hc).mp h2) ((win_le_iff hc).mp h1)) hinj hsub

end Chambers.Grow
