import Chambers.Grow.Belt

/-!
# The row of rungs below a window (spec notes/g1-specs/2026-12-16-strip-r1.md, S7 and S8)

The walk through the window `(u − c, u]` and the row of `2 c` triangles below it, on the rungs whose upper end is on the
walk. When the walk satisfies `Walk`, these triangles go to faces of `A` (`fringe_sub`), and the row is a `Belt`: if two
different triangles have the same face, the heights of corresponding corners add up to at most `2 (u − c)`
(`fringe_sum`). So a triangle with a corner at the greatest height `u` shares its face with no other
(`fringe_top`). -/

namespace Chambers.Grow

open Classical PC Chambers.Disc

variable {n c b : ℕ} {N : Net n} {Φ : ℤ → ℤ → Fin n} {u : ℤ} {A : Finset (Tri n)} {Y : ℤ → ℤ}

/-- The corners of the triangles of the rung at `(s, y)`. -/
def pts : Bool × ℤ × ℤ → List (ℤ × ℤ)
  | (true, s, y) => [(s, y), (s + 1, y + 1), (s, y + 1)]
  | (false, s, y) => [(s - 1, y), (s, y), (s, y + 1)]

/-- The column of the upper end of the crossing edge `i`. -/
noncomputable def colUp (Y : ℤ → ℤ) (i : ℤ) : ℤ :=
  if i % 2 = 0 then i / 2 else if Y (i / 2 + 1) = Y (i / 2) then i / 2 else i / 2 + 1

/-- The column of the lower end of the crossing edge `i`. -/
noncomputable def colLo (Y : ℤ → ℤ) (i : ℤ) : ℤ :=
  if i % 2 = 0 then i / 2 else if Y (i / 2 + 1) = Y (i / 2) then i / 2 + 1 else i / 2

/-- The crossing edges `i` and `i + 1` have their upper end in common. -/
def lowThird (Y : ℤ → ℤ) (i : ℤ) : Prop := if i % 2 = 0 then Y (i / 2 + 1) = Y (i / 2) else Y (i / 2 + 1) ≠ Y (i / 2)

theorem colUp_even (s : ℤ) : colUp Y (2 * s) = s := by unfold colUp; rw [if_pos (by omega)]; omega

theorem colLo_even (s : ℤ) : colLo Y (2 * s) = s := by unfold colLo; rw [if_pos (by omega)]; omega

theorem half_odd (s : ℤ) : (2 * s + 1) / 2 = s := by omega

theorem colUp_odd (s : ℤ) : colUp Y (2 * s + 1) = if Y (s + 1) = Y s then s else s + 1 := by
  unfold colUp; rw [if_neg (by omega), half_odd]

theorem colLo_odd (s : ℤ) : colLo Y (2 * s + 1) = if Y (s + 1) = Y s then s + 1 else s := by
  unfold colLo; rw [if_neg (by omega), half_odd]

theorem lowThird_even (s : ℤ) : lowThird Y (2 * s) ↔ Y (s + 1) = Y s := by
  unfold lowThird; rw [if_pos (by omega), show 2 * s / 2 = s by omega]

theorem lowThird_odd (s : ℤ) : lowThird Y (2 * s + 1) ↔ Y (s + 1) ≠ Y s := by
  unfold lowThird; rw [if_neg (by omega), half_odd]

/-- The triangle between the crossing edges `i` and `i + 1`. -/
theorem row_triangle (hst : Stair c b Y) (hR : ∀ s, Rung N Φ s (Y s)) (s : ℤ) :
    (N.faceOf (Φ (colLo Y (2 * s)) (Y (colLo Y (2 * s)) + 1)) (path Φ Y (colUp Y (2 * s))) =
      rungFace N Φ (true, s, Y s)) ∧
    (N.faceOf (Φ (colLo Y (2 * s + 1)) (Y (colLo Y (2 * s + 1)) + 1)) (path Φ Y (colUp Y (2 * s + 1))) =
      rungFace N Φ (false, s + 1, Y (s + 1))) := by
  constructor
  · rw [colLo_even, colUp_even]
    exact (hR s).1.rot.faceOf_rot.trans (hR s).1.faceOf_rot
  · have h2 := (hR (s + 1)).2
    change _ = N.faceOf (Φ (s + 1 - 1) (Y (s + 1))) (Φ (s + 1) (Y (s + 1)))
    rw [add_sub_cancel_right] at h2 ⊢
    rw [colLo_odd, colUp_odd]
    unfold path
    rcases hst.step s with h | h
    · rw [if_pos h, if_pos h]
      rw [h] at h2 ⊢
      exact h2.rot.faceOf_rot.trans h2.faceOf_rot
    · rw [if_neg (by omega), if_neg (by omega)]
      rw [h]

/-- The number of faces at the slot `t` before the first triangle of its rung. -/
noncomputable def lead (Y : ℤ → ℤ) (t : ℤ) : ℕ := if Y (t + 1) = Y t then 1 else 0

/-- The triangles of the row with a corner on the walk at the slot `t` are those turned through there. -/
theorem row_fan (hst : Stair c b Y) (hR : ∀ s, Rung N Φ s (Y s)) {i t : ℤ} (ht : t = colUp Y i ∨ t = colUp Y (i + 1)) :
    ∃ j < turn Y t, i + j = 2 * t + lead Y t ∧
      N.faceOf (Φ (colLo Y i) (Y (colLo Y i) + 1)) (path Φ Y (colUp Y i)) =
        N.faceOf (path Φ Y t) ((N.succAt (path Φ Y t))^[j] (path Φ Y (t + 1))) := by
  have st := hst.step
  have st' : ∀ s, Y s = Y (s - 1) ∨ Y s = Y (s - 1) + 1 := fun s => by
    have := st (s - 1); rwa [sub_add_cancel] at this
  have hlead : ∀ t, (N.succAt (path Φ Y t))^[lead Y t] (path Φ Y (t + 1)) = Φ (t + 1) (Y t + 1) := by
    intro t
    unfold lead path
    rcases st t with h | h
    · have h2 := (hR (t + 1)).2
      rw [add_sub_cancel_right] at h2
      rw [if_pos h, h]
      rw [h] at h2
      exact h2.2
    · rw [if_neg (by omega), h]; rfl
  have e1 : ∀ t, N.faceOf (path Φ Y t) ((N.succAt (path Φ Y t))^[lead Y t] (path Φ Y (t + 1))) =
      rungFace N Φ (true, t, Y t) := fun t => by rw [hlead]; rfl
  have e2 : ∀ t, N.faceOf (path Φ Y t) ((N.succAt (path Φ Y t))^[lead Y t + 1] (path Φ Y (t + 1))) =
      rungFace N Φ (false, t, Y t) := fun t => by
    rw [Function.iterate_succ_apply', hlead, show N.succAt (path Φ Y t) (Φ (t + 1) (Y t + 1)) = _ from (hR t).1.2]
    exact (hR t).2.faceOf_rot
  have hturn : ∀ t, (turn Y t : ℤ) = 2 + lead Y t + (Y t - Y (t - 1)) := fun t => by
    unfold turn lead
    have := st t
    have := st' t
    split_ifs <;> omega
  obtain ⟨s, rfl | rfl⟩ := Belt.even_or i
  · rw [(row_triangle hst hR s).1]
    rw [colUp_even, colUp_odd] at ht
    by_cases hts : t = s
    · subst hts
      exact ⟨lead Y t, by have := hturn t; have := st' t; omega, rfl, (e1 t).symm⟩
    · have h : Y (s + 1) = Y s + 1 := by
        rcases st s with h | h
        · rw [if_pos h] at ht; tauto
        · exact h
      rw [if_neg (by omega)] at ht
      obtain rfl : t = s + 1 := by tauto
      have hturn' := hturn (s + 1)
      rw [add_sub_cancel_right] at hturn'
      refine ⟨lead Y (s + 1) + 2, by omega, by push_cast; ring, ?_⟩
      have h1 : N.succAt (path Φ Y (s + 1)) (Φ (s + 1) (Y (s + 1) + 1)) = Φ s (Y (s + 1)) := by
        have := (hR (s + 1)).2.rot.2; rwa [add_sub_cancel_right] at this
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hlead,
        show N.succAt (path Φ Y (s + 1)) (Φ (s + 1 + 1) (Y (s + 1) + 1)) = _ from (hR (s + 1)).1.2, h1]
      unfold path
      rw [h]
      exact (hR s).1.faceOf_rot.symm
  · rw [(row_triangle hst hR s).2]
    rw [colUp_odd, show 2 * s + 1 + 1 = 2 * (s + 1) by ring, colUp_even] at ht
    by_cases hts : t = s + 1
    · subst hts
      have hturn' := hturn (s + 1)
      rw [add_sub_cancel_right] at hturn'
      exact ⟨lead Y (s + 1) + 1, by have := st s; omega, by push_cast; ring, (e2 (s + 1)).symm⟩
    · have h : Y (s + 1) = Y s := by
        rcases st s with h | h
        · exact h
        · rw [if_neg (by omega)] at ht; tauto
      rw [if_pos h] at ht
      obtain rfl : t = s := by tauto
      have hl : lead Y t = 1 := if_pos h
      refine ⟨0, by have := hturn t; have := st' t; omega, by rw [hl]; push_cast; ring, ?_⟩
      change N.faceOf (Φ (t + 1 - 1) (Y (t + 1))) (Φ (t + 1) (Y (t + 1))) = N.faceOf (Φ t (Y t)) (Φ (t + 1) (Y (t + 1)))
      rw [add_sub_cancel_right, h]

section Row

variable (hc : 0 < c) (hbc : b < c) (hd : Dev N c b Φ (u - c) u)
include hc hbc hd

omit hbc in
theorem row_rung (s : ℤ) : Rung N Φ s (win c b u s) := hd.rung _ _ (ht_win hc u s).1 (ht_win hc u s).2

variable (hc6 : c ≤ 6) (hW : Walk N c (path Φ (win c b u)) A (turn (win c b u)))
include hc6 hW

/-- **The row is a belt.** -/
theorem belt : Belt N c b (fun i => path Φ (win c b u) (colUp (win c b u) i))
    (fun i => Φ (colLo (win c b u) i) (win c b u (colLo (win c b u) i) + 1))
    (fun i => ht c b (colUp (win c b u) i) (win c b u (colUp (win c b u) i)))
    (fun i => ht c b (colLo (win c b u) i) (win c b u (colLo (win c b u) i) + 1)) (lowThird (win c b u)) (u - c) := by
  have hst : Stair c b (win c b u) := win_stair hc hbc.le u
  have hR := row_rung hc hd
  set Y := win c b u with hY
  have hshift : ∀ i, (i + 2 * (c : ℤ)) / 2 = i / 2 + c ∧ (i + 2 * (c : ℤ)) % 2 = i % 2 := fun i => by omega
  have hcol : ∀ i, colUp Y (i + 2 * c) = colUp Y i + c ∧ colLo Y (i + 2 * c) = colLo Y i + c := fun i => by
    obtain ⟨a1, a2⟩ := hshift i
    have a3 : Y (i / 2 + c + 1) = Y (i / 2 + 1) + b := by rw [← hst.per]; congr 1; ring
    unfold colUp colLo
    rw [a1, a2, a3, hst.per]
    simp only [add_left_inj]
    constructor <;> split_ifs <;> ring
  have hr2 : ∀ s, Ccw N (Φ s (Y (s + 1))) (Φ (s + 1) (Y (s + 1))) (Φ (s + 1) (Y (s + 1) + 1)) := fun s => by
    have := (hR (s + 1)).2; rwa [add_sub_cancel_right] at this
  refine ⟨fun i => ?_, fun i => ?_, fun i hL => ?_, fun i hL => ?_, fun s => ?_, fun s => ?_, fun s hL => ?_,
    fun s hL => ?_, fun i => ?_, fun i k hf hp => ?_⟩
  · simp only [(hcol i).1]; exact hd.path_per hc hbc.le u _
  · simp only [(hcol i).2, hst.per]
    rw [show Y (colLo Y i) + (b : ℤ) + 1 = Y (colLo Y i) + 1 + b by ring, hd.per]
  · obtain ⟨s, rfl | rfl⟩ := Belt.even_or i
    · rw [lowThird_even] at hL
      simp only [colUp_even, colUp_odd, colLo_even, colLo_odd, if_pos hL]
      refine ⟨trivial, trivial, ?_⟩
      rw [hL]; exact (hR s).1
    · rw [lowThird_odd] at hL
      have h := (hst.step s).resolve_left hL
      rw [show 2 * s + 1 + 1 = 2 * (s + 1) by ring]
      simp only [colUp_even, colUp_odd, colLo_even, colLo_odd, if_neg hL]
      refine ⟨trivial, trivial, ?_⟩
      have := (hr2 s).rot
      unfold path; rwa [← h]
  · obtain ⟨s, rfl | rfl⟩ := Belt.even_or i
    · rw [lowThird_even] at hL
      have h := (hst.step s).resolve_left hL
      simp only [colUp_even, colUp_odd, colLo_even, colLo_odd, if_neg hL]
      refine ⟨trivial, trivial, ?_⟩
      unfold path; rw [h]; exact (hR s).1
    · rw [lowThird_odd, not_not] at hL
      rw [show 2 * s + 1 + 1 = 2 * (s + 1) by ring]
      simp only [colUp_even, colUp_odd, colLo_even, colLo_odd, if_pos hL]
      refine ⟨trivial, trivial, ?_⟩
      have := hr2 s
      unfold path; rw [hL] at this ⊢; exact this
  · rw [lowThird_odd, lowThird_even]
  · simp only [colUp_even, colLo_even, ht_succ]; ring
  · rw [lowThird_even] at hL
    simp only [colUp_odd, colLo_odd, if_pos hL, ht_succ, ht_right]; rw [hL]; ring
  · rw [lowThird_even] at hL
    have h := (hst.step s).resolve_left hL
    simp only [colUp_odd, colLo_odd, if_neg hL, ht_succ, ht_right]; rw [h, ht_succ]; ring
  · simp only [ht_succ]
    have := (ht_win (b := b) hc u (colLo Y i)).2
    rw [← hY] at this; omega
  · obtain ⟨t, t', h1, h2, h3⟩ : ∃ t t', (t = colUp Y i ∨ t = colUp Y (i + 1)) ∧
        (t' = colUp Y k ∨ t' = colUp Y (k + 1)) ∧ path Φ Y t = path Φ Y t' := by
      rcases hp with h | h | h | h
      · exact ⟨_, _, .inl rfl, .inl rfl, h⟩
      · exact ⟨_, _, .inl rfl, .inr rfl, h⟩
      · exact ⟨_, _, .inr rfl, .inl rfl, h⟩
      · exact ⟨_, _, .inr rfl, .inr rfl, h⟩
    obtain ⟨j, hj, hj1, hj2⟩ := row_fan hst hR h1
    obtain ⟨j', hj', hj1', hj2'⟩ := row_fan hst hR h2
    rw [hj2, hj2'] at hf
    obtain ⟨m, hm⟩ := hW.simple hc6 hc h3
    have ht' : t' = t + m * c := by linarith
    have hY1 := hst.per_mul t m
    have hY2 := hst.per_mul (t + 1) m
    have hl : lead Y t' = lead Y t := by
      unfold lead
      rw [ht', show t + m * (c : ℤ) + 1 = t + 1 + m * c by ring, hY1, hY2]; simp
    have hnext : path Φ Y (t' + 1) = path Φ Y (t + 1) := by
      rw [ht', show t + m * (c : ℤ) + 1 = t + 1 + m * c by ring, per_mul (hd.path_per hc hbc.le u)]
    have htt : turn Y t' = turn Y t := by
      unfold turn
      rw [ht', show t + m * (c : ℤ) + 1 = t + 1 + m * c by ring, show t + m * (c : ℤ) - 1 = t - 1 + m * c by ring,
        hst.per_mul, hst.per_mul, hst.per_mul]
      congr 1; ring
    rw [← h3, hnext] at hf
    have he := hW.bounds.edge t
    have hlt : turn Y t < (linkOf N.faces (path Φ Y t)).length := by
      have := three_le_link (N := N) (path Φ Y t)
      have := hW.le_four t
      rcases hW.flat t with h5 | h5 <;> omega
    have := iterate_inj he (by omega) (by omega) (faceOf_inj (iterate_dir he j) (iterate_dir he j') hf)
    subst this
    rw [hl, ht'] at hj1'
    exact ⟨m, by linarith⟩

omit hW hd hc6 in
/-- The index of a triangle of the row between the crossing edges. -/
theorem corner_pts (hR : ∀ s, Rung N Φ s (win c b u s)) (t : Bool) (s : ℤ) :
    ∃ i, i = 2 * s - (if t then 0 else 1) ∧
      N.faceOf (Φ (colLo (win c b u) i) (win c b u (colLo (win c b u) i) + 1))
          (path Φ (win c b u) (colUp (win c b u) i)) = rungFace N Φ (t, s, win c b u s) ∧
      ∀ z ∈ pts (t, s, win c b u s), Belt.Corner (fun i => path Φ (win c b u) (colUp (win c b u) i))
        (fun i => Φ (colLo (win c b u) i) (win c b u (colLo (win c b u) i) + 1))
        (fun i => ht c b (colUp (win c b u) i) (win c b u (colUp (win c b u) i)))
        (fun i => ht c b (colLo (win c b u) i) (win c b u (colLo (win c b u) i) + 1)) i
        (Φ z.1 z.2) (ht c b z.1 z.2) := by
  have hst : Stair c b (win c b u) := win_stair hc hbc.le u
  set Y := win c b u with hY
  cases t
  · refine ⟨2 * (s - 1) + 1, by simp only [Bool.false_eq_true, if_false]; ring, ?_, ?_⟩
    · have := (row_triangle hst hR (s - 1)).2; rwa [sub_add_cancel] at this
    · intro z hz
      unfold Belt.Corner
      rw [show 2 * (s - 1) + 1 + 1 = 2 * s by ring]
      simp only [colUp_even, colUp_odd, colLo_even, colLo_odd, sub_add_cancel, path]
      simp only [pts, List.mem_cons, List.not_mem_nil, or_false] at hz
      have h := hst.step (s - 1)
      rw [sub_add_cancel] at h
      rcases hz with rfl | rfl | rfl
      · rcases h with h | h
        · left; rw [if_pos h, h]; exact ⟨rfl, rfl⟩
        · right; left; rw [if_neg (by omega), h]; exact ⟨rfl, rfl⟩
      · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      · exact .inr (.inr (.inr ⟨rfl, rfl⟩))
  · refine ⟨2 * s, by simp, (row_triangle hst hR s).1, ?_⟩
    intro z hz
    unfold Belt.Corner
    simp only [colUp_even, colUp_odd, colLo_even, colLo_odd, path]
    simp only [pts, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact .inl ⟨rfl, rfl⟩
    · rcases hst.step s with h | h
      · right; right; right; rw [if_pos h, h]; exact ⟨rfl, rfl⟩
      · right; right; left; rw [if_neg (by omega), h]; exact ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)

/-- **The fold is low.** Two triangles of the row with the same face are equal modulo the period, or the heights of
corresponding corners add up to at most `2 (u − c)`. -/
theorem fringe_sum {t t' : Bool} {s y s' y' : ℤ} (h1 : u - c < ht c b s y) (h2 : ht c b s y ≤ u)
    (h1' : u - c < ht c b s' y') (h2' : ht c b s' y' ≤ u) (hf : rungFace N Φ (t, s, y) = rungFace N Φ (t', s', y')) :
    (t = t' ∧ ∃ m : ℤ, s' = s + m * c ∧ y' = y + m * b) ∨ ∀ z ∈ pts (t, s, y), ∀ z' ∈ pts (t', s', y'),
      Φ z.1 z.2 = Φ z'.1 z'.2 → ht c b z.1 z.2 + ht c b z'.1 z'.2 ≤ 2 * (u - c) := by
  obtain rfl := win_eq hc h1 h2
  obtain rfl := win_eq hc h1' h2'
  have hB := belt hc hbc hd hc6 hW
  have hR := row_rung hc hd
  obtain ⟨i, hi, hi1, hi2⟩ := corner_pts hc hbc hR t s
  obtain ⟨k, hk, hk1, hk2⟩ := corner_pts hc hbc hR t' s'
  by_cases hm : 2 * (c : ℤ) ∣ k - i
  · left
    obtain ⟨m, hm⟩ := hm
    rw [hi, hk] at hm
    have hpar : ∃ x, (c : ℤ) * m = x := ⟨_, rfl⟩
    obtain ⟨x, hx⟩ := hpar
    rw [mul_assoc, hx] at hm
    have : t = t' ∧ s' = s + x := by cases t <;> cases t' <;> simp at hm ⊢ <;> omega
    refine ⟨this.1, m, by rw [this.2, ← hx]; ring, ?_⟩
    rw [this.2, ← hx, mul_comm, (win_stair hc hbc.le u).per_mul]
  · right
    intro z hz z' hz' he
    have e2 := hk2 z' hz'
    rw [← he] at e2
    exact hB.sum_le hc hm (by rw [hi1, hk1, hf]) (hi2 z hz) e2

/-- The triangles of the row go to faces of `A`. -/
theorem fringe_sub : used N c Φ (win c b u) (win c b (u - c)) ⊆ A := by
  have hst : Stair c b (win c b u) := win_stair hc hbc.le u
  have hR := row_rung hc hd
  intro f hf
  obtain ⟨t, s, y, h1, h2, rfl⟩ := (mem_used_win hc hbc.le hd.per).mp hf
  obtain rfl := win_eq hc h1 h2
  obtain ⟨i, hi, hi1, -⟩ := corner_pts hc hbc hR t s
  obtain ⟨j, hj, -, hj2⟩ := row_fan hst hR (i := i) (.inl rfl)
  rw [← hi1, hj2]
  exact hW.fan hc6 hc _ j hj

/-- A triangle of the row with its upper end at the greatest height `u` has the same face as another triangle of the row
only if they are equal modulo the period. -/
theorem fringe_top {t t' : Bool} {s y s' y' : ℤ} (h2 : ht c b s y = u) (h1' : u - c < ht c b s' y')
    (h2' : ht c b s' y' ≤ u) (hf : rungFace N Φ (t, s, y) = rungFace N Φ (t', s', y')) :
    t = t' ∧ ∃ m : ℤ, s' = s + m * c ∧ y' = y + m * b := by
  rcases fringe_sum hc hbc hd hc6 hW (by omega) h2.le h1' h2' hf with h | h
  · exact h
  · exfalso
    have hz : (s, y) ∈ pts (t, s, y) := by cases t <;> simp [pts]
    have hv : Φ s y ∈ (rungFace N Φ (t', s', y')).verts := by
      rw [← hf]
      have := rungFace_verts (hd.rung s y (by omega) (by omega))
      cases t
      · rw [this.2]; simp
      · rw [this.1]; simp
    have hv' := rungFace_verts (hd.rung s' y' (by omega) (by omega))
    have hb' : (b : ℤ) ≤ c := by omega
    obtain ⟨z', hz', he, hlow⟩ : ∃ z' ∈ pts (t', s', y'), Φ s y = Φ z'.1 z'.2 ∧
        ht c b s' y' - c ≤ ht c b z'.1 z'.2 := by
      cases t'
      · rw [hv'.2] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with h | h | h
        · exact ⟨(s' - 1, y'), by simp [pts], h, by simp only [ht_left]; omega⟩
        · exact ⟨(s', y'), by simp [pts], h, by change _ ≤ ht c b s' y'; omega⟩
        · exact ⟨(s', y' + 1), by simp [pts], h, by simp only [ht_succ]; omega⟩
      · rw [hv'.1] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with h | h | h
        · exact ⟨(s', y'), by simp [pts], h, by change _ ≤ ht c b s' y'; omega⟩
        · exact ⟨(s' + 1, y' + 1), by simp [pts], h, by simp only [ht_succ, ht_right]; omega⟩
        · exact ⟨(s', y' + 1), by simp [pts], h, by simp only [ht_succ]; omega⟩
    have := h (s, y) hz z' hz' he
    simp only at this
    omega

end Row

end Chambers.Grow
