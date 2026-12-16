import Chambers.Grow.Pattern

/-!
# The band below a walk, and one move (spec notes/g1-specs/2026-12-16-growth-r1.md, L6)

Lattice points are `(s, y)`, column `s` and depth `y`; the period is `(c, b)`. A path takes the depth `Y s` in the
column `s`, and goes from a column to the next by `0` or `1`. The depth grows to the left of the path. Between a path
`Y₀` and a path `Y ≥ Y₀` lie the *rungs* `(s, y)–(s, y + 1)`, `Y₀ s ≤ y < Y s`, each the common edge of the two
triangles `(s, y), (s + 1, y + 1), (s, y + 1)` and `(s − 1, y), (s, y), (s, y + 1)`. A `Band` sends the lattice points
between the paths to vertices, the triangles to faces of `A₀`, and `A` is the set of the other faces of `A₀`; it lies
to the left of the lower path. The height of `(s, y)` is `b s − c y`. -/

namespace Chambers.Grow

open Classical PC Chambers.Disc

variable {n c b : ℕ} {N : Net n} {ρ : ℤ → Fin n} {A A₀ : Finset (Tri n)} {Y Y₀ : ℤ → ℤ} {Φ : ℤ → ℤ → Fin n} {s : ℤ}

/-- `Y` is a lattice path of period `(c, b)`. -/
structure Stair (c b : ℕ) (Y : ℤ → ℤ) : Prop where
  step : ∀ s, Y (s + 1) = Y s ∨ Y (s + 1) = Y s + 1
  per : ∀ s, Y (s + c) = Y s + b

/-- The number of lattice triangles at `(s, Y s)` on the left of the path: 2 at a local maximum of height, 4 at a
local minimum, 3 elsewhere. -/
def turn (Y : ℤ → ℤ) (s : ℤ) : ℕ := (3 + (Y s - Y (s - 1)) - (Y (s + 1) - Y s)).toNat

/-- The `k` faces on the left at the slot `s` lead from the next vertex to the previous one. -/
def LeftTurn (N : Net n) (ρ : ℤ → Fin n) (k : ℕ) (s : ℤ) : Prop := (N.succAt (ρ s))^[k] (ρ (s + 1)) = ρ (s - 1)

/-- The `m` faces on the right at the slot `s` lead from the previous vertex to the next one, and are off `A`. -/
def RightTurn (N : Net n) (ρ : ℤ → Fin n) (A : Finset (Tri n)) (m : ℕ) (s : ℤ) : Prop :=
  (N.succAt (ρ s))^[m] (ρ (s - 1)) = ρ (s + 1) ∧ ∀ j < m, N.faceOf (ρ s) ((N.succAt (ρ s))^[j] (ρ (s - 1))) ∉ A

/-- The walk along the path `Y`. -/
def path (Φ : ℤ → ℤ → Fin n) (Y : ℤ → ℤ) : ℤ → Fin n := fun s => Φ s (Y s)

/-- The band between the paths `Y₀` and `Y`, started at the walk `ρ`; `A` is the set of the faces of `A₀` not yet
used. -/
structure Band (N : Net n) (c b : ℕ) (ρ : ℤ → Fin n) (Y₀ : ℤ → ℤ) (A₀ : Finset (Tri n)) (Φ : ℤ → ℤ → Fin n) (Y : ℤ → ℤ)
    (A : Finset (Tri n)) : Prop where
  stair₀ : Stair c b Y₀
  stair : Stair c b Y
  ge : ∀ s, Y₀ s ≤ Y s
  per : ∀ s y, Φ (s + c) (y + b) = Φ s y
  anchor : ∀ s, Φ s (Y₀ s) = ρ s
  bounds : Bounds N c (path Φ Y) A
  sub : A ⊆ A₀
  up : ∀ s y, Y₀ s ≤ y → y < Y s → (Φ s y, Φ (s + 1) (y + 1)) ∈ dirEdges N.faces ∧
    N.succAt (Φ s y) (Φ (s + 1) (y + 1)) = Φ s (y + 1) ∧ N.faceOf (Φ s y) (Φ (s + 1) (y + 1)) ∈ A₀ \ A
  down : ∀ s y, Y₀ s ≤ y → y < Y s → (Φ (s - 1) y, Φ s y) ∈ dirEdges N.faces ∧
    N.succAt (Φ (s - 1) y) (Φ s y) = Φ s (y + 1) ∧ N.faceOf (Φ (s - 1) y) (Φ s y) ∈ A₀ \ A
  area : (A.card : ℤ) + 2 * ∑ i ∈ Finset.range c, (Y i - Y₀ i) = A₀.card
  onto : ∀ f ∈ A₀ \ A, ∃ s y, Y₀ s ≤ y ∧ y < Y s ∧
    (N.faceOf (Φ s y) (Φ (s + 1) (y + 1)) = f ∨ N.faceOf (Φ (s - 1) y) (Φ s y) = f)
  turns : ∀ s, LeftTurn N (path Φ Y) (turn Y s) s ∨ RightTurn N (path Φ Y) A (6 - turn Y s) s

theorem Stair.per_mul (h : Stair c b Y) (s m : ℤ) : Y (s + m * c) = Y s + m * b := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih => rw [show s + ((m : ℤ) + 1) * c = s + m * c + c by ring, h.per, ih]; ring
  | pred m ih =>
    have := h.per (s + (-(m : ℤ) - 1) * c)
    rw [show s + (-(m : ℤ) - 1) * c + c = s + -(m : ℤ) * c by ring, ih] at this
    linarith

theorem winding_congr {d : ℕ} {r : Fin d → Fin n} {P Q : Tri n → ℤ} (h : N.IsWinding r P)
    (hPQ : ∀ f ∈ N.faces, P f = Q f) :
    N.IsWinding r Q := fun e => by
  rw [← h e]
  exact Finset.sum_congr rfl fun f hf => by rw [hPQ f (List.mem_toFinset.mp hf)]

/-- A face on the left of `v → x` determines `x`. -/
theorem faceOf_inj {v x y : Fin n} (hx : (v, x) ∈ dirEdges N.faces) (hy : (v, y) ∈ dirEdges N.faces)
    (h : N.faceOf v x = N.faceOf v y) : x = y := by
  have e1 := (N.faceOf_spec hx).2
  have e2 := (N.faceOf_spec hy).2
  rw [h] at e1
  have hd := N.distinct _ (N.faceOf_spec hy).1
  generalize N.faceOf v y = f at e1 e2 hd
  obtain ⟨p, q, r⟩ := f
  simp only [Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at e1 e2 hd
  grind

/-- The values of a pushed walk at and beside a moved slot. -/
theorem push_at (h : ∀ t, ρ (t + c) = ρ t) (hc : 2 ≤ c) {w : Fin n} {t : ℤ} (ht : (c : ℤ) ∣ t - s) :
    push c ρ s w t = w ∧ push c ρ s w (t - 1) = ρ (s - 1) ∧ push c ρ s w (t + 1) = ρ (s + 1) ∧ ρ t = ρ s ∧
      ρ (t - 1) = ρ (s - 1) ∧ ρ (t + 1) = ρ (s + 1) := by
  obtain ⟨m, hm⟩ := ht
  have hnd : ¬ (c : ℤ) ∣ 1 := fun h' => by have := Int.le_of_dvd one_pos h'; omega
  have e : ∀ u, ρ (t + u) = ρ (s + u) := fun u => by rw [← per_mul h (s + u) m]; congr 1; linarith
  have e1 : ρ (t - 1) = ρ (s - 1) := e (-1)
  refine ⟨if_pos ⟨m, hm⟩, ?_, ?_, by simpa using e 0, e1, e 1⟩
  · rw [push_of_not, e1]
    rw [show t - 1 - s = c * m - 1 by linarith]
    exact fun h' => hnd ((dvd_sub_right (Dvd.intro _ rfl)).mp h')
  · rw [push_of_not, e 1]
    rw [show t + 1 - s = c * m + 1 by linarith]
    exact fun h' => hnd ((dvd_add_right (Dvd.intro _ rfl)).mp h')

theorem push_edge (h : ∀ t, ρ (t + c) = ρ t) (hc : 2 ≤ c) {w : Fin n} (he : ∀ t, (ρ t, ρ (t + 1)) ∈ dirEdges N.faces)
    (h1 : (ρ (s - 1), w) ∈ dirEdges N.faces) (h2 : (w, ρ (s + 1)) ∈ dirEdges N.faces) (t : ℤ) :
    (push c ρ s w t, push c ρ s w (t + 1)) ∈ dirEdges N.faces := by
  by_cases ha : (c : ℤ) ∣ t - s
  · obtain ⟨e1, -, e2, -⟩ := push_at h hc (w := w) ha
    rwa [e1, e2]
  · by_cases hb : (c : ℤ) ∣ t + 1 - s
    · obtain ⟨e1, e2, -⟩ := push_at h hc (w := w) hb
      rw [add_sub_cancel_right] at e2
      rwa [e1, e2]
    · rw [push_of_not ha, push_of_not hb]; exact he t

/-- Folding a walk over the two faces at a slot with two faces on the left. -/
theorem Bounds.fold (h : Bounds N c ρ A) (hc : 2 ≤ c) (ht : LeftTurn N ρ 2 s) (h1 : N.faceOf (ρ s) (ρ (s + 1)) ∈ A)
    (h2 : N.faceOf (ρ (s - 1)) (ρ s) ∈ A) :
    Bounds N c (push c ρ s (apex N ρ s)) ((A.erase (N.faceOf (ρ s) (ρ (s + 1)))).erase (N.faceOf (ρ (s - 1)) (ρ s))) ∧
      N.faceOf (ρ s) (ρ (s + 1)) ≠ N.faceOf (ρ (s - 1)) (ρ s) := by
  have hw : (ρ s, apex N ρ s) ∈ dirEdges N.faces := N.succAt_mem (h.edge s)
  have ht' : N.succAt (ρ s) (apex N ρ s) = ρ (s - 1) := ht
  have e2 : N.faceOf (ρ (s - 1)) (ρ s) = N.faceOf (ρ s) (apex N ρ s) := by rw [← ht']; exact faceOf_last hw
  have hP := h.pushed.push hc ⟨s, rfl⟩ hw (h.edge s) (.inr ⟨hw, ht'⟩) (.inr ⟨h.edge s, rfl⟩)
    (.inr (.inl (ne_of_dir (dir_next (h.edge s)))))
  have hne : N.faceOf (ρ s) (ρ (s + 1)) ≠ N.faceOf (ρ (s - 1)) (ρ s) := fun he => by
    rw [e2] at he
    exact ne_of_dir (dir_next (h.edge s)) (faceOf_inj (h.edge s) hw he)
  refine ⟨⟨hP.per, fun t => ?_, fun f hf => h.sub f (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hf)),
    winding_congr hP.wind fun f hf => ?_⟩, hne⟩
  · refine push_edge h.per hc h.edge ?_ (N.dirEdges_symm _ (dir_next (h.edge s))) t
    rw [← ht']
    exact N.dirEdges_symm _ (dir_next hw)
  · have a1 := R183.positive_match_indicator (N.faceOf_spec hw).1 (faceMatch_faceOf hw) f hf
    have a2 := R183.positive_match_indicator (N.faceOf_spec (h.edge s)).1 (faceMatch_faceOf (h.edge s)) f hf
    rw [ht'] at a1
    change (if f ∈ A then (1 : ℤ) else 0) - (0 + faceMatch (ρ s, apex N ρ s, ρ (s - 1)) f +
      faceMatch (ρ s, ρ (s + 1), apex N ρ s) f) = _
    rw [a1, show faceMatch (ρ s, ρ (s + 1), apex N ρ s) f = _ from a2, ← e2]
    simp only [Finset.mem_erase]
    by_cases k1 : f = N.faceOf (ρ s) (ρ (s + 1)) <;> by_cases k2 : f = N.faceOf (ρ (s - 1)) (ρ s)
    · exact absurd (k1.symm.trans k2) hne
    · subst k1; simp [h1, hne]
    · subst k2; simp [h2, hne.symm]
    · simp [k1, k2]

/-! ## The move -/

theorem Band.path_per (h : Band N c b ρ Y₀ A₀ Φ Y A) (t : ℤ) : path Φ Y (t + c) = path Φ Y t := h.bounds.per t

/-- The map `Φ` with the new vertex `w` below the slots congruent to `s`. -/
def ext (c : ℕ) (Φ : ℤ → ℤ → Fin n) (Y : ℤ → ℤ) (s : ℤ) (w : Fin n) : ℤ → ℤ → Fin n := fun t y =>
  if (c : ℤ) ∣ t - s ∧ y = Y t + 1 then w else Φ t y

/-- The path `Y` lowered by one step at the slots congruent to `s`. -/
def lower (c : ℕ) (Y : ℤ → ℤ) (s : ℤ) : ℤ → ℤ := fun t => if (c : ℤ) ∣ t - s then Y t + 1 else Y t

theorem path_lower {w : Fin n} : path (ext c Φ Y s w) (lower c Y s) = push c (path Φ Y) s w := by
  funext t
  unfold path ext lower push
  by_cases h : (c : ℤ) ∣ t - s
  · simp [h]
  · simp [h]

theorem ext_old {w : Fin n} {t y : ℤ} (h : y ≤ Y t) : ext c Φ Y s w t y = Φ t y :=
  if_neg fun h' => by omega

theorem sum_lower (hc : 0 < c) : ∑ i ∈ Finset.range c, (lower c Y s i - Y₀ i) =
    ∑ i ∈ Finset.range c, (Y i - Y₀ i) + 1 := by
  obtain ⟨i, m, him⟩ := exists_slot_mod hc s
  have h1 : ∀ j ∈ Finset.range c, lower c Y s j - Y₀ j = (Y j - Y₀ j) + if j = i.val then 1 else 0 := by
    intro j hj
    have hj := Finset.mem_range.mp hj
    have hi := i.isLt
    unfold lower
    by_cases h : j = i.val
    · rw [if_pos h, if_pos ⟨-m, by rw [h, him]; ring⟩]; ring
    · rw [if_neg h, if_neg]
      · ring
      · rintro ⟨q, hq⟩
        rw [him] at hq
        have h2 : (j : ℤ) - i.val = c * (q + m) := by linear_combination hq
        have h3 : q + m = 0 := by
          by_contra h0
          rcases lt_or_gt_of_ne h0 with h' | h' <;> nlinarith
        rw [h3] at h2; omega
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq' , if_pos (Finset.mem_range.mpr i.isLt)]

/-- **The move.** At a local maximum `s` of height with two faces on the left, both faces in `A`, the path goes down
by one step. -/
theorem Band.move (h : Band N c b ρ Y₀ A₀ Φ Y A) (hc : 3 ≤ c) (hs0 : Y (s - 1) = Y s) (hs1 : Y (s + 1) = Y s + 1)
    (ht : LeftTurn N (path Φ Y) 2 s) (h1 : N.faceOf (path Φ Y s) (path Φ Y (s + 1)) ∈ A)
    (h2 : N.faceOf (path Φ Y (s - 1)) (path Φ Y s) ∈ A) :
    ∃ Φ' Y' A', Band N c b ρ Y₀ A₀ Φ' Y' A' ∧ A'.card < A.card := by
  set P := path Φ Y with hP
  set w := apex N P s with hw
  set g₁ := N.faceOf (P s) (P (s + 1)) with hg₁
  set g₂ := N.faceOf (P (s - 1)) (P s) with hg₂
  obtain ⟨hB, hne⟩ := h.bounds.fold (by omega) ht h1 h2
  have hPs : P s = Φ s (Y s) := rfl
  have hPn : P (s + 1) = Φ (s + 1) (Y s + 1) := by rw [hP, path, hs1]
  have hPp : P (s - 1) = Φ (s - 1) (Y s) := by rw [hP, path, hs0]
  have hE := h.bounds.edge s
  have hE' := h.bounds.edge (s - 1)
  rw [sub_add_cancel] at hE'
  have hwe : (P s, w) ∈ dirEdges N.faces := N.succAt_mem hE
  have hww : N.succAt (P s) w = P (s - 1) := ht
  have hwp : N.succAt (P (s - 1)) (P s) = w := by rw [← hww]; exact succAt_last hwe
  have hcard : ((A.erase g₁).erase g₂).card + 2 = A.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, h2⟩), Finset.card_erase_of_mem h1]
    have : 1 < A.card := Finset.one_lt_card.mpr ⟨g₁, h1, g₂, h2, hne⟩
    omega
  have hsubA : (A.erase g₁).erase g₂ ⊆ A := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hnew : ∀ {t}, (c : ℤ) ∣ t - s → Φ t (Y t) = P s ∧ Φ (t + 1) (Y t + 1) = P (s + 1) ∧ Φ (t - 1) (Y t) = P (s - 1) ∧
      ext c Φ Y s w t (Y t + 1) = w := by
    rintro t ⟨m, hm⟩
    obtain rfl : t = s + m * c := by linarith
    have hΦ : ∀ u y, Φ (u + m * c) (y + m * b) = Φ u y := by
      intro u y
      clear hm
      induction m using Int.induction_on with
      | zero => simp
      | succ m ih => rw [← ih, ← h.per (u + m * c)]; congr 1 <;> ring
      | pred m ih => rw [← ih, ← h.per (u + (-(m : ℤ) - 1) * c)]; congr 1 <;> ring
    rw [h.stair.per_mul, hPs, hPn, hPp]
    refine ⟨hΦ _ _, ?_, ?_, if_pos ⟨⟨m, hm⟩, by rw [h.stair.per_mul]⟩⟩
    · rw [← hΦ (s + 1) (Y s + 1)]; congr 1 <;> ring
    · rw [← hΦ (s - 1) (Y s)]; congr 1; ring
  have hstep : ∀ t, Y (t + 1) = Y t ∨ Y (t + 1) = Y t + 1 := h.stair.step
  have hstep' : ∀ t, Y t = Y (t - 1) ∨ Y t = Y (t - 1) + 1 := fun t => by
    have := hstep (t - 1); rwa [sub_add_cancel] at this
  have hYs : ∀ {t}, (c : ℤ) ∣ t - s → Y (t - 1) = Y t ∧ Y (t + 1) = Y t + 1 := by
    rintro t ⟨m, hm⟩
    obtain rfl : t = s + m * c := by linarith
    have e1 := h.stair.per_mul s m
    have e2 := h.stair.per_mul (s - 1) m
    have e3 := h.stair.per_mul (s + 1) m
    rw [show s - 1 + m * (c : ℤ) = s + m * c - 1 by ring] at e2
    rw [show s + 1 + m * (c : ℤ) = s + m * c + 1 by ring] at e3
    constructor <;> linarith
  have hd1 : ∀ {t : ℤ}, (c : ℤ) ∣ t - s → ¬ (c : ℤ) ∣ t + 1 - s := fun {t} h0 h3 => by
    have := Int.dvd_sub h3 h0
    rw [show t + 1 - s - (t - s) = 1 by ring] at this
    have := Int.le_of_dvd one_pos this; omega
  have hd1' : ∀ {t : ℤ}, (c : ℤ) ∣ t - s → ¬ (c : ℤ) ∣ t - 1 - s := fun {t} h0 h3 => by
    have := hd1 h3; rw [sub_add_cancel] at this; exact this h0
  have hd2 : ∀ {t : ℤ}, (c : ℤ) ∣ t - 1 - s → ¬ (c : ℤ) ∣ t + 1 - s := fun {t} h0 h3 => by
    have := Int.dvd_sub h3 h0
    rw [show t + 1 - s - (t - 1 - s) = 2 by ring] at this
    have := Int.le_of_dvd two_pos this; omega
  have hg₁A : g₁ ∈ A₀ \ ((A.erase g₁).erase g₂) := Finset.mem_sdiff.mpr ⟨h.sub h1, by simp⟩
  have hg₂A : g₂ ∈ A₀ \ ((A.erase g₁).erase g₂) := Finset.mem_sdiff.mpr ⟨h.sub h2, by simp⟩
  have hgrow : A₀ \ A ⊆ A₀ \ ((A.erase g₁).erase g₂) := Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hsubA
  refine ⟨ext c Φ Y s w, lower c Y s, (A.erase g₁).erase g₂, ⟨h.stair₀, ⟨fun t => ?_, fun t => ?_⟩, fun t => ?_,
    fun t y => ?_, fun t => ?_, ?_, hsubA.trans h.sub, fun t y h3 h4 => ?_, fun t y h3 h4 => ?_, ?_, fun f hf => ?_,
    fun t => ?_⟩, by omega⟩
  · -- steps
    unfold lower
    by_cases ha : (c : ℤ) ∣ t - s
    · rw [if_pos ha, if_neg (hd1 ha)]; exact .inl (hYs ha).2
    · by_cases ha' : (c : ℤ) ∣ t + 1 - s
      · have := (hYs ha').1
        rw [add_sub_cancel_right] at this
        rw [if_neg ha, if_pos ha']; exact .inr (by rw [this])
      · rw [if_neg ha, if_neg ha']; exact hstep t
  · -- period
    unfold lower
    have : (c : ℤ) ∣ t + c - s ↔ (c : ℤ) ∣ t - s := by
      rw [show t + c - s = t - s + c by ring]; exact dvd_add_self_right
    simp only [this, h.stair.per]
    split_ifs <;> ring
  · have := h.ge t; unfold lower; split_ifs <;> omega
  · have : (c : ℤ) ∣ t + c - s ↔ (c : ℤ) ∣ t - s := by
      rw [show t + c - s = t - s + c by ring]; exact dvd_add_self_right
    have h5 : y + b = Y t + b + 1 ↔ y = Y t + 1 := by constructor <;> intro <;> omega
    simp only [ext, this, h.stair.per, h.per, h5]
  · rw [ext_old (h.ge t), h.anchor]
  · rw [path_lower]; exact hB
  · -- the first triangle of a rung
    have e1 : ext c Φ Y s w t y = Φ t y := by
      refine ext_old ?_
      unfold lower at h4; split_ifs at h4 <;> omega
    by_cases hold : y < Y t
    · have e2 : ext c Φ Y s w (t + 1) (y + 1) = Φ (t + 1) (y + 1) := ext_old (by have := hstep t; omega)
      have e3 : ext c Φ Y s w t (y + 1) = Φ t (y + 1) := ext_old (by omega)
      obtain ⟨a1, a2, a3⟩ := h.up t y h3 hold
      rw [e1, e2, e3]
      exact ⟨a1, a2, hgrow a3⟩
    · have ha : (c : ℤ) ∣ t - s := by by_contra ha; unfold lower at h4; rw [if_neg ha] at h4; omega
      have hy : y = Y t := by unfold lower at h4; rw [if_pos ha] at h4; omega
      subst hy
      obtain ⟨b1, b2, b3, b4⟩ := hnew ha
      have e2 : ext c Φ Y s w (t + 1) (Y t + 1) = Φ (t + 1) (Y t + 1) := ext_old (by rw [(hYs ha).2])
      rw [e1, e2, b1, b2, b4]
      exact ⟨hE, rfl, hg₁A⟩
  · -- the second triangle of a rung
    have e1 : ext c Φ Y s w t y = Φ t y := by
      refine ext_old ?_
      unfold lower at h4; split_ifs at h4 <;> omega
    by_cases hold : y < Y t
    · have e2 : ext c Φ Y s w (t - 1) y = Φ (t - 1) y := ext_old (by have := hstep' t; omega)
      have e3 : ext c Φ Y s w t (y + 1) = Φ t (y + 1) := ext_old (by omega)
      obtain ⟨a1, a2, a3⟩ := h.down t y h3 hold
      rw [e1, e2, e3]
      exact ⟨a1, a2, hgrow a3⟩
    · have ha : (c : ℤ) ∣ t - s := by by_contra ha; unfold lower at h4; rw [if_neg ha] at h4; omega
      have hy : y = Y t := by unfold lower at h4; rw [if_pos ha] at h4; omega
      subst hy
      obtain ⟨b1, b2, b3, b4⟩ := hnew ha
      have e2 : ext c Φ Y s w (t - 1) (Y t) = Φ (t - 1) (Y t) := ext_old (by rw [(hYs ha).1])
      rw [e1, e2, b1, b3, b4]
      exact ⟨hE', hwp, hg₂A⟩
  · -- area
    rw [sum_lower (by omega)]
    have := h.area
    push_cast at this ⊢
    omega
  · -- every used face is on a rung
    by_cases hfA : f ∈ A
    · have hf' : f = g₁ ∨ f = g₂ := by
        have := (Finset.mem_sdiff.mp hf).2
        simp only [Finset.mem_erase, not_and] at this
        by_contra hcon
        push Not at hcon
        exact this hcon.2 hcon.1 hfA
      have hds : (c : ℤ) ∣ s - s := by simp
      obtain ⟨b1, b2, b3, b4⟩ := hnew hds
      have e0 : ext c Φ Y s w s (Y s) = P s := by rw [ext_old le_rfl, b1]
      refine ⟨s, Y s, h.ge s, by unfold lower; rw [if_pos hds]; omega, ?_⟩
      rcases hf' with rfl | rfl
      · left; rw [e0, ext_old (by rw [hs1]), b2]
      · right; rw [e0, ext_old (by rw [hs0]), b3]
    · obtain ⟨t, y, a1, a2, a3⟩ := h.onto f (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hf).1, hfA⟩)
      refine ⟨t, y, a1, by unfold lower; split_ifs <;> omega, ?_⟩
      rw [ext_old a2.le, ext_old (by have := hstep t; omega), ext_old (by have := hstep' t; omega)]
      exact a3
  · -- turns
    rw [path_lower, ← hP]
    have hper : ∀ t, P (t + c) = P t := h.bounds.per
    have hg₁' : g₁ ∉ (A.erase g₁).erase g₂ := by simp
    have hg₂' : g₂ ∉ (A.erase g₁).erase g₂ := by simp
    have hg₂e : N.faceOf (P s) w = g₂ := by rw [hg₂, ← hww]; exact (faceOf_last hwe).symm
    by_cases h0 : (c : ℤ) ∣ t - s
    · obtain ⟨p1, p2, p3, -⟩ := push_at hper (by omega) (w := w) h0
      have htn : turn (lower c Y s) t = 4 := by
        unfold turn lower
        rw [if_pos h0, if_neg (hd1' h0), if_neg (hd1 h0), (hYs h0).1, (hYs h0).2]
        ring_nf; rfl
      right
      rw [htn]
      unfold RightTurn
      rw [p1, p2, p3]
      have q1 : N.succAt w (P (s - 1)) = P s := by rw [← hww]; exact succAt_next hwe
      have q2 : N.succAt w (P s) = P (s + 1) := succAt_last hE
      refine ⟨by rw [← q2, ← q1]; rfl, fun j hj => ?_⟩
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · have : N.faceOf w (P (s - 1)) = g₂ := by rw [← hg₂e, ← hww]; exact faceOf_next hwe
        rw [Function.iterate_zero_apply, this]; exact hg₂'
      · have : N.faceOf w (P s) = g₁ := faceOf_last hE
        rw [Function.iterate_one, q1, this]; exact hg₁'
    by_cases h1p : (c : ℤ) ∣ t - 1 - s
    · obtain ⟨p1, -, -, e1, -, e2⟩ := push_at hper (by omega) (w := w) h1p
      rw [sub_add_cancel] at e2
      have hn := hd2 h1p
      have hY1 := (hYs h1p).2
      rw [sub_add_cancel] at hY1
      have hY2 := hstep t
      obtain ⟨k, hk1, hk2⟩ : ∃ k, turn Y t = k + 1 ∧ turn (lower c Y s) t = k := by
        refine ⟨turn (lower c Y s) t, ?_, rfl⟩
        unfold turn lower
        rw [if_neg h0, if_pos h1p, if_neg hn]
        omega
      have hk6 : k + 1 ≤ 6 := by rw [← hk1]; unfold turn; omega
      have q1 : N.succAt (P t) w = P (t - 1) := by rw [e1, e2]; exact succAt_next hE
      have q2 : (P t, w) ∈ dirEdges N.faces := by rw [e2]; exact dir_next hE
      rw [hk2]
      rcases h.turns t with hl | ⟨hr1, hr2⟩
      · left
        rw [hk1] at hl
        unfold LeftTurn at hl ⊢
        rw [push_of_not h0, push_of_not hn, p1]
        rw [Function.iterate_succ_apply', ← hP, ← q1] at hl
        exact R229o.succAt_inj (iterate_dir (h.bounds.edge t) k) q2 hl
      · right
        rw [hk1] at hr1 hr2
        unfold RightTurn
        rw [push_of_not h0, push_of_not hn, p1, show 6 - k = 6 - (k + 1) + 1 by omega, Function.iterate_succ_apply, q1]
        refine ⟨hr1, fun j hj => ?_⟩
        rcases j with - | j
        · rw [Function.iterate_zero_apply, e2, show N.faceOf (P (s + 1)) w = g₁ from faceOf_next hE]; exact hg₁'
        · rw [Function.iterate_succ_apply, q1]
          exact fun h' => hr2 j (by omega) (hsubA h')
    by_cases h1n : (c : ℤ) ∣ t + 1 - s
    · obtain ⟨p1, -, -, e1, e2, -⟩ := push_at hper (by omega) (w := w) h1n
      rw [add_sub_cancel_right] at e2
      have hY1 := (hYs h1n).1
      rw [add_sub_cancel_right] at hY1
      have hY2 := hstep' t
      obtain ⟨k, hk1, hk2⟩ : ∃ k, turn Y t = k + 1 ∧ turn (lower c Y s) t = k := by
        refine ⟨turn (lower c Y s) t, ?_, rfl⟩
        unfold turn lower
        rw [if_neg h0, if_neg h1p, if_pos h1n]
        omega
      have hk6 : k + 1 ≤ 6 := by rw [← hk1]; unfold turn; omega
      have q1 : N.succAt (P t) (P (t + 1)) = w := by rw [e1, e2]; exact hwp
      rw [hk2]
      rcases h.turns t with hl | ⟨hr1, hr2⟩
      · left
        rw [hk1] at hl
        unfold LeftTurn at hl ⊢
        rw [push_of_not h0, push_of_not h1p, p1, ← q1]
        exact hl
      · right
        rw [hk1] at hr1 hr2
        unfold RightTurn
        rw [push_of_not h0, push_of_not h1p, p1, show 6 - k = 6 - (k + 1) + 1 by omega, Function.iterate_succ_apply']
        refine ⟨by rw [← hP] at hr1; rw [hr1, q1], fun j hj => ?_⟩
        rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with hlt | rfl
        · exact fun h' => hr2 j hlt (hsubA h')
        · rw [← hP] at hr1
          rw [hr1, e1, e2]; exact hg₂'
    have htn : turn (lower c Y s) t = turn Y t := by
      unfold turn lower; rw [if_neg h0, if_neg h1p, if_neg h1n]
    rw [htn]
    unfold LeftTurn RightTurn
    rw [push_of_not h0, push_of_not h1p, push_of_not h1n]
    rcases h.turns t with hl | ⟨hr1, hr2⟩
    · exact .inl hl
    · exact .inr ⟨hr1, fun j hj h' => hr2 j hj (hsubA h')⟩

end Chambers.Grow
