import Chambers.Grow.Stop

/-!
# The two sides of the starting walk (spec notes/g1-specs/2026-12-16-growth-r1.md, L8 and L9)

The walk run backwards has the other faces on its left, and the path `Y₀` becomes `s ↦ − Y₀ (− s)`. The moves start on
both sides and leave at most `(c − 1)² − 3` faces on each. -/

namespace Chambers.Grow

open Classical PC Chambers.Disc

variable {n c b : ℕ} {N : Net n} {ρ : ℤ → Fin n} {A : Finset (Tri n)} {Y : ℤ → ℤ} {k : ℤ → ℕ}

/-- The walk run backwards, with the other faces on its left. -/
theorem Bounds.reverse (h : Bounds N c ρ A) : Bounds N c (fun t => ρ (-t)) (N.faces.toFinset \ A) := by
  have hper : ∀ t, (fun t => ρ (-t)) (t + c) = (fun t => ρ (-t)) t := fun t => by
    simp only
    rw [← h.per (-(t + c))]
    congr 1
    ring
  have hedge : ∀ t : ℤ, (ρ (-t), ρ (-(t + 1))) ∈ dirEdges N.faces := fun t => by
    rw [show -(t + 1) = -t - 1 by ring]; exact h.edge' (-t)
  have hrow : N.IsRow (row c fun t => ρ (-t)) := fun i => by rw [row_next hper]; exact .inr (hedge i.val)
  have hchain : ∀ e, Net.walkChain (row c fun t => ρ (-t)) e = -Net.walkChain (row c ρ) e := by
    intro e
    rw [walkChain_row hper, walkChain_row h.per, ← Finset.sum_neg_distrib]
    have h2 := sum_period_neg (c := c) (g := fun t : ℤ => -edgeVec (ρ t) (ρ (t + 1)) e) fun t => by
      simp only
      rw [h.per, show t + (c : ℤ) + 1 = t + 1 + c by ring, h.per]
    have h3 := sum_period (c := c) (g := fun t : ℤ => edgeVec (ρ (-t)) (ρ (-t + 1)) e) (fun t => by
      simp only
      rw [show -(t + (c : ℤ)) = -t - c by ring, show -t - (c : ℤ) + 1 = -t + 1 - c by ring, ← h.per (-t - c),
        ← h.per (-t + 1 - c)]; simp) 1
    rw [← h2, Finset.sum_neg_distrib, ← h3, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SixNetLower.edgeVec_swap]
    congr 2 <;> congr 1 <;> ring
  refine ⟨hper, hedge, fun f hf => List.mem_toFinset.mp (Finset.mem_sdiff.mp hf).1, ?_⟩
  refine R180.winding_of_differences hrow fun a b hab => ?_
  have h1 := R180.winding_differences h.wind hab
  have h2 := List.mem_toFinset.mpr (N.faceOf_spec hab).1
  have h3 := List.mem_toFinset.mpr (N.faceOf_spec (N.dirEdges_symm _ hab)).1
  rw [hchain, ← h1]
  simp only [Finset.mem_sdiff, h2, h3, true_and]
  by_cases h4 : N.faceOf a b ∈ A <;> by_cases h5 : N.faceOf b a ∈ A <;> simp [h4, h5]

/-- If the interior deficit on one side is 6, that on the other is at most 6. -/
theorem deficit_reverse (h6 : N.SixNet)
    (hδ : ∑ v ∈ interior N A (Net.SuppEdge (row c ρ)), N.deficit v = 6) :
    ∑ v ∈ interior N (N.faces.toFinset \ A) (Net.SuppEdge (row c fun t => ρ (-t))), N.deficit v ≤ 6 := by
  have hdis : Disjoint (interior N (N.faces.toFinset \ A) (Net.SuppEdge (row c fun t => ρ (-t))))
      (interior N A (Net.SuppEdge (row c ρ))) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨f, hf, hvf⟩ := N.exists_face_of_vertex v
    exact (Finset.mem_sdiff.mp ((mem_interior.mp h1).1 f hf hvf)).2 ((mem_interior.mp h2).1 f hf hvf)
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (interior N (N.faces.toFinset \ A) (Net.SuppEdge (row c fun t => ρ (-t))) ∪
      interior N A (Net.SuppEdge (row c ρ)))) fun v _ _ => N.deficit_nonneg h6 v
  rw [Finset.sum_union hdis, N.sum_deficit, hδ] at h1
  linarith

theorem Stair.reverse (h : Stair c b Y) : Stair c b fun t => -Y (-t) where
  step t := by
    have := h.step (-(t + 1))
    rw [show -(t + 1) + 1 = -t by ring] at this
    omega
  per t := by
    have := h.per (-(t + c))
    rw [show -(t + (c : ℤ)) + c = -t by ring] at this
    omega

theorem Stair.turn_le (h : Stair c b Y) (s : ℤ) : turn Y s ≤ 4 := by
  have h1 := h.step s
  have h2 := h.step (s - 1)
  rw [sub_add_cancel] at h2
  unfold turn; omega

theorem Stair.turn_reverse (h : Stair c b Y) (s : ℤ) : 6 - turn (fun t => -Y (-t)) s = turn Y (-s) := by
  have h1 := h.step (-s)
  have h2 := h.step (-s - 1)
  rw [sub_add_cancel] at h2
  simp only [turn]
  rw [show -(s - 1) = -s + 1 by ring, show -(s + 1) = -s - 1 by ring]
  omega

/-- The start of the moves on the side of `A`. -/
theorem Sectors.band (h : Bounds N c ρ A) (hs : Sectors N c ρ A k) (hY : Stair c b Y)
    (hk : ∀ s, (k s : ℤ) = 3 + (Y s - Y (s - 1)) - (Y (s + 1) - Y s)) : Band N c b ρ Y A (fun s _ => ρ s) Y A where
  stair₀ := hY
  stair := hY
  ge _ := le_rfl
  per s _ := h.per s
  anchor _ := rfl
  bounds := h
  sub := Finset.Subset.refl _
  up s y h1 h2 := by omega
  down s y h1 h2 := by omega
  area := by simp
  onto f hf := by simp at hf
  turns s := by
    left
    have : Grow.turn Y s = k s := by unfold Grow.turn; rw [← hk s]; simp
    rw [this]; exact hs.turn s

/-- The start of the moves on the other side, for the walk run backwards. -/
theorem Sectors.band_reverse (h : Bounds N c ρ A) (hs : Sectors N c ρ A k) (hY : Stair c b Y)
    (hk : ∀ s, (k s : ℤ) = 3 + (Y s - Y (s - 1)) - (Y (s + 1) - Y s)) :
    Band N c b (fun t => ρ (-t)) (fun t => -Y (-t)) (N.faces.toFinset \ A) (fun s _ => ρ (-s)) (fun t => -Y (-t))
      (N.faces.toFinset \ A) where
  stair₀ := hY.reverse
  stair := hY.reverse
  ge _ := le_rfl
  per s _ := h.reverse.per s
  anchor _ := rfl
  bounds := h.reverse
  sub := Finset.Subset.refl _
  up s y h1 h2 := by omega
  down s y h1 h2 := by omega
  area := by simp
  onto f hf := by simp at hf
  turns s := by
    right
    have : Grow.turn Y (-s) = k (-s) := by unfold Grow.turn; rw [← hk (-s)]; simp
    rw [hY.turn_reverse, this]
    simp only [RightTurn, path]
    rw [show -(s - 1) = -s + 1 by ring, show -(s + 1) = -s - 1 by ring]
    exact ⟨hs.turn (-s), fun j hj h' => (Finset.mem_sdiff.mp h').2 (hs.mem (-s) j hj)⟩

/-- With `b = 0` or `b = c` every slot has three faces on the left. -/
theorem Stair.turn_three (h : Stair c b Y) (hc : 0 < c) (hb : b = 0 ∨ b = c) (s : ℤ) : turn Y s = 3 := by
  have hmono : ∀ (s : ℤ) (m : ℕ), Y s ≤ Y (s + m) ∧ Y (s + m) ≤ Y s + m := by
    intro s m
    induction m with
    | zero => simp
    | succ m ih =>
      have := h.step (s + m)
      rw [show s + ((m + 1 : ℕ) : ℤ) = s + m + 1 by push_cast; ring]
      push_cast; omega
  have key : ∀ t, Y (t + 1) = Y t + if b = 0 then 0 else 1 := by
    intro t
    have h1 := hmono (t + 1) (c - 1)
    have h2 := h.per t
    rw [show t + 1 + ((c - 1 : ℕ) : ℤ) = t + c by omega] at h1
    have h3 := h.step t
    split_ifs with h0 <;> omega
  have h1 := key s
  have h2 := key (s - 1)
  rw [sub_add_cancel] at h2
  unfold turn
  split_ifs at h1 h2 <;> omega

/-- **The two sides.** A 6-net with at least `c² − 1` vertices, `c ≥ 3` the length of a shortest balanced row, has a
walk `ρ` of length `c` beside a set `A` of faces of interior deficit 6 such that either every slot has three faces of
`A` on the left (as a sector), or `ρ` is drawn as a lattice path of period `(c, b)`, `0 < b < c`, and there are bands
on both sides of it that leave at most `(c − 1)² − 3` faces each. -/
theorem exists_sides (h6 : N.SixNet) (hl : N.balLen = c) (h3 : 3 ≤ c) (hn : c ^ 2 ≤ n + 1) :
    ∃ (ρ : ℤ → Fin n) (A₀ : Finset (Tri n)), Bounds N c ρ A₀ ∧
      ∑ v ∈ interior N A₀ (Net.SuppEdge (row c ρ)), N.deficit v = 6 ∧
      (Sectors N c ρ A₀ (fun _ => 3) ∨
        ∃ (b : ℕ) (Y₀ : ℤ → ℤ), 0 < b ∧ b < c ∧
          (∃ Φ Y A, Band N c b ρ Y₀ A₀ Φ Y A ∧ A.card + 3 ≤ (c - 1) ^ 2) ∧
          ∃ Φ Y B, Band N c b (fun t => ρ (-t)) (fun t => -Y₀ (-t)) (N.faces.toFinset \ A₀) Φ Y B ∧
            B.card + 3 ≤ (c - 1) ^ 2) := by
  obtain ⟨ρ, A₀, k, hB, hs, hδ, -, -⟩ := exists_start h6 hl h3 hn
  obtain ⟨Y, b, hbc, h1, h2, hk⟩ := hs.exists_turns hB h6 hl hδ (by omega)
  have hY : Stair c b Y := ⟨h1, h2⟩
  refine ⟨ρ, A₀, hB, hδ, ?_⟩
  by_cases hb : b = 0 ∨ b = c
  · left
    have : k = fun _ => 3 := funext fun s => by
      have h := hY.turn_three (by omega) hb s
      unfold turn at h
      rw [← hk s] at h
      simpa using h
    rwa [this] at hs
  · right
    push Not at hb
    exact ⟨b, Y, by omega, by omega, (hs.band hB hY hk).exists_stop h6 h3 hl (by omega) (by omega) hδ.le,
      (hs.band_reverse hB hY hk).exists_stop h6 h3 hl (by omega) (by omega) (deficit_reverse h6 hδ)⟩

end Chambers.Grow
