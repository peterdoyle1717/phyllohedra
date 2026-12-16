import Chambers.Grow.Axial

/-!
# The gap between the two bands (notes/g1-specs/2026-12-16-growth-r1.md, Section 3 and the review's part (c))

Both sides of the starting walk carry bands. The point `(s, y)` of the upper band stands for `(− s, − y)`, so its
height is minus `b s − c y`. `exists_gap`: for `3 ≤ c ≤ 6` and at least `c² − 1` vertices the lower path lies wholly
below the upper path in height. In the axial case one of the two bands has one row. -/

namespace Chambers.Grow

open Classical PC Chambers.Disc

variable {n c b : ℕ} {N : Net n} {ρ : ℤ → Fin n} {A A₀ : Finset (Tri n)} {Y Y₀ : ℤ → ℤ} {Φ : ℤ → ℤ → Fin n}

/-- The height of any point of a path is at most `b (c − b) + b (b − 1)/2` more than minus the sum of the depths over
a period. -/
theorem Stair.height_le (h : Stair c b Y) (hb : b ≤ c) (hc : 0 < c) (s : ℤ) :
    2 * ((b : ℤ) * s - c * Y s) ≤ -2 * ∑ i ∈ Finset.range c, Y i + 2 * b * (c - b) + b * (b - 1) := by
  have hmono : ∀ m : ℕ, Y s ≤ Y (s + m) ∧ Y (s + m) ≤ Y s + m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have := h.step (s + m)
      rw [show s + ((m + 1 : ℕ) : ℤ) = s + m + 1 by push_cast; ring]
      push_cast; omega
  have hle : ∀ m : ℕ, m ≤ c → Y (s + m) ≤ Y s + b := by
    intro m hm
    have hmono' : ∀ k : ℕ, Y (s + m) ≤ Y (s + m + k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have := h.step (s + m + k)
        rw [show s + (m : ℤ) + ((k + 1 : ℕ) : ℤ) = s + m + k + 1 by push_cast; ring]
        omega
    have h1 := hmono' (c - m)
    rw [show s + (m : ℤ) + ((c - m : ℕ) : ℤ) = s + c by omega, h.per] at h1
    exact h1
  -- the sum over a period from `s`
  have h0 : (c : ℤ) ≠ 0 := by omega
  have hsum : ∑ i ∈ Finset.range c, ((c : ℤ) * Y (s + i) - b * (s + i)) =
      ∑ i ∈ Finset.range c, ((c : ℤ) * Y i - b * i) :=
    sum_period (g := fun t : ℤ => (c : ℤ) * Y t - b * t) (fun t => by simp only [h.per]; ring) s
  have hsplit : ∑ i ∈ Finset.range c, Y (s + i) ≤ ∑ i ∈ Finset.range c, (Y s + if i < b then (i : ℤ) else b) := by
    refine Finset.sum_le_sum fun i hi => ?_
    split_ifs with hib
    · exact (hmono i).2
    · exact hle i (Finset.mem_range.mp hi).le
  have hG : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range m, (i : ℤ) = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hM : 2 * ∑ i ∈ Finset.range c, (if i < b then (i : ℤ) else b) = b * (b - 1) + 2 * b * (c - b) := by
    obtain ⟨d, rfl⟩ : ∃ d, c = b + d := ⟨c - b, by omega⟩
    rw [Finset.sum_range_add, mul_add]
    rw [Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.mp hi), hG]
    rw [Finset.sum_congr rfl fun i _ => if_neg (by omega : ¬ b + i < b)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsplit
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  have key : (c : ℤ) * (2 * ((b : ℤ) * s - c * Y s)) ≤
      c * (-2 * ∑ i ∈ Finset.range c, Y i + 2 * b * (c - b) + b * (b - 1)) := by
    nlinarith [mul_le_mul_of_nonneg_left hsplit hc'.le]
  exact le_of_mul_le_mul_left key hc'

/-- The sum of the depths of the reversed path. -/
theorem Stair.sum_reverse (h : Stair c b Y) (hc : 0 < c) :
    ∑ i ∈ Finset.range c, -Y (-i) = -∑ i ∈ Finset.range c, Y i + b * (c - 1) := by
  have h1 := sum_period_neg (c := c) (g := fun t : ℤ => (c : ℤ) * Y t - b * t) (fun t => by simp only [h.per]; ring)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_neg, Finset.sum_neg_distrib] at h1 ⊢
  have hG : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range m, (i : ℤ) = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have h2 := hG c
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  have key : (c : ℤ) * -∑ i ∈ Finset.range c, Y (-i) = c * (-∑ i ∈ Finset.range c, Y i + b * (c - 1)) := by
    linear_combination (-1 : ℤ) * h1 + (b : ℤ) * h2
  exact mul_left_cancel₀ hc'.ne' key

/-- If every slot has three faces on the left and the other side has more than `c² − 4` faces, the reversed walk has
three faces on the left at every slot. -/
theorem Sectors.flat_reverse (h : Bounds N c ρ A) (hs : Sectors N c ρ A fun _ => 3) (h6 : N.SixNet) (hc : 0 < c)
    (hδ : ∑ v ∈ interior N A (Net.SuppEdge (row c ρ)), N.deficit v = 6)
    (hbig : c ^ 2 < (N.faces.toFinset \ A).card + 4) (s : ℤ) : LeftTurn N (fun t => ρ (-t)) 3 s := by
  have hr := h.reverse
  set B := N.faces.toFinset \ A
  have hdeg : (linkOf N.faces (ρ (-s))).length = 6 := by
    by_contra hne
    have hpos : 1 ≤ N.deficit (ρ (-s)) := by have := h6 (ρ (-s)); unfold Net.deficit; omega
    set I := interior N B (Net.SuppEdge (row c fun t => ρ (-t)))
    set J := interior N A (Net.SuppEdge (row c ρ))
    have hdis : Disjoint I J := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      obtain ⟨f, hf, hvf⟩ := N.exists_face_of_vertex v
      exact (Finset.mem_sdiff.mp ((mem_interior.mp h1).1 f hf hvf)).2 ((mem_interior.mp h2).1 f hf hvf)
    have hv : ρ (-s) ∉ I ∪ J := by
      rw [Finset.mem_union, not_or]
      exact ⟨fun h' => ((hr.mem_interior_iff hc).mp h').2 s rfl, fun h' => ((h.mem_interior_iff hc).mp h').2 (-s) rfl⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (insert (ρ (-s)) (I ∪ J)))
      fun v _ _ => N.deficit_nonneg h6 v
    rw [Finset.sum_insert hv, Finset.sum_union hdis, N.sum_deficit, hδ] at h1
    have hne' : B.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro h'
      rw [h', Finset.card_empty] at hbig
      have : c ≤ 1 := by nlinarith
      have hc1 : c = 1 := by omega
      subst hc1
      exact h.ne 0 (by have := h.per 0; simpa using this.symm)
    have := light_bound hr.isRow hr.moves hr.sub hr.wind h6 hc hne' fun g hg => by
      have hsub := region_subset hr.wind g hg
      have h3 : interior N (R188.regionFaces N (row c fun t => ρ (-t)) g) (Net.SuppEdge (row c fun t => ρ (-t))) ⊆ I :=
        fun v hv => mem_interior.mpr
          ⟨fun f hf hvf => hsub ((mem_interior.mp hv).1 f hf hvf), (mem_interior.mp hv).2⟩
      have h4 := Finset.sum_le_sum_of_subset_of_nonneg h3 fun v _ _ => N.deficit_nonneg h6 v
      omega
    omega
  have h1 := hs.turn (-s)
  have h2 := iterate_length (h.edge (-s))
  rw [hdeg] at h2
  unfold LeftTurn
  simp only
  rw [show -(s + 1) = -s - 1 by ring, show -(s - 1) = -s + 1 by ring, ← h1, ← Function.iterate_add_apply]
  exact h2

/-- **The gap.** A 6-net whose shortest balanced row has length `c`, `3 ≤ c ≤ 6`, with at least `c² − 1` vertices, has
bands on both sides of a walk of length `c`, drawn as a lattice path of period `(c, b)`, `b < c`, such that every
point of the lower path is lower than every point of the upper path. -/
theorem exists_gap (h6 : N.SixNet) (hl : N.balLen = c) (h3 : 3 ≤ c) (hc6 : c ≤ 6) (hn : c ^ 2 ≤ n + 1) :
    ∃ (b : ℕ) (ρ : ℤ → Fin n) (Y₀ : ℤ → ℤ) (A₀ : Finset (Tri n)) (Φ : ℤ → ℤ → Fin n) (Y : ℤ → ℤ) (A : Finset (Tri n))
      (Φ' : ℤ → ℤ → Fin n) (Y' : ℤ → ℤ) (B : Finset (Tri n)), b < c ∧ Band N c b ρ Y₀ A₀ Φ Y A ∧
      Band N c b (fun t => ρ (-t)) (fun t => -Y₀ (-t)) (N.faces.toFinset \ A₀) Φ' Y' B ∧
      ∑ v ∈ interior N A₀ (Net.SuppEdge (row c ρ)), N.deficit v = 6 ∧
      ∀ s t : ℤ, ((b : ℤ) * s - c * Y s) + (b * t - c * Y' t) < 0 := by
  obtain ⟨ρ, A₀, hB, hδ, hcase⟩ := exists_sides h6 hl h3 hn
  have hcard : (N.faces.toFinset \ A₀).card + A₀.card + 4 = 2 * n := by
    have e1 := Finset.card_sdiff_add_card_eq_card (s := A₀) (t := N.faces.toFinset) fun f hf =>
      List.mem_toFinset.mpr (hB.sub f hf)
    have e2 : N.faces.toFinset.card = N.faces.length := List.toFinset_card_of_nodup N.nodup_faces
    have e3 := N.faces_add_four
    omega
  rcases hcase with hs | ⟨b, Y₀, hb, hbc, ⟨Φ, Y, A, hL, hA⟩, Φ', Y', B, hU, hB'⟩
  · have hst : Stair c 0 fun _ => (0 : ℤ) := ⟨fun _ => .inl rfl, fun _ => by simp⟩
    have hk : ∀ s : ℤ, (((fun _ => 3 : ℤ → ℕ) s : ℕ) : ℤ) = 3 + ((0 : ℤ) - 0) - (0 - 0) := fun _ => by simp
    by_cases hbig : c ^ 2 < A₀.card + 4
    · obtain ⟨Φ, C, hL⟩ := hB.row_down h6 h3 hl hδ.le hs.turn hbig
      refine ⟨0, ρ, _, A₀, Φ, _, C, _, _, _, by omega, hL, hs.band_reverse hB hst hk, hδ, fun s t => ?_⟩
      push_cast; omega
    · obtain ⟨Φ, C, hU⟩ := hB.reverse.row_down h6 h3 hl (deficit_reverse h6 hδ)
        (hs.flat_reverse hB h6 (by omega) hδ (by omega)) (by omega)
      refine ⟨0, ρ, fun _ => 0, A₀, _, _, _, Φ, _, C, by omega, hs.band hB hst hk, by simpa using hU, hδ, fun s t => ?_⟩
      push_cast; omega
  · refine ⟨b, ρ, Y₀, A₀, Φ, Y, A, Φ', Y', B, hbc, hL, hU, hδ, fun s t => ?_⟩
    have h1 := hL.stair.height_le hbc.le (by omega) s
    have h2 := hU.stair.height_le hbc.le (by omega) t
    have h4 := hL.area
    have h5 := hU.area
    have h7 := hL.stair₀.sum_reverse (by omega)
    rw [Finset.sum_sub_distrib] at h4 h5
    rw [h7] at h5
    have h8 : ((b : ℤ) * (c - b)) + (c - 1 : ℤ) ^ 2 - 3 < c ^ 2 - 3 := by
      interval_cases c <;> interval_cases b <;> norm_num
    have h9 : (A.card : ℤ) + 3 ≤ (c - 1) ^ 2 := by
      have : (((c - 1 : ℕ) : ℤ)) = c - 1 := by omega
      rw [← this]; exact_mod_cast hA
    have h10 : (B.card : ℤ) + 3 ≤ (c - 1) ^ 2 := by
      have : (((c - 1 : ℕ) : ℤ)) = c - 1 := by omega
      rw [← this]; exact_mod_cast hB'
    zify at hcard hn
    nlinarith

end Chambers.Grow
