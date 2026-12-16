import Chambers.Grow.Band

/-!
# Where the moves stop (spec notes/g1-specs/2026-12-16-growth-r1.md, L7 to L9)

When no highest point of the path can be moved, `|A| ≤ (c − 1)² − 3`: either some slot has its left face off `A`, or
at a highest point only one face of `A` is left, and without it `A` lies beside a walk of `c − 1` steps. -/

namespace Chambers.Grow

open Classical PC Chambers.Disc

variable {n c b : ℕ} {N : Net n} {ρ : ℤ → Fin n} {A A₀ : Finset (Tri n)} {Y Y₀ : ℤ → ℤ} {Φ : ℤ → ℤ → Fin n} {s : ℤ}

section Row

variable {d : ℕ} {r : Fin d → Fin n}

/-- The boundary length of `A` is at most the number of slots of the row that are not pauses. -/
theorem frontier_le_rowLen (hr : N.IsRow r) (hw : N.IsWinding r (fun f => if f ∈ A then 1 else 0)) :
    (frontier N A (Net.SuppEdge r)).card ≤ Net.rowLen r := by
  refine (Finset.card_le_card (t := (Finset.univ.filter fun i => r i ≠ r (next i)).image fun i => (r i, r (next i)))
    fun e he => ?_).trans Finset.card_image_le
  obtain ⟨i, h1, h2⟩ := exists_slot hr hw he
  refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext h1 h2⟩
  rw [h1, h2]
  exact ne_of_dir (mem_frontier.mp he).1

/-- `A` is on the left of a row, possibly with pauses, its interior deficit is at most 6 and its boundary length less
than the length of a shortest balanced row: then `|A| ≤ p² − 4`, `p` the boundary length. -/
theorem short_bound (hr : N.IsRow r) (hm : ∃ i, r i ≠ r (next i)) (hA : ∀ f ∈ A, f ∈ N.faces)
    (hw : N.IsWinding r (fun f => if f ∈ A then 1 else 0)) (h6 : N.SixNet) (hne : A.Nonempty)
    (hδ : ∑ v ∈ interior N A (Net.SuppEdge r), N.deficit v ≤ 6)
    (hp : ((frontier N A (Net.SuppEdge r)).card : ℕ∞) < N.balLen) :
    A.card + 4 ≤ (frontier N A (Net.SuppEdge r)).card ^ 2 := by
  refine regions_le h6 hr hm hA (region_subset hw) hne fun g hg => ?_
  have hsub := region_subset hw g hg
  have h1 : interior N (R188.regionFaces N r g) (Net.SuppEdge r) ⊆ interior N A (Net.SuppEdge r) := fun v hv =>
    mem_interior.mpr ⟨fun f hf hvf => hsub ((mem_interior.mp hv).1 f hf hvf), (mem_interior.mp hv).2⟩
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg h1 fun v _ _ => N.deficit_nonneg h6 v
  by_contra hlt
  have h3 := balLen_le_region h6 hr hm (hA g hg) (by omega)
  have h4 : frontier N (R188.regionFaces N r g) (Net.SuppEdge r) ⊆ frontier N A (Net.SuppEdge r) := by
    intro e he
    obtain ⟨h5, h6⟩ := (mem_frontier_union hr fun x hx => (region_eq hx).subset).mp he
    exact (mem_frontier_union hr (region_subset hw)).mpr ⟨h5, hsub h6⟩
  have h5 : ((frontier N (R188.regionFaces N r g) (Net.SuppEdge r)).card : ℕ∞) ≤
      (frontier N A (Net.SuppEdge r)).card := by exact_mod_cast Finset.card_le_card h4
  exact absurd hp (not_lt.mpr (h3.trans h5))

end Row

/-- Folding a walk over the one face at a slot with one face on the left leaves a pause. -/
theorem Bounds.wind_fold_one (h : Bounds N c ρ A) (hc : 2 ≤ c) (ht : LeftTurn N ρ 1 s)
    (hg : N.faceOf (ρ s) (ρ (s + 1)) ∈ A) : N.IsWinding (row c (push c ρ s (apex N ρ s)))
      (fun f => if f ∈ A.erase (N.faceOf (ρ s) (ρ (s + 1))) then 1 else 0) := by
  have ht' : apex N ρ s = ρ (s - 1) := ht
  have hP := h.pushed.push hc ⟨s, rfl⟩ (w := apex N ρ s) (N.succAt_mem (h.edge s)) (h.edge s) (.inl ht')
    (.inr ⟨h.edge s, rfl⟩) (.inr (.inl (ne_of_dir (dir_next (h.edge s)))))
  refine winding_congr hP.wind fun f hf => ?_
  have a1 : faceMatch (ρ s, apex N ρ s, ρ (s - 1)) f = 0 := by
    rw [ht']; exact faceMatch_eq_zero_of_degenerate (N.distinct f hf) (.inr (.inl rfl))
  have a2 := R183.positive_match_indicator (N.faceOf_spec (h.edge s)).1 (faceMatch_faceOf (h.edge s)) f hf
  change (if f ∈ A then (1 : ℤ) else 0) - (0 + faceMatch (ρ s, apex N ρ s, ρ (s - 1)) f +
    faceMatch (ρ s, ρ (s + 1), apex N ρ s) f) = _
  rw [a1, show faceMatch (ρ s, ρ (s + 1), apex N ρ s) f = _ from a2]
  by_cases k : f = N.faceOf (ρ s) (ρ (s + 1))
  · subst k; simp [hg]
  · simp [k]

/-- **The ear.** A slot with one face on the left: without that face `A` lies beside a walk of `c − 1` steps. -/
theorem Bounds.ear (h : Bounds N c ρ A) (h6 : N.SixNet) (hc : 3 ≤ c) (hl : N.balLen = c)
    (hδ : ∑ v ∈ interior N A (Net.SuppEdge (row c ρ)), N.deficit v ≤ 6) (ht : LeftTurn N ρ 1 s)
    (hg : N.faceOf (ρ s) (ρ (s + 1)) ∈ A) : A.card + 3 ≤ (c - 1) ^ 2 := by
  set g := N.faceOf (ρ s) (ρ (s + 1)) with hgdef
  have ht' : apex N ρ s = ρ (s - 1) := ht
  have hsq : 4 ≤ (c - 1) ^ 2 := by
    have : 2 ≤ c - 1 := by omega
    nlinarith
  have hcard : (A.erase g).card + 1 = A.card := Finset.card_erase_add_one hg
  have hP := h.pushed.push (by omega) ⟨s, rfl⟩ (w := apex N ρ s) (N.succAt_mem (h.edge s)) (h.edge s) (.inl ht')
    (.inr ⟨h.edge s, rfl⟩) (.inr (.inl (ne_of_dir (dir_next (h.edge s)))))
  set σ := push c ρ s (apex N ρ s) with hσ
  have hrow : N.IsRow (row c σ) := fun i => by rw [row_next hP.per]; exact hP.near i.val
  have hw : N.IsWinding (row c σ) (fun f => if f ∈ A.erase g then 1 else 0) := h.wind_fold_one (by omega) ht hg
  have hgv : g.verts = {ρ s, ρ (s + 1), ρ (s - 1)} := by
    rw [hgdef, verts_faceOf (h.edge s)]; unfold LeftTurn at ht; rw [← ht]; rfl
  have hoff : ∀ {u : ℤ}, ¬ (c : ℤ) ∣ u - s → ¬ (c : ℤ) ∣ u + 1 - s → Net.SuppEdge (row c σ) (ρ u) (ρ (u + 1)) := by
    intro u h1 h2
    obtain ⟨i, hi⟩ := exists_slot_eq hP.per (by omega) u
    have e0 : row c σ i = ρ u := by
      have := hi 0; simp only [add_zero] at this; rw [← push_of_not (σ := ρ) (w := apex N ρ s) h1]; exact this.symm
    have e1 : row c σ (next i) = ρ (u + 1) := by rw [row_next hP.per, ← hi 1, hσ, push_of_not h2]
    exact ⟨i, by rw [e0, e1]; exact h.ne u, .inl ⟨e0, e1⟩⟩
  have hnd : ∀ m : ℤ, 0 < m → m < c → ¬ (c : ℤ) ∣ m := fun m h0 h1 h' => by have := Int.le_of_dvd h0 h'; omega
  have hmove : ∃ i, row c σ i ≠ row c σ (next i) := by
    obtain ⟨i, hi, -⟩ := hoff (u := s + 1) (by rw [add_sub_cancel_left]; exact hnd 1 one_pos (by omega))
      (by rw [show s + 1 + 1 - s = 2 by ring]; exact hnd 2 two_pos (by omega))
    exact ⟨i, hi⟩
  have hlen : Net.rowLen (row c σ) < c := by
    obtain ⟨i, hi⟩ := exists_slot_eq hP.per (by omega) (s - 1)
    have e : row c σ i = row c σ (next i) := by
      obtain ⟨e1, e2, -⟩ := push_at h.per (by omega) (w := apex N ρ s) (t := s) (s := s) (by simp)
      have h0 := hi 0
      have h1 := hi 1
      rw [add_zero, add_zero] at h0
      rw [sub_add_cancel] at h1
      have h2 : row c σ i = σ (s - 1) := h0.symm
      rw [h2, row_next hP.per, ← h1, hσ, e2, e1, ht']
    have : (Finset.univ.filter fun i => row c σ i ≠ row c σ (next i)).card < (Finset.univ : Finset (Fin c)).card :=
      Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨i, Finset.mem_univ _, not_not.mpr e⟩)
    simpa using this
  by_cases hne : (A.erase g).Nonempty
  · have hfr := frontier_le_rowLen hrow hw
    have hδ' : ∑ v ∈ interior N (A.erase g) (Net.SuppEdge (row c σ)), N.deficit v ≤ 6 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => N.deficit_nonneg h6 v).trans hδ
      obtain ⟨h1, h2⟩ := mem_interior.mp hv
      have hvg : v ∉ g.verts := fun h' => by
        have := h1 g (N.faceOf_spec (h.edge s)).1 h'
        simp at this
      rw [hgv] at hvg
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvg
      refine (h.mem_interior_iff (by omega)).mpr ⟨fun f hf hvf => Finset.mem_of_mem_erase (h1 f hf hvf), fun u hu => ?_⟩
      by_cases k1 : (c : ℤ) ∣ u - s
      · exact hvg.1 (by rw [← hu]; exact (push_at h.per (by omega) (w := apex N ρ s) k1).2.2.2.1)
      · by_cases k2 : (c : ℤ) ∣ u + 1 - s
        · have := (push_at h.per (by omega) (w := apex N ρ s) k2).2.2.2.2.1
          rw [add_sub_cancel_right] at this
          exact hvg.2.2 (by rw [← hu]; exact this)
        · have := hoff k1 k2
          rw [hu] at this
          exact h2 _ (R205.suppEdge_dir hrow this) this
    have h1 := short_bound hrow hmove (fun f hf => h.sub f (Finset.mem_of_mem_erase hf)) hw h6 hne hδ'
      (by rw [hl]; exact_mod_cast (by omega))
    have h2 : (frontier N (A.erase g) (Net.SuppEdge (row c σ))).card ^ 2 ≤ (c - 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty] at hcard
    omega

/-- Going once round a vertex. -/
theorem iterate_length {v x : Fin n} (h : (v, x) ∈ dirEdges N.faces) :
    (N.succAt v)^[(linkOf N.faces v).length] x = x := by
  obtain ⟨h1, -, h2⟩ := N.link_orbit v
  obtain ⟨i, -, rfl⟩ := h2 x (N.mem_linkSupport_iff.mpr h)
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, h1]

/-- A slot turned through two faces on the left, or four faces off `A` on the right: either both faces on the left are
in `A` and there are two, or `|A| ≤ (c − 1)² − 3`. -/
theorem Bounds.move_or_stop (h : Bounds N c ρ A) (h6 : N.SixNet) (hc : 3 ≤ c) (hl : N.balLen = c)
    (hδ : ∑ v ∈ interior N A (Net.SuppEdge (row c ρ)), N.deficit v ≤ 6)
    (ht : LeftTurn N ρ 2 s ∨ RightTurn N ρ A 4 s) :
    (LeftTurn N ρ 2 s ∧ N.faceOf (ρ s) (ρ (s + 1)) ∈ A ∧ N.faceOf (ρ (s - 1)) (ρ s) ∈ A) ∨
      A.card + 3 ≤ (c - 1) ^ 2 := by
  have hsq : 4 ≤ (c - 1) ^ 2 := by
    have : 2 ≤ c - 1 := by omega
    nlinarith
  by_cases hleft : ∀ u, N.faceOf (ρ u) (ρ (u + 1)) ∈ A
  · by_cases h2 : LeftTurn N ρ 2 s
    · have := hleft (s - 1)
      rw [sub_add_cancel] at this
      exact .inl ⟨h2, hleft s, this⟩
    · obtain ⟨h3, h4⟩ := ht.resolve_left h2
      right
      have hd := iterate_length (h.edge' s)
      have hlen := (N.link (ρ s)).1
      have hlen' := h6 (ρ s)
      generalize (linkOf N.faces (ρ s)).length = m at hd hlen hlen'
      have h5 := hleft s
      interval_cases m
      · refine absurd h5 ?_
        have := h4 1 (by omega)
        rwa [show ρ (s + 1) = (N.succAt (ρ s))^[1] (ρ (s - 1)) by
          rw [← h3, show (4 : ℕ) = 1 + 3 from rfl, Function.iterate_add_apply, hd]]
      · refine absurd h5 ?_
        have := h4 0 (by omega)
        rwa [← h3, hd]
      · refine h.ear h6 hc hl hδ (s := s) ?_ h5
        unfold LeftTurn
        rw [← h3, ← Function.iterate_add_apply]; exact hd
      · refine absurd ?_ h2
        unfold LeftTurn
        rw [← h3, ← Function.iterate_add_apply]; exact hd
  · right
    push Not at hleft
    obtain ⟨u, hu⟩ := hleft
    by_cases hne : A.Nonempty
    · obtain ⟨i, hi⟩ := exists_slot_eq h.per (by omega) u
      have h1 := blocked_bound h.isRow h.moves h.sub h.wind h6 ⟨i, by
        rw [row_next h.per, ← hi 1]
        have := hi 0
        simp only [add_zero] at this
        rw [show row c ρ i = ρ u from this.symm]; exact hu⟩ hne hδ (by rw [hl]; exact le_self_add)
      have h2 : (c - 2) ^ 2 + 1 ≤ (c - 1) ^ 2 := by
        obtain ⟨e, rfl⟩ : ∃ e, c = e + 2 := ⟨c - 2, by omega⟩
        have e1 : e + 2 - 2 = e := by omega
        have e2 : e + 2 - 1 = e + 1 := by omega
        rw [e1, e2]; nlinarith
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega

/-! ## The end of the moves -/

/-- The interior of `A` for the walk along the path lies in the interior of `A₀` for the starting walk. -/
theorem Band.interior_sub (h : Band N c b ρ Y₀ A₀ Φ Y A) (hc : 0 < c) :
    interior N A (Net.SuppEdge (row c (path Φ Y))) ⊆ interior N A₀ (Net.SuppEdge (row c ρ)) := by
  intro v hv
  obtain ⟨h1, h2⟩ := (h.bounds.mem_interior_iff hc).mp hv
  refine mem_interior.mpr ⟨fun f hf hvf => h.sub (h1 f hf hvf), fun w _ hw => ?_⟩
  have hon : ∀ t, ρ t ≠ v := by
    intro t ht
    rw [← h.anchor] at ht
    rcases (h.ge t).lt_or_eq with hlt | heq
    · obtain ⟨a1, -, a3⟩ := h.up t _ le_rfl hlt
      rw [ht] at a1 a3
      exact (Finset.mem_sdiff.mp a3).2 (h1 _ (N.faceOf_spec a1).1 (fst_mem_faceOf a1))
    · exact h2 t (by unfold path; rw [← heq]; exact ht)
  have hper : ∀ t, ρ (t + c) = ρ t := fun t => by rw [← h.anchor, ← h.anchor t, h.stair₀.per, h.per]
  obtain ⟨i, -, ⟨h3, -⟩ | ⟨-, h3⟩⟩ := hw
  · exact hon i.val h3
  · rw [row_next hper] at h3; exact hon _ h3

/-- A periodic path with `0 < b < c` has a highest point, and it is a local maximum. -/
theorem Stair.exists_highest (h : Stair c b Y) (hb : 0 < b) (hbc : b < c) :
    ∃ s, (∀ t, (b : ℤ) * t - c * Y t ≤ b * s - c * Y s) ∧ Y (s - 1) = Y s ∧ Y (s + 1) = Y s + 1 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.range c) (fun i : ℕ => (b : ℤ) * i - c * Y i)
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hmax : ∀ t, (b : ℤ) * t - c * Y t ≤ b * i - c * Y i := by
    intro t
    obtain ⟨j, m, rfl⟩ := exists_slot_mod (c := c) (by omega) t
    have := hi j.val (Finset.mem_range.mpr j.isLt)
    rw [h.per_mul]
    linarith
  refine ⟨i, hmax, ?_, ?_⟩
  · have h1 := h.step (i - 1)
    rw [sub_add_cancel] at h1
    rcases h1 with h1 | h1
    · exact h1.symm
    · have := hmax (i - 1); rw [h1] at this; exfalso; nlinarith
  · rcases h.step i with h1 | h1
    · have := hmax (i + 1); rw [h1] at this; exfalso; nlinarith
    · exact h1

/-- **The moves end** at a band with at most `(c − 1)² − 3` faces left. -/
theorem Band.exists_stop (h6 : N.SixNet) (hc : 3 ≤ c) (hl : N.balLen = c) (hb : 0 < b) (hbc : b < c)
    (hδ : ∑ v ∈ interior N A₀ (Net.SuppEdge (row c ρ)), N.deficit v ≤ 6) :
    ∀ {Φ Y A}, Band N c b ρ Y₀ A₀ Φ Y A → ∃ Φ' Y' A', Band N c b ρ Y₀ A₀ Φ' Y' A' ∧ A'.card + 3 ≤ (c - 1) ^ 2 := by
  intro Φ Y A
  induction hm : A.card using Nat.strong_induction_on generalizing Φ Y A with
  | _ m ih =>
    intro h
    obtain ⟨s, -, h1, h2⟩ := h.stair.exists_highest hb hbc
    have htn : turn Y s = 2 := by unfold turn; rw [h1, h2]; ring_nf; rfl
    have ht := h.turns s
    rw [htn] at ht
    have hδ' := (Finset.sum_le_sum_of_subset_of_nonneg (h.interior_sub (by omega))
      fun v _ _ => N.deficit_nonneg h6 v).trans hδ
    rcases h.bounds.move_or_stop h6 hc hl hδ' ht with ⟨h3, h4, h5⟩ | h3
    · obtain ⟨Φ', Y', A', h', hlt⟩ := h.move hc h1 h2 h3 h4 h5
      exact ih _ (hm ▸ hlt) rfl h'
    · exact ⟨Φ, Y, A, h, h3⟩

end Chambers.Grow
