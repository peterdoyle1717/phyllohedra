import Chambers.Grow.Sides

/-!
# One row down (spec notes/g1-specs/2026-12-16-growth-r1.md, L10)

The walk `ρ` has three faces of `A` on the left at every slot. Unless `|A| ≤ c² − 4`, the next row, the apexes of the
faces on the left of `ρ`, bounds `A` less the `2 c` faces between. The way there is through walks of `c + 1` slots:
insert the apex of the step `0`, move the slots `1, …, c − 1` one after another, and drop `ρ 0`. -/

namespace Chambers.Grow

open Classical PC Chambers.Disc

variable {n c : ℕ} {N : Net n} {ρ : ℤ → Fin n} {A : Finset (Tri n)}

/-- A walk of `c` steps and the same walk with a pause of one slot have the same chain. -/
theorem walkChain_pad {g G : ℤ → Fin n} (hg : ∀ t, g (t + c) = g t) (hG : ∀ t, G (t + (c + 1 : ℕ)) = G t) (t₀ : ℤ)
    (h : ∀ r : ℕ, r ≤ c → G (t₀ + r) = g r) (e : Fin n × Fin n) :
    Net.walkChain (row (c + 1) G) e = Net.walkChain (row c g) e := by
  rw [walkChain_row hG, walkChain_row hg, ← sum_period (g := fun t : ℤ => edgeVec (G t) (G (t + 1)) e) (fun t => by
    simp only
    rw [hG, show t + ((c + 1 : ℕ) : ℤ) + 1 = t + 1 + ((c + 1 : ℕ) : ℤ) by ring, hG]) t₀, Finset.sum_range_succ]
  have h0 : G (t₀ + (c : ℤ) + 1) = G (t₀ + c) := by
    have h1 := h 0 (Nat.zero_le _)
    rw [show t₀ + (c : ℤ) + 1 = t₀ + ((0 : ℕ) : ℤ) + ((c + 1 : ℕ) : ℤ) by push_cast; ring, hG, h1, h c le_rfl]
    have := hg 0
    rw [zero_add] at this
    rw [this]; rfl
  rw [h0, SixNetLower.edgeVec_self, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  have h2 := h (i + 1) (by omega)
  push_cast at h2
  rw [h i (by omega), add_assoc, h2]

/-- The walk between two rows: `ρ 0`, then `J` apexes, then `ρ J, …, ρ (c − 1)`. -/
noncomputable def mid (N : Net n) (c : ℕ) (ρ : ℤ → Fin n) (J : ℕ) : ℤ → Fin n := fun u =>
  if u % (c + 1 : ℕ) = 0 then ρ 0 else if u % (c + 1 : ℕ) ≤ J then apex N ρ (u % (c + 1 : ℕ) - 1)
    else ρ (u % (c + 1 : ℕ) - 1)

theorem mid_per (J : ℕ) (u : ℤ) : mid N c ρ J (u + (c + 1 : ℕ)) = mid N c ρ J u := by
  simp only [mid, Int.add_emod_right]

theorem mid_zero (J : ℕ) : mid N c ρ J 0 = ρ 0 := by simp [mid]

theorem mid_apex {J r : ℕ} (h0 : r < J) (h1 : r < c) : mid N c ρ J (r + 1) = apex N ρ r := by
  have h : ((r : ℤ) + 1) % (c + 1 : ℕ) = r + 1 := Int.emod_eq_of_lt (by omega) (by push_cast; omega)
  simp only [mid, h]
  rw [if_neg (by omega), if_pos (by omega), add_sub_cancel_right]

theorem mid_old {J r : ℕ} (h0 : J ≤ r) (h1 : r < c) : mid N c ρ J (r + 1) = ρ r := by
  have h : ((r : ℤ) + 1) % (c + 1 : ℕ) = r + 1 := Int.emod_eq_of_lt (by omega) (by push_cast; omega)
  simp only [mid, h]
  rw [if_neg (by omega), if_neg (by omega), add_sub_cancel_right]

theorem mid_old' (h : ∀ t, ρ (t + c) = ρ t) {J r : ℕ} (h0 : J ≤ r) (h1 : r ≤ c) : mid N c ρ J (r + 1) = ρ r := by
  rcases h1.lt_or_eq with h1 | rfl
  · exact mid_old h0 h1
  · have e1 := mid_per (N := N) (c := r) (ρ := ρ) J 0
    have e2 := h 0
    rw [zero_add] at e1 e2
    rw [e2, ← mid_zero (N := N) (c := r) (ρ := ρ) J, ← e1]; congr 1

theorem mid_succ {J : ℕ} (hJ : J < c) : mid N c ρ (J + 1) = push (c + 1) (mid N c ρ J) (J + 1) (apex N ρ J) := by
  funext u
  have hc : ((c + 1 : ℕ) : ℤ) ≠ 0 := by omega
  have hr0 := Int.emod_nonneg u hc
  have hdiv := Int.emod_add_mul_ediv u (c + 1 : ℕ)
  by_cases hu : u % (c + 1 : ℕ) = J + 1
  · have e1 : ((c + 1 : ℕ) : ℤ) ∣ u - (J + 1) := ⟨u / (c + 1 : ℕ), by rw [hu] at hdiv; linarith⟩
    unfold push
    rw [if_pos e1]
    simp only [mid, hu]
    rw [if_neg (by omega), if_pos (by push_cast; omega), add_sub_cancel_right]
  · have e1 : ¬ ((c + 1 : ℕ) : ℤ) ∣ u - (J + 1) := fun ⟨m, hm⟩ => hu (by
      rw [show u = (J + 1 : ℤ) + ((c + 1 : ℕ) : ℤ) * m by linarith, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by push_cast; omega)])
    rw [push_of_not e1]
    have : u % (c + 1 : ℕ) ≤ ((J + 1 : ℕ) : ℤ) ↔ u % (c + 1 : ℕ) ≤ J := by
      rw [show ((J + 1 : ℕ) : ℤ) = J + 1 by push_cast; ring]; omega
    simp only [mid, this]

/-- The face on the left of the step `j` of `ρ`. -/
noncomputable def stepFace (N : Net n) (ρ : ℤ → Fin n) (j : ℤ) : Tri n := N.faceOf (ρ j) (ρ (j + 1))

/-- The middle face on the left at the slot `j` of `ρ`. -/
noncomputable def midFace (N : Net n) (ρ : ℤ → Fin n) (j : ℤ) : Tri n := N.faceOf (ρ j) (apex N ρ j)

theorem Bounds.dir_apex (h : Bounds N c ρ A) (t : ℤ) : (ρ t, apex N ρ t) ∈ dirEdges N.faces := N.succAt_mem (h.edge t)

theorem Bounds.apex_prev (h : Bounds N c ρ A) {t : ℤ} (ht : LeftTurn N ρ 3 t) :
    N.succAt (ρ t) (apex N ρ t) = apex N ρ (t - 1) := by
  have h0 := h.edge (t - 1)
  rw [sub_add_cancel] at h0
  have h1 : N.succAt (ρ t) (apex N ρ (t - 1)) = ρ (t - 1) := by
    unfold apex; rw [sub_add_cancel]; exact succAt_next h0
  have h2 : (ρ t, apex N ρ (t - 1)) ∈ dirEdges N.faces := by
    unfold apex; rw [sub_add_cancel]; exact dir_next h0
  exact R229o.succAt_inj (N.succAt_mem (h.dir_apex t)) h2 (Eq.trans ht h1.symm)

/-- The first walk of `c + 1` slots: `ρ` with the apex of the step `0` put in. -/
theorem Bounds.mid_one (h : Bounds N c ρ A) (hc : 3 ≤ c) (h0 : stepFace N ρ 0 ∈ A) :
    Bounds N (c + 1) (mid N c ρ 1) (A.erase (stepFace N ρ 0)) := by
  have e0 : ∀ r : ℕ, r ≤ c → mid N c ρ 0 (1 + r) = ρ r := fun r hr => by
    rw [add_comm]; exact mid_old' h.per (Nat.zero_le _) hr
  have hmid : mid N c ρ 1 = push (c + 1) (mid N c ρ 0) 1 (apex N ρ 0) := by
    have := mid_succ (N := N) (ρ := ρ) (c := c) (J := 0) (by omega)
    simpa using this
  have m0 := mid_zero (N := N) (c := c) (ρ := ρ) 0
  have m1 : mid N c ρ 0 1 = ρ 0 := by simpa using e0 0 (by omega)
  have m2 : mid N c ρ 0 2 = ρ 1 := by simpa using e0 1 (by omega)
  refine ⟨mid_per 1, fun t => ?_, fun f hf => h.sub f (Finset.mem_of_mem_erase hf), ?_⟩
  · -- the steps of the walk
    obtain ⟨i, m, rfl⟩ := exists_slot_mod (c := c + 1) (by omega) t
    have hp := fun u => per_mul (g := mid N c ρ 1) (c := c + 1) (mid_per 1) u m
    rw [hp, show (i.val : ℤ) + m * ((c + 1 : ℕ) : ℤ) + 1 = i.val + 1 + m * ((c + 1 : ℕ) : ℤ) by ring, hp]
    obtain ⟨i, hi⟩ := i
    simp only
    rcases i with - | i
    · have := mid_apex (N := N) (c := c) (ρ := ρ) (J := 1) (r := 0) (by omega) (by omega)
      rw [Nat.cast_zero] at this
      rw [Nat.cast_zero, mid_zero, this]
      exact h.dir_apex 0
    · rcases i with - | i
      · have e1 := mid_apex (N := N) (c := c) (ρ := ρ) (J := 1) (r := 0) (by omega) (by omega)
        have e2 := mid_old' (N := N) h.per (J := 1) (r := 1) le_rfl (by omega)
        rw [Nat.cast_zero] at e1
        rw [show ((0 + 1 : ℕ) : ℤ) = 0 + 1 by norm_num, e1, show (0 : ℤ) + 1 + 1 = ((1 : ℕ) : ℤ) + 1 by norm_num, e2]
        exact N.dirEdges_symm _ (dir_next (h.edge 0))
      · have e1 := mid_old' (N := N) h.per (J := 1) (r := i + 1) (by omega) (by omega)
        have e2 := mid_old' (N := N) h.per (J := 1) (r := i + 2) (by omega) (by omega)
        rw [show ((i + 1 + 1 : ℕ) : ℤ) = ((i + 1 : ℕ) : ℤ) + 1 by push_cast; ring, e1,
          show ((i + 1 : ℕ) : ℤ) + 1 + 1 = ((i + 2 : ℕ) : ℤ) + 1 by push_cast; ring, e2]
        have := h.edge ((i + 1 : ℕ) : ℤ)
        rw [show ((i + 1 : ℕ) : ℤ) + 1 = ((i + 2 : ℕ) : ℤ) by push_cast; ring] at this
        exact this
  · intro e
    have h1 := walkChain_push (c := c + 1) (s := 1) (w := apex N ρ 0)
      (mid_per (N := N) (c := c) (ρ := ρ) 0) (by omega) e
    have h2 := walkChain_pad h.per (mid_per (N := N) (c := c) (ρ := ρ) 0) 1 e0 e
    rw [show (1 : ℤ) - 1 = 0 by ring, show (1 : ℤ) + 1 = 2 by ring, m0, m1, m2,
      SixNetLower.bdry_degenerate (.inl rfl), h2] at h1
    have h3 := SixNetLower.bdry_eq_sum N (x := (ρ 0, ρ 1, apex N ρ 0))
      (.inr (.inr (.inr ⟨_, (N.faceOf_spec (h.edge 0)).1, by
        have := faceMatch_faceOf (h.edge 0)
        rw [zero_add] at this
        rw [show faceMatch (ρ 0, ρ 1, apex N ρ 0) _ = 1 by simpa [apex] using this]; exact one_ne_zero⟩))) e
    rw [hmid, h1, ← h.wind e, h3, sub_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f hf => ?_
    have h4 := R183.positive_match_indicator (N.faceOf_spec (h.edge 0)).1 (faceMatch_faceOf (h.edge 0)) f
      (List.mem_toFinset.mp hf)
    have h5 : faceMatch (ρ 0, ρ 1, apex N ρ 0) f = if f = stepFace N ρ 0 then 1 else 0 := by
      simpa [apex, stepFace] using h4
    rw [h5]
    by_cases k : f = stepFace N ρ 0
    · subst k; simp [h0]
    · simp [k]

/-- While `|A| > c² − 4`, every slot of the walk `mid J` has its left face in the set it bounds. -/
theorem Bounds.mid_left (h : Bounds N c ρ A) (h6 : N.SixNet) (hc : 3 ≤ c) (hl : N.balLen = c)
    (hδ : ∑ v ∈ interior N A (Net.SuppEdge (row c ρ)), N.deficit v ≤ 6) (hbig : c ^ 2 < A.card + 4) {J : ℕ} (hJ : J ≤ c)
    {C : Finset (Tri n)} (hCA : C ⊆ A) (hB : Bounds N (c + 1) (mid N c ρ J) C) (hcard : C.card + 2 * J = A.card + 1)
    (hF : ∀ j : ℕ, j < J → stepFace N ρ j ∈ A \ C) (s : ℤ) : N.faceOf (mid N c ρ J s) (mid N c ρ J (s + 1)) ∈ C := by
  by_contra hs
  obtain ⟨i, hi⟩ := exists_slot_eq hB.per (by omega) s
  have hcard1 : (c - 1) ^ 2 + 2 * c = c ^ 2 + 1 := by
    obtain ⟨e, rfl⟩ : ∃ e, c = e + 1 := ⟨c - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  by_cases hne : C.Nonempty
  · have hδ' : ∑ v ∈ interior N C (Net.SuppEdge (row (c + 1) (mid N c ρ J))), N.deficit v ≤ 6 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => N.deficit_nonneg h6 v).trans hδ
      obtain ⟨h1, h2⟩ := (hB.mem_interior_iff (by omega)).mp hv
      refine (h.mem_interior_iff (by omega)).mpr ⟨fun f hf hvf => hCA (h1 f hf hvf), fun t ht => ?_⟩
      obtain ⟨j, m, rfl⟩ := exists_slot_mod (c := c) (by omega) t
      rw [per_mul h.per] at ht
      rcases lt_or_ge j.val J with hj | hj
      · refine (Finset.mem_sdiff.mp (hF j hj)).2 (h1 _ (N.faceOf_spec (h.edge j)).1 ?_)
        rw [← ht]; exact fst_mem_faceOf (h.edge j)
      · exact h2 _ (by rw [← ht]; exact mid_old hj j.isLt)
    have := blocked_bound hB.isRow hB.moves hB.sub hB.wind h6 ⟨i, by
      rw [row_next hB.per, ← hi 1]
      have h0 := hi 0
      simp only [add_zero] at h0
      rw [show row (c + 1) (mid N c ρ J) i = mid N c ρ J s from h0.symm]; exact hs⟩ hne hδ'
      (by rw [hl]; push_cast; rfl)
    rw [show c + 1 - 2 = c - 1 by omega] at this
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty] at hcard
    nlinarith

/-- The state after `J ≥ 1` apexes: the walk `mid J` bounds `A` less the `2 J − 1` faces passed, unless `|A| ≤ c² −
4`. -/
theorem Bounds.mid_bounds (h : Bounds N c ρ A) (h6 : N.SixNet) (hc : 3 ≤ c) (hl : N.balLen = c)
    (hδ : ∑ v ∈ interior N A (Net.SuppEdge (row c ρ)), N.deficit v ≤ 6) (ht : ∀ s, LeftTurn N ρ 3 s)
    (hbig : c ^ 2 < A.card + 4) : ∀ J : ℕ, 1 ≤ J → J ≤ c → ∃ C ⊆ A, Bounds N (c + 1) (mid N c ρ J) C ∧
      C.card + 2 * J = A.card + 1 ∧ (∀ j : ℕ, j < J → stepFace N ρ j ∈ A \ C) ∧
      (∀ j : ℕ, 1 ≤ j → j < J → midFace N ρ j ∈ A \ C) ∧
      ∀ f ∈ A \ C, ∃ j : ℕ, j < J ∧ (f = stepFace N ρ j ∨ f = midFace N ρ j) := by
  intro J h1
  induction J, h1 using Nat.le_induction with
  | base =>
    intro _
    have h0 : stepFace N ρ 0 ∈ A := by
      by_contra h0
      have hne : A.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; rintro rfl
        rw [Finset.card_empty] at hbig; nlinarith
      have := blocked_bound h.isRow h.moves h.sub h.wind h6 ⟨⟨0, by omega⟩, by rw [row_next h.per]; exact h0⟩ hne hδ
        (by rw [hl]; exact le_self_add)
      have h2 : (c - 2) ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    refine ⟨A.erase (stepFace N ρ 0), Finset.erase_subset _ _, h.mid_one hc h0, ?_, fun j hj => ?_,
      fun j h2 h3 => by omega,
      fun f hf => ⟨0, one_pos, .inl ?_⟩⟩
    · have := Finset.card_erase_add_one h0; omega
    · obtain rfl : j = 0 := by omega
      simpa using h0
    · obtain ⟨h2, h3⟩ := Finset.mem_sdiff.mp hf
      by_contra h4
      exact h3 (Finset.mem_erase.mpr ⟨h4, h2⟩)
  | succ J hJ ih =>
    intro hJc
    obtain ⟨C, hCA, hB, hcard, hF, hG, honto⟩ := ih (by omega)
    have a0 : mid N c ρ J (J + 1) = ρ J := mid_old le_rfl (by omega)
    have a1 : mid N c ρ J (J + 1 + 1) = ρ (J + 1) := by
      have := mid_old' (N := N) h.per (J := J) (r := J + 1) (by omega) hJc
      push_cast at this; exact this
    have a2 : mid N c ρ J (J + 1 - 1) = apex N ρ (J - 1) := by
      have := mid_apex (N := N) (c := c) (ρ := ρ) (J := J) (r := J - 1) (by omega) (by omega)
      rw [Nat.cast_sub hJ, Nat.cast_one, sub_add_cancel] at this
      rw [add_sub_cancel_right]; exact this
    have hap := h.apex_prev (ht J)
    have hfs : N.faceOf (mid N c ρ J (J + 1)) (mid N c ρ J (J + 1 + 1)) = stepFace N ρ J := by rw [a0, a1]; rfl
    have hfm : N.faceOf (mid N c ρ J (J + 1 - 1)) (mid N c ρ J (J + 1)) = midFace N ρ J := by
      rw [a0, a2, ← hap]; exact faceOf_last (h.dir_apex J)
    have hmem := h.mid_left h6 hc hl hδ hbig (by omega) hCA hB hcard hF
    have hlt : LeftTurn N (mid N c ρ J) 2 (J + 1) := by
      unfold LeftTurn
      rw [a0, a1, a2, ← hap]; rfl
    have m1 := hmem (J + 1)
    have m2 := hmem (J + 1 - 1)
    rw [sub_add_cancel] at m2
    obtain ⟨hB', hne⟩ := hB.fold (by omega) hlt m1 m2
    rw [hfs, hfm] at hB' hne
    rw [hfs] at m1
    rw [hfm] at m2
    have hapx : apex N (mid N c ρ J) (J + 1) = apex N ρ J := by unfold apex; rw [a0, a1]
    rw [hapx, ← mid_succ (by omega)] at hB'
    have hsub : (C.erase (stepFace N ρ J)).erase (midFace N ρ J) ⊆ C :=
      (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    refine ⟨_, hsub.trans hCA, hB', ?_, fun j hj => ?_, fun j h2 hj => ?_, fun f hf => ?_⟩
    · have e1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne.symm, m2⟩)
      have e2 := Finset.card_erase_add_one m1
      omega
    · rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with hj | rfl
      · obtain ⟨k1, k2⟩ := Finset.mem_sdiff.mp (hF j hj)
        exact Finset.mem_sdiff.mpr ⟨k1, fun h' => k2 (hsub h')⟩
      · exact Finset.mem_sdiff.mpr ⟨hCA m1, by simp⟩
    · rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with hj | rfl
      · obtain ⟨k1, k2⟩ := Finset.mem_sdiff.mp (hG j h2 hj)
        exact Finset.mem_sdiff.mpr ⟨k1, fun h' => k2 (hsub h')⟩
      · exact Finset.mem_sdiff.mpr ⟨hCA m2, by simp⟩
    · obtain ⟨k1, k2⟩ := Finset.mem_sdiff.mp hf
      by_cases hfC : f ∈ C
      · refine ⟨J, by omega, ?_⟩
        by_contra hcon
        push Not at hcon
        exact k2 (Finset.mem_erase.mpr ⟨hcon.2, Finset.mem_erase.mpr ⟨hcon.1, hfC⟩⟩)
      · obtain ⟨j, hj, h'⟩ := honto f (Finset.mem_sdiff.mpr ⟨k1, hfC⟩)
        exact ⟨j, by omega, h'⟩

/-- **One row down.** If every slot has three faces on the left and `|A| > c² − 4`, the band of one row below `ρ`
exists. -/
theorem Bounds.row_down (h : Bounds N c ρ A) (h6 : N.SixNet) (hc : 3 ≤ c) (hl : N.balLen = c)
    (hδ : ∑ v ∈ interior N A (Net.SuppEdge (row c ρ)), N.deficit v ≤ 6) (ht : ∀ s, LeftTurn N ρ 3 s)
    (hbig : c ^ 2 < A.card + 4) :
    ∃ Φ C, Band N c 0 ρ (fun _ => 0) A Φ (fun _ => 1) C := by
  obtain ⟨C, hCA, hB, hcard, hF, hG, honto⟩ := h.mid_bounds h6 hc hl hδ ht hbig c (by omega) le_rfl
  have hmem := h.mid_left h6 hc hl hδ hbig le_rfl hCA hB hcard hF 0
  have a0 := mid_zero (N := N) (c := c) (ρ := ρ) c
  have a1 : mid N c ρ c (0 + 1) = apex N ρ 0 := by
    have := mid_apex (N := N) (c := c) (ρ := ρ) (J := c) (r := 0) (by omega) (by omega)
    simpa using this
  have a2 : mid N c ρ c (0 - 1) = apex N ρ (0 - 1) := by
    have h1 := mid_apex (N := N) (c := c) (ρ := ρ) (J := c) (r := c - 1) (by omega) (by omega)
    rw [← mid_per, ← h.apex_per (0 - 1)]
    rw [show (0 : ℤ) - 1 + ((c + 1 : ℕ) : ℤ) = ((c - 1 : ℕ) : ℤ) + 1 by omega, h1]
    congr 1; omega
  have hap := h.apex_prev (ht 0)
  have hg : N.faceOf (mid N c ρ c 0) (mid N c ρ c (0 + 1)) = midFace N ρ 0 := by rw [a0, a1]; rfl
  have hapx : apex N (mid N c ρ c) 0 = apex N ρ (0 - 1) := by
    rw [← hap]; unfold apex; rw [a0, a1]; rfl
  have hw := hB.wind_fold_one (s := 0) (by omega) (by unfold LeftTurn; rw [a0, a1, a2, ← hap]; rfl) hmem
  rw [hg] at hmem hw
  rw [hapx] at hw
  have hgper : ∀ t, (fun u => apex N ρ (u - 1)) (t + c) = (fun u => apex N ρ (u - 1)) t := fun t => by
    simp only; rw [← h.apex_per (t - 1)]; congr 1; ring
  have hpad := fun e => walkChain_pad (g := fun u => apex N ρ (u - 1)) hgper
    (push_per (s := 0) (w := apex N ρ (0 - 1)) (mid_per (N := N) (c := c) (ρ := ρ) c)) 0 (fun r hr => by
      rw [zero_add]
      rcases r with - | r
      · rw [Nat.cast_zero, push_self]
      · rw [push_of_not, Nat.cast_succ, mid_apex (by omega) (by omega)]
        · simp only [add_sub_cancel_right]
        intro h'
        rw [sub_zero] at h'
        have := Int.le_of_dvd (by push_cast; omega) h'
        push_cast at this; omega) e
  set D := C.erase (midFace N ρ 0) with hD
  have hDA : D ⊆ A := (Finset.erase_subset _ _).trans hCA
  have hcard' := Finset.card_erase_add_one hmem
  rw [← hD] at hcard'
  have hcD : ∀ {f}, f ∈ A \ C → f ∈ A \ D := fun hf =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hf).1, fun h' => (Finset.mem_sdiff.mp hf).2 (Finset.mem_of_mem_erase h')⟩
  have hsF : ∀ t, stepFace N ρ t ∈ A \ D := fun t => by
    obtain ⟨j, hj⟩ := exists_slot_eq h.per (by omega) t
    have e1 := hj 0
    rw [add_zero, add_zero] at e1
    have : stepFace N ρ t = stepFace N ρ j.val := by unfold stepFace; rw [e1, hj 1]
    rw [this]; exact hcD (hF j j.isLt)
  have hsG : ∀ t, midFace N ρ t ∈ A \ D := fun t => by
    obtain ⟨j, hj⟩ := exists_slot_eq h.per (by omega) t
    have e1 := hj 0
    rw [add_zero, add_zero] at e1
    have : midFace N ρ t = midFace N ρ j.val := by unfold midFace apex; rw [e1, hj 1]
    rw [this]
    rcases Nat.eq_zero_or_pos j.val with h0 | h0
    · rw [h0]; exact Finset.mem_sdiff.mpr ⟨hCA hmem, by simp [hD]⟩
    · exact hcD (hG j h0 j.isLt)
  have hE : ∀ t, (ρ (t - 1), ρ t) ∈ dirEdges N.faces := fun t => by
    have := h.edge (t - 1); rwa [sub_add_cancel] at this
  have hEa : ∀ t, N.succAt (ρ (t - 1)) (ρ t) = apex N ρ (t - 1) := fun t => by unfold apex; rw [sub_add_cancel]
  have hstair : ∀ y : ℤ, Stair c 0 fun _ => y := fun y => ⟨fun _ => .inl rfl, fun _ => by simp⟩
  refine ⟨fun s y => if y = 1 then apex N ρ (s - 1) else ρ s, D, hstair 0, hstair 1, fun _ => zero_le_one,
    fun s y => ?_,
    fun s => by simp, ⟨hgper, fun t => ?_, fun f hf => h.sub f (hDA hf), fun e => ?_⟩, hDA, fun s y h1 h2 => ?_,
    fun s y h1 h2 => ?_, ?_, fun f hf => ?_, fun s => .inr ?_⟩
  · simp only [Nat.cast_zero, add_zero, h.per]
    rw [show s + (c : ℤ) - 1 = s - 1 + c by ring, h.apex_per]
  · change (apex N ρ (t - 1), apex N ρ (t + 1 - 1)) ∈ _
    rw [add_sub_cancel_right, ← h.apex_prev (ht t)]
    exact N.dirEdges_symm _ (dir_next (h.dir_apex t))
  · exact (hw e).trans (hpad e)
  · obtain rfl : y = 0 := by omega
    simp only [zero_add, if_true, add_sub_cancel_right]
    rw [if_neg (by norm_num)]
    exact ⟨h.dir_apex s, h.apex_prev (ht s), hsG s⟩
  · obtain rfl : y = 0 := by omega
    simp only [zero_add, if_true]
    rw [if_neg (by norm_num), if_neg (by norm_num)]
    refine ⟨hE s, hEa s, ?_⟩
    have := hsF (s - 1)
    unfold stepFace at this; rwa [sub_add_cancel] at this
  · simp only [sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    omega
  · have hcase : ∃ j : ℤ, f = stepFace N ρ j ∨ f = midFace N ρ j := by
      obtain ⟨k1, k2⟩ := Finset.mem_sdiff.mp hf
      by_cases hfC : f ∈ C
      · refine ⟨0, .inr ?_⟩
        by_contra h'
        exact k2 (Finset.mem_erase.mpr ⟨h', hfC⟩)
      · obtain ⟨j, -, h'⟩ := honto f (Finset.mem_sdiff.mpr ⟨k1, hfC⟩)
        exact ⟨j, h'⟩
    obtain ⟨j, rfl | rfl⟩ := hcase
    · refine ⟨j + 1, 0, le_rfl, one_pos, .inr ?_⟩
      simp only [zero_ne_one, if_false, add_sub_cancel_right]; rfl
    · refine ⟨j, 0, le_rfl, one_pos, .inl ?_⟩
      simp only [zero_add, if_true, add_sub_cancel_right, zero_ne_one, if_false]; rfl
  · -- three faces on the right at the new row
    have q1 : N.succAt (apex N ρ (s - 1)) (apex N ρ (s - 1 - 1)) = ρ (s - 1) := by
      rw [← h.apex_prev (ht (s - 1))]; exact succAt_next (h.dir_apex (s - 1))
    have q2 : N.succAt (apex N ρ (s - 1)) (ρ (s - 1)) = ρ s := by
      rw [← hEa s]; exact succAt_last (hE s)
    have q3 : N.succAt (apex N ρ (s - 1)) (ρ s) = apex N ρ s := by
      rw [← h.apex_prev (ht s)]; exact succAt_last (h.dir_apex s)
    have f1 : N.faceOf (apex N ρ (s - 1)) (apex N ρ (s - 1 - 1)) = midFace N ρ (s - 1) := by
      rw [← h.apex_prev (ht (s - 1))]; exact faceOf_next (h.dir_apex (s - 1))
    have f2 : N.faceOf (apex N ρ (s - 1)) (ρ (s - 1)) = stepFace N ρ (s - 1) := by
      unfold stepFace; rw [sub_add_cancel, ← hEa s]; exact faceOf_last (hE s)
    have f3 : N.faceOf (apex N ρ (s - 1)) (ρ s) = midFace N ρ s := by
      rw [← h.apex_prev (ht s)]; exact faceOf_last (h.dir_apex s)
    have htn : 6 - turn (fun _ => (1 : ℤ)) s = 3 := by unfold turn; simp
    rw [htn]
    simp only [RightTurn, path, if_true, add_sub_cancel_right]
    refine ⟨by rw [← q3, ← q2, ← q1]; rfl, fun j hj => ?_⟩
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · rw [Function.iterate_zero_apply, f1]; exact (Finset.mem_sdiff.mp (hsG _)).2
    · rw [Function.iterate_one, q1, f2]; exact (Finset.mem_sdiff.mp (hsF _)).2
    · rw [show (N.succAt (apex N ρ (s - 1)))^[2] (apex N ρ (s - 1 - 1)) = ρ s by rw [← q2, ← q1]; rfl, f3]
      exact (Finset.mem_sdiff.mp (hsG _)).2

end Chambers.Grow
