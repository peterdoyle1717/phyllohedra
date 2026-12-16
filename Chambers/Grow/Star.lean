import Chambers.Grow.Embed

/-!
# A point of the open strip in every face with its vertices (spec notes/g1-specs/2026-12-16-strip-r1.md, S9)

If a point of the open strip has weights `w` in some triangle, and the face `f` of the net has all vertices with non-zero
weights, then some triangle of the strip with the face `f` contains the point, with the same weights (`Strip.star`).
Inside a triangle there is one such face; on an edge there are two, the faces of the two triangles at the edge; at a
lattice point, which has degree 6, the six faces are those of the six triangles there. -/

namespace Chambers.Grow

open Classical PC Chambers.Disc

variable {n c b : ℕ} {N : Net n} {φ : ℤ → ℤ → Fin n} {l u : ℤ} {A B : Finset (Tri n)} {x y z : Fin n}

theorem Ccw.not_reverse (h : Ccw N x y z) : ¬ Ccw N y x z := fun h' => by
  have h1 : (N.succAt x)^[2] y = (N.succAt x)^[0] y := by
    change N.succAt x (N.succAt x y) = y
    rw [h.2]; exact h'.rot.2
  have h2 := (iterate_eq_iff h.1).mp h1
  have h3 := three_le_link (N := N) x
  rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h2
  omega

/-- A face with two given vertices lies on one side or the other of the edge between them. -/
theorem face_of_two {f : Tri n} (hf : f ∈ N.faces) (hx : x ∈ f.verts) (hy : y ∈ f.verts) (hxy : x ≠ y) :
    ((x, y) ∈ dirEdges N.faces ∧ f = N.faceOf x y) ∨ (y, x) ∈ dirEdges N.faces ∧ f = N.faceOf y x := by
  have key : (x, y) ∈ f.dirEdges ∨ (y, x) ∈ f.dirEdges := by
    obtain ⟨p, q, r⟩ := f
    simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton] at hx hy
    simp only [Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp at hxy ⊢
  rcases key with k | k
  · exact .inl ⟨N.mem_dirEdges_of_mem_face hf k, (N.faceOf_eq_of_mem hf k).symm⟩
  · exact .inr ⟨N.mem_dirEdges_of_mem_face hf k, (N.faceOf_eq_of_mem hf k).symm⟩

/-- Some lattice triangle has the corners `p` and `q`, and its face, if its rung is developed, is that of the reversed
edge from `φ q` to `φ p`. For an edge `p → q` of a triangle, `corners_across` gives the triangle on the other side. -/
def Across (N : Net n) (φ : ℤ → ℤ → Fin n) (p q : ℤ × ℤ) : Prop := ∃ j : Bool × ℤ × ℤ, p ∈ pts j ∧ q ∈ pts j ∧
  (Rung N φ j.2.1 j.2.2 → rungFace N φ j = N.faceOf (φ q.1 q.2) (φ p.1 p.2))

theorem corners_across {s y : ℤ} (h : Rung N φ s y) (t : Bool) : ∃ p q r : ℤ × ℤ, (∀ z, z ∈ pts (t, s, y) ↔
    z = p ∨ z = q ∨ z = r) ∧ Ccw N (φ p.1 p.2) (φ q.1 q.2) (φ r.1 r.2) ∧
    rungFace N φ (t, s, y) = N.faceOf (φ p.1 p.2) (φ q.1 q.2) ∧ Across N φ p q ∧ Across N φ q r ∧ Across N φ r p := by
  cases t
  · refine ⟨(s - 1, y), (s, y), (s, y + 1), fun z => by simp [pts], h.2, rfl,
      ⟨(true, s - 1, y - 1), by simp [pts], by simp [pts], fun k => ?_⟩, ⟨(true, s, y), by simp [pts], by simp [pts],
      fun k => ?_⟩, ⟨(true, s - 1, y), by simp [pts], by simp [pts], fun k => ?_⟩⟩
    · have := k.1.faceOf_rot
      simp only [sub_add_cancel] at this
      simp only [rungFace, sub_add_cancel]; exact this.symm
    · exact (k.1.rot.faceOf_rot.trans k.1.faceOf_rot).symm
    · simp only [rungFace, sub_add_cancel]
  · refine ⟨(s, y), (s + 1, y + 1), (s, y + 1), fun z => by simp [pts], h.1, rfl,
      ⟨(false, s + 1, y), by simp [pts], by simp [pts], fun k => ?_⟩, ⟨(false, s + 1, y + 1), by simp [pts], by simp [pts],
      fun k => ?_⟩, ⟨(false, s, y), by simp [pts], by simp [pts], fun k => ?_⟩⟩
    · have := k.2.rot.faceOf_rot.trans k.2.faceOf_rot
      simp only [add_sub_cancel_right] at this
      simp only [rungFace, add_sub_cancel_right]; exact this.symm
    · simp only [rungFace, add_sub_cancel_right]
    · exact k.2.faceOf_rot.symm

/-- The corners of a triangle have different images. -/
theorem pts_inj {s y : ℤ} (h : Rung N φ s y) {t : Bool} {z z' : ℤ × ℤ} (hz : z ∈ pts (t, s, y)) (hz' : z' ∈ pts (t, s, y))
    (he : φ z.1 z.2 = φ z'.1 z'.2) : z = z' := by
  obtain ⟨p, q, r, e, hN, -⟩ := corners_ccw h t
  have h1 := hN.ne
  have h2 := hN.rot.ne
  have h3 := hN.rot.rot.ne
  rw [e] at hz hz'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hz'
  rcases hz with rfl | rfl | rfl <;> rcases hz' with rfl | rfl | rfl <;> first | rfl | exact absurd he (by tauto)

theorem pts_face {s y : ℤ} (h : Rung N φ s y) {t : Bool} {v : Fin n} :
    v ∈ (rungFace N φ (t, s, y)).verts ↔ ∃ z ∈ pts (t, s, y), φ z.1 z.2 = v := by
  cases t
  · rw [(rungFace_verts h).2]; simp [pts, eq_comm]
  · rw [(rungFace_verts h).1]; simp [pts, eq_comm]

/-- A point with the weights `w` is in every triangle with all corners of non-zero weight. -/
theorem Lift.move {w : Fin n → ℝ} {t t' : Bool} {s y s' y' : ℤ} {X Y : ℝ} (hi : Lift φ w (t, s, y) X Y)
    (h : Rung N φ s y) (h' : Rung N φ s' y') (hw : ∀ v, w v ≠ 0 → v ∈ (rungFace N φ (t, s, y)).verts)
    (hz : ∀ z ∈ pts (t, s, y), w (φ z.1 z.2) ≠ 0 → z ∈ pts (t', s', y')) : Lift φ w (t', s', y') X Y := by
  have key : ∀ g, ave φ w (t', s', y') g = ave φ w (t, s, y) g := fun g => by
    have h1 : ave φ w (t, s, y) g = ∑ z ∈ (pts (t, s, y)).toFinset ∩ (pts (t', s', y')).toFinset, w (φ z.1 z.2) * g z := by
      refine (Finset.sum_subset Finset.inter_subset_left fun z k k' => ?_).symm
      by_cases k2 : w (φ z.1 z.2) = 0
      · rw [k2, zero_mul]
      · exact absurd (Finset.mem_inter.mpr ⟨k, List.mem_toFinset.mpr (hz z (List.mem_toFinset.mp k) k2)⟩) k'
    rw [h1]
    refine (Finset.sum_subset Finset.inter_subset_right fun z k k' => ?_).symm
    by_cases k2 : w (φ z.1 z.2) = 0
    · rw [k2, zero_mul]
    · obtain ⟨z0, k3, k4⟩ := (pts_face h).mp (hw _ k2)
      have := pts_inj h' (hz z0 k3 (by rw [k4]; exact k2)) (List.mem_toFinset.mp k) k4
      subst this
      exact absurd (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr k3, k⟩) k'
  exact ⟨(key _).trans hi.one, (key _).trans hi.fst, (key _).trans hi.snd⟩

/-- The height of a point lies between those of the corners of every triangle with all corners of non-zero weight. -/
theorem Lift.range {w : Fin n → ℝ} {t t' : Bool} {s y s' y' : ℤ} {X Y : ℝ} (hi : Lift φ w (t, s, y) X Y)
    (hb : b ≤ c) (hw : ∀ v, 0 ≤ w v) (hz : ∀ z ∈ pts (t, s, y), w (φ z.1 z.2) ≠ 0 → z ∈ pts (t', s', y')) :
    (ht c b s' y' : ℝ) - c ≤ b * X - c * Y ∧ b * X - c * Y ≤ ht c b s' y' := by
  rw [← ave_ht hi]
  have h1 := hi.one
  constructor
  · calc (ht c b s' y' : ℝ) - c = ave φ w (t, s, y) (fun _ => 1) * (ht c b s' y' - c) := by rw [h1, one_mul]
      _ ≤ _ := by
        rw [ave, ave, Finset.sum_mul]
        refine Finset.sum_le_sum fun z k => ?_
        by_cases k2 : w (φ z.1 z.2) = 0
        · simp [k2]
        · rw [mul_one]
          refine mul_le_mul_of_nonneg_left ?_ (hw _)
          exact_mod_cast (pts_ht (c := c) hb (hz z (List.mem_toFinset.mp k) k2)).1
  · calc _ ≤ ave φ w (t, s, y) (fun _ => 1) * (ht c b s' y' : ℝ) := by
          rw [ave, ave, Finset.sum_mul]
          refine Finset.sum_le_sum fun z k => ?_
          by_cases k2 : w (φ z.1 z.2) = 0
          · simp [k2]
          · rw [mul_one]
            refine mul_le_mul_of_nonneg_left ?_ (hw _)
            exact_mod_cast (pts_ht (c := c) hb (hz z (List.mem_toFinset.mp k) k2)).2
      _ = _ := by rw [h1, one_mul]

namespace Strip

variable (h : Strip N c b φ l u A B)
include h

/-- The six faces at a point of the open strip. -/
theorem around (hb : b ≤ c) {s y : ℤ} (h1 : l < ht c b s y) (h2 : ht c b s y < u) {f : Tri n} (hf : f ∈ N.faces)
    (hv : φ s y ∈ f.verts) : ∃ t s' y', (s, y) ∈ pts (t, s', y') ∧ l < ht c b s' y' ∧ ht c b s' y' < u + c ∧
      rungFace N φ (t, s', y') = f := by
  have hb' : (b : ℤ) ≤ c := by exact_mod_cast hb
  have hu := h.lt
  have r1 := h.dev.rung s y h1 (by omega)
  have r2 := h.dev.rung (s + 1) y (by rw [ht_right]; omega) (by rw [ht_right]; omega)
  have e3 : ht c b (s - 1) (y - 1) = ht c b s y + c - b := by rw [ht_pred, ht_left]; ring
  have r3 := h.dev.rung (s - 1) (y - 1) (by omega) (by omega)
  have r4 := h.dev.rung s (y - 1) (by rw [ht_pred]; omega) (by rw [ht_pred]; omega)
  have k0 := Dev.right r2
  obtain ⟨k1, k2, -⟩ := Dev.about r1
  have k3 := Dev.left r3
  obtain ⟨k4, k5⟩ := Dev.above r4
  have h6 := h.flat s y h1 h2
  obtain ⟨x, hx, rfl⟩ : ∃ x, (φ s y, x) ∈ dirEdges N.faces ∧ N.faceOf (φ s y) x = f := by
    obtain ⟨p, q, r⟩ := f
    simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton] at hv
    have hm : ∀ {x}, (φ s y, x) ∈ Tri.dirEdges (p, q, r) →
        ∃ x, (φ s y, x) ∈ dirEdges N.faces ∧ N.faceOf (φ s y) x = (p, q, r) := fun {x} k =>
      ⟨x, N.mem_dirEdges_of_mem_face hf k, N.faceOf_eq_of_mem hf k⟩
    rcases hv with k | k | k
    · exact hm (x := q) (by simp [Tri.dirEdges, k])
    · exact hm (x := r) (by simp [Tri.dirEdges, k])
    · exact hm (x := p) (by simp [Tri.dirEdges, k])
  obtain ⟨i, hi, rfl⟩ := exists_iterate k0.1 hx
  rw [h6] at hi
  have s1 : (N.succAt (φ s y))^[1] (φ (s + 1) y) = φ (s + 1) (y + 1) := k0.2
  have s2 : (N.succAt (φ s y))^[2] (φ (s + 1) y) = φ s (y + 1) := by
    rw [Function.iterate_succ_apply', s1]; exact k1.2
  have s3 : (N.succAt (φ s y))^[3] (φ (s + 1) y) = φ (s - 1) y := by
    rw [Function.iterate_succ_apply', s2]; exact k2.2
  have s4 : (N.succAt (φ s y))^[4] (φ (s + 1) y) = φ (s - 1) (y - 1) := by
    rw [Function.iterate_succ_apply', s3]; exact k3.2
  have s5 : (N.succAt (φ s y))^[5] (φ (s + 1) y) = φ s (y - 1) := by
    rw [Function.iterate_succ_apply', s4]; exact k4.2
  interval_cases i
  · refine ⟨false, s + 1, y, by simp [pts], by rw [ht_right]; omega, by rw [ht_right]; omega, ?_⟩
    simp only [rungFace, add_sub_cancel_right]; rfl
  · exact ⟨true, s, y, by simp [pts], h1, by omega, by rw [s1]; rfl⟩
  · refine ⟨false, s, y, by simp [pts], h1, by omega, ?_⟩
    rw [s2]; exact r1.2.faceOf_rot.symm
  · refine ⟨true, s - 1, y - 1, by simp [pts], by omega, by omega, ?_⟩
    rw [s3]
    have := r3.1.faceOf_rot
    simp only [sub_add_cancel] at this
    simp only [rungFace, sub_add_cancel]; exact this.symm
  · refine ⟨false, s, y - 1, by simp [pts], by rw [ht_pred]; omega, by rw [ht_pred]; omega, ?_⟩
    rw [s4]
    have := r4.2.rot.faceOf_rot.trans r4.2.faceOf_rot
    simp only [sub_add_cancel] at this
    exact this.symm
  · refine ⟨true, s, y - 1, by simp [pts], by rw [ht_pred]; omega, by rw [ht_pred]; omega, ?_⟩
    rw [s5]
    have := r4.1.rot.faceOf_rot.trans r4.1.faceOf_rot
    simp only [sub_add_cancel] at this
    simp only [rungFace, sub_add_cancel]; exact this.symm

/-- **The point is in a triangle of every face with its vertices.** -/
theorem star (hb : b ≤ c) {w : Fin n → ℝ} (hw : ∀ v, 0 ≤ w v) {t : Bool} {s y : ℤ} {X Y : ℝ}
    (hi : Lift φ w (t, s, y) X Y) (hr : Rung N φ s y) (hP : (l : ℝ) < b * X - c * Y) (hP' : b * X - c * Y < u)
    (hv : ∀ v, w v ≠ 0 → v ∈ (rungFace N φ (t, s, y)).verts) {f : Tri n} (hf : f ∈ N.faces)
    (hfv : ∀ v, w v ≠ 0 → v ∈ f.verts) : ∃ t' s' y', l < ht c b s' y' ∧ ht c b s' y' < u + c ∧
      Lift φ w (t', s', y') X Y ∧ rungFace N φ (t', s', y') = f := by
  -- it is enough to have a triangle with the corners of non-zero weight
  have enough : ∀ j : Bool × ℤ × ℤ, (∀ z ∈ pts (t, s, y), w (φ z.1 z.2) ≠ 0 → z ∈ pts j) →
      (Rung N φ j.2.1 j.2.2 → rungFace N φ j = f) → ∃ t' s' y', l < ht c b s' y' ∧ ht c b s' y' < u + c ∧
      Lift φ w (t', s', y') X Y ∧ rungFace N φ (t', s', y') = f := by
    rintro ⟨t', s', y'⟩ k1 k2
    obtain ⟨a1, a2⟩ := hi.range hb hw k1
    have b1 : l < ht c b s' y' := by exact_mod_cast hP.trans_le a2
    have b2 : ht c b s' y' < u + c := by
      have : (ht c b s' y' : ℝ) < u + c := by linarith
      exact_mod_cast this
    have hr' := h.dev.rung s' y' b1 (by omega)
    exact ⟨t', s', y', b1, b2, hi.move hr hr' hv k1, k2 hr'⟩
  obtain ⟨p, q, r, hpts, hN, hF, x1, x2, x3⟩ := corners_across hr t
  -- one corner
  have one : ∀ p q r : ℤ × ℤ, (∀ z, z ∈ pts (t, s, y) ↔ z = p ∨ z = q ∨ z = r) → w (φ p.1 p.2) ≠ 0 → w (φ q.1 q.2) = 0 →
      w (φ r.1 r.2) = 0 → ∃ t' s' y', l < ht c b s' y' ∧ ht c b s' y' < u + c ∧
      Lift φ w (t', s', y') X Y ∧ rungFace N φ (t', s', y') = f := by
    intro p q r hpts wp wq wr
    have hz : ∀ z ∈ pts (t, s, y), w (φ z.1 z.2) ≠ 0 → z = p := fun z k k2 => by
      rcases (hpts z).mp k with rfl | rfl | rfl
      · rfl
      · exact absurd wq k2
      · exact absurd wr k2
    have e : b * X - c * Y = (ht c b p.1 p.2 : ℝ) := by
      have hone := hi.one
      rw [← ave_ht hi]
      have key : ∀ g, ave φ w (t, s, y) g = w (φ p.1 p.2) * g p := fun g =>
        Finset.sum_eq_single p (fun z k k2 => by
          by_cases k3 : w (φ z.1 z.2) = 0
          · rw [k3, zero_mul]
          · exact absurd (hz z (List.mem_toFinset.mp k) k3) k2) fun k =>
            absurd (List.mem_toFinset.mpr ((hpts p).mpr (.inl rfl))) k
      rw [key] at hone ⊢
      rw [mul_one] at hone
      rw [hone, one_mul]
    rw [e] at hP hP'
    obtain ⟨t', s', y', k1, -, -, k4⟩ := h.around hb (by exact_mod_cast hP) (by exact_mod_cast hP') hf (hfv _ wp)
    exact enough (t', s', y') (fun z k k2 => by rw [hz z k k2]; exact k1) fun _ => k4
  -- two corners
  have two : ∀ p q r : ℤ × ℤ, (∀ z, z ∈ pts (t, s, y) ↔ z = p ∨ z = q ∨ z = r) →
      Ccw N (φ p.1 p.2) (φ q.1 q.2) (φ r.1 r.2) → rungFace N φ (t, s, y) = N.faceOf (φ p.1 p.2) (φ q.1 q.2) →
      Across N φ p q → w (φ p.1 p.2) ≠ 0 → w (φ q.1 q.2) ≠ 0 → w (φ r.1 r.2) = 0 → ∃ t' s' y', l < ht c b s' y' ∧
      ht c b s' y' < u + c ∧ Lift φ w (t', s', y') X Y ∧ rungFace N φ (t', s', y') = f := by
    intro p q r hpts hN hF hx wp wq wr
    rcases face_of_two hf (hfv _ wp) (hfv _ wq) hN.ne with ⟨-, k⟩ | ⟨-, k⟩
    · exact enough (t, s, y) (fun z k _ => k) fun _ => by rw [hF, k]
    · obtain ⟨j, j1, j2, j3⟩ := hx
      refine enough j (fun z k k2 => ?_) fun k2 => by rw [j3 k2, k]
      rcases (hpts z).mp k with rfl | rfl | rfl
      · exact j1
      · exact j2
      · exact absurd wr k2
  have p2 : ∀ z, z ∈ pts (t, s, y) ↔ z = q ∨ z = r ∨ z = p := fun z => by rw [hpts]; tauto
  have p3 : ∀ z, z ∈ pts (t, s, y) ↔ z = r ∨ z = p ∨ z = q := fun z => by rw [hpts]; tauto
  by_cases wp : w (φ p.1 p.2) = 0 <;> by_cases wq : w (φ q.1 q.2) = 0 <;> by_cases wr : w (φ r.1 r.2) = 0
  · exfalso
    have hone := hi.one
    rw [ave, Finset.sum_eq_zero] at hone
    · exact zero_ne_one hone
    · intro z k
      rcases (hpts z).mp (List.mem_toFinset.mp k) with rfl | rfl | rfl <;> simp [wp, wq, wr]
  · exact one r p q p3 wr wp wq
  · exact one q r p p2 wq wr wp
  · exact two q r p p2 hN.rot (hF.trans hN.faceOf_rot.symm) x2 wq wr wp
  · exact one p q r hpts wp wq wr
  · exact two r p q p3 hN.rot.rot (hF.trans (hN.rot.faceOf_rot.trans hN.faceOf_rot).symm) x3 wr wp wq
  · exact two p q r hpts hN hF x1 wp wq wr
  · rcases face_of_two hf (hfv _ wp) (hfv _ wq) hN.ne with ⟨-, k⟩ | ⟨k', k⟩
    · exact enough (t, s, y) (fun z k _ => k) fun _ => by rw [hF, k]
    · exfalso
      have k2 := hfv _ wr
      have k3 : Ccw N (φ q.1 q.2) (φ p.1 p.2) (N.succAt (φ q.1 q.2) (φ p.1 p.2)) := ⟨k', rfl⟩
      rw [k, k3.verts] at k2
      simp only [Finset.mem_insert, Finset.mem_singleton] at k2
      rcases k2 with k2 | k2 | k2
      · exact hN.rot.ne k2.symm
      · exact hN.rot.rot.ne k2
      · rw [← k2] at k3; exact hN.not_reverse k3

end Strip

end Chambers.Grow
