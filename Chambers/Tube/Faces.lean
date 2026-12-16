import Chambers.Tube.Count

/-!
# Faces, end lines and frames of a tube

Facts about a tube `Z` of a net with end pieces `K₀`, `K₁`:
* the affine extension on a closed lattice triangle (`extend_up`, `extend_down`);
* two lattice triangles whose centres are in the open strip and which have the same face differ by a multiple of the
  period (`NetTube.face_inj`);
* a vertex on the open tube is not the image of a lattice point on an end line (`NetTube.end_ne_inner`);
* every face is covered by the tube, or lies in `K₀`, or lies in `K₁`, and only one of these holds (`NetTube.Ends.face`);
* the reflection `(x, y) ↦ (−y, −x)` gives a tube of period `(q, p)` with the same end pieces (`NetTube.reflect`), so the
  period in `targetTube` can be taken to be `(a, b)` (`exists_tube`). -/

namespace Chambers

open Classical Tube

variable {n : ℕ} {N : Net n} {τ : ℤ × ℤ} {T : ℕ} {ε : ℤ}

/-! ## The affine extension on closed triangles -/

theorem floor_add_of {i : ℤ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) : ⌊(i : ℝ) + α⌋ = i := by
  rw [Int.floor_eq_iff]; constructor <;> linarith

theorem extend_up (φ : ℤ × ℤ → Fin n) (i j : ℤ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β ≤ 1) :
    extend φ ((i : ℝ) + α, (j : ℝ) + β) =
      Pi.single (φ (i, j)) (1 - α - β) + Pi.single (φ (i + 1, j)) α + Pi.single (φ (i, j + 1)) β := by
  rcases eq_or_lt_of_le (show α ≤ 1 by linarith) with h1 | h1
  · obtain rfl : β = 0 := by linarith
    subst h1
    have := extend_lattice φ (i + 1, j)
    push_cast at this
    rw [add_zero, this]; simp
  rcases eq_or_lt_of_le (show β ≤ 1 by linarith) with h2 | h2
  · obtain rfl : α = 0 := by linarith
    subst h2
    have := extend_lattice φ (i, j + 1)
    push_cast at this
    rw [add_zero, this]; simp
  · simp only [extend, floor_add_of hα h1, floor_add_of hβ h2, add_sub_cancel_left, if_pos h]

theorem extend_down (φ : ℤ × ℤ → Fin n) (i j : ℤ) {α β : ℝ} (hα : α ≤ 1) (hβ : β ≤ 1) (h : 1 ≤ α + β) :
    extend φ ((i : ℝ) + α, (j : ℝ) + β) =
      Pi.single (φ (i + 1, j + 1)) (α + β - 1) + Pi.single (φ (i + 1, j)) (1 - β) + Pi.single (φ (i, j + 1)) (1 - α) := by
  rcases eq_or_lt_of_le hα with rfl | h1
  · have := extend_up φ (i + 1) j le_rfl (show 0 ≤ β by linarith) (by linarith)
    push_cast at this
    rw [add_zero] at this
    rw [this]; simp [add_comm]
  rcases eq_or_lt_of_le hβ with rfl | h2
  · have := extend_up φ i (j + 1) (show 0 ≤ α by linarith) le_rfl (by linarith)
    push_cast at this
    rw [add_zero] at this
    rw [this]; simp [add_comm]
  rcases eq_or_lt_of_le h with h3 | h3
  · rw [extend_up φ i j (by linarith) (by linarith) h3.symm.le, show 1 - α - β = 0 by linarith,
      show α + β - 1 = 0 by linarith, show 1 - β = α by linarith, show 1 - α = β by linarith]
    simp
  · simp only [extend, floor_add_of (show 0 ≤ α by linarith) h1, floor_add_of (show 0 ≤ β by linarith) h2,
      add_sub_cancel_left, if_neg (not_le.mpr h3)]

/-- The six lattice edge vectors. -/
theorem extend_edge (φ : ℤ × ℤ → Fin n) (z v : ℤ × ℤ) (hv : v ∈ [((1 : ℤ), (0 : ℤ)), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)])
    {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    extend φ ((z.1 : ℝ) + s * v.1, (z.2 : ℝ) + s * v.2) = Pi.single (φ z) (1 - s) + Pi.single (φ (z + v)) s := by
  obtain ⟨x, y⟩ := z
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · have := extend_up φ x y h0 le_rfl (by linarith)
    simpa using this
  · have := extend_up φ x y le_rfl h0 (by linarith)
    simpa using this
  · have := extend_up φ (x - 1) y (show 0 ≤ 1 - s by linarith) h0 (by linarith)
    rw [sub_add_cancel, show 1 - (1 - s) - s = 0 by ring] at this
    push_cast at this ⊢
    rw [show (x : ℝ) + s * -1 = x - 1 + (1 - s) by ring, mul_one, this]
    simp [sub_eq_add_neg]
  · have := extend_up φ (x - 1) y (show 0 ≤ 1 - s by linarith) le_rfl (by linarith)
    rw [sub_add_cancel, show 1 - (1 - s) - 0 = s by ring] at this
    push_cast at this ⊢
    rw [show (x : ℝ) + s * -1 = x - 1 + (1 - s) by ring, mul_zero, this]
    simp [sub_eq_add_neg, add_comm]
  · have := extend_up φ x (y - 1) le_rfl (show 0 ≤ 1 - s by linarith) (by linarith)
    rw [sub_add_cancel, show 1 - 0 - (1 - s) = s by ring] at this
    push_cast at this ⊢
    rw [show (y : ℝ) + s * -1 = y - 1 + (1 - s) by ring, mul_zero, this]
    simp [sub_eq_add_neg, add_comm]
  · have := extend_up φ x (y - 1) h0 (show 0 ≤ 1 - s by linarith) (by linarith)
    rw [sub_add_cancel, show 1 - s - (1 - s) = 0 by ring] at this
    push_cast at this ⊢
    rw [show (y : ℝ) + s * -1 = y - 1 + (1 - s) by ring, mul_one, this]
    simp [sub_eq_add_neg, add_comm]

/-! ## Triangles with the same face -/

/-- The sum over the corners of a triangle that has the face `f` is the sum over the corners of `f`. -/
theorem sum_of_match {M : Type*} [AddCommMonoid M] {x y z : Fin n} {f : Tri n} (h : faceMatch (x, y, z) f ≠ 0)
    (g : Fin n → M) : g x + g y + g z = g f.1 + g f.2.1 + g f.2.2 := by
  obtain ⟨p, q, r⟩ := f
  simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  split_ifs at h with h1 h2
  · rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp only <;> abel
  · rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp only <;> abel
  · exact absurd rfl h

theorem extend_centre (φ : ℤ × ℤ → Fin n) (Δ : Bool × (ℤ × ℤ)) :
    extend φ ((Δ.2.1 : ℝ) + (if Δ.1 then 1 / 3 else 2 / 3), (Δ.2.2 : ℝ) + (if Δ.1 then 1 / 3 else 2 / 3)) =
      Pi.single (φ (corners Δ).1) (1 / 3) + Pi.single (φ (corners Δ).2.1) (1 / 3) +
        Pi.single (φ (corners Δ).2.2) (1 / 3) := by
  obtain ⟨t, i, j⟩ := Δ
  cases t
  · have := extend_down φ i j (α := 2 / 3) (β := 2 / 3) (by norm_num) (by norm_num) (by norm_num)
    simp only [Bool.false_eq_true, if_false, corners]
    rw [this]; norm_num; abel
  · have := extend_up φ i j (α := 1 / 3) (β := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
    simp only [if_true, corners]
    rw [this]; norm_num

/-- The sum of the heights of the corners of a triangle: three times the height of its centre. -/
theorem heightR_centre (τ : ℤ × ℤ) (Δ : Bool × (ℤ × ℤ)) :
    3 * heightR τ ((Δ.2.1 : ℝ) + (if Δ.1 then 1 / 3 else 2 / 3), (Δ.2.2 : ℝ) + (if Δ.1 then 1 / 3 else 2 / 3)) =
      ((height τ (corners Δ).1 + height τ (corners Δ).2.1 + height τ (corners Δ).2.2 : ℤ) : ℝ) := by
  obtain ⟨t, i, j⟩ := Δ
  cases t <;> simp [corners, height, heightR] <;> ring

/-- **Two triangles with centres in the open strip and the same face differ by a multiple of the period.** -/
theorem NetTube.face_inj (Z : NetTube N τ T ε) {Δ Δ' : Bool × (ℤ × ℤ)} {f : Tri n}
    (h : faceMatch (Z.φ (corners Δ).1, Z.φ (corners Δ).2.1, Z.φ (corners Δ).2.2) f ≠ 0)
    (h' : faceMatch (Z.φ (corners Δ').1, Z.φ (corners Δ').2.1, Z.φ (corners Δ').2.2) f ≠ 0)
    (h0 : 0 < height τ (corners Δ).1 + height τ (corners Δ).2.1 + height τ (corners Δ).2.2)
    (h1 : height τ (corners Δ).1 + height τ (corners Δ).2.1 + height τ (corners Δ).2.2 < 3 * T)
    (h0' : 0 < height τ (corners Δ').1 + height τ (corners Δ').2.1 + height τ (corners Δ').2.2)
    (h1' : height τ (corners Δ').1 + height τ (corners Δ').2.1 + height τ (corners Δ').2.2 < 3 * T) :
    Δ.1 = Δ'.1 ∧ ∃ k : ℤ, Δ.2 = Δ'.2 + k • τ := by
  have e := heightR_centre τ Δ
  have e' := heightR_centre τ Δ'
  have b0 : (0 : ℝ) < ((height τ (corners Δ).1 + height τ (corners Δ).2.1 + height τ (corners Δ).2.2 : ℤ) : ℝ) := by
    exact_mod_cast h0
  have b1 : ((height τ (corners Δ).1 + height τ (corners Δ).2.1 + height τ (corners Δ).2.2 : ℤ) : ℝ) < 3 * T := by
    exact_mod_cast h1
  have b0' : (0 : ℝ) < ((height τ (corners Δ').1 + height τ (corners Δ').2.1 + height τ (corners Δ').2.2 : ℤ) : ℝ) := by
    exact_mod_cast h0'
  have b1' : ((height τ (corners Δ').1 + height τ (corners Δ').2.1 + height τ (corners Δ').2.2 : ℤ) : ℝ) < 3 * T := by
    exact_mod_cast h1'
  obtain ⟨k, hk⟩ := Z.embedded _ _ (by linarith) (by linarith) (by linarith) (by linarith)
    (((extend_centre Z.φ Δ).trans ((sum_of_match h fun v => (Pi.single v (1 / 3) : Fin n → ℝ)).trans
      (sum_of_match h' fun v => (Pi.single v (1 / 3) : Fin n → ℝ)).symm)).trans (extend_centre Z.φ Δ').symm)
  obtain ⟨t, i, j⟩ := Δ
  obtain ⟨t', i', j'⟩ := Δ'
  rw [Prod.mk_sub_mk, Prod.mk.injEq] at hk
  obtain ⟨k1, k2⟩ := hk
  simp only at k1 k2
  have ht : t = t' := by
    by_contra hne
    have k3 : 3 * (i - i' - k * τ.1) = 1 ∨ 3 * (i - i' - k * τ.1) = -1 := by
      cases t <;> cases t' <;> simp only [Bool.false_eq_true, if_false, if_true, not_true_eq_false] at k1 hne
      · right
        have : (3 * (i - i' - k * τ.1) : ℝ) = -1 := by push_cast at k1; linarith
        exact_mod_cast this
      · left
        have : (3 * (i - i' - k * τ.1) : ℝ) = 1 := by push_cast at k1; linarith
        exact_mod_cast this
    omega
  subst ht
  refine ⟨rfl, k, Prod.ext ?_ ?_⟩
  · have : (i - i' : ℝ) = ((k * τ.1 : ℤ) : ℝ) := by linarith
    have : i - i' = k * τ.1 := by exact_mod_cast this
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; omega
  · have : (j - j' : ℝ) = ((k * τ.2 : ℤ) : ℝ) := by linarith
    have : j - j' = k * τ.2 := by exact_mod_cast this
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; omega

/-! ## The neighbours of an inner vertex -/

theorem mem_link_of_match {x y z : Fin n} {f : Tri n} (hf : f ∈ N.faces) (h : faceMatch (x, y, z) f = 1) :
    (y, z) ∈ linkOf N.faces x := by
  obtain ⟨p, q, r⟩ := f
  simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  split_ifs at h with h1 h2
  on_goal 2 => omega
  obtain ⟨d1, d2, d3⟩ := N.distinct _ hf
  simp only at d1 d2 d3
  refine List.mem_filterMap.mpr ⟨_, hf, ?_⟩
  rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp_all [Tri.linkAt, eq_comm]

theorem match_swap {x y z : Fin n} {f : Tri n} (hf : f ∈ N.faces) (h : faceMatch (x, y, z) f = -1) :
    faceMatch (x, z, y) f = 1 := by
  obtain ⟨p, q, r⟩ := f
  simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h ⊢
  split_ifs at h with h1 h2
  rw [if_pos]
  tauto

/-- The next edge vector, counterclockwise. -/
theorem next_mem {v : ℤ × ℤ} (hv : v ∈ [((1 : ℤ), (0 : ℤ)), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]) :
    (-v.2, v.1 + v.2) ∈ [((1 : ℤ), (0 : ℤ)), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)] ∧
      (v.1 + v.2, -v.1) ∈ [((1 : ℤ), (0 : ℤ)), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The triangle with corners `z`, `z + v` and `z + v'`, `v'` the next edge vector after `v`. -/
theorem exists_corner (z : ℤ × ℤ) {v : ℤ × ℤ} (hv : v ∈ [((1 : ℤ), (0 : ℤ)), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]) :
    ∃ Δ, corners Δ = (z, z + v, z + (-v.2, v.1 + v.2)) ∨ corners Δ = (z + (-v.2, v.1 + v.2), z, z + v) ∨
      corners Δ = (z + v, z + (-v.2, v.1 + v.2), z) := by
  obtain ⟨x, y⟩ := z
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(true, x, y), by simp [corners]⟩
  · exact ⟨(false, x - 1, y), by simp [corners, sub_eq_add_neg]⟩
  · exact ⟨(true, x - 1, y), by simp [corners, sub_eq_add_neg]⟩
  · exact ⟨(false, x - 1, y - 1), by simp [corners, sub_eq_add_neg]⟩
  · exact ⟨(true, x, y - 1), by simp [corners, sub_eq_add_neg]⟩
  · exact ⟨(false, x, y - 1), by simp [corners, sub_eq_add_neg]⟩

theorem match_rot {x y z : Fin n} {f : Tri n} : faceMatch (y, z, x) f = faceMatch (x, y, z) f := by
  obtain ⟨p, q, r⟩ := f
  have h1 : (y, z, x) ∈ [(p, q, r), (q, r, p), (r, p, q)] ↔ (x, y, z) ∈ [(p, q, r), (q, r, p), (r, p, q)] := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]; tauto
  have h2 : (y, z, x) ∈ [(p, r, q), (r, q, p), (q, p, r)] ↔ (x, y, z) ∈ [(p, r, q), (r, q, p), (q, p, r)] := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]; tauto
  simp only [faceMatch, h1, h2]

/-- An edge with one end below `T` and one end above `0` (they may be one end) has a face on its left. -/
theorem NetTube.face_at (Z : NetTube N τ T ε) {z v : ℤ × ℤ}
    (hv : v ∈ [((1 : ℤ), (0 : ℤ)), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)])
    (h0 : 0 < height τ z ∨ 0 < height τ (z + v)) (h1 : height τ z < T ∨ height τ (z + v) < T) :
    ∃ f ∈ N.faces, faceMatch (Z.φ z, Z.φ (z + v), Z.φ (z + (-v.2, v.1 + v.2))) f = ε := by
  obtain ⟨Δ, hΔ⟩ := exists_corner z hv
  have ha : Active τ T Δ := by
    rcases hΔ with h | h | h <;> simp only [Active, h] <;> omega
  obtain ⟨f, hf, hm⟩ := Z.faces Δ ha
  refine ⟨f, hf, ?_⟩
  rcases hΔ with h | h | h <;> rw [h] at hm <;> simp only at hm
  · exact hm
  · rw [match_rot]; exact hm
  · rw [← match_rot]; exact hm

/-- The ends of a lattice edge that meets the open strip are joined by an edge. -/
theorem NetTube.dir_at (Z : NetTube N τ T ε) {z v : ℤ × ℤ}
    (hv : v ∈ [((1 : ℤ), (0 : ℤ)), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)])
    (h0 : 0 < height τ z ∨ 0 < height τ (z + v)) (h1 : height τ z < T ∨ height τ (z + v) < T) :
    (Z.φ z, Z.φ (z + v)) ∈ dirEdges N.faces := by
  obtain ⟨f, hf, hm⟩ := Z.face_at hv h0 h1
  rcases Z.eps with h | h <;> replace hm := hm.trans h
  · exact N.mem_linkSupport_iff.mp (List.mem_map.mpr ⟨_, mem_link_of_match hf hm, rfl⟩)
  · have h2 := mem_link_of_match hf (match_swap hf hm)
    have h3 := N.succAt_mem (N.mem_linkSupport_iff.mp (List.mem_map.mpr ⟨_, h2, rfl⟩))
    rwa [N.succAt_eq_of_mem h2] at h3

/-- **The neighbours of an inner vertex** are the images of the six lattice neighbours. -/
theorem NetTube.neighbour (Z : NetTube N τ T ε) {z : ℤ × ℤ} (h0 : 0 < height τ z) (h1 : height τ z < T) {w : Fin n}
    (hw : (Z.φ z, w) ∈ dirEdges N.faces) :
    ∃ v ∈ [((1 : ℤ), (0 : ℤ)), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)], Z.φ (z + v) = w := by
  have hs : (Z.φ z, Z.φ (z + (1, 0))) ∈ dirEdges N.faces := Z.dir_at (by simp) (.inl h0) (.inl h1)
  obtain ⟨j, -, rfl⟩ := Grow.exists_iterate hs hw
  clear hw
  induction j with
  | zero => exact ⟨(1, 0), by simp, rfl⟩
  | succ j ih =>
    obtain ⟨v, hv, e⟩ := ih
    rw [Function.iterate_succ_apply', ← e]
    obtain ⟨k1, k2⟩ := next_mem hv
    rcases Z.eps with h | h
    · obtain ⟨f, hf, hm⟩ := Z.face_at hv (.inl h0) (.inl h1)
      replace hm := hm.trans h
      exact ⟨_, k1, (N.succAt_eq_of_mem (mem_link_of_match hf hm)).symm⟩
    · obtain ⟨f, hf, hm⟩ := Z.face_at k2 (.inl h0) (.inl h1)
      replace hm := hm.trans h
      have e2 : (-(v.1 + v.2, -v.1).2, (v.1 + v.2, -v.1).1 + (v.1 + v.2, -v.1).2) = v := by ext <;> simp
      rw [e2] at hm
      exact ⟨_, k2, (N.succAt_eq_of_mem (mem_link_of_match hf (match_swap hf hm))).symm⟩

/-! ## The end lines -/

/-- Some edge vector goes up. -/
theorem exists_up (hτ : τ ≠ 0) : ∃ v ∈ [((1 : ℤ), (0 : ℤ)), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)], 0 < height τ v := by
  have hne : τ.1 ≠ 0 ∨ τ.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hτ (Prod.ext h.1 h.2)
  rcases lt_trichotomy τ.2 0 with h | h | h
  · exact ⟨(-1, 0), by simp, by simp [height, h]⟩
  · rcases lt_or_gt_of_ne (hne.resolve_right (by omega)) with k | k
    · exact ⟨(0, 1), by simp, by simp [height, k]⟩
    · exact ⟨(0, -1), by simp, by simp [height, k]⟩
  · exact ⟨(1, 0), by simp, by simp [height, h]⟩

theorem height_add (τ z v : ℤ × ℤ) : height τ (z + v) = height τ z + height τ v := by
  simp only [height, Prod.fst_add, Prod.snd_add]; ring

/-- An edge out of a point not in the open strip, into the strip, does not start at an inner vertex. -/
theorem NetTube.ne_of_edge (Z : NetTube N τ T ε) {z z' v : ℤ × ℤ}
    (hv : v ∈ [((1 : ℤ), (0 : ℤ)), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)])
    (h : (height τ z = 0 ∧ 0 < height τ v) ∨ (height τ z = T ∧ height τ v < 0))
    (h0 : 0 < height τ z') (h1 : height τ z' < T) : Z.φ z ≠ Z.φ z' := by
  intro he
  have hT := Z.T_pos
  have hd := Z.dir_at (z := z) hv (by rw [height_add]; omega) (by rw [height_add]; omega)
  rw [he] at hd
  obtain ⟨v', hv', e⟩ := Z.neighbour h0 h1 hd
  -- a small part of the edge, seen from both points
  set M : ℝ := |(height τ v : ℝ)| + |(height τ v' : ℝ)| + 2 with hM
  have a0 := abs_nonneg (height τ v : ℝ)
  have a0' := abs_nonneg (height τ v' : ℝ)
  have hMpos : 0 < M := by linarith
  set s : ℝ := 1 / M with hs
  have s0 : 0 < s := by positivity
  have sM : s * M = 1 := by rw [hs]; field_simp
  have s1 : s ≤ 1 := by nlinarith
  have b : ∀ x : ℝ, |x| ≤ M - 2 → |s * x| < 1 := fun x hx => by
    rw [abs_mul, abs_of_pos s0]; nlinarith
  have b1 := abs_lt.mp (b (height τ v) (by rw [hM]; linarith))
  have b2 := abs_lt.mp (b (height τ v') (by rw [hM]; linarith))
  have b3 := abs_lt.mp (b (height τ v - height τ v') (by
    rw [hM]; have := abs_sub (height τ v : ℝ) (height τ v'); linarith))
  have hR : ∀ z v : ℤ × ℤ, heightR τ ((z.1 : ℝ) + s * v.1, (z.2 : ℝ) + s * v.2) = height τ z + s * height τ v :=
    fun z v => by simp only [heightR, height]; push_cast; ring
  have r0 : (1 : ℝ) ≤ height τ z' := by exact_mod_cast h0
  have r1 : (height τ z' : ℝ) + 1 ≤ T := by exact_mod_cast h1
  have rT : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have c0 : 0 < (height τ z : ℝ) + s * height τ v ∧ (height τ z : ℝ) + s * height τ v < T := by
    rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2]
    · have : 0 < s * (height τ v : ℝ) := mul_pos s0 (by exact_mod_cast h3)
      push_cast; constructor <;> linarith
    · have : s * (height τ v : ℝ) < 0 := mul_neg_of_pos_of_neg s0 (by exact_mod_cast h3)
      push_cast; constructor <;> linarith
  obtain ⟨k, hk⟩ := Z.embedded ((z.1 : ℝ) + s * v.1, (z.2 : ℝ) + s * v.2) ((z'.1 : ℝ) + s * v'.1, (z'.2 : ℝ) + s * v'.2)
    (by rw [hR]; exact c0.1) (by rw [hR]; exact c0.2) (by rw [hR]; linarith) (by rw [hR]; linarith)
    (by rw [extend_edge Z.φ z v hv s0.le s1, extend_edge Z.φ z' v' hv' s0.le s1, he, e])
  rw [Prod.mk_sub_mk, Prod.mk.injEq] at hk
  have e1 : (height τ z : ℝ) + s * height τ v - (height τ z' + s * height τ v') = 0 := by
    rw [← hR, ← hR]
    simp only [heightR]
    push_cast at hk
    linear_combination (τ.2 : ℝ) * hk.1 - τ.1 * hk.2
  rcases h with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h2] at e1 <;> push_cast at e1 <;> linarith

/-- **A vertex on the open tube is not the image of a lattice point on an end line.** -/
theorem NetTube.end_ne_inner (Z : NetTube N τ T ε) {z z' : ℤ × ℤ} (h : height τ z = 0 ∨ height τ z = T)
    (h0 : 0 < height τ z') (h1 : height τ z' < T) : Z.φ z ≠ Z.φ z' := by
  obtain ⟨v, hv, hup⟩ := exists_up Z.tau_ne
  rcases h with h | h
  · exact Z.ne_of_edge hv (.inl ⟨h, hup⟩) h0 h1
  · refine Z.ne_of_edge (v := -v) ?_ (.inr ⟨h, ?_⟩) h0 h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · simp only [height, Prod.fst_neg, Prod.snd_neg] at hup ⊢; linarith

/-! ## Every face is in one of three places -/

/-- A covered face lies in neither end piece. -/
theorem NetTube.Ends.not_covers {Z : NetTube N τ T ε} {K₀ K₁ : Finset (Fin n)} (h : Z.Ends K₀ K₁) {f : Tri n}
    (hc : Z.Covers f) : ¬ f.verts ⊆ K₀ ∧ ¬ f.verts ⊆ K₁ := by
  obtain ⟨Δ, hΔ, hm⟩ := hc
  have hmem : ∀ z ∈ [(corners Δ).1, (corners Δ).2.1, (corners Δ).2.2], Z.φ z ∈ f.verts := by
    intro z hz
    obtain ⟨p, q, r⟩ := f
    simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton]
    split_ifs at hm with h1 h2
    · rcases hz with rfl | rfl | rfl <;> tauto
    · rcases hz with rfl | rfl | rfl <;> tauto
    · exact absurd rfl hm
  have hno : ∀ {v : Fin n}, v ∈ K₀ → v ∈ K₁ → False := fun a b => Finset.disjoint_left.mp h.disjoint a b
  have hlow : ∃ z ∈ [(corners Δ).1, (corners Δ).2.1, (corners Δ).2.2], height τ z < T := by
    have := hΔ.1
    simp only [min_lt_iff] at this
    rcases this with (k | k) | k <;> exact ⟨_, by simp, k⟩
  have hhigh : ∃ z ∈ [(corners Δ).1, (corners Δ).2.1, (corners Δ).2.2], 0 < height τ z := by
    have := hΔ.2
    simp only [lt_max_iff] at this
    rcases this with (k | k) | k <;> exact ⟨_, by simp, k⟩
  constructor <;> intro hs
  · obtain ⟨z, hz, k⟩ := hhigh
    have hK := hs (hmem z hz)
    have hi : ¬ Z.Inner (Z.φ z) := (h.cover _).mp (.inl hK)
    refine hno hK (h.near1 Δ hΔ z hz ?_ hi)
    by_contra k2
    exact hi ⟨z, k, not_le.mp k2, rfl⟩
  · obtain ⟨z, hz, k⟩ := hlow
    have hK := hs (hmem z hz)
    have hi : ¬ Z.Inner (Z.φ z) := (h.cover _).mp (.inr hK)
    refine hno (h.near0 Δ hΔ z hz ?_ hi) hK
    by_contra k2
    exact hi ⟨z, not_le.mp k2, k, rfl⟩

/-- **Every face is covered by the tube, or lies in one of the two end pieces, and only one of the three holds.** -/
theorem NetTube.Ends.face {Z : NetTube N τ T ε} {K₀ K₁ : Finset (Fin n)} (h : Z.Ends K₀ K₁) {f : Tri n}
    (hf : f ∈ N.faces) : (Z.Covers f ∧ ¬ f.verts ⊆ K₀ ∧ ¬ f.verts ⊆ K₁) ∨ (¬ Z.Covers f ∧ f.verts ⊆ K₀ ∧ ¬ f.verts ⊆ K₁) ∨
      (¬ Z.Covers f ∧ ¬ f.verts ⊆ K₀ ∧ f.verts ⊆ K₁) := by
  by_cases hc : Z.Covers f
  · exact .inl ⟨hc, h.not_covers hc⟩
  · have hv : f.1 ∈ f.verts := by simp [Tri.verts]
    rcases h.beyond f hf hc with k | k
    · exact .inr (.inl ⟨hc, k, fun k' => Finset.disjoint_left.mp h.disjoint (k hv) (k' hv)⟩)
    · exact .inr (.inr ⟨hc, fun k' => Finset.disjoint_left.mp h.disjoint (k' hv) (k hv), k⟩)

/-! ## The reflection -/

theorem height_reflect (τ z : ℤ × ℤ) : height (τ.2, τ.1) z = height τ (-z.2, -z.1) := by simp only [height]; ring

/-- The reflected triangle has the reflected corners, in the opposite order. -/
theorem corners_reflect (Δ : Bool × (ℤ × ℤ)) : corners (!Δ.1, (-Δ.2.2 - 1, -Δ.2.1 - 1)) =
    ((-(corners Δ).2.1.2, -(corners Δ).2.1.1), (-(corners Δ).1.2, -(corners Δ).1.1),
      (-(corners Δ).2.2.2, -(corners Δ).2.2.1)) := by
  obtain ⟨t, i, j⟩ := Δ
  cases t <;> simp [corners] <;> omega

theorem extend_reflect (φ : ℤ × ℤ → Fin n) (P : ℝ × ℝ) :
    extend (fun z => φ (-z.2, -z.1)) P = extend φ (-P.2, -P.1) := by
  obtain ⟨X, Y⟩ := P
  set i := ⌊X⌋ with hi
  set j := ⌊Y⌋ with hj
  obtain ⟨α, hα, a0, a1⟩ : ∃ α : ℝ, X = i + α ∧ 0 ≤ α ∧ α < 1 :=
    ⟨X - i, by ring, sub_nonneg.mpr (Int.floor_le X), by have := Int.lt_floor_add_one X; linarith⟩
  obtain ⟨β, hβ, b0, b1⟩ : ∃ β : ℝ, Y = j + β ∧ 0 ≤ β ∧ β < 1 :=
    ⟨Y - j, by ring, sub_nonneg.mpr (Int.floor_le Y), by have := Int.lt_floor_add_one Y; linarith⟩
  have e : ((-Y, -X) : ℝ × ℝ) = (((-j - 1 : ℤ) : ℝ) + (1 - β), ((-i - 1 : ℤ) : ℝ) + (1 - α)) := by
    rw [hα, hβ]; push_cast; ext <;> simp <;> ring
  simp only
  rw [e]
  rw [hα, hβ]
  rcases le_total (α + β) 1 with h | h
  · rw [extend_up _ i j a0 b0 h, extend_down φ (-j - 1) (-i - 1) (by linarith) (by linarith) (by linarith)]
    simp only [sub_add_cancel, neg_add, ← sub_eq_add_neg]
    rw [show 1 - β + (1 - α) - 1 = 1 - α - β by ring, show 1 - (1 - α) = α by ring, show 1 - (1 - β) = β by ring]
  · rw [extend_down _ i j a1.le b1.le h, extend_up φ (-j - 1) (-i - 1) (by linarith) (by linarith) (by linarith)]
    simp only [sub_add_cancel, neg_add, ← sub_eq_add_neg]
    rw [show 1 - (1 - β) - (1 - α) = α + β - 1 by ring]

/-- **The reflected tube**: period `(q, p)` for `(p, q)`, the same length and end pieces, the opposite orientation. -/
theorem NetTube.reflect (Z : NetTube N τ T ε) : ∃ Z' : NetTube N (τ.2, τ.1) T (-ε), (∀ z, Z'.φ z = Z.φ (-z.2, -z.1)) ∧
    ∀ K₀ K₁, Z.Ends K₀ K₁ → Z'.Ends K₀ K₁ := by
  have hA : ∀ Δ, Active (τ.2, τ.1) T Δ → Active τ T (!Δ.1, (-Δ.2.2 - 1, -Δ.2.1 - 1)) := fun Δ h => by
    simp only [Active, corners_reflect, height_reflect] at h ⊢
    omega
  have hA' : ∀ Δ, Active τ T Δ → Active (τ.2, τ.1) T (!Δ.1, (-Δ.2.2 - 1, -Δ.2.1 - 1)) := fun Δ h => by
    simp only [Active, corners_reflect, height_reflect, neg_neg, Prod.mk.eta] at h ⊢
    omega
  have hm : ∀ x y z : Fin n, ∀ f ∈ N.faces, faceMatch (x, y, z) f = -faceMatch (y, x, z) f := fun x y z f hf => by
    obtain ⟨p, q, r⟩ := f
    obtain ⟨d1, d2, d3⟩ := N.distinct _ hf
    simp only at d1 d2 d3
    simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    split_ifs <;> first | rfl | (exfalso; aesop)
  have hhR : ∀ P : ℝ × ℝ, heightR (τ.2, τ.1) P = heightR τ (-P.2, -P.1) := fun P => by simp only [heightR]; ring
  have hpt : ∀ z : ℤ × ℤ, ((-(-z.2, -z.1).2, -(-z.2, -z.1).1) : ℤ × ℤ) = z := fun z => by simp
  let Z' : NetTube N (τ.2, τ.1) T (-ε) :=
    { φ := fun z => Z.φ (-z.2, -z.1)
      tau_ne := fun h => Z.tau_ne (by
        simp only [Prod.mk_eq_zero] at h
        exact Prod.ext h.2 h.1)
      T_pos := Z.T_pos
      eps := by rcases Z.eps with h | h <;> rw [h] <;> simp
      periodic := fun z => by
        have := Z.periodic_mul (-z.2, -z.1) (-1)
        rw [← this]; congr 1; ext <;> simp <;> ring
      faces := fun Δ hΔ => by
        obtain ⟨f, hf, h⟩ := Z.faces _ (hA Δ hΔ)
        refine ⟨f, hf, ?_⟩
        rw [corners_reflect] at h
        rw [hm _ _ _ f hf]
        exact congrArg Neg.neg h
      embedded := fun P Q h1 h2 h3 h4 h => by
        rw [hhR] at h1 h2 h3 h4
        rw [extend_reflect, extend_reflect] at h
        obtain ⟨k, hk⟩ := Z.embedded _ _ h1 h2 h3 h4 h
        refine ⟨-k, ?_⟩
        rw [Prod.mk_sub_mk, Prod.mk.injEq] at hk
        obtain ⟨k1, k2⟩ := hk
        push_cast at k1 k2
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_sub]; push_cast; linarith
        · simp only [Prod.snd_sub]; push_cast; linarith
      flat := fun z h1 h2 => by rw [height_reflect] at h1 h2; exact Z.flat _ h1 h2
      end0 := by
        obtain ⟨z, h1, h2⟩ := Z.end0
        exact ⟨(-z.2, -z.1), by rw [height_reflect, hpt]; exact h1, by rw [hpt]; exact h2⟩
      end1 := by
        obtain ⟨z, h1, h2⟩ := Z.end1
        exact ⟨(-z.2, -z.1), by rw [height_reflect, hpt]; exact h1, by rw [hpt]; exact h2⟩ }
  have hφ : ∀ z, Z'.φ z = Z.φ (-z.2, -z.1) := fun _ => rfl
  have hI : ∀ v, Z'.Inner v ↔ Z.Inner v := fun v => by
    constructor
    · rintro ⟨z, h1, h2, h3⟩
      rw [height_reflect] at h1 h2
      exact ⟨_, h1, h2, h3⟩
    · rintro ⟨z, h1, h2, h3⟩
      exact ⟨(-z.2, -z.1), by rw [height_reflect, hpt]; exact h1, by rw [height_reflect, hpt]; exact h2,
        by rw [hφ, hpt]; exact h3⟩
  have hC : ∀ Δ, ∀ z ∈ [(corners Δ).1, (corners Δ).2.1, (corners Δ).2.2], (-z.2, -z.1) ∈
      [(corners (!Δ.1, (-Δ.2.2 - 1, -Δ.2.1 - 1))).1, (corners (!Δ.1, (-Δ.2.2 - 1, -Δ.2.1 - 1))).2.1,
        (corners (!Δ.1, (-Δ.2.2 - 1, -Δ.2.1 - 1))).2.2] := fun Δ z hz => by
    rw [corners_reflect]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
    rcases hz with rfl | rfl | rfl <;> simp
  refine ⟨Z', hφ, fun K₀ K₁ h => ⟨h.disjoint, fun v => by rw [hI]; exact h.cover v, fun Δ hΔ z hz h0 hi => ?_,
    fun Δ hΔ z hz h1 hi => ?_, fun f hf hc => h.beyond f hf fun hc' => hc ?_⟩⟩
  · rw [hI, hφ] at hi
    rw [height_reflect] at h0
    exact h.near0 _ (hA Δ hΔ) _ (hC Δ z hz) h0 hi
  · rw [hI, hφ] at hi
    rw [height_reflect] at h1
    exact h.near1 _ (hA Δ hΔ) _ (hC Δ z hz) h1 hi
  · obtain ⟨Δ, hΔ, h1⟩ := hc'
    refine ⟨_, hA' Δ hΔ, ?_⟩
    rw [corners_reflect]
    simp only [hφ, neg_neg, Prod.mk.eta]
    rw [hm _ _ _ f hf]
    exact neg_ne_zero.mpr h1

/-- **The tube theorem with the period `(a, b)`.** -/
theorem exists_tube (N : Net n) (h6 : N.SixNet) {g : ℕ} (hg : N.balLen = g) (h3 : 3 ≤ g) (hg6 : g ≤ 6)
    (hn : (if g = 3 then 9 else g ^ 2 - 1) ≤ n) :
    ∃ (a b T : ℕ) (ε : ℤ) (Z : NetTube N ((a : ℤ), (b : ℤ)) T ε) (K₀ K₁ : Finset (Fin n)),
      b ≤ a ∧ a + b = g ∧ g ≤ T ∧ Z.Ends K₀ K₁ ∧ 2 * K₀.card ≤ endBound a b ∧ 2 * K₁.card ≤ endBound a b := by
  obtain ⟨b, T, Z, K₀, K₁, hbc, hT, hE, b0, b1⟩ := exists_tube_per N h6 hg h3 hg6 hn
  by_cases hab : b ≤ g - b
  · refine ⟨g - b, b, T, 1, Z, K₀, K₁, hab, by omega, hT, hE, ?_, ?_⟩ <;> rwa [endBound, show g - b + b = g by omega]
  · have hb : b ≠ 0 := by omega
    rw [if_neg hb] at b0 b1
    obtain ⟨Z', -, h'⟩ := Z.reflect
    refine ⟨b, g - b, T, -1, Z', K₀, K₁, by omega, by omega, hT, h' _ _ hE, ?_, ?_⟩ <;>
      rwa [endBound, show b + (g - b) = g by omega, if_neg (by omega)]

end Chambers
