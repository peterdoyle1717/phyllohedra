import Chambers.Grow.Start

/-!
# Faces about a vertex, and moving one slot of a walk

For an edge `v → x` the face on its left is `(v, x, z)`, `z = succAt v x`; seen from `x` the next neighbour after `z`
is `v`, and seen from `z` the next after `v` is `x`. `push c σ s w` is the periodic walk `σ` with the slot `s` moved
to the vertex `w`; its chain is that of `σ` less the boundaries of the triangles `(σ (s − 1), σ s, w)` and `(σ s, σ (s
+ 1), w)`. -/

namespace Chambers.Grow

open Classical PC Chambers.Disc

variable {n c : ℕ} {N : Net n}

/-! ## Faces about a vertex -/

section Faces

variable {v x : Fin n}

theorem face_spec (h : (v, x) ∈ dirEdges N.faces) : (v, x) ∈ (N.faceOf v x).dirEdges ∧
    (x, N.succAt v x) ∈ (N.faceOf v x).dirEdges ∧ (N.succAt v x, v) ∈ (N.faceOf v x).dirEdges := by
  obtain ⟨f, hf, h1, h2, h3⟩ := N.exists_face_of_mem_linkOf (N.mem_linkOf_succAt (N.mem_linkSupport_iff.mpr h))
  rw [N.faceOf_eq_of_mem hf h1]
  exact ⟨h1, h2, h3⟩

theorem dir_next (h : (v, x) ∈ dirEdges N.faces) : (x, N.succAt v x) ∈ dirEdges N.faces :=
  N.mem_dirEdges_of_mem_face (N.faceOf_spec h).1 (face_spec h).2.1

theorem dir_last (h : (v, x) ∈ dirEdges N.faces) : (N.succAt v x, v) ∈ dirEdges N.faces :=
  N.mem_dirEdges_of_mem_face (N.faceOf_spec h).1 (face_spec h).2.2

theorem faceOf_next (h : (v, x) ∈ dirEdges N.faces) : N.faceOf x (N.succAt v x) = N.faceOf v x :=
  N.faceOf_eq_of_mem (N.faceOf_spec h).1 (face_spec h).2.1

theorem faceOf_last (h : (v, x) ∈ dirEdges N.faces) : N.faceOf (N.succAt v x) v = N.faceOf v x := N.faceOf_succAt h

/-- A face with the three directed edges `a → b → d → a`. -/
theorem tri_of_edges {f : Tri n} {a b d : Fin n} (hab : a ≠ b) (hbd : b ≠ d) (hda : d ≠ a) (h1 : (a, b) ∈ f.dirEdges)
    (h2 : (b, d) ∈ f.dirEdges) (h3 : (d, a) ∈ f.dirEdges) :
    f = (a, b, d) ∨ f = (b, d, a) ∨ f = (d, a, b) := by
  obtain ⟨p, q, r⟩ := f
  simp only [Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1 h2 h3 ⊢
  grind

theorem ne_of_dir {a b : Fin n} (h : (a, b) ∈ dirEdges N.faces) : a ≠ b := fun e =>
  N.not_mem_dirEdges_self a (by rwa [← e] at h)

theorem faceOf_cases (h : (v, x) ∈ dirEdges N.faces) : N.faceOf v x = (v, x, N.succAt v x) ∨
    N.faceOf v x = (x, N.succAt v x, v) ∨ N.faceOf v x = (N.succAt v x, v, x) :=
  tri_of_edges (ne_of_dir h) (ne_of_dir (dir_next h)) (ne_of_dir (dir_last h)) (face_spec h).1 (face_spec h).2.1
    (face_spec h).2.2

theorem verts_faceOf (h : (v, x) ∈ dirEdges N.faces) : (N.faceOf v x).verts = {v, x, N.succAt v x} := by
  rcases faceOf_cases h with e | e | e <;> rw [e] <;> ext u <;>
    simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton] <;> tauto

theorem faceMatch_faceOf (h : (v, x) ∈ dirEdges N.faces) : faceMatch (v, x, N.succAt v x) (N.faceOf v x) = 1 := by
  rcases faceOf_cases h with e | e | e <;> rw [e] <;> simp [faceMatch]

/-- `succAt` about the second vertex of a face. -/
theorem succAt_next (h : (v, x) ∈ dirEdges N.faces) : N.succAt x (N.succAt v x) = v := by
  have h1 := dir_next h
  have k := tri_of_edges (ne_of_dir h1) (ne_of_dir (dir_next h1)) (ne_of_dir (dir_last h1)) (face_spec h1).1
    (face_spec h1).2.1 (face_spec h1).2.2
  rw [faceOf_next h] at k
  have a1 := ne_of_dir h
  have a2 := ne_of_dir h1
  have a3 := ne_of_dir (dir_last h)
  rcases faceOf_cases h with e | e | e <;> rw [e] at k <;> simp only [Prod.mk.injEq] at k <;> grind

/-- `succAt` about the third vertex of a face. -/
theorem succAt_last (h : (v, x) ∈ dirEdges N.faces) : N.succAt (N.succAt v x) v = x := by
  have h1 := succAt_next (dir_next h)
  rwa [succAt_next h] at h1

theorem iterate_cancel {y : Fin n} (hx : (v, x) ∈ dirEdges N.faces) (hy : (v, y) ∈ dirEdges N.faces) :
    ∀ k, (N.succAt v)^[k] x = (N.succAt v)^[k] y → x = y := by
  intro k
  induction k with
  | zero => exact id
  | succ k ih =>
    intro h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact ih (R229o.succAt_inj (iterate_dir hx k) (iterate_dir hy k) h)

end Faces

/-! ## Moving one slot -/

/-- The periodic walk `σ` with the slots congruent to `s` moved to `w`. -/
def push (c : ℕ) (σ : ℤ → Fin n) (s : ℤ) (w : Fin n) : ℤ → Fin n := fun t => if (c : ℤ) ∣ t - s then w else σ t

variable {σ : ℤ → Fin n} {s : ℤ} {w : Fin n}

theorem push_self : push c σ s w s = w := by simp [push]

theorem push_of_not {t : ℤ} (h : ¬ (c : ℤ) ∣ t - s) : push c σ s w t = σ t := if_neg h

theorem push_per (h : ∀ t, σ (t + c) = σ t) (t : ℤ) : push c σ s w (t + c) = push c σ s w t := by
  have : (c : ℤ) ∣ t + c - s ↔ (c : ℤ) ∣ t - s := by
    rw [show t + c - s = t - s + c by ring]; exact dvd_add_self_right
  simp only [push, this, h]

theorem walkChain_push (h : ∀ t, σ (t + c) = σ t) (hc : 2 ≤ c) (e : Fin n × Fin n) :
    Net.walkChain (row c (push c σ s w)) e = Net.walkChain (row c σ) e -
      Tri.bdry (σ (s - 1), σ s, w) e - Tri.bdry (σ s, σ (s + 1), w) e := by
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 2 := ⟨c - 2, by omega⟩
  have hnd : ∀ u : ℤ, 0 < u → u < (d : ℤ) + 2 → ¬ ((d + 2 : ℕ) : ℤ) ∣ u := fun u h0 h1 h2 => by
    have := Int.le_of_dvd h0 h2; push_cast at this; omega
  have per : ∀ g : ℤ → Fin n, (∀ t, g (t + (d + 2 : ℕ)) = g t) → Net.walkChain (row (d + 2) g) e =
      ∑ i : Fin d, edgeVec (g (s + 1 + i.val)) (g (s + 1 + i.val + 1)) e + edgeVec (g (s - 1)) (g s) e +
        edgeVec (g s) (g (s + 1)) e := by
    intro g hg
    have h1 := sum_period (c := d + 2) (g := fun t : ℤ => edgeVec (g t) (g (t + 1)) e) (fun t => by
      simp only
      rw [hg, show t + ((d + 2 : ℕ) : ℤ) + 1 = t + 1 + ((d + 2 : ℕ) : ℤ) by ring, hg]) (s + 1)
    rw [walkChain_row hg, ← h1, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range (fun i : ℕ => edgeVec (g (s + 1 + i)) (g (s + 1 + i + 1)) e)]
    have e1 : g (s + 1 + (d : ℤ)) = g (s - 1) := by rw [← hg (s - 1)]; congr 1; push_cast; ring
    have e2 : g (s + 1 + (d : ℤ) + 1) = g s := by rw [← hg s]; congr 1; push_cast; ring
    have e3 : g (s + 1 + ((d + 1 : ℕ) : ℤ)) = g s := by rw [← hg s]; congr 1; push_cast; ring
    have e4 : g (s + 1 + ((d + 1 : ℕ) : ℤ) + 1) = g (s + 1) := by rw [← hg (s + 1)]; congr 1; push_cast; ring
    rw [e1, e2, e3, e4]
  have hr : ∀ i : Fin d, push (d + 2) σ s w (s + 1 + i.val) = σ (s + 1 + i.val) := fun i => push_of_not (by
    rw [show s + 1 + (i.val : ℤ) - s = i.val + 1 by ring]; exact hnd _ (by omega) (by have := i.isLt; omega))
  have hr' : ∀ i : Fin d, push (d + 2) σ s w (s + 1 + i.val + 1) = σ (s + 1 + i.val + 1) := fun i => push_of_not (by
    rw [show s + 1 + (i.val : ℤ) + 1 - s = i.val + 2 by ring]; exact hnd _ (by omega) (by have := i.isLt; omega))
  have hp : push (d + 2) σ s w (s + 1) = σ (s + 1) := push_of_not (by
    rw [show s + 1 - s = 1 by ring]; exact hnd _ (by omega) (by omega))
  have hm : push (d + 2) σ s w (s - 1) = σ (s - 1) := push_of_not (by
    rw [show s - 1 - s = -1 by ring, Int.dvd_neg]; exact hnd _ (by omega) (by omega))
  rw [per σ h, per _ (push_per h), hp, hm, push_self]
  simp only [hr, hr', SixNetLower.bdry_mk]
  have a1 := SixNetLower.edgeVec_swap w (σ (s - 1)) e
  have a2 := SixNetLower.edgeVec_swap w (σ s) e
  have a3 := SixNetLower.edgeVec_swap w (σ (s + 1)) e
  linarith

/-! ## Walks with faces passed over -/

/-- The triangle `(v, a, b)` is the face on the left of `v → a`, or `a = b`. -/
def Flap (N : Net n) (v a b : Fin n) : Prop := a = b ∨ (v, a) ∈ dirEdges N.faces ∧ N.succAt v a = b

theorem Flap.nonneg {v a b : Fin n} (h : Flap N v a b) {f : Tri n} (hf : f ∈ N.faces) : 0 ≤ faceMatch (v, a, b) f := by
  rcases h with rfl | ⟨h, rfl⟩
  · rw [faceMatch_eq_zero_of_degenerate (N.distinct f hf) (.inr (.inl rfl))]
  · rw [R183.positive_match_indicator (N.faceOf_spec h).1 (faceMatch_faceOf h) f hf]
    split_ifs <;> simp

theorem Flap.spans {v a b : Fin n} (h : Flap N v a b) (ha : (v, a) ∈ dirEdges N.faces) : N.Spans v a b := by
  rcases h with rfl | ⟨h, rfl⟩
  · exact .inr (.inl ⟨rfl, .inr (N.dirEdges_symm _ ha)⟩)
  · exact .inr (.inr (.inr ⟨_, (N.faceOf_spec h).1, by rw [faceMatch_faceOf h]; exact one_ne_zero⟩))

/-- The walk `σ` is got from `ρ` by passing over faces, `M` the number of times each is passed. -/
structure Pushed (N : Net n) (c : ℕ) (ρ : ℤ → Fin n) (A : Finset (Tri n)) (σ : ℤ → Fin n) (M : Tri n → ℤ) : Prop where
  per : ∀ t, σ (t + c) = σ t
  near : ∀ t, N.Near (σ t) (σ (t + 1))
  nonneg : ∀ f ∈ N.faces, 0 ≤ M f
  wind : N.IsWinding (row c σ) (fun f => (if f ∈ A then 1 else 0) - M f)
  verts : ∀ f ∈ N.faces, M f ≠ 0 → ∀ v ∈ f.verts, (∃ t, ρ t = v) ∨ ∃ t, σ t = v
  gone : ∀ t, (∃ u, σ u = ρ t) ∨ ∃ f ∈ N.faces, ρ t ∈ f.verts ∧ M f ≠ 0

theorem Bounds.pushed {ρ : ℤ → Fin n} {A : Finset (Tri n)} (h : Bounds N c ρ A) : Pushed N c ρ A ρ (fun _ => 0) where
  per := h.per
  near t := .inr (h.edge t)
  nonneg _ _ := le_refl 0
  wind := by simpa using h.wind
  verts _ _ h0 := absurd rfl h0
  gone t := .inl ⟨t, rfl⟩

namespace Pushed

variable {ρ : ℤ → Fin n} {A : Finset (Tri n)} {M : Tri n → ℤ}

/-- The multiplicity after the slot `s` has moved to `w`. -/
def mult (σ : ℤ → Fin n) (M : Tri n → ℤ) (s : ℤ) (w : Fin n) : Tri n → ℤ := fun f =>
  M f + faceMatch (σ s, w, σ (s - 1)) f + faceMatch (σ s, σ (s + 1), w) f

theorem push (h : Pushed N c ρ A σ M) (hc : 2 ≤ c) (hρ : ∃ t, ρ t = σ s) (hw : (σ s, w) ∈ dirEdges N.faces)
    (hn : (σ s, σ (s + 1)) ∈ dirEdges N.faces) (h1 : Flap N (σ s) w (σ (s - 1))) (h2 : Flap N (σ s) (σ (s + 1)) w)
    (hv : w ≠ σ (s - 1) ∨ σ (s + 1) ≠ w ∨ ∃ f ∈ N.faces, σ s ∈ f.verts ∧ M f ≠ 0) :
    Pushed N c ρ A (push c σ s w) (mult σ M s w) := by
  have hmono : ∀ f ∈ N.faces, M f ≤ mult σ M s w f := fun f hf => by
    have := h1.nonneg hf; have := h2.nonneg hf; unfold mult; linarith
  have hpos : ∀ f ∈ N.faces, M f ≠ 0 → mult σ M s w f ≠ 0 := fun f hf h0 => by
    have := h.nonneg f hf; have := hmono f hf; omega
  have hold : ∀ v, (∃ t, ρ t = v) ∨ (∃ t, σ t = v) → (∃ t, ρ t = v) ∨ ∃ t, Grow.push c σ s w t = v := by
    rintro v (hv | ⟨t, rfl⟩)
    · exact .inl hv
    · by_cases ht : (c : ℤ) ∣ t - s
      · obtain ⟨m, hm⟩ := ht
        obtain ⟨t', ht'⟩ := hρ
        refine .inl ⟨t', ?_⟩
        rw [ht', ← per_mul h.per s m]; congr 1; linarith
      · exact .inr ⟨t, push_of_not ht⟩
  have hg1 : w ≠ σ (s - 1) → ∃ f ∈ N.faces, σ s ∈ f.verts ∧ mult σ M s w f ≠ 0 := fun hne => by
    obtain h' | ⟨h', hb⟩ := h1
    · exact absurd h' hne
    · have hf := (N.faceOf_spec h').1
      refine ⟨N.faceOf (σ s) w, hf, fst_mem_faceOf h', ?_⟩
      have a1 := h.nonneg _ hf
      have a2 := h2.nonneg hf
      have a3 := faceMatch_faceOf h'
      rw [hb] at a3
      unfold mult; omega
  have hg2 : σ (s + 1) ≠ w → ∃ f ∈ N.faces, σ s ∈ f.verts ∧ mult σ M s w f ≠ 0 := fun hne => by
    obtain h' | ⟨h', hb⟩ := h2
    · exact absurd h' hne
    · have hf := (N.faceOf_spec h').1
      refine ⟨N.faceOf (σ s) (σ (s + 1)), hf, fst_mem_faceOf h', ?_⟩
      have a1 := h.nonneg _ hf
      have a2 := h1.nonneg hf
      have a3 := faceMatch_faceOf h'
      rw [hb] at a3
      unfold mult; omega
  refine ⟨push_per h.per, fun t => ?_, fun f hf => (h.nonneg f hf).trans (hmono f hf), fun e => ?_,
    fun f hf h0 v hvf => ?_, fun t => ?_⟩
  · -- consecutive slots are equal or adjacent
    have hcz : (c : ℤ) ≠ 0 := by omega
    by_cases ha : (c : ℤ) ∣ t - s <;> by_cases hb : (c : ℤ) ∣ t + 1 - s
    · exfalso
      have := (Int.dvd_sub hb ha)
      rw [show t + 1 - s - (t - s) = 1 by ring] at this
      have := Int.le_of_dvd one_pos this
      omega
    · rw [push_of_not hb]
      have e1 : Grow.push c σ s w t = w := if_pos ha
      obtain ⟨m, hm⟩ := ha
      have e2 : σ (t + 1) = σ (s + 1) := by rw [← per_mul h.per (s + 1) m]; congr 1; linarith
      rw [e1, e2]
      rcases h2 with h' | ⟨h', rfl⟩
      · exact .inl h'.symm
      · exact .inr (N.dirEdges_symm _ (dir_next h'))
    · rw [push_of_not ha]
      have e1 : Grow.push c σ s w (t + 1) = w := if_pos hb
      obtain ⟨m, hm⟩ := hb
      have e2 : σ t = σ (s - 1) := by rw [← per_mul h.per (s - 1) m]; congr 1; linarith
      rw [e1, e2]
      rcases h1 with h' | ⟨h', hb⟩
      · exact .inl h'.symm
      · rw [← hb]; exact .inr (N.dirEdges_symm _ (dir_next h'))
    · rw [push_of_not ha, push_of_not hb]; exact h.near t
  · have e1 := SixNetLower.bdry_eq_sum N (x := (σ s, w, σ (s - 1))) (h1.spans hw) e
    have e2 := SixNetLower.bdry_eq_sum N (x := (σ s, σ (s + 1), w)) (h2.spans hn) e
    have e3 := h.wind e
    rw [walkChain_push h.per hc]
    have e4 : Tri.bdry (σ (s - 1), σ s, w) e = Tri.bdry (σ s, w, σ (s - 1)) e := by
      rw [SixNetLower.bdry_mk, SixNetLower.bdry_mk]; ring
    rw [e4, e1, e2, ← e3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    unfold mult; ring
  · by_cases hM : M f = 0
    · have hwn : ∃ t, Grow.push c σ s w t = w := ⟨s, push_self⟩
      have key : ∀ a b, faceMatch (σ s, a, b) f ≠ 0 → v = σ s ∨ v = a ∨ v = b := fun a b hab => by
        rw [← Tri.verts_of_faceMatch hab] at hvf
        simpa [Tri.verts] using hvf
      have : faceMatch (σ s, w, σ (s - 1)) f ≠ 0 ∨ faceMatch (σ s, σ (s + 1), w) f ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h0 (by unfold mult; rw [hM, hcon.1, hcon.2]; rfl)
      rcases this with h' | h' <;> rcases key _ _ h' with rfl | rfl | rfl
      · exact .inl hρ
      · exact .inr hwn
      · exact hold _ (.inr ⟨_, rfl⟩)
      · exact .inl hρ
      · exact hold _ (.inr ⟨_, rfl⟩)
      · exact .inr hwn
    · exact hold v (h.verts f hf hM v hvf)
  · rcases h.gone t with ⟨u, hu⟩ | ⟨f, hf, h3, h4⟩
    · by_cases hd : (c : ℤ) ∣ u - s
      · refine .inr ?_
        have e1 : ρ t = σ s := by
          obtain ⟨m, hm⟩ := hd
          rw [← hu, ← per_mul h.per s m]; congr 1; linarith
        rw [e1]
        rcases hv with hv | hv | ⟨f, hf, h3, h4⟩
        · exact hg1 hv
        · exact hg2 hv
        · exact ⟨f, hf, h3, hpos f hf h4⟩
      · exact .inl ⟨u, by rw [push_of_not hd, hu]⟩
    · exact .inr ⟨f, hf, h3, hpos f hf h4⟩

/-- If `A` has interior deficit 6, the new walk is balanced. -/
theorem balanced (h : Pushed N c ρ A σ M) (hb : Bounds N c ρ A) (hc : 0 < c) (h6 : N.SixNet)
    (hδ : ∑ v ∈ interior N A (Net.SuppEdge (row c ρ)), N.deficit v = 6) : N.Balanced (row c σ) := by
  have hrow : N.IsRow (row c σ) := fun i => by rw [row_next h.per]; exact h.near i.val
  refine ⟨hrow, _, h.wind, fun ℓ => ?_⟩
  set I := interior N A (Net.SuppEdge (row c ρ))
  have hoff : ∀ {v}, v ∈ N.levelSet (row c σ) (fun f => (if f ∈ A then 1 else 0) - M f) ℓ →
      (∀ t, σ t ≠ v) ∧ ∀ f ∈ N.faces, v ∈ f.verts → (if f ∈ A then 1 else 0) - M f = ℓ := fun {v} hv => by
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hv
    refine ⟨fun t ht => ?_, h2⟩
    obtain ⟨i, hi⟩ := exists_slot_eq h.per hc t
    exact h1 i (by rw [← ht]; have := hi 0; simpa [row] using this.symm)
  by_cases hℓ : ℓ = 1
  · rw [← hδ]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => N.deficit_nonneg h6 v
    obtain ⟨h1, h2⟩ := hoff hv
    have h3 : ∀ f ∈ N.faces, v ∈ f.verts → f ∈ A ∧ M f = 0 := fun f hf hvf => by
      have a1 := h2 f hf hvf
      have a2 := h.nonneg f hf
      by_cases hfA : f ∈ A
      · rw [if_pos hfA] at a1; exact ⟨hfA, by omega⟩
      · rw [if_neg hfA] at a1; omega
    refine (hb.mem_interior_iff hc).mpr ⟨fun f hf hvf => (h3 f hf hvf).1, fun s hs => ?_⟩
    rcases h.gone s with ⟨u, hu⟩ | ⟨f, hf, h4, h5⟩
    · exact h1 u (hu.trans hs)
    · exact h5 (h3 f hf (hs ▸ h4)).2
  · have hdis : Disjoint (N.levelSet (row c σ) (fun f => (if f ∈ A then 1 else 0) - M f) ℓ) I := by
      rw [Finset.disjoint_left]
      intro v hv hvI
      obtain ⟨h1, h2⟩ := hoff hv
      obtain ⟨h3, h4⟩ := (hb.mem_interior_iff hc).mp hvI
      obtain ⟨f, hf, hvf⟩ := N.exists_face_of_vertex v
      have a1 := h2 f hf hvf
      rw [if_pos (h3 f hf hvf)] at a1
      rcases h.verts f hf (by omega) v hvf with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact h4 t ht
      · exact h1 t ht
    set L := N.levelSet (row c σ) (fun f => (if f ∈ A then 1 else 0) - M f) ℓ
    have h1 : ∑ v ∈ L ∪ I, N.deficit v ≤ ∑ v, N.deficit v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => N.deficit_nonneg h6 v
    rw [Finset.sum_union hdis, N.sum_deficit, hδ] at h1
    linarith

/-- If moreover `c` is the length of a shortest balanced row, the new walk has no pause. -/
theorem ne (h : Pushed N c ρ A σ M) (hb : Bounds N c ρ A) (hc : 0 < c) (h6 : N.SixNet)
    (hδ : ∑ v ∈ interior N A (Net.SuppEdge (row c ρ)), N.deficit v = 6) (hl : N.balLen = c) (s : ℤ) :
    σ s ≠ σ (s + 1) := by
  intro he
  have h1 := R180.balLen_le_rowLen (h.balanced hb hc h6 hδ)
  rw [hl, Nat.cast_le] at h1
  obtain ⟨i, hi⟩ := exists_slot_eq h.per hc s
  have h2 : row c σ i = row c σ (next i) := by
    rw [row_next h.per, ← hi 1, ← he, ← add_zero s, hi 0, add_zero]; rfl
  have h3 : Net.rowLen (row c σ) < c := by
    have : (Finset.univ.filter fun i => row c σ i ≠ row c σ (next i)).card < (Finset.univ : Finset (Fin c)).card :=
      Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨i, Finset.mem_univ _, not_not.mpr h2⟩)
    simpa using this
  omega

end Pushed

end Chambers.Grow
