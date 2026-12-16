import Chambers.Grow.Star

/-!
# The two end pieces (spec notes/g1-specs/2026-12-16-strip-r1.md, S10)

The vertices interior to `A`, the side of the walk at the lower end, are those of the piece beyond the lower end. A corner
at a height at most `l` of a triangle of the strip belongs to it, unless it is on the open strip (`Strip.near`); a vertex
that is not on the open strip is in one of the two pieces (`Strip.cover'`), and in just one (`Strip.disjoint`); and a face
that is not in the strip lies in one piece (`Strip.beyond`). The lower piece has at most `(|A| − c + 2) / 2` vertices
(`Strip.count`). -/

namespace Chambers.Grow

open Classical PC Chambers.Disc

variable {n c b : ℕ} {N : Net n} {φ : ℤ → ℤ → Fin n} {l u : ℤ} {A B : Finset (Tri n)} {ρ : ℤ → Fin n} {k : ℤ → ℕ}

theorem exists_dir {f : Tri n} (hf : f ∈ N.faces) {v : Fin n} (hv : v ∈ f.verts) :
    ∃ x, (v, x) ∈ dirEdges N.faces ∧ N.faceOf v x = f := by
  obtain ⟨p, q, r⟩ := f
  simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton] at hv
  have hm : ∀ {x}, (v, x) ∈ Tri.dirEdges (p, q, r) → ∃ x, (v, x) ∈ dirEdges N.faces ∧ N.faceOf v x = (p, q, r) :=
    fun {x} k => ⟨x, N.mem_dirEdges_of_mem_face hf k, N.faceOf_eq_of_mem hf k⟩
  rcases hv with k | k | k
  · exact hm (x := q) (by simp [Tri.dirEdges, k])
  · exact hm (x := r) (by simp [Tri.dirEdges, k])
  · exact hm (x := p) (by simp [Tri.dirEdges, k])

/-- The faces at a vertex off the walk are all on the same side. -/
theorem Bounds.const (h : Bounds N c ρ A) {v : Fin n} (hv : ∀ s, ρ s ≠ v) {f g : Tri n} (hf : f ∈ N.faces)
    (hg : g ∈ N.faces) (hvf : v ∈ f.verts) (hvg : v ∈ g.verts) (hA : f ∈ A) : g ∈ A := by
  obtain ⟨x, hx, rfl⟩ := exists_dir hf hvf
  obtain ⟨y, hy, rfl⟩ := exists_dir hg hvg
  obtain ⟨j, -, rfl⟩ := exists_iterate hx hy
  clear hg hvg hy
  induction j with
  | zero => exact hA
  | succ j ih =>
    have hd := iterate_dir hx j
    have hl : N.faceOf ((N.succAt v)^[j + 1] x) v = N.faceOf v ((N.succAt v)^[j] x) := by
      rw [Function.iterate_succ_apply']; exact faceOf_last hd
    have hy := h.jump (iterate_dir hx (j + 1))
    rw [Finset.sum_eq_zero fun i _ => ?_, hl, if_pos ih] at hy
    · by_contra hcon
      rw [if_neg hcon] at hy; norm_num at hy
    · rw [if_neg fun h' => hv _ h'.1, if_neg fun h' => hv _ h'.2, sub_zero]

/-- The faces at a vertex of the walk that are not turned through are off `A`. -/
theorem Walk.fan_only (h : Walk N c ρ A k) (hc6 : c ≤ 6) (hc : 0 < c) (s : ℤ) : ∀ j, k s ≤ j →
    j < (linkOf N.faces (ρ s)).length → N.faceOf (ρ s) ((N.succAt (ρ s))^[j] (ρ (s + 1))) ∉ A := by
  intro j hj
  have h2 := h.two_le s
  induction j, hj using Nat.le_induction with
  | base =>
    intro hlt hmem
    obtain ⟨i, hi⟩ : ∃ i, k s = i + 1 := ⟨k s - 1, by omega⟩
    have hd := iterate_dir (h.bounds.edge s) i
    have hd' := iterate_dir (h.bounds.edge s) (i + 1)
    have hl : N.faceOf ((N.succAt (ρ s))^[i + 1] (ρ (s + 1))) (ρ s) = N.faceOf (ρ s) ((N.succAt (ρ s))^[i] (ρ (s + 1))) := by
      rw [Function.iterate_succ_apply']; exact faceOf_last hd
    have hy := h.bounds.jump hd'
    rw [hl, if_pos (h.fan hc6 hc s i (by omega)), ← hi, if_pos hmem, sub_self] at hy
    have ht : (N.succAt (ρ s))^[k s] (ρ (s + 1)) = ρ (s - 1) := h.turn s
    rw [ht] at hy
    obtain ⟨e, m, he⟩ := exists_slot_mod hc (s - 1)
    have e1 : ρ (e.val : ℤ) = ρ (s - 1) := by rw [he, per_mul h.bounds.per]
    have e2 : ρ ((e.val : ℤ) + 1) = ρ s := by
      rw [show s = (e.val : ℤ) + 1 + m * c by linarith, per_mul h.bounds.per]
    have hneg : ∑ i ∈ Finset.range c, ((if ρ i = ρ s ∧ ρ (i + 1) = ρ (s - 1) then (1 : ℤ) else 0) -
        if ρ i = ρ (s - 1) ∧ ρ (i + 1) = ρ s then 1 else 0) < 0 := by
      refine Finset.sum_neg' (fun i _ => ?_) ⟨e.val, Finset.mem_range.mpr e.isLt, ?_⟩
      · rw [if_neg]
        · split_ifs <;> norm_num
        · rintro ⟨h1, h2⟩
          obtain ⟨m, hm⟩ := h.simple hc6 hc h1
          have : (N.succAt (ρ s))^[k s] (ρ (s + 1)) = (N.succAt (ρ s))^[0] (ρ (s + 1)) := by
            rw [ht, ← h2, Function.iterate_zero, id, ← per_mul h.bounds.per ((i : ℤ) + 1) m]; congr 1; linarith
          have := iterate_inj (h.bounds.edge s) hlt (by omega) this
          omega
      · have e3 : ¬ (ρ (e.val : ℤ) = ρ s ∧ ρ ((e.val : ℤ) + 1) = ρ (s - 1)) := by
          rintro ⟨h1, -⟩
          rw [e1] at h1
          exact ne_of_dir (h.bounds.edge' s) h1.symm
        rw [if_neg e3, if_pos ⟨e1, e2⟩]
        norm_num
    omega
  | succ j hj ih =>
    intro hlt hmem
    have hd := iterate_dir (h.bounds.edge s) j
    have hd' := iterate_dir (h.bounds.edge s) (j + 1)
    have hl : N.faceOf ((N.succAt (ρ s))^[j + 1] (ρ (s + 1))) (ρ s) = N.faceOf (ρ s) ((N.succAt (ρ s))^[j] (ρ (s + 1))) := by
      rw [Function.iterate_succ_apply']; exact faceOf_last hd
    have hy := h.bounds.jump hd'
    rw [hl, if_neg (ih (by omega)), if_pos hmem, Finset.sum_eq_zero fun i _ => ?_] at hy
    · norm_num at hy
    · rw [if_neg, if_neg, sub_zero]
      · rintro ⟨h1, h2⟩
        obtain ⟨m, hm⟩ := h.simple hc6 hc h2
        have : (N.succAt (ρ s))^[j + 1] (ρ (s + 1)) = (N.succAt (ρ s))^[k s] (ρ (s + 1)) := by
          rw [show (N.succAt (ρ s))^[k s] (ρ (s + 1)) = ρ (s - 1) from h.turn s, ← h1, ← per_mul h.bounds.per (i : ℤ) m]
          congr 1; linarith
        have := iterate_inj (h.bounds.edge s) hlt (by omega) this
        omega
      · rintro ⟨h1, h2⟩
        obtain ⟨m, hm⟩ := h.simple hc6 hc h1
        have : (N.succAt (ρ s))^[j + 1] (ρ (s + 1)) = (N.succAt (ρ s))^[0] (ρ (s + 1)) := by
          rw [← h2, Function.iterate_zero, id, ← per_mul h.bounds.per ((i : ℤ) + 1) m]; congr 1; linarith
        have := iterate_inj (h.bounds.edge s) hlt (by omega) this
        omega

/-- Corners with the same image of triangles equal up to the period have the same height. -/
theorem Same.corner {t t' : Bool} {s y s' y' : ℤ} (hs : Same c b (t, s, y) (t', s', y'))
    (hper : ∀ s y, φ (s + c) (y + b) = φ s y) (h' : Rung N φ s' y') {z z' : ℤ × ℤ} (hz : z ∈ pts (t, s, y))
    (hz' : z' ∈ pts (t', s', y')) (he : φ z.1 z.2 = φ z'.1 z'.2) : ht c b z'.1 z'.2 = ht c b z.1 z.2 := by
  obtain ⟨h1, k, h2, h3⟩ := hs
  simp only at h1 h2 h3
  subst h1 h2 h3
  have hm : (z.1 + k * c, z.2 + k * b) ∈ pts (t, s + k * c, y + k * b) := by
    obtain ⟨p, q⟩ := z
    cases t <;> simp only [pts, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hz ⊢ <;>
      rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [left; (right; left); (right; right); left; (right; left);
        (right; right)] <;> constructor <;> ring
  have := pts_inj h' hm hz' (by simp only; rw [per_mul₂ hper]; exact he)
  rw [← this]; simp only [ht_mul]

theorem sum_turn {Y : ℤ → ℤ} (h : Stair c b Y) : ∑ i ∈ Finset.range c, (turn Y i : ℤ) = 3 * c := by
  have h1 : ∀ s, (turn Y s : ℤ) = 3 - (Y (s + 1) - Y s) + (Y s - Y (s - 1)) := fun s => by
    have h1 := h.step s
    have h2 := h.step (s - 1)
    rw [sub_add_cancel] at h2
    unfold turn; omega
  have h2 := sum_Ico_shift (c := c) (g := fun s => Y s - Y (s - 1)) (fun s => by
    simp only; rw [h.per, show s + (c : ℤ) - 1 = s - 1 + c by ring, h.per]; ring) 1
  simp only [add_sub_cancel_right] at h2
  rw [← sum_Ico_eq (fun s => (turn Y s : ℤ)), Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, h2]
  simp [mul_comm]

/-- The corners of the faces of `A` at the vertices of the walk. -/
theorem Walk.outer (h : Walk N c ρ A k) (hc6 : c ≤ 6) (hc : 0 < c) : ∑ i ∈ Finset.range c, (k i : ℤ) ≤
    ∑ f ∈ A, ((Disc.outer N A (Net.SuppEdge (row c ρ)) f).card : ℤ) := by
  set V := (Finset.range c).image fun i : ℕ => ρ i with hV
  have h1 : ∀ f ∈ A, ((f.verts ∩ V).card : ℤ) ≤ (Disc.outer N A (Net.SuppEdge (row c ρ)) f).card := fun f _ => by
    refine Int.ofNat_le.mpr (Finset.card_le_card fun v hv => ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h2
    exact Finset.mem_sdiff.mpr ⟨h1, fun h' => ((h.bounds.mem_interior_iff hc).mp h').2 i rfl⟩
  refine le_trans ?_ (Finset.sum_le_sum h1)
  have h2 : ∑ f ∈ A, ((f.verts ∩ V).card : ℤ) = ∑ v ∈ V, ((A.filter fun f => v ∈ f.verts).card : ℤ) := by
    simp only [← Finset.filter_mem_eq_inter, Finset.card_filter]
    push_cast
    rw [Finset.sum_congr rfl fun f _ => show ∑ a ∈ f.verts, (if a ∈ V then (1 : ℤ) else 0) =
      ∑ a ∈ V, if a ∈ f.verts then 1 else 0 by simp [Finset.sum_ite_mem, Finset.inter_comm], Finset.sum_comm]
  rw [h2, hV, Finset.sum_image]
  · refine Finset.sum_le_sum fun i _ => Int.ofNat_le.mpr ?_
    have hlt : k i ≤ (linkOf N.faces (ρ i)).length := by
      have := three_le_link (N := N) (ρ i)
      have := h.le_four i
      rcases h.flat i with h5 | h5 <;> omega
    have h3 : ((Finset.range (k i)).image fun j => N.faceOf (ρ i) ((N.succAt (ρ i))^[j] (ρ (i + 1)))).card = k i := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro j hj j' hj' he
      simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
      have he' := h.bounds.edge i
      exact iterate_inj he' (by omega) (by omega) (faceOf_inj (iterate_dir he' j) (iterate_dir he' j') he)
    rw [← h3]
    refine Finset.card_le_card fun f hf => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_filter.mpr ⟨h.fan hc6 hc i j (Finset.mem_range.mp hj), fst_mem_faceOf (iterate_dir (h.bounds.edge i) j)⟩
  · intro i hi j hj he
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    obtain ⟨m, hm⟩ := h.simple hc6 hc he
    have : m = 0 := by
      by_contra h0
      rcases lt_or_gt_of_ne h0 with h' | h' <;> nlinarith
    subst this; simp at hm; omega

namespace Strip

/-- The vertex is on the open strip. -/
def Inner (c b : ℕ) (φ : ℤ → ℤ → Fin n) (l u : ℤ) (v : Fin n) : Prop := ∃ s y, l < ht c b s y ∧ ht c b s y < u ∧ φ s y = v

/-- The piece at the lower end. -/
noncomputable def piece (N : Net n) (c b : ℕ) (φ : ℤ → ℤ → Fin n) (l : ℤ) (A : Finset (Tri n)) : Finset (Fin n) :=
  side N c (path φ (win c b (l + c))) A

theorem inner_rev {v : Fin n} : Inner c b (rev φ) (-u) (-l) v ↔ Inner c b φ l u v := by
  constructor
  · rintro ⟨s, y, h1, h2, h3⟩
    exact ⟨-s, -y, by rw [ht_neg]; omega, by rw [ht_neg]; omega, h3⟩
  · rintro ⟨s, y, h1, h2, h3⟩
    exact ⟨-s, -y, by rw [ht_neg]; omega, by rw [ht_neg]; omega, by simpa [rev] using h3⟩

variable (h : Strip N c b φ l u A B) (hL : Long N c b)
include h hL

omit h in
theorem pos : 0 < c := by have := hL.le; omega

theorem mem_piece {v : Fin n} : v ∈ piece N c b φ l A ↔ (∀ f ∈ N.faces, v ∈ f.verts → f ∈ A) ∧
    ∀ s y, l < ht c b s y → ht c b s y ≤ l + c → φ s y ≠ v := by
  have hc := pos hL
  rw [piece, h.low.mem_side hc]
  refine and_congr_right fun _ => ⟨fun h1 s y h2 h3 => ?_, fun h1 s => ?_⟩
  · rw [← on_path (Φ := φ) hc (by omega : l + c - c < ht c b s y) h3]; exact h1 s
  · have := ht_win (b := b) hc (l + c) s
    exact h1 s _ (by omega) this.2

/-- In the short case the points at the two ends of a triangle have different images, also up to the fold. -/
theorem apart (hu : u = l + c) {t : Bool} {s y s' y' : ℤ} {z : ℤ × ℤ} (h1 : l < ht c b s y) (h2 : ht c b s y ≤ l + c)
    (hz : z ∈ pts (t, s, y)) (hzl : ht c b z.1 z.2 ≤ l) (h3 : ht c b s' y' = u) : φ z.1 z.2 ≠ φ s' y' := by
  intro he
  have hc := pos hL
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  have hbc := hL.lt
  have hper := h.dev.per
  have hR : ∀ s y, l < ht c b s y → ht c b s y < u + c → Rung N φ s y := fun s y k1 k2 =>
    h.dev.rung s y k1 (by omega)
  have hH := pts_ht (c := c) hbc.le hz
  -- no triangle of the row is equal, up to the period, to one at `(s', y')`
  have hsame : ∀ t', ¬ Same c b (t, s, y) (t', s', y') := fun t' k => by
    have := k.corner hper (hR s' y' (by omega) (by omega)) hz (z' := (s', y')) (by cases t' <;> simp [pts]) he
    simp only at this; omega
  by_cases hb : b = 0
  · -- a whole row
    subst hb
    have hht : ∀ k s y, ht c 0 (s - k) y = ht c 0 s y := fun k s y => by unfold ht; push_cast; ring
    have hht1 : ∀ s y, ht c 0 (s + 1) y = ht c 0 s y := fun s y => by rw [ht_right]; simp
    have hzl' : ht c 0 z.1 z.2 = l := by
      have := h.axial hL ⟨rfl, hu⟩ h1 h2; omega
    have step : ∀ p q : ℤ × ℤ, ht c 0 p.1 p.2 = l → ht c 0 q.1 q.2 = u → φ p.1 p.2 = φ q.1 q.2 →
        (linkOf N.faces (φ p.1 p.2)).length = 6 ∧ φ (p.1 - 1) p.2 = φ (q.1 - 1) q.2 := by
      rintro ⟨s, y⟩ ⟨s', y'⟩ h1 h2 he
      simp only at h1 h2 he ⊢
      have r1 := hR s' y' (by omega) (by omega)
      have r2 := hR (s' + 1) y' (by rw [hht1]; omega) (by rw [hht1]; omega)
      have r3 := hR (s - 1) (y - 1) (by rw [ht_pred, hht]; omega) (by rw [ht_pred, hht]; omega)
      have r4 := hR s (y - 1) (by rw [ht_pred]; omega) (by rw [ht_pred]; omega)
      have k0 := Dev.right r2
      obtain ⟨k1, k2, -⟩ := Dev.about r1
      have k3 := Dev.left r3
      obtain ⟨k4, k5⟩ := Dev.above r4
      rw [he] at k3 k4 k5
      set v := φ s' y' with hv
      set x := φ (s' + 1) y' with hx
      have s1 : (N.succAt v)^[1] x = φ (s' + 1) (y' + 1) := k0.2
      have s2 : (N.succAt v)^[2] x = φ s' (y' + 1) := by rw [Function.iterate_succ_apply', s1]; exact k1.2
      have s3 : (N.succAt v)^[3] x = φ (s' - 1) y' := by rw [Function.iterate_succ_apply', s2]; exact k2.2
      obtain ⟨j, hj, hjx⟩ := exists_iterate k0.1 k3.1
      have j1 : (N.succAt v)^[j + 1] x = φ (s - 1) (y - 1) := by rw [Function.iterate_succ_apply', hjx]; exact k3.2
      have j2 : (N.succAt v)^[j + 2] x = φ s (y - 1) := by rw [Function.iterate_succ_apply', j1]; exact k4.2
      have hd : (linkOf N.faces v).length ≤ 6 := hL.six v
      have hd3 := three_le_link (N := N) v
      -- the three faces at the one point are none of the three at the other
      have f0 : N.faceOf v x = rungFace N φ (false, s' + 1, y') := by simp only [rungFace, add_sub_cancel_right]; rfl
      have f1 : N.faceOf v ((N.succAt v)^[1] x) = rungFace N φ (true, s', y') := by rw [s1]; rfl
      have f2 : N.faceOf v ((N.succAt v)^[2] x) = rungFace N φ (false, s', y') := by rw [s2]; exact r1.2.faceOf_rot
      have g0 : N.faceOf v ((N.succAt v)^[j] x) = rungFace N φ (true, s - 1, y - 1) := by
        rw [hjx, ← he]
        have := r3.1.faceOf_rot
        simp only [sub_add_cancel] at this
        simp only [rungFace, sub_add_cancel]; exact this
      have g1 : N.faceOf v ((N.succAt v)^[j + 1] x) = rungFace N φ (false, s, y - 1) := by
        rw [j1, ← he]
        have := r4.2.rot.faceOf_rot.trans r4.2.faceOf_rot
        simp only [sub_add_cancel] at this
        exact this
      have g2 : N.faceOf v ((N.succAt v)^[j + 2] x) = rungFace N φ (true, s, y - 1) := by
        rw [j2, ← he]
        have := r4.1.rot.faceOf_rot.trans r4.1.faceOf_rot
        simp only [sub_add_cancel] at this
        simp only [rungFace, sub_add_cancel]; exact this
      have hne : ∀ t t' a e a' e', ht c 0 a e = u → ht c 0 a' e' = u → (s, y) ∈ pts (t, a, e) → (s', y') ∈ pts (t', a', e') →
          rungFace N φ (t, a, e) ≠ rungFace N φ (t', a', e') := by
        intro t t' a e a' e' a1 a2 a3 a4 a5
        have := (h.inj _ _ _ _ _ _ a5 (.inl (by omega))).corner hper (hR a' e' (by omega) (by omega)) a3 a4 he
        simp only at this; omega
      have e1 : ht c 0 (s' + 1) y' = u := by rw [hht1, h2]
      have e3 : ht c 0 (s - 1) (y - 1) = u := by rw [ht_pred, hht, h1, hu]
      have e4 : ht c 0 s (y - 1) = u := by rw [ht_pred, h1, hu]
      have m1 : (s', y') ∈ pts (false, s' + 1, y') := by simp [pts]
      have m2 : (s', y') ∈ pts (true, s', y') := by simp [pts]
      have m3 : (s', y') ∈ pts (false, s', y') := by simp [pts]
      have q1 : (s, y) ∈ pts (true, s - 1, y - 1) := by simp [pts]
      have q2 : (s, y) ∈ pts (false, s, y - 1) := by simp [pts]
      have q3 : (s, y) ∈ pts (true, s, y - 1) := by simp [pts]
      have mod : ∀ i i', (N.faceOf v ((N.succAt v)^[i] x) ≠ N.faceOf v ((N.succAt v)^[i'] x)) →
          i % (linkOf N.faces v).length ≠ i' % (linkOf N.faces v).length := fun i i' k k' =>
        k (by rw [(iterate_eq_iff k0.1).mpr k'])
      have a0 := mod j 0 (by rw [g0]; change _ ≠ N.faceOf v x; rw [f0]; exact hne _ _ _ _ _ _ e3 e1 q1 m1)
      have a1 := mod j 1 (by rw [g0, f1]; exact hne _ _ _ _ _ _ e3 h2 q1 m2)
      have a2 := mod j 2 (by rw [g0, f2]; exact hne _ _ _ _ _ _ e3 h2 q1 m3)
      have b0 := mod (j + 1) 0 (by rw [g1]; change _ ≠ N.faceOf v x; rw [f0]; exact hne _ _ _ _ _ _ e4 e1 q2 m1)
      have c0 := mod (j + 2) 0 (by rw [g2]; change _ ≠ N.faceOf v x; rw [f0]; exact hne _ _ _ _ _ _ e4 e1 q3 m1)
      clear f0 f1 f2 g0 g1 g2 mod s1 s2 j1 j2
      rw [he]
      generalize (linkOf N.faces v).length = d at *
      have : d = 6 ∧ j = 3 := by
        interval_cases d <;> interval_cases j <;> simp at a0 a1 a2 b0 c0 ⊢
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨rfl, by rw [← hjx, s3]⟩
    -- so the whole row is flat
    have all : ∀ k : ℕ, φ (z.1 - k) z.2 = φ (s' - k) y' := by
      intro k
      induction k with
      | zero => simpa using he
      | succ k ih =>
        have := (step (z.1 - k, z.2) (s' - k, y') (by simp only [hht]; exact hzl') (by simp only [hht]; exact h3) ih).2
        simp only at this
        rw [show z.1 - ((k + 1 : ℕ) : ℤ) = z.1 - k - 1 by push_cast; ring,
          show s' - ((k + 1 : ℕ) : ℤ) = s' - k - 1 by push_cast; ring]
        exact this
    obtain ⟨s₀, y₀, h4, h5⟩ := h.cone0
    have hy : y₀ = z.2 := by
      have : (c : ℤ) * (y₀ - z.2) = 0 := by
        have k1 : ht c 0 s₀ y₀ = ht c 0 z.1 z.2 := by rw [h4, hzl']
        unfold ht at k1; push_cast at k1; linarith
      rcases mul_eq_zero.mp this with k | k <;> omega
    have e1 := Int.emod_nonneg (z.1 - s₀) hc'.ne'
    have e2 := Int.emod_add_mul_ediv (z.1 - s₀) c
    set r := ((z.1 - s₀) % c).toNat with hr
    have hr' : (r : ℤ) = (z.1 - s₀) % c := Int.toNat_of_nonneg e1
    refine h5 ?_
    have := (step (z.1 - r, z.2) (s' - r, y') (by simp only [hht]; exact hzl') (by simp only [hht]; exact h3) (all r)).1
    simp only at this
    rw [hy]
    have k := per_mul₂ hper (-((z.1 - s₀) / c)) (z.1 - r) z.2
    rw [show z.1 - (r : ℤ) + -((z.1 - s₀) / c) * c = s₀ + 2 * 0 + (z.1 - s₀ - ((z.1 - s₀) % c + c * ((z.1 - s₀) / c))) by
      rw [hr']; ring, e2, sub_self] at k
    simp only [Nat.cast_zero, mul_zero, add_zero] at k
    rw [k]; exact this
  · -- one fold
    have hW := h.walk hL (fun k => hb k.1)
    have hw : win c b (l + c) s' = y' := win_eq hc (by omega) (by omega)
    have hρ : path φ (win c b (l + c)) s' = φ s' y' := by rw [path, hw]
    have hρ1 : path φ (win c b (l + c)) (s' + 1) = φ (s' + 1) (y' + 1) := by
      rw [path, win_eq hc (y := y' + 1) (by rw [ht_succ, ht_right]; omega) (by rw [ht_succ, ht_right]; omega)]
    have hw1 : win c b (l + c) (s' - 1) = y' := win_eq hc (by rw [ht_left]; omega) (by rw [ht_left]; omega)
    have hw2 : win c b (l + c) (s' + 1) = y' + 1 :=
      win_eq hc (by rw [ht_succ, ht_right]; omega) (by rw [ht_succ, ht_right]; omega)
    have ht2 : turn (win c b (l + c)) s' = 2 := by unfold turn; rw [hw, hw1, hw2]; simp
    have r0 := hR s' y' (by omega) (by omega)
    have rz := hR s y h1 (by omega)
    obtain ⟨x, hx, hxf⟩ := exists_dir (rungFace_mem rz t) ((pts_face rz).mpr ⟨z, hz, he⟩)
    obtain ⟨j, hj, rfl⟩ := exists_iterate r0.1.1 hx
    have hj2 : j < 2 := by
      by_contra hj2
      have := hW.fan_only hL.le' hc s' j (by rw [ht2]; omega) (by rw [hρ]; exact hj)
      rw [hρ, hρ1, hxf] at this
      exact this (h.low_mem hL h1 h2)
    have key : ∃ t', rungFace N φ (t, s, y) = rungFace N φ (t', s', y') := by
      rw [← hxf]
      interval_cases j
      · exact ⟨true, rfl⟩
      · refine ⟨false, ?_⟩
        change N.faceOf _ (N.succAt _ _) = _
        rw [r0.1.2]; exact r0.2.faceOf_rot
    obtain ⟨t', hf⟩ := key
    rcases h.low_pair hL h1 h2 (by omega) (by omega) hf with k | k
    · exact hsame t' k
    · have := k z hz (s', y') (by cases t' <;> simp [pts]) he
      simp only at this; omega

/-- **A corner on or below the lower end is in the lower piece**, unless it is on the open strip. -/
theorem near {t : Bool} {s y : ℤ} {z : ℤ × ℤ} (h1 : l < ht c b s y) (h2 : ht c b s y < u + c) (hz : z ∈ pts (t, s, y))
    (hzl : ht c b z.1 z.2 ≤ l) (hi : ¬ Inner c b φ l u (φ z.1 z.2)) : φ z.1 z.2 ∈ piece N c b φ l A := by
  have hu := h.long' hL
  have hH := pts_ht (c := c) hL.lt.le hz
  have hr := h.dev.rung s y h1 (by omega)
  have hoff : ∀ s' y', l < ht c b s' y' → ht c b s' y' ≤ l + c → φ s' y' ≠ φ z.1 z.2 := fun s' y' k1 k2 k3 => by
    have k4 : u ≤ ht c b s' y' := by
      by_contra k4
      exact hi ⟨s', y', k1, not_le.mp k4, k3⟩
    exact h.apart hL (by omega) h1 (by omega) hz hzl (by omega) k3.symm
  refine (h.mem_piece hL).mpr ⟨fun f hf hvf => ?_, hoff⟩
  refine h.low.const (fun s' => ?_) (rungFace_mem hr t) hf ((pts_face hr).mpr ⟨z, hz, rfl⟩) hvf
    (h.low_mem hL h1 (by omega))
  have := ht_win (b := b) (pos hL) (l + c) s'
  exact hoff s' _ (by omega) this.2

/-- The same at the upper end. -/
theorem near' {t : Bool} {s y : ℤ} {z : ℤ × ℤ} (h1 : l < ht c b s y) (h2 : ht c b s y < u + c) (hz : z ∈ pts (t, s, y))
    (hzu : u ≤ ht c b z.1 z.2) (hi : ¬ Inner c b φ l u (φ z.1 z.2)) : φ z.1 z.2 ∈ piece N c b (rev φ) (-u) B := by
  have := (h.reverse (pos hL) hL.lt.le).near hL (by rw [ht_rev]; omega) (by rw [ht_rev]; omega) (pts_rev hz)
    (by simp only [ht_neg]; omega) (by rw [inner_rev]; simpa [rev] using hi)
  simpa [rev] using this

theorem disjoint : Disjoint (piece N c b φ l A) (piece N c b (rev φ) (-u) B) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  obtain ⟨a1, a2⟩ := (h.mem_piece hL).mp h1
  obtain ⟨b1, b2⟩ := ((h.reverse (pos hL) hL.lt.le).mem_piece hL).mp h2
  obtain ⟨f, hf, hvf⟩ := N.exists_face_of_vertex v
  obtain ⟨t, s, y, k1, k2, rfl⟩ := h.inter f (a1 f hf hvf) (b1 f hf hvf)
  have hlt := h.lt
  have hr := h.dev.rung s y (by omega) (by omega)
  obtain ⟨z, hz, hzv⟩ := (pts_face hr).mp hvf
  have hH := pts_ht (c := c) hL.lt.le hz
  by_cases k : l < ht c b z.1 z.2
  · exact a2 _ _ k (by omega) hzv
  · exact b2 (-z.1) (-z.2) (by rw [ht_neg]; omega) (by rw [ht_neg]; omega) (by simpa [rev] using hzv)

/-- A vertex off the open strip with a face in `A` is in one of the two pieces. -/
theorem of_low {v : Fin n} (hi : ¬ Inner c b φ l u v) {f : Tri n} (hf : f ∈ N.faces) (hvf : v ∈ f.verts) (hA : f ∈ A) :
    v ∈ piece N c b φ l A ∨ (u = l + c ∧ v ∈ piece N c b (rev φ) (-u) B) := by
  have hu := h.long' hL
  by_cases hon : ∃ s y, l < ht c b s y ∧ ht c b s y ≤ l + c ∧ φ s y = v
  · obtain ⟨s, y, k1, k2, rfl⟩ := hon
    have k3 : u ≤ ht c b s y := by
      by_contra k3
      exact hi ⟨s, y, k1, not_le.mp k3, rfl⟩
    have := pos hL
    exact .inr ⟨by omega, h.near' hL (t := true) (s := s) (y := y) (z := (s, y)) k1 (by omega) (by simp [pts]) k3 hi⟩
  · left
    push Not at hon
    refine (h.mem_piece hL).mpr ⟨fun g hg hvg => h.low.const (fun s' => ?_) hf hg hvf hvg hA, hon⟩
    have := ht_win (b := b) (pos hL) (l + c) s'
    exact hon s' _ (by omega) this.2

theorem of_high {v : Fin n} (hi : ¬ Inner c b φ l u v) {f : Tri n} (hf : f ∈ N.faces) (hvf : v ∈ f.verts) (hB : f ∈ B) :
    v ∈ piece N c b (rev φ) (-u) B ∨ (u = l + c ∧ v ∈ piece N c b φ l A) := by
  have := (h.reverse (pos hL) hL.lt.le).of_low hL (by rwa [inner_rev]) hf hvf hB
  rw [rev_rev, neg_neg] at this
  exact this.imp_right fun k => ⟨by omega, k.2⟩

/-- **The pieces hold the vertices off the open strip.** -/
theorem cover' {v : Fin n} : (v ∈ piece N c b φ l A ∨ v ∈ piece N c b (rev φ) (-u) B) ↔ ¬ Inner c b φ l u v := by
  have hu := h.long' hL
  have hc := pos hL
  have low : ∀ {φ l u A B}, Strip N c b φ l u A B → v ∈ piece N c b φ l A → ¬ Inner c b φ l u v := by
    intro φ l u A B h h1
    rintro ⟨s, y, k1, k2, rfl⟩
    obtain ⟨a1, a2⟩ := (h.mem_piece hL).mp h1
    have k3 : l + c < ht c b s y := by
      by_contra k3
      exact a2 s y k1 (not_lt.mp k3) rfl
    have hr := h.dev.rung s y k1 (by omega)
    exact (h.mid true s y k3 k2).1 (a1 _ (rungFace_mem hr true) (by rw [(rungFace_verts hr).1]; simp))
  constructor
  · rintro (h1 | h1)
    · exact low h h1
    · rw [← inner_rev]; exact low (h.reverse hc hL.lt.le) h1
  · intro hi
    obtain ⟨f, hf, hvf⟩ := N.exists_face_of_vertex v
    rcases h.cover f hf with k | k | ⟨t, s, y, k1, k2, rfl⟩
    · exact (h.of_low hL hi hf hvf k).imp_right And.right
    · exact (h.of_high hL hi hf hvf k).symm.imp_left And.right
    · exfalso
      have hlt := h.lt
      obtain ⟨z, hz, hzv⟩ := (pts_face (h.dev.rung s y (by omega) (by omega))).mp hvf
      have hH := pts_ht (c := c) hL.lt.le hz
      exact hi ⟨z.1, z.2, by omega, by omega, hzv⟩

/-- **A face that is not in the strip lies in one piece.** -/
theorem beyond {f : Tri n} (hf : f ∈ N.faces)
    (hn : ¬ ∃ t s y, l < ht c b s y ∧ ht c b s y < u + c ∧ rungFace N φ (t, s, y) = f) :
    f.verts ⊆ piece N c b φ l A ∨ f.verts ⊆ piece N c b (rev φ) (-u) B := by
  have hu := h.long' hL
  have hc := pos hL
  have hlt := h.lt
  -- no vertex of the face is on the open strip
  have hi : ∀ v ∈ f.verts, ¬ Inner c b φ l u v := by
    rintro _ hv ⟨s, y, k1, k2, rfl⟩
    obtain ⟨t, s', y', -, a2, a3, a4⟩ := h.around hL.lt.le k1 k2 hf hv
    exact hn ⟨t, s', y', a2, a3, a4⟩
  have both : f ∈ A → f ∉ B := fun k1 k2 => by
    obtain ⟨t, s, y, a1, a2, a3⟩ := h.inter f k1 k2
    exact hn ⟨t, s, y, by omega, by omega, a3⟩
  rcases h.cover f hf with k | k | ⟨t, s, y, k1, k2, k3⟩
  · left
    intro v hv
    refine (h.of_low hL (hi v hv) hf hv k).resolve_right fun k' => both k ?_
    exact (((h.reverse hc hL.lt.le).mem_piece hL).mp k'.2).1 f hf hv
  · right
    intro v hv
    refine (h.of_high hL (hi v hv) hf hv k).resolve_right fun k' => both ?_ k
    exact ((h.mem_piece hL).mp k'.2).1 f hf hv
  · exact absurd ⟨t, s, y, by omega, by omega, k3⟩ hn

/-- **The number of vertices of the lower piece.** -/
theorem count : 2 * (piece N c b φ l A).card + c ≤ A.card + 2 := by
  have hc := pos hL
  have hb := hL.lt.le
  have hlt := h.lt
  have hu := h.long' hL
  have h1 := corners_count (W := Net.SuppEdge (row c (path φ (win c b (l + c))))) h.low.sub
  have h2 : 3 * (c : ℤ) ≤
      ∑ f ∈ A, ((Disc.outer N A (Net.SuppEdge (row c (path φ (win c b (l + c))))) f).card : ℤ) := by
    by_cases hne : b = 0 ∧ u = l + c
    · refine corners_row hc hb (h.dev.mono (by omega) (by omega)) h.low ?_ fun f hf => ?_
      · rintro ⟨t, s, y⟩ hi ⟨t', s', y'⟩ hi' he
        obtain ⟨a0, a1, a2⟩ := (mem_between_win hc).mp hi
        obtain ⟨a0', a1', a2'⟩ := (mem_between_win hc).mp hi'
        have e1 := h.axial hL hne (by omega) a2
        have e2 := h.axial hL hne (by omega) a2'
        obtain ⟨k1, k, k2, k3⟩ := h.inj _ _ _ _ _ _ he (.inl (by omega))
        simp only at k1 k2 k3
        have : k = 0 := by
          by_contra h0
          rcases lt_or_gt_of_ne h0 with h' | h' <;> nlinarith
        subst this
        rw [k1, k2, k3]; simp
      · obtain ⟨t, s, y, a1, a2, rfl⟩ := (mem_used_win hc hb h.dev.per).mp hf
        exact h.low_mem hL (by omega) a2
    · have hW := h.walk hL hne
      rw [← sum_turn (win_stair hc hb (l + c))]
      exact hW.outer hL.le' hc
  have h3 := h.defA
  unfold side at h3
  rw [h3] at h1
  unfold piece side
  omega

end Strip

end Chambers.Grow
