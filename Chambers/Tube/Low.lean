import Chambers.Tube.Rel
import Chambers.Tube.Turn

/-!
# The ends of the tubes of `exists_tube` (spec notes/g1-specs/2026-12-16-splice-r2.md, §2)

`Strip.fold_low`: in a strip, a triangle of the lowest row shares its face only with its translates and with triangles
below it in the fold: the heights of corresponding corners add to at most twice that of the lower end.
`NetTube.star_inj`: different edges at an inner point have different images. -/

namespace Chambers

open Classical

variable {n : ℕ} {N : Net n}

namespace Grow.Strip

open PC Chambers.Disc

variable {c b : ℕ} {φ : ℤ → ℤ → Fin n} {l u : ℤ} {A B : Finset (Tri n)}

/-- Corners of triangles with the same face correspond. -/
theorem exists_partner {t t' : Bool} {s y s' y' : ℤ} (h : Rung N φ s y) (h' : Rung N φ s' y')
    (hf : rungFace N φ (t, s, y) = rungFace N φ (t', s', y')) {z : ℤ × ℤ} (hz : z ∈ pts (t, s, y)) :
    ∃ z' ∈ pts (t', s', y'), φ z.1 z.2 = φ z'.1 z'.2 := by
  obtain ⟨p, q, r, e, hN, hF⟩ := corners_ccw h t
  obtain ⟨p', q', r', e', hN', hF'⟩ := corners_ccw h' t'
  have hv := hN.verts
  rw [← hF, hf, hF', hN'.verts] at hv
  have hm : φ z.1 z.2 ∈ ({φ p.1 p.2, φ q.1 q.2, φ r.1 r.2} : Finset (Fin n)) := by
    rw [e] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> simp
  rw [← hv] at hm
  rw [e']
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with k | k | k <;> exact ⟨_, by simp, k⟩

variable (h : Strip N c b φ l u A B) (hL : Long N c b)
include h hL

/-- **The lowest row folds below the lower end.** -/
theorem fold_low {t t' : Bool} {s y s' y' : ℤ} (h1 : l < ht c b s y) (h2 : ht c b s y ≤ l + c)
    (h1' : l < ht c b s' y') (h2' : ht c b s' y' < u + c) (hf : rungFace N φ (t, s, y) = rungFace N φ (t', s', y')) :
    Same c b (t, s, y) (t', s', y') ∨ ∀ z ∈ pts (t, s, y), ∀ z' ∈ pts (t', s', y'),
      φ z.1 z.2 = φ z'.1 z'.2 → ht c b z.1 z.2 + ht c b z'.1 z'.2 ≤ 2 * l := by
  have hu := h.long' hL
  have hbc := hL.lt.le
  have hc := pos hL
  have hR : ∀ s y, l < ht c b s y → ht c b s y < u + c → Rung N φ s y := fun s y k1 k2 => h.dev.rung s y k1 (by omega)
  by_cases k : ht c b s' y' ≤ l + c
  · exact h.low_pair hL h1 h2 h1' k hf
  have hA := h.low_mem hL (t := t) h1 h2
  by_cases k' : ht c b s' y' < u
  · exact absurd (hf ▸ hA) (h.mid t' s' y' (by omega) k').1
  have hB := h.high_mem hL (t := t') (by omega) h2'
  obtain ⟨t'', s'', y'', j1, j2, j3⟩ := h.inter _ (hf ▸ hA) hB
  left
  have r0 := hR s'' y'' (by omega) (by omega)
  have top : ∀ (t : Bool) (s y : ℤ), (s, y) ∈ pts (t, s, y) := fun t s y => by cases t <;> simp [pts]
  have bot : ∀ (t : Bool) (s y : ℤ), (s, y + 1) ∈ pts (t, s, y) := fun t s y => by cases t <;> simp [pts]
  have s1 : Same c b (t, s, y) (t'', s'', y'') := by
    rcases h.low_pair hL h1 h2 (by omega) j2 (hf.trans j3.symm) with k1 | k1
    · exact k1
    · obtain ⟨z, hz, e⟩ := exists_partner r0 (hR s y h1 (by omega)) (j3.trans hf.symm) (top t'' s'' y'')
      have := k1 z hz _ (top t'' s'' y'') e.symm
      have := (pts_ht (c := c) hbc hz).1
      simp only at *; omega
  have s2 : Same c b (t', s', y') (t'', s'', y'') := by
    rcases h.high_pair hL (by omega) h2' j1 (by omega) j3.symm with k1 | k1
    · exact k1
    · obtain ⟨z, hz, e⟩ := exists_partner r0 (hR s' y' h1' h2') j3 (bot t'' s'' y'')
      have := k1 z hz _ (bot t'' s'' y'') e.symm
      have := (pts_ht (c := c) hbc hz).2
      simp only [ht_succ] at *; omega
  exact s1.trans s2.symm

theorem fold_high {t t' : Bool} {s y s' y' : ℤ} (h1 : u ≤ ht c b s y) (h2 : ht c b s y < u + c)
    (h1' : l < ht c b s' y') (h2' : ht c b s' y' < u + c) (hf : rungFace N φ (t, s, y) = rungFace N φ (t', s', y')) :
    Same c b (t, s, y) (t', s', y') ∨ ∀ z ∈ pts (t, s, y), ∀ z' ∈ pts (t', s', y'),
      φ z.1 z.2 = φ z'.1 z'.2 → 2 * u ≤ ht c b z.1 z.2 + ht c b z'.1 z'.2 := by
  have hu := h.lt
  rw [← rungFace_rev (h.dev.rung s y (by omega) (by omega)), ← rungFace_rev (h.dev.rung s' y' (by omega) (by omega))] at hf
  rcases (h.reverse (pos hL) hL.lt.le).fold_low hL (by rw [ht_rev]; omega) (by rw [ht_rev]; omega) (by rw [ht_rev]; omega)
    (by rw [ht_rev]; omega) hf with k | k
  · exact .inl (same_rev k)
  · refine .inr fun z hz z' hz' he => ?_
    have := k _ (pts_rev hz) _ (pts_rev hz') (by simpa [rev] using he)
    simp only [ht_neg] at this
    omega

end Grow.Strip

open Tube

variable {τ : ℤ × ℤ} {T : ℕ} {ε : ℤ}

/-- **Different edges at an inner point have different images.** -/
theorem NetTube.star_inj (Z : NetTube N τ T ε) {z v v' : ℤ × ℤ}
    (hv : v ∈ [((1 : ℤ), (0 : ℤ)), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)])
    (hv' : v' ∈ [((1 : ℤ), (0 : ℤ)), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)])
    (h0 : 0 < height τ z) (h1 : height τ z < T) (he : Z.φ (z + v) = Z.φ (z + v')) : v = v' := by
  set M : ℝ := |(height τ v : ℝ)| + |(height τ v' : ℝ)| + 4 with hM
  have a0 := abs_nonneg (height τ v : ℝ)
  have a0' := abs_nonneg (height τ v' : ℝ)
  have hMpos : 0 < M := by linarith
  set s : ℝ := 1 / M with hs
  have s0 : 0 < s := by positivity
  have sM : s * M = 1 := by rw [hs]; field_simp
  have s1 : s ≤ 1 := by nlinarith
  have s4 : 4 * s ≤ 1 := by nlinarith
  have b : ∀ x : ℝ, |x| ≤ M - 4 → |s * x| < 1 := fun x hx => by
    rw [abs_mul, abs_of_pos s0]; nlinarith
  have b1 := abs_lt.mp (b (height τ v) (by rw [hM]; linarith))
  have b2 := abs_lt.mp (b (height τ v') (by rw [hM]; linarith))
  have hR : ∀ z v : ℤ × ℤ, heightR τ ((z.1 : ℝ) + s * v.1, (z.2 : ℝ) + s * v.2) = height τ z + s * height τ v :=
    fun z v => by simp only [heightR, height]; push_cast; ring
  have r0 : (1 : ℝ) ≤ height τ z := by exact_mod_cast h0
  have r1 : (height τ z : ℝ) + 1 ≤ T := by exact_mod_cast h1
  obtain ⟨k, hk⟩ := Z.embedded ((z.1 : ℝ) + s * v.1, (z.2 : ℝ) + s * v.2) ((z.1 : ℝ) + s * v'.1, (z.2 : ℝ) + s * v'.2)
    (by rw [hR]; linarith) (by rw [hR]; linarith) (by rw [hR]; linarith) (by rw [hR]; linarith)
    (by rw [extend_edge Z.φ z v hv s0.le s1, extend_edge Z.φ z v' hv' s0.le s1, he])
  rw [Prod.mk_sub_mk, Prod.mk.injEq] at hk
  obtain ⟨k1, k2⟩ := hk
  have e1 : s * ((v.1 - v'.1 : ℤ) : ℝ) = ((k * τ.1 : ℤ) : ℝ) := by rw [← k1]; push_cast; ring
  have e2 : s * ((v.2 - v'.2 : ℤ) : ℝ) = ((k * τ.2 : ℤ) : ℝ) := by rw [← k2]; push_cast; ring
  -- a multiple of `s` less than 1 that is an integer is 0
  have key : ∀ d m : ℤ, -2 ≤ d → d ≤ 2 → s * (d : ℝ) = (m : ℝ) → d = 0 := by
    intro d m h1 h2 h3
    have h1' : (-2 : ℝ) ≤ d := by exact_mod_cast h1
    have h2' : (d : ℝ) ≤ 2 := by exact_mod_cast h2
    have h4 : (-1 : ℝ) < m := by rw [← h3]; nlinarith
    have h5 : (m : ℝ) < 1 := by rw [← h3]; nlinarith
    have h4' : -1 < m := by exact_mod_cast h4
    have h5' : m < 1 := by exact_mod_cast h5
    obtain rfl : m = 0 := by omega
    rw [Int.cast_zero] at h3
    rcases mul_eq_zero.mp h3 with h | h
    · linarith
    · exact_mod_cast h
  have hb : ∀ v ∈ [((1 : ℤ), (0 : ℤ)), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)],
      -1 ≤ v.1 ∧ v.1 ≤ 1 ∧ -1 ≤ v.2 ∧ v.2 ≤ 1 := by simp
  obtain ⟨a1, a2, a3, a4⟩ := hb v hv
  obtain ⟨c1, c2, c3, c4⟩ := hb v' hv'
  exact Prod.ext (by have := key _ _ (by omega) (by omega) e1; omega) (by have := key _ _ (by omega) (by omega) e2; omega)

/-- The end of the tube at height 0 is *tight*: a triangle with a corner at height at most 0 shares its face only with its
translates along the period and with triangles below it in the fold, where the heights of corresponding corners add to
at most 0; and the deficits of the vertices of the end piece `K` add to 6. -/
structure NetTube.LowEnd (Z : NetTube N τ T ε) (K : Finset (Fin n)) : Prop where
  fold : ∀ Δ Δ', Active τ T Δ → Active τ T Δ' →
    (∃ z ∈ [(corners Δ).1, (corners Δ).2.1, (corners Δ).2.2], height τ z ≤ 0) → ∀ f ∈ N.faces,
    faceMatch (Z.φ (corners Δ).1, Z.φ (corners Δ).2.1, Z.φ (corners Δ).2.2) f = ε →
    faceMatch (Z.φ (corners Δ').1, Z.φ (corners Δ').2.1, Z.φ (corners Δ').2.2) f = ε →
    (Δ.1 = Δ'.1 ∧ ∃ k : ℤ, Δ.2 = Δ'.2 + k • τ) ∨
      ∀ z ∈ [(corners Δ).1, (corners Δ).2.1, (corners Δ).2.2], ∀ z' ∈ [(corners Δ').1, (corners Δ').2.1, (corners Δ').2.2],
        Z.φ z = Z.φ z' → height τ z + height τ z' ≤ 0
  deficit : ∑ v ∈ K, N.deficit v = 6

namespace Grow.Strip

variable {c b : ℕ} {φ : ℤ → ℤ → Fin n} {l u : ℤ} {A B : Finset (Tri n)} {s₀ y₀ : ℤ}

/-- The face of a triangle of the tube. -/
theorem tube_face (h : Strip N c b φ l u A B) (hL : Long N c b) (h0 : ht c b s₀ y₀ = l)
    {Δ : Bool × (ℤ × ℤ)} (hΔ : Active (per c b) (u - l).toNat Δ) {f : Tri n} (hf : f ∈ N.faces)
    (hm : faceMatch (vert φ s₀ y₀ (corners Δ).1, vert φ s₀ y₀ (corners Δ).2.1, vert φ s₀ y₀ (corners Δ).2.2) f = 1) :
    l < ht c b (idx s₀ y₀ Δ).2.1 (idx s₀ y₀ Δ).2.2 ∧ ht c b (idx s₀ y₀ Δ).2.1 (idx s₀ y₀ Δ).2.2 < u + c ∧
      rungFace N φ (idx s₀ y₀ Δ) = f := by
  have hT : ((u - l).toNat : ℤ) = u - l := Int.toNat_of_nonneg (by have := h.lt; omega)
  obtain ⟨k1, k2⟩ := (active_iff h0 hL.lt.le hT Δ).mp hΔ
  obtain ⟨hN, hF⟩ := rung_idx (fun s y k1 k2 => h.dev.rung s y k1 (by omega)) k1 k2
  refine ⟨k1, k2, ?_⟩
  rw [hN.indicator hf] at hm
  rw [hF]
  by_contra hne
  rw [if_neg fun e => hne e.symm] at hm
  exact zero_ne_one hm

theorem same_idx {Δ Δ' : Bool × (ℤ × ℤ)} (h : Same c b (idx s₀ y₀ Δ) (idx s₀ y₀ Δ')) :
    Δ.1 = Δ'.1 ∧ ∃ k : ℤ, Δ.2 = Δ'.2 + k • per c b := by
  obtain ⟨h1, k, h2, h3⟩ := h
  refine ⟨by simpa [idx] using h1, -k, Prod.ext ?_ ?_⟩ <;>
    simp only [idx, per, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h2 h3 ⊢ <;> linarith

theorem mem_idx {Δ : Bool × (ℤ × ℤ)} {z : ℤ × ℤ} (hz : z ∈ [(corners Δ).1, (corners Δ).2.1, (corners Δ).2.2]) :
    lat s₀ y₀ z ∈ pts ((idx s₀ y₀ Δ).1, (idx s₀ y₀ Δ).2.1, (idx s₀ y₀ Δ).2.2) := by
  rw [show ((idx s₀ y₀ Δ).1, (idx s₀ y₀ Δ).2.1, (idx s₀ y₀ Δ).2.2) = idx s₀ y₀ Δ from rfl, pts_idx]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
  rcases hz with rfl | rfl | rfl <;> simp

/-- **Both ends of the tube of a strip are tight.** -/
theorem tube_low (h : Strip N c b φ l u A B) (hL : Long N c b) (h0 : ht c b s₀ y₀ = l)
    (hcone : (linkOf N.faces (φ s₀ y₀)).length ≠ 6) :
    (h.tube hL h0 hcone).LowEnd (piece N c b φ l A) ∧ ∀ w hw,
      ((h.tube hL h0 hcone).turn w hw).LowEnd (piece N c b (rev φ) (-u) B) := by
  have hT : ((u - l).toNat : ℤ) = u - l := Int.toNat_of_nonneg (by have := h.lt; omega)
  have hbc := hL.lt.le
  refine ⟨⟨fun Δ Δ' hΔ hΔ' ⟨z, hz, hz0⟩ f hf hm hm' => ?_, h.defA⟩, fun w hw => ⟨fun Δ Δ' hΔ hΔ' ⟨z, hz, hz0⟩ f hf hm hm' => ?_, h.defB⟩⟩
  · obtain ⟨a1, a2, a3⟩ := tube_face h hL h0 hΔ hf hm
    obtain ⟨b1, b2, b3⟩ := tube_face h hL h0 hΔ' hf hm'
    have e := ht_lat h0 z
    have k := (pts_ht (c := c) hbc (mem_idx (s₀ := s₀) (y₀ := y₀) hz)).1
    rcases h.fold_low hL a1 (by omega) b1 b2 (a3.trans b3.symm) with k | k
    · exact .inl (same_idx k)
    · refine .inr fun z hz z' hz' he => ?_
      have := k _ (mem_idx hz) _ (mem_idx hz') he
      rw [ht_lat h0, ht_lat h0] at this
      omega
  · have hA := active_turn hw hΔ
    have hA' := active_turn hw hΔ'
    simp only [NetTube.turn_φ] at hm hm'
    rw [faceMatch_turn] at hm hm'
    obtain ⟨a1, a2, a3⟩ := tube_face h hL h0 hA hf hm
    obtain ⟨b1, b2, b3⟩ := tube_face h hL h0 hA' hf hm'
    have e := ht_lat h0 (w - z)
    rw [height_turn, hw] at e
    have k := (pts_ht (c := c) hbc (mem_idx (s₀ := s₀) (y₀ := y₀) (mem_corners_turn (w := w) hz))).2
    rcases h.fold_high hL (by omega) a2 b1 b2 (a3.trans b3.symm) with k | k
    · obtain ⟨k1, m, k2⟩ := same_idx k
      refine .inl ⟨by simpa [turnTri] using k1, -m, ?_⟩
      have e1 := congrArg Prod.fst k2
      have e2 := congrArg Prod.snd k2
      refine Prod.ext ?_ ?_ <;>
        simp only [turnTri, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2 ⊢ <;> linarith
    · refine .inr fun z hz z' hz' he => ?_
      have := k _ (mem_idx (mem_corners_turn (w := w) hz)) _ (mem_idx (mem_corners_turn (w := w) hz')) he
      rw [ht_lat h0, ht_lat h0, height_turn, height_turn, hw] at this
      omega

end Grow.Strip

theorem match_swap_neg {x y z : Fin n} {f : Tri n} (hf : f ∈ N.faces) : faceMatch (x, y, z) f = -faceMatch (y, x, z) f := by
  obtain ⟨p, q, r⟩ := f
  obtain ⟨d1, d2, d3⟩ := N.distinct _ hf
  simp only at d1 d2 d3
  simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  split_ifs <;> first | rfl | (exfalso; aesop)

/-- The reflection of `NetTube.reflect` keeps a tight end. -/
theorem NetTube.LowEnd.reflect {Z : NetTube N τ T ε} {K : Finset (Fin n)} (h : Z.LowEnd K)
    (Z' : NetTube N (τ.2, τ.1) T (-ε)) (hφ : ∀ z, Z'.φ z = Z.φ (-z.2, -z.1)) : Z'.LowEnd K := by
  have hA : ∀ Δ, Active (τ.2, τ.1) T Δ → Active τ T (!Δ.1, (-Δ.2.2 - 1, -Δ.2.1 - 1)) := fun Δ h => by
    simp only [Active, corners_reflect, height_reflect] at h ⊢
    omega
  have hC : ∀ Δ, ∀ z ∈ [(corners Δ).1, (corners Δ).2.1, (corners Δ).2.2], (-z.2, -z.1) ∈
      [(corners (!Δ.1, (-Δ.2.2 - 1, -Δ.2.1 - 1))).1, (corners (!Δ.1, (-Δ.2.2 - 1, -Δ.2.1 - 1))).2.1,
        (corners (!Δ.1, (-Δ.2.2 - 1, -Δ.2.1 - 1))).2.2] := fun Δ z hz => by
    rw [corners_reflect]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
    rcases hz with rfl | rfl | rfl <;> simp
  have hM : ∀ Δ, ∀ f ∈ N.faces, faceMatch (Z'.φ (corners Δ).1, Z'.φ (corners Δ).2.1, Z'.φ (corners Δ).2.2) f = -ε →
      faceMatch (Z.φ (corners (!Δ.1, (-Δ.2.2 - 1, -Δ.2.1 - 1))).1, Z.φ (corners (!Δ.1, (-Δ.2.2 - 1, -Δ.2.1 - 1))).2.1,
        Z.φ (corners (!Δ.1, (-Δ.2.2 - 1, -Δ.2.1 - 1))).2.2) f = ε := fun Δ f hf hm => by
    rw [corners_reflect]
    simp only [hφ] at hm
    rw [match_swap_neg hf] at hm
    exact neg_injective hm
  refine ⟨fun Δ Δ' hΔ hΔ' ⟨z, hz, hz0⟩ f hf hm hm' => ?_, h.deficit⟩
  rw [height_reflect] at hz0
  rcases h.fold _ _ (hA Δ hΔ) (hA Δ' hΔ') ⟨_, hC Δ z hz, hz0⟩ f hf (hM Δ f hf hm) (hM Δ' f hf hm') with k | k
  · obtain ⟨k1, m, k2⟩ := k
    refine .inl ⟨by simpa using k1, -m, ?_⟩
    have e1 := congrArg Prod.fst k2
    have e2 := congrArg Prod.snd k2
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2 ⊢ <;> linarith
  · refine .inr fun z hz z' hz' he => ?_
    rw [hφ, hφ] at he
    rw [height_reflect, height_reflect]
    exact k _ (hC Δ z hz) _ (hC Δ' z' hz') he

/-- **The tube theorem with tight ends**: `exists_tube`, and both ends of the tube are tight. -/
theorem exists_tube_ends (N : Net n) (h6 : N.SixNet) {g : ℕ} (hg : N.balLen = g) (h3 : 3 ≤ g) (hg6 : g ≤ 6)
    (hn : (if g = 3 then 9 else g ^ 2 - 1) ≤ n) :
    ∃ (a b T : ℕ) (ε : ℤ) (Z : NetTube N ((a : ℤ), (b : ℤ)) T ε) (K₀ K₁ : Finset (Fin n)),
      b ≤ a ∧ a + b = g ∧ g ≤ T ∧ Z.Ends K₀ K₁ ∧ 2 * K₀.card ≤ endBound a b ∧ 2 * K₁.card ≤ endBound a b ∧
      Z.LowEnd K₀ ∧ ∀ w hw, (Z.turn w hw).LowEnd K₁ := by
  obtain ⟨b, φ, l, u, A, B, h, hL, k0, k1⟩ := exists_tube_strip N h6 hg h3 hg6 hn
  obtain ⟨s₀, y₀, h0, hcone⟩ := h.cone0
  have hlong := h.long' hL
  have hbc := hL.lt
  have key : ∃ (T : ℕ) (Z : NetTube N (Grow.Strip.per g b) T 1) (K₀ K₁ : Finset (Fin n)), g ≤ T ∧ Z.Ends K₀ K₁ ∧
      (2 * K₀.card ≤ if b = 0 then g ^ 2 + g - 2 else g ^ 2 - g) ∧
      (2 * K₁.card ≤ if b = 0 then g ^ 2 + g - 2 else g ^ 2 - g) ∧ Z.LowEnd K₀ ∧ ∀ w hw, (Z.turn w hw).LowEnd K₁ :=
    ⟨(u - l).toNat, h.tube hL h0 hcone, _, _, by omega, h.tube_ends hL h0 hcone, k0, k1, h.tube_low hL h0 hcone⟩
  rw [per_eq hbc.le] at key
  obtain ⟨T, Z, K₀, K₁, hT, hE, b0, b1, l0, l1⟩ := key
  by_cases hab : b ≤ g - b
  · refine ⟨g - b, b, T, 1, Z, K₀, K₁, hab, by omega, hT, hE, ?_, ?_, l0, l1⟩ <;>
      rwa [endBound, show g - b + b = g by omega]
  · have hb : b ≠ 0 := by omega
    rw [if_neg hb] at b0 b1
    obtain ⟨Z', hφ, h'⟩ := Z.reflect
    refine ⟨b, g - b, T, -1, Z', K₀, K₁, by omega, by omega, hT, h' _ _ hE, ?_, ?_, l0.reflect Z' hφ, fun w hw => ?_⟩
    · rwa [endBound, show b + (g - b) = g by omega, if_neg (by omega)]
    · rwa [endBound, show b + (g - b) = g by omega, if_neg (by omega)]
    · have hw' : height (((g - b : ℕ) : ℤ), (b : ℤ)) (-w.2, -w.1) = T := by rw [← hw, ← height_reflect]
      refine (l1 (-w.2, -w.1) hw').reflect (Z'.turn w hw) fun z => ?_
      rw [NetTube.turn_φ, NetTube.turn_φ, hφ]
      congr 1
      refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring

end Chambers
