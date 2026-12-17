import Chambers.Tube.TwoEnds

/-!
# The height of a vertex (spec notes/g1-specs/2026-12-16-converse-r1.md, §4)

For a tube with end pieces `K₀`, `K₁`, the height of a vertex on the open tube is that of its lattice points; it is `0` on
`K₀` and `T` on `K₁`. In normal form, with `T > c`: the heights of the ends of an edge differ by at most `c`
(`hgt_step`), and an edge is low (its heights add to at most `c`), or high (to at least `2T − c`), or the image of a lattice
edge between points of the open strip (`hgt_edge`). -/

namespace Chambers

open Classical Tube Net NetTube Grow Chambers.Disc

variable {n : ℕ} {N : Net n} {T c b : ℕ}

namespace NetTube

section General

variable {τ : ℤ × ℤ} {ε : ℤ} (Z : NetTube N τ T ε) {K₀ K₁ : Finset (Fin n)}

/-- The height of a vertex, for a tube with upper end piece `K₁`. -/
noncomputable def hgt (K₁ : Finset (Fin n)) (v : Fin n) : ℤ :=
  if h : Z.Inner v then height τ h.choose else if v ∈ K₁ then T else 0

theorem hgt_inner {z : ℤ × ℤ} (h0 : 0 < height τ z) (h1 : height τ z < T) : Z.hgt K₁ (Z.φ z) = height τ z := by
  have h : Z.Inner (Z.φ z) := ⟨z, h0, h1, rfl⟩
  rw [hgt, dif_pos h]
  obtain ⟨k0, k1, k2⟩ := h.choose_spec
  obtain ⟨k, hk⟩ := Z.inner_inj k0 k1 h0 h1 k2
  rw [hk, height_add]
  simp only [height, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

variable {Z}

theorem hgt_zero (hE : Z.Ends K₀ K₁) {v : Fin n} (hv : v ∈ K₀) : Z.hgt K₁ v = 0 := by
  rw [hgt, dif_neg ((hE.cover v).mp (.inl hv)), if_neg (Finset.disjoint_left.mp hE.disjoint hv)]

theorem hgt_top (hE : Z.Ends K₀ K₁) {v : Fin n} (hv : v ∈ K₁) : Z.hgt K₁ v = T := by
  rw [hgt, dif_neg ((hE.cover v).mp (.inr hv)), if_pos hv]

theorem hgt_cases (hE : Z.Ends K₀ K₁) (v : Fin n) : (v ∈ K₀ ∧ Z.hgt K₁ v = 0) ∨ (v ∈ K₁ ∧ Z.hgt K₁ v = T) ∨
    ∃ z, 0 < height τ z ∧ height τ z < T ∧ Z.φ z = v ∧ Z.hgt K₁ v = height τ z := by
  by_cases h : Z.Inner v
  · obtain ⟨z, h0, h1, rfl⟩ := h
    exact .inr (.inr ⟨z, h0, h1, rfl, Z.hgt_inner h0 h1⟩)
  · rcases (hE.cover v).mpr h with h | h
    · exact .inl ⟨h, hgt_zero hE h⟩
    · exact .inr (.inl ⟨h, hgt_top hE h⟩)

theorem hgt_range (hE : Z.Ends K₀ K₁) (v : Fin n) : 0 ≤ Z.hgt K₁ v ∧ Z.hgt K₁ v ≤ T := by
  rcases hgt_cases hE v with ⟨-, h⟩ | ⟨-, h⟩ | ⟨z, h0, h1, -, h⟩ <;> rw [h] <;> constructor <;> omega

/-- The half turn of the tube turns the heights over. -/
theorem hgt_turn (hE : Z.Ends K₀ K₁) (w : ℤ × ℤ) (hw : height τ w = T) (v : Fin n) :
    (Z.turn w hw).hgt K₀ v = T - Z.hgt K₁ v := by
  rcases hgt_cases hE v with ⟨hv, h⟩ | ⟨hv, h⟩ | ⟨z, h0, h1, rfl, h⟩
  · rw [h, hgt_top (hE.turn w hw) hv, sub_zero]
  · rw [h, hgt_zero (hE.turn w hw) hv, sub_self]
  · have e : Z.φ z = (Z.turn w hw).φ (w - z) := by rw [turn_φ, sub_sub_cancel]
    have hz : height τ (w - z) = T - height τ z := by rw [height_turn, hw]
    rw [h, e, (Z.turn w hw).hgt_inner (by omega) (by omega), hz]

end General

variable {Z : NetTube N (Strip.per c b) T 1} {K₀ K₁ : Finset (Fin n)}

theorem dir_bound (hb : b < c) {v : ℤ × ℤ} (hv : v ∈ dirs) : -(c : ℤ) ≤ height (Strip.per c b) v ∧ height (Strip.per c b) v ≤ c := by
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [height, Strip.per] <;> constructor <;> omega

theorem height_add_per (τ z : ℤ × ℤ) (k : ℤ) : height τ (z + k • τ) = height τ z := by
  simp only [height, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

variable (hb : b < c) (hc : 3 ≤ c) (hT : c < T) (hE : Z.Ends K₀ K₁)
include hb hc hT hE

/-- **An edge over the lower end is low.** -/
theorem hgt_low {z d : ℤ × ℤ} (hd : d ∈ dirs) (h0 : 0 < height (Strip.per c b) z) (h1 : height (Strip.per c b) z < T)
    (h2 : height (Strip.per c b) (z + d) ≤ 0) : Z.hgt K₁ (Z.φ z) + Z.hgt K₁ (Z.φ (z + d)) ≤ c := by
  have hAct : Act (Strip.per c b) T z d := ⟨.inl h1, .inl h0⟩
  have hD := dir_bound hb hd
  have hzd := height_add (Strip.per c b) z d
  by_cases hi : Z.Inner (Z.φ (z + d))
  · obtain ⟨z', k0, k1, e⟩ := hi
    rw [← e, Z.hgt_inner h0 h1, Z.hgt_inner k0 k1]
    have hcc := Z.ccw hd hAct
    obtain ⟨u, hu, eu⟩ := Z.neighbour k0 k1 (show (Z.φ z', Z.φ z) ∈ dirEdges N.faces by
      rw [e]; exact N.dirEdges_symm _ hcc.1)
    have hU := dir_bound hb hu
    have hzu := height_add (Strip.per c b) z' u
    have hback : z' + u + -u = z' := add_neg_cancel_right z' u
    have hneg : height (Strip.per c b) (-u) = -height (Strip.per c b) u := by simp only [height, Prod.fst_neg, Prod.snd_neg]; ring
    have e2 : Z.φ (z + d) = Z.φ (z' + u + -u) := by rw [hback, e]
    rcases le_or_gt (height (Strip.per c b) (z' + u)) 0 with a | a
    · by_contra hcon
      push Not at hcon
      have r1 : (0 : ℝ) < height (Strip.per c b) z := by exact_mod_cast h0
      have r2 : (0 : ℝ) < height (Strip.per c b) z' := by exact_mod_cast k0
      have r3 : (height (Strip.per c b) z : ℝ) + height (Strip.per c b) d ≤ 0 := by rw [hzd] at h2; exact_mod_cast h2
      have r4 : (height (Strip.per c b) z' : ℝ) + height (Strip.per c b) u ≤ 0 := by rw [hzu] at a; exact_mod_cast a
      have r5 : -(c : ℝ) ≤ height (Strip.per c b) d := by exact_mod_cast hD.1
      have r6 : -(c : ℝ) ≤ height (Strip.per c b) u := by exact_mod_cast hU.1
      have r7 : (c : ℝ) < height (Strip.per c b) z + height (Strip.per c b) z' := by exact_mod_cast hcon
      have r8 : (height (Strip.per c b) z : ℝ) < T := by exact_mod_cast h1
      have r9 : (height (Strip.per c b) z' : ℝ) < T := by exact_mod_cast k1
      have c0 : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
      have d1 : (0 : ℝ) < -height (Strip.per c b) d := by linarith
      have d2 : (0 : ℝ) < -height (Strip.per c b) u := by linarith
      have q1 : (height (Strip.per c b) z : ℝ) / c ≤ height (Strip.per c b) z / -height (Strip.per c b) d := div_le_div_of_nonneg_left r1.le d1 (by linarith)
      have q2 : (height (Strip.per c b) z' : ℝ) / c ≤ height (Strip.per c b) z' / -height (Strip.per c b) u := div_le_div_of_nonneg_left r2.le d2 (by linarith)
      have q3 : 1 < (height (Strip.per c b) z : ℝ) / c + height (Strip.per c b) z' / c := by rw [← add_div, lt_div_iff₀ c0]; linarith
      have q4 : (height (Strip.per c b) z' : ℝ) / -height (Strip.per c b) u ≤ 1 := by rw [div_le_one d2]; linarith
      have q5 : (height (Strip.per c b) z : ℝ) / -height (Strip.per c b) d ≤ 1 := by rw [div_le_one d1]; linarith
      obtain ⟨-, k, hk⟩ := Z.edge_inj (p := z) (q := z' + u) hd (neg_mem hu)
        (x₀ := 1 - (height (Strip.per c b) z' : ℝ) / -height (Strip.per c b) u) (x₁ := (height (Strip.per c b) z : ℝ) / -height (Strip.per c b) d) (by linarith) (by linarith) q5
        (fun x x0 x1 => by
          rw [lt_div_iff₀ d1] at x1
          exact ⟨by linarith, by nlinarith⟩)
        (fun x x0 x1 => by
          have x0' : 1 - x < (height (Strip.per c b) z' : ℝ) / -height (Strip.per c b) u := by linarith
          rw [lt_div_iff₀ d2] at x0'
          rw [hneg, hzu]; push_cast
          exact ⟨by linarith, by nlinarith⟩) eu.symm e2
      have := height_add_per (Strip.per c b) (z' + u) k
      rw [← hk] at this
      omega
    · rcases lt_or_ge (height (Strip.per c b) (z' + u)) T with a' | a'
      · obtain ⟨rfl, k, hk⟩ := Z.edge_inner (p := z) (q := z' + u) hd (neg_mem hu) (.inl h0) (.inl h1) a a'
          (by rw [hback]; exact k0) (by rw [hback]; exact k1) eu.symm e2
        have := height_add_per (Strip.per c b) (z' + u) k
        rw [← hk] at this
        omega
      · obtain ⟨A, -, hlow⟩ := Z.exists_low hb hc hT
        obtain ⟨t, s, y, f1, g1, g2, -, -, -, -, g3⟩ := Z.tri_rung hb hd hAct
        have hAct' : Act (Strip.per c b) T (z' + u) (-u) := ⟨.inr (.inl (by rw [hback]; exact k1)), .inl a⟩
        obtain ⟨t', s', y', f1', g1', g2', g3', -⟩ := Z.tri_rung hb (neg_mem hu) hAct'
        have m1 := (hlow t s y g1 g2).mpr (by
          have i1 := dir_bound hb (rot_mem (rot_mem hd))
          have i2 : height (Strip.per c b) (z + rot d) = height (Strip.per c b) (z + d) + height (Strip.per c b) (rot (rot d)) := by
            simp only [height, rot, Prod.fst_add, Prod.snd_add]; ring
          omega)
        have m2 := (hlow t' s' y' g1' g2').mp (by rw [f1', eu, ← e2, ← f1]; exact m1)
        omega
  · obtain ⟨Δ, hΔ⟩ := exists_isTri z hd
    have := hE.near0 Δ (hΔ.active.mpr hAct) _ (hΔ.mem.mpr (.inr (.inl rfl))) h2 hi
    rw [hgt_zero hE this, Z.hgt_inner h0 h1]
    omega

/-- **An edge over the upper end is high.** -/
theorem hgt_high {z d : ℤ × ℤ} (hd : d ∈ dirs) (h0 : 0 < height (Strip.per c b) z) (h1 : height (Strip.per c b) z < T)
    (h2 : T ≤ height (Strip.per c b) (z + d)) : 2 * (T : ℤ) - c ≤ Z.hgt K₁ (Z.φ z) + Z.hgt K₁ (Z.φ (z + d)) := by
  obtain ⟨w, hw⟩ := Z.exists_top
  have e : w - z + -d = w - (z + d) := by abel
  have := hgt_low (Z := Z.turn w hw) hb hc hT (hE.turn w hw) (z := w - z) (neg_mem hd) (by rw [height_turn, hw]; omega)
    (by rw [height_turn, hw]; omega) (by rw [e, height_turn, hw]; omega)
  rw [hgt_turn hE, hgt_turn hE, e, turn_φ, turn_φ, sub_sub_cancel, sub_sub_cancel] at this
  linarith

/-- An edge between vertices off the open tube is in one end piece. -/
theorem ends_edge {v w : Fin n} (h : (v, w) ∈ dirEdges N.faces) (hv : ¬ Z.Inner v) (hw : ¬ Z.Inner w) :
    (v ∈ K₀ ∧ w ∈ K₀) ∨ (v ∈ K₁ ∧ w ∈ K₁) := by
  obtain ⟨A, L₀, L₁, hL, -, l0, l1, -⟩ := Z.exists_ends hb hc hT
  obtain ⟨rfl, rfl⟩ := hE.unique hL
  obtain ⟨f, hf, hvf, hwf⟩ := N.exists_face_of_dirEdge h
  rcases (hE.cover v).mpr hv with k | k <;> rcases (hE.cover w).mpr hw with k' | k'
  · exact .inl ⟨k, k'⟩
  · exact absurd (((l0 v).mp k).1 f hf hvf) (l1 w k' f hf hwf)
  · exact absurd (((l0 w).mp k').1 f hf hwf) (l1 v k f hf hvf)
  · exact .inr ⟨k, k'⟩

/-- **Every edge is low, or high, or on the open tube.** -/
theorem hgt_edge {v w : Fin n} (h : (v, w) ∈ dirEdges N.faces) : Z.hgt K₁ v + Z.hgt K₁ w ≤ c ∨
    2 * (T : ℤ) - c ≤ Z.hgt K₁ v + Z.hgt K₁ w ∨ ∃ z, ∃ d ∈ dirs, 0 < height (Strip.per c b) z ∧ height (Strip.per c b) z < T ∧
      0 < height (Strip.per c b) (z + d) ∧ height (Strip.per c b) (z + d) < T ∧ Z.φ z = v ∧ Z.φ (z + d) = w := by
  -- from an inner end
  have key : ∀ {v w : Fin n}, (v, w) ∈ dirEdges N.faces → Z.Inner v → Z.hgt K₁ v + Z.hgt K₁ w ≤ c ∨
      2 * (T : ℤ) - c ≤ Z.hgt K₁ v + Z.hgt K₁ w ∨ ∃ z, ∃ d ∈ dirs, 0 < height (Strip.per c b) z ∧ height (Strip.per c b) z < T ∧
        0 < height (Strip.per c b) (z + d) ∧ height (Strip.per c b) (z + d) < T ∧ Z.φ z = v ∧ Z.φ (z + d) = w := by
    rintro _ w h ⟨z, h0, h1, rfl⟩
    obtain ⟨d, hd, rfl⟩ := Z.neighbour h0 h1 h
    rcases le_or_gt (height (Strip.per c b) (z + d)) 0 with a | a
    · exact .inl (hgt_low hb hc hT hE hd h0 h1 a)
    · rcases lt_or_ge (height (Strip.per c b) (z + d)) T with a' | a'
      · exact .inr (.inr ⟨z, d, hd, h0, h1, a, a', rfl, rfl⟩)
      · exact .inr (.inl (hgt_high hb hc hT hE hd h0 h1 a'))
  by_cases hv : Z.Inner v
  · exact key h hv
  by_cases hw : Z.Inner w
  · rcases key (N.dirEdges_symm _ h) hw with k | k | ⟨z, d, -, -, -, k0, k1, -, rfl⟩
    · left; linarith
    · right; left; linarith
    · exact absurd ⟨_, k0, k1, rfl⟩ hv
  rcases ends_edge hb hc hT hE h hv hw with ⟨k, k'⟩ | ⟨k, k'⟩
  · left; rw [hgt_zero hE k, hgt_zero hE k']; omega
  · right; left; rw [hgt_top hE k, hgt_top hE k']; omega

/-- The heights at the ends of an edge differ by at most `c`. -/
theorem hgt_step {v w : Fin n} (h : (v, w) ∈ dirEdges N.faces) : |Z.hgt K₁ v - Z.hgt K₁ w| ≤ c := by
  have hv := hgt_range hE v
  have hw := hgt_range hE w
  rw [abs_le]
  rcases hgt_edge hb hc hT hE h with k | k | ⟨z, d, hd, h0, h1, h2, h3, rfl, rfl⟩
  · constructor <;> omega
  · constructor <;> omega
  · rw [Z.hgt_inner h0 h1, Z.hgt_inner h2 h3, height_add]
    have := dir_bound hb hd
    constructor <;> omega

end NetTube

end Chambers
