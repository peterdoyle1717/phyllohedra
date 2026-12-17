import Chambers.Tube.Rotate
import Chambers.Tube.Grown

/-!
# Edges of a tube, and its rungs (spec notes/g1-specs/2026-12-16-converse-r1.md, §2 and §3)

Two lattice edges with one directed image, both in the open strip for the same parameters of an interval, are equal up
to the period (`NetTube.edge_inj`). In the coordinates `(x + y, y)` a tube of period `(a, b)` and sign 1 is a
development of rungs (`NetTube.dev`). -/

namespace Chambers

open Classical Tube Net NetTube Grow

variable {n : ℕ} {N : Net n} {τ : ℤ × ℤ} {T : ℕ} {ε : ℤ}

/-- **Edges embed.** The two edges run through the open strip together for the parameters in an interval. -/
theorem NetTube.edge_inj (Z : NetTube N τ T ε) {p q v u : ℤ × ℤ} (hv : v ∈ dirs) (hu : u ∈ dirs) {x₀ x₁ : ℝ}
    (hx : x₀ < x₁) (h0 : 0 ≤ x₀) (h1 : x₁ ≤ 1)
    (hp : ∀ x, x₀ < x → x < x₁ → 0 < (height τ p : ℝ) + x * height τ v ∧ (height τ p : ℝ) + x * height τ v < T)
    (hq : ∀ x, x₀ < x → x < x₁ → 0 < (height τ q : ℝ) + x * height τ u ∧ (height τ q : ℝ) + x * height τ u < T)
    (e1 : Z.φ p = Z.φ q) (e2 : Z.φ (p + v) = Z.φ (q + u)) : v = u ∧ ∃ k : ℤ, p = q + k • τ := by
  obtain ⟨x, hxi, k1, k2⟩ := exists_irrational_btwn hx
  have hR : ∀ z v : ℤ × ℤ, heightR τ ((z.1 : ℝ) + x * v.1, (z.2 : ℝ) + x * v.2) = height τ z + x * height τ v :=
    fun z v => by simp only [heightR, height]; push_cast; ring
  obtain ⟨k, hk⟩ := Z.embedded ((p.1 : ℝ) + x * v.1, (p.2 : ℝ) + x * v.2) ((q.1 : ℝ) + x * u.1, (q.2 : ℝ) + x * u.2)
    (by rw [hR]; exact (hp x k1 k2).1) (by rw [hR]; exact (hp x k1 k2).2) (by rw [hR]; exact (hq x k1 k2).1)
    (by rw [hR]; exact (hq x k1 k2).2)
    (by rw [extend_edge Z.φ p v hv (by linarith) (by linarith), extend_edge Z.φ q u hu (by linarith) (by linarith), e1, e2])
  rw [Prod.mk_sub_mk, Prod.mk.injEq] at hk
  -- an irrational multiple of an integer is an integer only if it is 0
  have key : ∀ d m : ℤ, x * (d : ℝ) = (m : ℝ) → d = 0 ∧ m = 0 := by
    intro d m h
    have hd : d = 0 := by
      by_contra hd
      refine hxi ⟨(m : ℚ) / d, ?_⟩
      have : (d : ℝ) ≠ 0 := by exact_mod_cast hd
      push_cast
      rw [div_eq_iff this]; exact h.symm
    refine ⟨hd, ?_⟩
    rw [hd, Int.cast_zero, mul_zero] at h
    exact_mod_cast h.symm
  obtain ⟨a1, a2⟩ := key (v.1 - u.1) (k * τ.1 - (p.1 - q.1)) (by push_cast at hk ⊢; linarith [hk.1])
  obtain ⟨b1, b2⟩ := key (v.2 - u.2) (k * τ.2 - (p.2 - q.2)) (by push_cast at hk ⊢; linarith [hk.2])
  exact ⟨Prod.ext (by omega) (by omega), k, Prod.ext (by simp; omega) (by simp; omega)⟩

/-- An edge with a point in the open strip has an interval of them. -/
theorem exists_interval {A B : ℤ} (hT : 0 < T) (h0 : 0 < A ∨ 0 < B) (h1 : A < T ∨ B < T) :
    ∃ x₀ x₁ : ℝ, x₀ < x₁ ∧ 0 ≤ x₀ ∧ x₁ ≤ 1 ∧ ∀ x, x₀ < x → x < x₁ → 0 < (A : ℝ) + x * (B - A : ℤ) ∧ (A : ℝ) + x * (B - A : ℤ) < T := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  -- the parameters where the height is in the strip, when one end is at a height at most the other
  have up : ∀ {A B : ℤ}, A ≤ B → 0 < B → A < T → ∃ x₀ x₁ : ℝ, x₀ < x₁ ∧ 0 ≤ x₀ ∧ x₁ ≤ 1 ∧
      ∀ x, x₀ < x → x < x₁ → 0 < (A : ℝ) + x * (B - A : ℤ) ∧ (A : ℝ) + x * (B - A : ℤ) < T := by
    intro A B hAB hB hA
    rcases hAB.eq_or_lt with rfl | hlt
    · refine ⟨0, 1, by norm_num, le_rfl, le_rfl, fun x _ _ => ?_⟩
      rw [sub_self, Int.cast_zero, mul_zero, add_zero]
      exact ⟨by exact_mod_cast hB, by exact_mod_cast hA⟩
    · have hd : (0 : ℝ) < ((B - A : ℤ) : ℝ) := by exact_mod_cast sub_pos.mpr hlt
      have hB' : (0 : ℝ) < B := by exact_mod_cast hB
      have hA' : (A : ℝ) < T := by exact_mod_cast hA
      have hBA : ((B - A : ℤ) : ℝ) = B - A := by push_cast; ring
      refine ⟨max 0 (-A / ((B - A : ℤ) : ℝ)), min 1 ((T - A) / ((B - A : ℤ) : ℝ)), ?_, le_max_left .., min_le_left ..,
        fun x h1 h2 => ?_⟩
      · refine max_lt (lt_min one_pos (div_pos (by linarith) hd)) (lt_min ?_ ?_)
        · rw [div_lt_one hd, hBA]; linarith
        · exact div_lt_div_of_pos_right (by linarith) hd
      · have k1 := (le_max_right _ _).trans_lt h1
        have k2 := h2.trans_le (min_le_right _ _)
        rw [div_lt_iff₀ hd] at k1
        rw [lt_div_iff₀ hd] at k2
        constructor <;> linarith
  rcases le_total A B with h | h
  · exact up h (by omega) (by omega)
  · obtain ⟨x₀, x₁, k1, k2, k3, k4⟩ := up h (by omega) (by omega)
    refine ⟨1 - x₁, 1 - x₀, by linarith, by linarith, by linarith, fun x h1 h2 => ?_⟩
    have := k4 (1 - x) (by linarith) (by linarith)
    push_cast at this ⊢
    constructor <;> linarith [this.1, this.2]

/-- An edge that meets the open strip and has the directed image of an edge between inner points is equal to it up to the
period. -/
theorem NetTube.edge_inner (Z : NetTube N τ T ε) {p q v u : ℤ × ℤ} (hv : v ∈ dirs) (hu : u ∈ dirs)
    (h0 : 0 < height τ p ∨ 0 < height τ (p + v)) (h1 : height τ p < T ∨ height τ (p + v) < T)
    (q0 : 0 < height τ q) (q1 : height τ q < T) (r0 : 0 < height τ (q + u)) (r1 : height τ (q + u) < T)
    (e1 : Z.φ p = Z.φ q) (e2 : Z.φ (p + v) = Z.φ (q + u)) : v = u ∧ ∃ k : ℤ, p = q + k • τ := by
  obtain ⟨x₀, x₁, k1, k2, k3, k4⟩ := exists_interval Z.T_pos h0 h1
  have e : ∀ z v : ℤ × ℤ, height τ (z + v) - height τ z = height τ v := fun z v => by rw [height_add]; ring
  rw [e] at k4
  refine Z.edge_inj hv hu k1 k2 k3 k4 (fun x a b => ?_) e1 e2
  rw [height_add] at r0 r1
  have a0 : (0 : ℝ) < height τ q := by exact_mod_cast q0
  have a1 : (height τ q : ℝ) < T := by exact_mod_cast q1
  have b0 : (0 : ℝ) < height τ q + height τ u := by exact_mod_cast r0
  have b1 : (height τ q : ℝ) + height τ u < T := by exact_mod_cast r1
  have c0 : 0 < x := by linarith
  have c1 : x < 1 := by linarith
  constructor <;> nlinarith

/-- A lattice triangle that meets the open strip of a tube with sign 1 is a counterclockwise face. -/
theorem NetTube.ccw (Z : NetTube N τ T 1) {p v : ℤ × ℤ} (hv : v ∈ dirs) (hA : Act τ T p v) :
    Ccw N (Z.φ p) (Z.φ (p + v)) (Z.φ (p + rot v)) := by
  obtain ⟨Δ, hΔ⟩ := exists_isTri p hv
  obtain ⟨f, hf, hm⟩ := Z.faces Δ (hΔ.active.mpr hA)
  rw [hΔ.match_eq] at hm
  have k := mem_link_of_match hf hm
  exact ⟨N.mem_linkSupport_iff.mp (List.mem_map.mpr ⟨_, k, rfl⟩), N.succAt_eq_of_mem k⟩

/-! ## The development -/

variable {c b : ℕ}

/-- **A tube with sign 1 as a development of rungs**: the lattice point `(x, y)` is in column `x + y`. -/
theorem NetTube.dev (Z : NetTube N (Strip.per c b) T 1) (hb : b ≤ c) :
    Dev N c b (fun s y => Z.φ (s - y, y)) 0 (T + c - 1) where
  per s y := by
    rw [← Z.periodic (s - y, y)]; congr 1; ext <;> simp only [Strip.per, Prod.mk_add_mk] <;> ring
  rung s y h1 h2 := by
    have hb' : (b : ℤ) ≤ c := by exact_mod_cast hb
    have e : ∀ x z : ℤ, height (Strip.per c b) (x, z) = b * x - (c - b) * z := fun x z => rfl
    have hh : ht c b s y = b * (s - y) - (c - b) * y := by unfold ht; ring
    have t1 := Z.ccw (p := (s - y, y)) (v := (0, 1)) (by simp) (by
      simp only [Act, rot, Prod.mk_add_mk, e]; constructor
      · right; right; nlinarith
      · left; nlinarith)
    have t2 := Z.ccw (p := (s - 1 - y, y)) (v := (1, 0)) (by simp) (by
      simp only [Act, rot, Prod.mk_add_mk, e]; constructor
      · right; right; nlinarith
      · right; left; nlinarith)
    simp only [rot, Prod.mk_add_mk] at t1 t2
    constructor
    · convert t1 using 3 <;> ring
    · convert t2 using 3 <;> ring

end Chambers
