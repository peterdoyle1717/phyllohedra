import Chambers.Tube.Star

/-!
# One end of the splice (spec notes/g1-specs/2026-12-16-splice-r2.md, §4, with the changes in §8)

`Side Z K K₁ S lab cap`: `lab` names the lattice points at the lower end of a strip of length `S` and `cap` the vertices
of the end piece `K` of the tube `Z`, in a common set of names `β`, as in the splice: a point at height at most 0 has the
name of its image in `K`, or else of the inner point of `Z` with the same image; the points of the open strip have
different names modulo the period. From this the link of every name at this end is read off. -/

namespace Chambers

open Classical Tube Net

variable {n : ℕ} {N : Net n} {τ : ℤ × ℤ} {T S : ℕ} {ε : ℤ} {K K₁ : Finset (Fin n)} {β : Type*}

namespace NetTube

/-- A corner of a triangle that meets the open strip. -/
def Corner (τ : ℤ × ℤ) (T : ℕ) (p : ℤ × ℤ) : Prop := ∃ v ∈ dirs, Act τ T p v

theorem corners_of_act {p v : ℤ × ℤ} (hv : v ∈ dirs) (h : Act τ T p v) :
    Corner τ T p ∧ Corner τ T (p + v) ∧ Corner τ T (p + rot v) := by
  refine ⟨⟨v, hv, h⟩, ⟨_, rot_mem (rot_mem hv), h.next⟩, ⟨_, rot_mem (rot_mem (rot_mem (rot_mem hv))), ?_⟩⟩
  have := h.next.next
  rwa [(shift p v).1] at this

theorem Corner.low {p : ℤ × ℤ} (h : Corner τ T p) : -(hexNorm τ : ℤ) < height τ p := by
  obtain ⟨v, hv, -, h⟩ := h
  have := height_tri τ p hv
  omega

theorem act_of_inner {p v : ℤ × ℤ} (h0 : 0 < height τ p) (h1 : height τ p < T) : Act τ T p v := ⟨.inl h1, .inl h0⟩

theorem Ends.low {Z : NetTube N τ T ε} (h : Z.Ends K K₁) {p : ℤ × ℤ} (hp : Corner τ T p) (h0 : height τ p ≤ 0)
    (hi : ¬ Z.Inner (Z.φ p)) : Z.φ p ∈ K := by
  obtain ⟨v, hv, ha⟩ := hp
  obtain ⟨Δ, hΔ⟩ := exists_isTri p hv
  exact h.near0 Δ (hΔ.active.mpr ha) p (hΔ.mem.mpr (.inl rfl)) h0 hi

theorem Ends.high {Z : NetTube N τ T ε} (h : Z.Ends K K₁) {p : ℤ × ℤ} (hp : Corner τ T p) (h0 : (T : ℤ) ≤ height τ p)
    (hi : ¬ Z.Inner (Z.φ p)) : Z.φ p ∈ K₁ := by
  obtain ⟨v, hv, ha⟩ := hp
  obtain ⟨Δ, hΔ⟩ := exists_isTri p hv
  exact h.near1 Δ (hΔ.active.mpr ha) p (hΔ.mem.mpr (.inl rfl)) h0 hi

/-- A vertex of `K` is seen only at heights at most 0. -/
theorem Ends.low_of_mem {Z : NetTube N τ T ε} (h : Z.Ends K K₁) {p : ℤ × ℤ} (hp : Corner τ T p) (hK : Z.φ p ∈ K) :
    height τ p ≤ 0 := by
  have hi := (h.cover _).mp (.inl hK)
  by_contra h0
  by_cases h1 : height τ p < T
  · exact hi ⟨p, by omega, h1, rfl⟩
  · exact Finset.disjoint_left.mp h.disjoint hK (h.high hp (by omega) hi)

/-- Two edges that cross the open strip from one end line to the other and have the same image are equal modulo the
period. -/
theorem cross (Z : NetTube N τ T ε) {p u q u' : ℤ × ℤ} (hu : u ∈ dirs) (hu' : u' ∈ dirs) (h0 : height τ p = 0)
    (h1 : height τ (p + u) = T) (h0' : height τ q = 0) (h1' : height τ (q + u') = T) (e0 : Z.φ p = Z.φ q)
    (e1 : Z.φ (p + u) = Z.φ (q + u')) : ∃ k : ℤ, p + u = q + u' + k • τ := by
  have hT : (1 : ℝ) ≤ T := by exact_mod_cast Z.T_pos
  rw [height_add] at h1 h1'
  have hR : ∀ z v : ℤ × ℤ, heightR τ ((z.1 : ℝ) + 1 / 2 * v.1, (z.2 : ℝ) + 1 / 2 * v.2) = height τ z + 1 / 2 * height τ v :=
    fun z v => by simp only [heightR, height]; push_cast; ring
  have a1 : (height τ u : ℝ) = T := by have : height τ u = T := by omega
                                       exact_mod_cast this
  have a2 : (height τ u' : ℝ) = T := by have : height τ u' = T := by omega
                                        exact_mod_cast this
  obtain ⟨k, hk⟩ := Z.embedded ((p.1 : ℝ) + 1 / 2 * u.1, (p.2 : ℝ) + 1 / 2 * u.2)
    ((q.1 : ℝ) + 1 / 2 * u'.1, (q.2 : ℝ) + 1 / 2 * u'.2)
    (by rw [hR, h0, a1]; push_cast; linarith) (by rw [hR, h0, a1]; push_cast; linarith)
    (by rw [hR, h0', a2]; push_cast; linarith) (by rw [hR, h0', a2]; push_cast; linarith)
    (by rw [extend_edge Z.φ p u hu (by norm_num) (by norm_num), extend_edge Z.φ q u' hu' (by norm_num) (by norm_num),
      e0, e1])
  rw [Prod.mk_sub_mk, Prod.mk.injEq] at hk
  obtain ⟨k1, k2⟩ := hk
  have k1' : 2 * p.1 + u.1 - (2 * q.1 + u'.1) = 2 * (k * τ.1) := by
    have : ((2 * p.1 + u.1 - (2 * q.1 + u'.1) : ℤ) : ℝ) = ((2 * (k * τ.1) : ℤ) : ℝ) := by
      push_cast at k1 ⊢; linarith
    exact_mod_cast this
  have k2' : 2 * p.2 + u.2 - (2 * q.2 + u'.2) = 2 * (k * τ.2) := by
    have : ((2 * p.2 + u.2 - (2 * q.2 + u'.2) : ℤ) : ℝ) = ((2 * (k * τ.2) : ℤ) : ℝ) := by
      push_cast at k2 ⊢; linarith
    exact_mod_cast this
  have huu : u = u' := by
    have b1 : 0 < height τ u := by have := Z.T_pos; omega
    have b2 : 0 < height τ u' := by have := Z.T_pos; omega
    simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hu hu'
    generalize k * τ.1 = x at k1'
    generalize k * τ.2 = y at k2'
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; simp only [height] at b1 b2 k1' k2'; omega)
  subst huu
  refine ⟨k, Prod.ext ?_ ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    linarith

end NetTube

open NetTube

/-- The names at the lower end of the splice. At a height at most 0 only the corners of triangles that meet the open strip have
a prescribed name. -/
structure Side (Z : NetTube N τ T ε) (K K₁ : Finset (Fin n)) (S : ℕ) (lab : ℤ × ℤ → β) (cap : Fin n → β) : Prop where
  ends : Z.Ends K K₁
  tight : Z.LowEnd K
  three : 3 ≤ hexNorm τ
  le : hexNorm τ ≤ T
  lt : hexNorm τ < S
  per : ∀ z, lab (z + τ) = lab z
  mid : ∀ z w, 0 < height τ z → height τ z < S → 0 < height τ w → height τ w < S → lab z = lab w → ∃ k : ℤ, z = w + k • τ
  low : ∀ z, Corner τ T z → height τ z ≤ 0 → Z.φ z ∈ K → lab z = cap (Z.φ z)
  fold : ∀ z w, Corner τ T z → height τ z ≤ 0 → 0 < height τ w → height τ w < T → height τ w < S → Z.φ z = Z.φ w →
    lab z = lab w
  inj : Set.InjOn cap K
  off : ∀ v ∈ K, ∀ w, 0 < height τ w → height τ w < S → cap v ≠ lab w

namespace Side

variable {Z : NetTube N τ T ε} {lab : ℤ × ℤ → β} {cap : Fin n → β} (s : Side Z K K₁ S lab cap)
include s

theorem per_smul (z : ℤ × ℤ) (k : ℤ) : lab (z + k • τ) = lab z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_smul, one_smul, ← add_assoc, s.per, ih]
  | pred k ih => rw [← ih, ← s.per (z + (-(k : ℤ) - 1) • τ), sub_smul, one_smul]; congr 1; abel

theorem per_add {p q : ℤ × ℤ} {k : ℤ} (h : p = q + k • τ) (w : ℤ × ℤ) : lab (p + w) = lab (q + w) := by
  rw [h, add_right_comm]; exact s.per_smul _ _

/-- The name of a corner at height at most 0: that of its image in `K`, or of a low inner point. -/
theorem cases_low {p : ℤ × ℤ} (hp : Corner τ T p) (h0 : height τ p ≤ 0) : (Z.φ p ∈ K ∧ lab p = cap (Z.φ p)) ∨
    (Z.φ p ∉ K ∧ ∃ q, 0 < height τ q ∧ height τ q < hexNorm τ ∧ Z.φ p = Z.φ q ∧ lab p = lab q) := by
  by_cases hi : Z.Inner (Z.φ p)
  · obtain ⟨q, h1, h2, h3⟩ := hi
    have hc := hp
    obtain ⟨v, hv, ha⟩ := hp
    have hb : ∀ u ∈ dirs, 0 < height τ (p + u) → height τ (p + u) + height τ q ≤ hexNorm τ := fun u hu h4 =>
      (s.tight.bound s.le (neg_mem hu) h4 (by rwa [add_neg_cancel_right]) h1 h2 (by rw [add_neg_cancel_right, h3])).2
    have hq : height τ q < hexNorm τ := by
      obtain ⟨-, h4 | h4 | h4⟩ := ha
      · omega
      · have := hb v hv h4; omega
      · have := hb _ (rot_mem hv) h4; omega
    have := s.lt
    exact .inr ⟨fun hK => (s.ends.cover _).mp (.inl hK) ⟨q, h1, h2, h3⟩, q, h1, hq, h3.symm,
      s.fold p q hc h0 h1 h2 (by omega) h3.symm⟩
  · have hK := s.ends.low hp h0 hi
    exact .inl ⟨hK, s.low p hp h0 hK⟩

/-- Corners with the same image whose heights add to at most 0 have the same name. -/
theorem lab_sum {x y : ℤ × ℤ} (hx : Corner τ T x) (hy : Corner τ T y) (he : Z.φ x = Z.φ y)
    (h : height τ x + height τ y ≤ 0) : lab x = lab y := by
  have h1 := hx.low
  have h2 := hy.low
  have h3 := s.le
  have h4 := s.lt
  by_cases hx0 : 0 < height τ x
  · exact (s.fold y x hy (by omega) hx0 (by omega) (by omega) he.symm).symm
  by_cases hy0 : 0 < height τ y
  · exact s.fold x y hx (by omega) hy0 (by omega) (by omega) he
  rcases s.cases_low hx (by omega) with ⟨a1, a2⟩ | ⟨a1, q, a2, a3, a4, a5⟩ <;>
    rcases s.cases_low hy (by omega) with ⟨b1, b2⟩ | ⟨b1, q', b2, b3, b4, b5⟩
  · rw [a2, b2, he]
  · exact absurd (he ▸ a1) b1
  · exact absurd (he ▸ b1) a1
  · obtain ⟨k, hk⟩ := Z.inner_inj a2 (by omega) b2 (by omega) (a4.symm.trans (he.trans b4))
    rw [a5, b5, hk, s.per_smul]

/-- A low triangle and another with the same face have the same names at corresponding corners. -/
theorem lab_tri {p v q w : ℤ × ℤ} (hv : v ∈ dirs) (hw : w ∈ dirs) (h1 : Act τ T p v) (h2 : Act τ T q w)
    (hl : height τ p ≤ 0 ∨ height τ (p + v) ≤ 0 ∨ height τ (p + rot v) ≤ 0) (e1 : Z.φ p = Z.φ q)
    (e2 : Z.φ (p + v) = Z.φ (q + w)) : lab p = lab q ∧ lab (p + v) = lab (q + w) ∧ lab (p + rot v) = lab (q + rot w) := by
  obtain ⟨c1, c2, c3⟩ := corners_of_act hv h1
  obtain ⟨d1, d2, d3⟩ := corners_of_act hw h2
  obtain ⟨e3, ⟨rfl, k, hk⟩ | ⟨k1, k2, k3⟩⟩ := s.tight.tri hv hw h1 h2 hl e1 e2
  · exact ⟨by rw [hk, s.per_smul], s.per_add hk _, s.per_add hk _⟩
  · exact ⟨s.lab_sum c1 d1 e1 k1, s.lab_sum c2 d2 e2 k2, s.lab_sum c3 d3 e3 k3⟩

/-- A lattice point at the lower end. -/
def Low (τ : ℤ × ℤ) (T : ℕ) (p : ℤ × ℤ) : Prop := (0 < height τ p ∧ height τ p ≤ hexNorm τ) ∨ (height τ p ≤ 0 ∧ Corner τ T p)

theorem repr {p : ℤ × ℤ} (h : Low τ T p) : (Z.φ p ∈ K ∧ height τ p ≤ 0 ∧ lab p = cap (Z.φ p)) ∨
    ∃ q, 0 < height τ q ∧ height τ q ≤ hexNorm τ ∧ Z.φ p = Z.φ q ∧ lab p = lab q := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inr ⟨p, h1, h2, rfl, rfl⟩
  · rcases s.cases_low h2 h1 with ⟨a1, a2⟩ | ⟨-, q, a2, a3, a4, a5⟩
    · exact .inl ⟨a1, h1, a2⟩
    · exact .inr ⟨q, a2, by omega, a4, a5⟩

/-- **At the lower end the name determines the image.** -/
theorem back {p p' : ℤ × ℤ} (h : Low τ T p) (h' : Low τ T p') (he : lab p = lab p') : Z.φ p = Z.φ p' := by
  have h4 := s.lt
  rcases s.repr h with ⟨a1, a2, a3⟩ | ⟨q, a1, a2, a3, a4⟩ <;> rcases s.repr h' with ⟨b1, b2, b3⟩ | ⟨q', b1, b2, b3, b4⟩
  · exact s.inj a1 b1 (by rw [← a3, ← b3, he])
  · exact absurd (by rw [← a3, ← b4, he]) (s.off _ a1 q' b1 (by omega))
  · exact absurd (by rw [← b3, ← a4, he]) (s.off _ b1 q a1 (by omega))
  · obtain ⟨k, hk⟩ := s.mid q q' a1 (by omega) b1 (by omega) (by rw [← a4, ← b4, he])
    rw [a3, b3, hk, Z.periodic_mul]

/-! ## The link of a point of the open strip -/

/-- A triangle with a corner at height at most 0 named like a point `z` of the open strip has the names of a triangle at
`z`. -/
theorem mid_low {p v z : ℤ × ℤ} (hv : v ∈ dirs) (ha : Act τ S p v) (hp : height τ p ≤ 0) (h0 : 0 < height τ z)
    (h1 : height τ z < S) (he : lab p = lab z) :
    ∃ w ∈ dirs, lab (p + v) = lab (z + w) ∧ lab (p + rot v) = lab (z + rot w) := by
  have hT := Z.T_pos
  have ha' : Act τ T p v := ⟨.inl (by omega), ha.2⟩
  have hlt := s.lt
  have hle := s.le
  rcases s.cases_low ⟨v, hv, ha'⟩ hp with ⟨a1, a2⟩ | ⟨a1, q, a2, a3, a4, a5⟩
  · exact absurd (a2.symm.trans he) (s.off _ a1 z h0 h1)
  · obtain ⟨k, hk⟩ := s.mid q z a2 (by omega) h0 h1 (a5.symm.trans he)
    have hd := srel_dir Z.eps (Z.tri hv ha')
    rw [a4] at hd
    obtain ⟨w, hw, e⟩ := Z.neighbour a2 (by omega) hd
    obtain ⟨-, k2, k3⟩ := s.lab_tri hv hw ha' (act_of_inner a2 (by omega)) (.inl hp) a4 e.symm
    exact ⟨w, hw, by rw [k2, s.per_add hk], by rw [k3, s.per_add hk]⟩

omit s in
/-- A difference of two edge vectors is no multiple of a period of hex norm at least 3, but for 0. -/
theorem dirs_mid (h3 : 3 ≤ hexNorm τ) {v w : ℤ × ℤ} (hv : v ∈ dirs) (hw : w ∈ dirs) {k : ℤ} (h : v = w + k • τ) : v = w := by
  by_cases hk : k = 0
  · rw [h, hk]; simp
  exfalso
  have hk' : 1 ≤ |k| := Int.one_le_abs hk
  have e1 : v.1 - w.1 = k * τ.1 := by rw [h]; simp
  have e2 : v.2 - w.2 = k * τ.2 := by rw [h]; simp
  have hm : ∀ x : ℤ, 3 ≤ |x| → 3 ≤ |k * x| := fun x hx => by rw [abs_mul]; nlinarith
  have hb : |k * τ.1| ≤ 2 ∧ |k * τ.2| ≤ 2 ∧ |k * (τ.1 + τ.2)| ≤ 2 := by
    rw [mul_add, ← e1, ← e2]
    simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hv hw
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have : 3 ≤ |τ.1| ∨ 3 ≤ |τ.2| ∨ 3 ≤ |τ.1 + τ.2| := by
    simp only [hexNorm] at h3
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    omega
  rcases this with k' | k' | k' <;> have := hm _ k' <;> omega

/-- Different neighbours of a point of the open strip, not both above it at the far end, have different names. -/
theorem star {z v w : ℤ × ℤ} (hv : v ∈ dirs) (hw : w ∈ dirs) (h0 : 0 < height τ z) (hw1 : height τ (z + w) < S)
    (hv1 : height τ (z + v) ≤ 0 ∨ 0 < height τ (z + w) ∧ height τ (z + v) < S)
    (he : lab (z + v) = lab (z + w)) : v = w := by
  have hlt := s.lt
  have hle := s.le
  have hzv := (height_tri τ z hv).1
  have hzw := (height_tri τ z hw).1
  by_cases hv0 : 0 < height τ (z + v)
  · by_cases hw0 : 0 < height τ (z + w)
    · obtain ⟨k, hk⟩ := s.mid _ _ hv0 (by omega) hw0 hw1 he
      rw [add_assoc] at hk
      exact dirs_mid s.three hv hw (add_left_cancel hk)
    · omega
  have aT : Act τ T z v := ⟨.inr (.inl (by have := Z.T_pos; omega)), .inl h0⟩
  have cv := (corners_of_act hv aT).2.1
  by_cases hw0 : 0 < height τ (z + w)
  · -- one below and one in the strip
    rcases s.cases_low cv (by omega) with ⟨a1, a2⟩ | ⟨-, q, a2, a3, a4, a5⟩
    · exact absurd (a2.symm.trans he) (s.off _ a1 _ hw0 hw1)
    · obtain ⟨k, hk⟩ := s.mid q _ a2 (by omega) hw0 hw1 (a5.symm.trans he)
      have hb := s.tight.bound hle hv h0 (by omega) a2 (by omega) a4
      refine Z.star_inj hv hw h0 hb.1 ?_
      rw [a4, hk, Z.periodic_mul]
  · -- both below
    have aT' : Act τ T z w := ⟨.inr (.inl (by have := Z.T_pos; omega)), .inl h0⟩
    have hφ := s.back (.inr ⟨by omega, cv⟩) (.inr ⟨by omega, (corners_of_act hw aT').2.1⟩) he
    by_cases hz : height τ z < T
    · exact Z.star_inj hv hw h0 hz hφ
    · by_contra hne
      -- both edges go straight down: they are neighbours
      have hn : w = rot v ∨ v = rot w := by
        have e1 : height τ v = -(hexNorm τ : ℤ) := by rw [height_add] at hzv hv0; omega
        have e2 : height τ w = -(hexNorm τ : ℤ) := by rw [height_add] at hzw hw0; omega
        have m1 := height_dir τ 0 (rot_mem hv)
        have m2 := height_dir τ 0 (rot_mem hw)
        have h30 := s.three
        rw [zero_add] at m1 m2
        have h30' : (3 : ℤ) ≤ (hexNorm τ : ℤ) := by exact_mod_cast h30
        generalize (hexNorm τ : ℤ) = c at e1 e2 m1 m2 h30'
        clear hzv hzw hv0 hw0 hv1 hw1 hlt hle h0 hz hφ he aT aT' cv h30
        simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hv hw
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hne | exact .inl rfl | exact .inr rfl |
            (exfalso; simp only [height, rot, Prod.fst_zero, Prod.snd_zero] at e1 e2 m1 m2; omega)
      rcases hn with rfl | rfl
      · exact (srel_ne Z.eps (Z.tri hv aT)).2.1 hφ
      · exact (srel_ne Z.eps (Z.tri hw aT')).2.1 hφ.symm

/-- The name of a neighbour at height at most 0 of a point `z` of the open strip. -/
theorem below {z v : ℤ × ℤ} (hv : v ∈ dirs) (h0 : 0 < height τ z) (hv0 : height τ (z + v) ≤ 0) :
    (∃ u ∈ K, lab (z + v) = cap u) ∨ ∃ q, 0 < height τ q ∧ height τ q < hexNorm τ ∧ lab (z + v) = lab q ∧
      height τ z + height τ q ≤ hexNorm τ := by
  have aT : Act τ T z v := ⟨.inr (.inl (by have := Z.T_pos; omega)), .inl h0⟩
  have hle := s.le
  rcases s.cases_low (corners_of_act hv aT).2.1 hv0 with ⟨a1, a2⟩ | ⟨-, q, a2, a3, a4, a5⟩
  · exact .inl ⟨_, a1, a2⟩
  · exact .inr ⟨q, a2, a3, a5, (s.tight.bound hle hv h0 hv0 a2 (by omega) a4).2⟩

/-! ## The link of a vertex of the end piece -/

/-- An edge from a vertex of the end piece has one name at its far end. -/
theorem edge_lab {p u q u' : ℤ × ℤ} (hu : u ∈ dirs) (hu' : u' ∈ dirs) (h0 : height τ p ≤ 0) (h0' : height τ q ≤ 0)
    (c : Corner τ T (p + u)) (c' : Corner τ T (q + u')) (e0 : Z.φ p = Z.φ q) (e1 : Z.φ (p + u) = Z.φ (q + u')) :
    lab (p + u) = lab (q + u') := by
  have k1 := (height_tri τ p hu).1
  have k2 := (height_tri τ q hu').1
  have hle := s.le
  have hlt := s.lt
  have hT := Z.T_pos
  -- one far end on or below the lower line, the other at the upper line
  have key : ∀ {x y : ℤ × ℤ}, Corner τ T x → Corner τ T y → height τ x ≤ 0 → height τ y = T → Z.φ x = Z.φ y → False := by
    intro x y hx hy h1 h2 he
    have hi : ¬ Z.Inner (Z.φ y) := fun ⟨z, a1, a2, a3⟩ => Z.end_ne_inner (.inr h2) a1 a2 a3.symm
    exact Finset.disjoint_left.mp s.ends.disjoint (s.ends.low hx h1 (by rwa [he])) (he ▸ s.ends.high hy (by omega) hi)
  by_cases x0 : height τ (p + u) ≤ 0
  · by_cases y0 : height τ (q + u') ≤ 0
    · exact s.lab_sum c c' e1 (by omega)
    by_cases y1 : height τ (q + u') < T
    · exact s.fold _ _ c x0 (by omega) y1 (by omega) e1
    · exact (key c c' x0 (by omega) e1).elim
  by_cases x1 : height τ (p + u) < T
  · by_cases y0 : height τ (q + u') ≤ 0
    · exact (s.fold _ _ c' y0 (by omega) x1 (by omega) e1.symm).symm
    by_cases y1 : height τ (q + u') < T
    · obtain ⟨k, hk⟩ := Z.inner_inj (by omega) x1 (by omega) y1 e1
      rw [hk, s.per_smul]
    · exact (Z.end_ne_inner (.inr (by omega)) (by omega) x1 e1.symm).elim
  · by_cases y0 : height τ (q + u') ≤ 0
    · exact (key c' c y0 (by omega) e1.symm).elim
    by_cases y1 : height τ (q + u') < T
    · exact (Z.end_ne_inner (.inr (by omega)) (by omega) y1 e1).elim
    · obtain ⟨k, hk⟩ := Z.cross hu hu' (by omega) (by omega) (by omega) (by omega) e0 e1
      rw [hk, s.per_smul]

omit s in
/-- `X` is the name, seen from the vertex `v` of the end piece, of its neighbour `x`. -/
def Name (Z : NetTube N τ T ε) (K : Finset (Fin n)) (lab : ℤ × ℤ → β) (cap : Fin n → β) (v x : Fin n) (X : β) : Prop :=
  (x ∈ K ∧ cap x = X) ∨
    (x ∉ K ∧ ∃ p u, u ∈ dirs ∧ height τ p ≤ 0 ∧ Corner τ T (p + u) ∧ Z.φ p = v ∧ Z.φ (p + u) = x ∧ lab (p + u) = X)

theorem name_of {p u : ℤ × ℤ} (hu : u ∈ dirs) (h0 : height τ p ≤ 0) (c : Corner τ T (p + u)) :
    Name Z K lab cap (Z.φ p) (Z.φ (p + u)) (lab (p + u)) := by
  by_cases hK : Z.φ (p + u) ∈ K
  · exact .inl ⟨hK, (s.low _ c (s.ends.low_of_mem c hK) hK).symm⟩
  · exact .inr ⟨hK, p, u, hu, h0, c, rfl, rfl, rfl⟩

theorem name_unique {v x : Fin n} {X X' : β} (h : Name Z K lab cap v x X) (h' : Name Z K lab cap v x X') : X = X' := by
  rcases h with ⟨a1, a2⟩ | ⟨a1, p, u, hu, a2, a3, a4, a5, a6⟩ <;>
    rcases h' with ⟨b1, b2⟩ | ⟨b1, q, u', hu', b2, b3, b4, b5, b6⟩
  · rw [← a2, ← b2]
  · exact absurd a1 b1
  · exact absurd b1 a1
  · rw [← a6, ← b6]
    exact s.edge_lab hu hu' a2 b2 a3 b3 (a4.trans b4.symm) (a5.trans b5.symm)

theorem name_inj {v x x' : Fin n} {X : β} (h : Name Z K lab cap v x X) (h' : Name Z K lab cap v x' X) : x = x' := by
  have low : ∀ {p u : ℤ × ℤ}, u ∈ dirs → height τ p ≤ 0 → Corner τ T (p + u) → Low τ T (p + u) := fun {p u} hu h0 c => by
    have := (height_tri τ p hu).1
    by_cases h1 : height τ (p + u) ≤ 0
    · exact .inr ⟨h1, c⟩
    · exact .inl ⟨by omega, by omega⟩
  have hlt := s.lt
  have key : ∀ {x p u}, x ∈ K → u ∈ dirs → height τ p ≤ 0 → Corner τ T (p + u) → Z.φ (p + u) ∉ K →
      cap x = lab (p + u) → False := fun {x p u} hx hu h0 c hK he => by
    rcases s.repr (low hu h0 c) with ⟨a1, -⟩ | ⟨q, a1, a2, -, a4⟩
    · exact hK a1
    · exact s.off x hx q a1 (by omega) (he.trans a4)
  rcases h with ⟨a1, a2⟩ | ⟨a1, p, u, hu, a2, a3, a4, a5, a6⟩ <;>
    rcases h' with ⟨b1, b2⟩ | ⟨b1, q, u', hu', b2, b3, b4, b5, b6⟩
  · exact s.inj a1 b1 (a2.trans b2.symm)
  · exact (key a1 hu' b2 b3 (b5 ▸ b1) (a2.trans b6.symm)).elim
  · exact (key b1 hu a2 a3 (a5 ▸ a1) (b2.trans a6.symm)).elim
  · rw [← a5, ← b5]
    exact s.back (low hu a2 a3) (low hu' b2 b3) (a6.trans b6.symm)

end Side

/-! ## The triples -/

theorem verts_of_match {x y z : Fin n} {f : Tri n} (h : faceMatch (x, y, z) f ≠ 0) : f.verts = {x, y, z} := by
  obtain ⟨p, q, r⟩ := f
  simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  simp only [Tri.verts]
  split_ifs at h with h1 h2
  · rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ext <;> simp <;> tauto
  · rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ext <;> simp <;> tauto
  · exact absurd rfl h

theorem match_unique {v x y x' y' : Fin n} {f : Tri n} (hf : f ∈ N.faces) (hε : ε = 1 ∨ ε = -1)
    (h : faceMatch (v, x, y) f = ε) (h' : faceMatch (v, x', y') f = ε) : x = x' ∧ y = y' := by
  obtain ⟨d1, d2, d3⟩ := N.distinct _ hf
  obtain ⟨p, q, r⟩ := f
  simp only at d1 d2 d3
  simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h h'
  rcases hε with rfl | rfl <;> split_ifs at h <;> split_ifs at h' <;> omega

/-- A covered face seen from one of its corners. -/
theorem NetTube.Covers.tri {Z : NetTube N τ T ε} {f : Tri n} (hc : Z.Covers f) (hf : f ∈ N.faces) {v x y : Fin n}
    (h : faceMatch (v, x, y) f = ε) :
    ∃ p w, w ∈ dirs ∧ Act τ T p w ∧ Z.φ p = v ∧ Z.φ (p + w) = x ∧ Z.φ (p + rot w) = y := by
  have hε0 : ε ≠ 0 := by rcases Z.eps with h | h <;> rw [h] <;> decide
  obtain ⟨Δ, hΔ, hm⟩ := hc
  have hv : v ∈ f.verts := by rw [verts_of_match (by rw [h]; exact hε0)]; simp
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ [(corners Δ).1, (corners Δ).2.1, (corners Δ).2.2], Z.φ p = v := by
    rcases mem_of_faceMatch hm hv with k | k | k <;> exact ⟨_, by simp, k.symm⟩
  obtain ⟨w, hw, hT⟩ := exists_edge hp
  have ha := hT.active.mp hΔ
  obtain ⟨f', hf', hm'⟩ := Z.tri hw ha
  rw [hT.match_eq] at hm
  obtain rfl : f' = f := N.face_eq_of_verts hf' hf (by rw [verts_of_match hm, verts_of_match (by rw [hm']; exact hε0)])
  obtain ⟨e1, e2⟩ := match_unique hf Z.eps hm' h
  exact ⟨p, w, hw, ha, rfl, e1, e2⟩

/-- The names of the corners, counterclockwise, of a triangle that meets the open strip. -/
def TriRel (τ : ℤ × ℤ) (S : ℕ) (lab : ℤ × ℤ → β) (x y w : β) : Prop :=
  ∃ p v, v ∈ dirs ∧ Act τ S p v ∧ lab p = x ∧ lab (p + v) = y ∧ lab (p + rot v) = w

/-- The names of the corners of a face inside the end piece `K`. -/
def CapRel (N : Net n) (ε : ℤ) (K : Finset (Fin n)) (cap : Fin n → β) (x y w : β) : Prop :=
  ∃ u₁ u₂ u₃, u₁ ∈ K ∧ u₂ ∈ K ∧ u₃ ∈ K ∧ N.srel ε u₁ u₂ u₃ ∧ cap u₁ = x ∧ cap u₂ = y ∧ cap u₃ = w

namespace Side

variable {Z : NetTube N τ T ε} {lab : ℤ × ℤ → β} {cap : Fin n → β} (s : Side Z K K₁ S lab cap)
include s

/-- Every face at a vertex of the end piece is a triple of names. -/
theorem cap_of_srel {v x y : Fin n} (hv : v ∈ K) (h : N.srel ε v x y) :
    ∃ X Y, Name Z K lab cap v x X ∧ Name Z K lab cap v y Y ∧ (TriRel τ S lab (cap v) X Y ∨ CapRel N ε K cap (cap v) X Y) := by
  obtain ⟨f, hf, hm⟩ := h
  have hε0 : ε ≠ 0 := by rcases Z.eps with h | h <;> rw [h] <;> decide
  have hvs : f.verts = {v, x, y} := verts_of_match (by rw [hm]; exact hε0)
  by_cases hc : Z.Covers f
  · obtain ⟨p, w, hw, ha, rfl, rfl, rfl⟩ := hc.tri hf hm
    obtain ⟨c1, c2, c3⟩ := corners_of_act hw ha
    have h0 := s.ends.low_of_mem c1 hv
    have hlt := s.lt
    exact ⟨_, _, s.name_of hw h0 c2, s.name_of (rot_mem hw) h0 c3,
      .inl ⟨p, w, hw, ⟨.inl (by omega), ha.2⟩, s.low p c1 h0 hv, rfl, rfl⟩⟩
  · have hK : f.verts ⊆ K := by
      rcases s.ends.beyond f hf hc with k | k
      · exact k
      · exact absurd hv (Finset.disjoint_right.mp s.ends.disjoint (k (by rw [hvs]; simp)))
    have hx : x ∈ K := hK (by rw [hvs]; simp)
    have hy : y ∈ K := hK (by rw [hvs]; simp)
    exact ⟨_, _, .inl ⟨hx, rfl⟩, .inl ⟨hy, rfl⟩, .inr ⟨v, x, y, hv, hx, hy, ⟨f, hf, hm⟩, rfl, rfl, rfl⟩⟩

/-- A triangle at a point below the far end that is named like a vertex of the end piece has the names of a face at it. -/
theorem srel_of_tri {v : Fin n} (hv : v ∈ K) {p w : ℤ × ℤ} (hw : w ∈ dirs) (ha : Act τ S p w) (hp : height τ p < S)
    (he : lab p = cap v) : height τ p ≤ 0 ∧ Act τ T p w ∧ Z.φ p = v ∧ N.srel ε v (Z.φ (p + w)) (Z.φ (p + rot w)) ∧
      Name Z K lab cap v (Z.φ (p + w)) (lab (p + w)) ∧ Name Z K lab cap v (Z.φ (p + rot w)) (lab (p + rot w)) := by
  have hlt := s.lt
  have h0 : height τ p ≤ 0 := by
    by_contra h0
    exact s.off v hv p (by omega) hp he.symm
  have ha' : Act τ T p w := ⟨.inl (by have := Z.T_pos; omega), ha.2⟩
  obtain ⟨c1, c2, c3⟩ := corners_of_act hw ha'
  have hφ : Z.φ p = v := by
    rcases s.cases_low c1 h0 with ⟨a1, a2⟩ | ⟨-, q, a1, a2, -, a3⟩
    · exact s.inj a1 hv (a2.symm.trans he)
    · exact absurd (he.symm.trans a3) (s.off v hv q a1 (by omega))
  subst hφ
  exact ⟨h0, ha', rfl, Z.tri hw ha', s.name_of hw h0 c2, s.name_of (rot_mem hw) h0 c3⟩

theorem srel_of_cap {v : Fin n} (hv : v ∈ K) {X Y : β} (h : CapRel N ε K cap (cap v) X Y) :
    ∃ x y, N.srel ε v x y ∧ Name Z K lab cap v x X ∧ Name Z K lab cap v y Y := by
  obtain ⟨u₁, u₂, u₃, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain rfl := s.inj h1 hv h5
  exact ⟨u₂, u₃, h4, .inl ⟨h2, h6⟩, .inl ⟨h3, h7⟩⟩

end Side

end Chambers
