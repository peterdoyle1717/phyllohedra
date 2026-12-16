import Chambers.Tube.Glue

/-!
# Folds in the spliced net (spec notes/g1-specs/2026-12-16-splice-r2.md, §4, (F))

`Pair.fold`: two triangles that meet the open strip of length `S` and have the same names are equal modulo the period, or
the heights of corresponding corners add to at most 0, or they add to at least `2 S`. -/

namespace Chambers

open Classical Tube Net NetTube

variable {n n' m : ℕ} {N : Net n} {N' : Net n'} {τ : ℤ × ℤ} {T T' S : ℕ} {ε ε' : ℤ} {K K₁ : Finset (Fin n)}
  {K' K₁' : Finset (Fin n')} {Z : NetTube N τ T ε} {Z' : NetTube N' τ T' ε'} {w : ℤ × ℤ} {lab : ℤ × ℤ → Fin m}
  {cap : Fin n → Fin m} {cap' : Fin n' → Fin m}

namespace Tube

theorem rot2_inj {v u : ℤ × ℤ} (h : rot (rot v) = rot (rot u)) : v = u := by
  simp only [rot, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

/-- The same triangle from its third corner. -/
theorem shift3 (p v : ℤ × ℤ) : p + rot v + rot (rot (rot (rot v))) = p ∧ p + rot v + rot (rot (rot (rot (rot v)))) = p + v := by
  constructor <;> ext <;> simp only [rot, Prod.fst_add, Prod.snd_add] <;> ring

theorem Act.third {p v : ℤ × ℤ} (h : Act τ T p v) : Act τ T (p + rot v) (rot (rot (rot (rot v)))) := by
  have := h.next.next
  rwa [(shift p v).1] at this

/-- A triangle that meets the open strip has a corner in it, when the strip is longer than the circumference. -/
theorem Act.mid {p v : ℤ × ℤ} (hv : v ∈ dirs) (hS : hexNorm τ < S) (h : Act τ S p v) :
    (0 < height τ p ∧ height τ p < S) ∨ (0 < height τ (p + v) ∧ height τ (p + v) < S) ∨
      (0 < height τ (p + rot v) ∧ height τ (p + rot v) < S) := by
  have := height_tri τ p hv
  unfold Act at h
  omega

end Tube

/-- Two triangles are equal modulo the period, or folded at the lower end, or folded at the upper end. -/
def Folded (τ : ℤ × ℤ) (S : ℕ) (p v q u : ℤ × ℤ) : Prop :=
  (v = u ∧ ∃ k : ℤ, p = q + k • τ) ∨
    (height τ p + height τ q ≤ 0 ∧ height τ (p + v) + height τ (q + u) ≤ 0 ∧
      height τ (p + rot v) + height τ (q + rot u) ≤ 0) ∨
    (2 * S ≤ height τ p + height τ q ∧ 2 * S ≤ height τ (p + v) + height τ (q + u) ∧
      2 * S ≤ height τ (p + rot v) + height τ (q + rot u))

namespace Side

variable {β : Type*} {lab : ℤ × ℤ → β} {cap : Fin n → β} (s : Side Z K K₁ S lab cap)
include s

/-- Two low triangles with the same names. -/
theorem fold_low {p v q u : ℤ × ℤ} (hv : v ∈ dirs) (hu : u ∈ dirs) (h1 : Act τ S p v) (h2 : Act τ S q u)
    (l1 : height τ p ≤ 0 ∨ height τ (p + v) ≤ 0 ∨ height τ (p + rot v) ≤ 0)
    (l2 : height τ q ≤ 0 ∨ height τ (q + u) ≤ 0 ∨ height τ (q + rot u) ≤ 0) (e1 : lab p = lab q)
    (e2 : lab (p + v) = lab (q + u)) : Folded τ S p v q u := by
  have hT := Z.T_pos
  have key : ∀ {p v : ℤ × ℤ}, v ∈ dirs → Act τ S p v →
      (height τ p ≤ 0 ∨ height τ (p + v) ≤ 0 ∨ height τ (p + rot v) ≤ 0) →
      Act τ T p v ∧ Low τ T p ∧ Low τ T (p + v) := fun {p v} hv h l => by
    have ha : Act τ T p v := ⟨by omega, h.2⟩
    obtain ⟨c1, c2, -⟩ := corners_of_act hv ha
    have := height_tri τ p hv
    refine ⟨ha, ?_, ?_⟩
    · by_cases h0 : height τ p ≤ 0
      · exact .inr ⟨h0, c1⟩
      · exact .inl ⟨by omega, by omega⟩
    · by_cases h0 : height τ (p + v) ≤ 0
      · exact .inr ⟨h0, c2⟩
      · exact .inl ⟨by omega, by omega⟩
  obtain ⟨a1, a2, a3⟩ := key hv h1 l1
  obtain ⟨b1, b2, b3⟩ := key hu h2 l2
  obtain ⟨-, k | k⟩ := s.tight.tri hv hu a1 b1 l1 (s.back a2 b2 e1) (s.back a3 b3 e2)
  · exact .inl k
  · exact .inr (.inl k)

end Side

namespace Pair

variable (P : Pair Z Z' K K₁ K' K₁' S w lab cap cap')
include P

theorem third {p v q u : ℤ × ℤ} (hv : v ∈ dirs) (hu : u ∈ dirs) (h1 : Act τ S p v) (h2 : Act τ S q u)
    (e1 : lab p = lab q) (e2 : lab (p + v) = lab (q + u)) : lab (p + rot v) = lab (q + rot u) := by
  have r1 : P.Rel (lab p) (lab (p + v)) (lab (p + rot v)) := .inl ⟨p, v, hv, h1, rfl, rfl, rfl⟩
  have r2 : P.Rel (lab p) (lab (p + v)) (lab (q + rot u)) := .inl ⟨q, u, hu, h2, e1.symm, e2.symm, rfl⟩
  exact (P.loc _).next r1 r2

theorem same_mid {p v q u : ℤ × ℤ} (hv : v ∈ dirs) (hu : u ∈ dirs) (h0 : 0 < height τ p) (h1 : height τ p < S)
    (h0' : 0 < height τ q) (h1' : height τ q < S) (e1 : lab p = lab q) (e2 : lab (p + v) = lab (q + u)) :
    v = u ∧ ∃ k : ℤ, p = q + k • τ := by
  obtain ⟨k, hk⟩ := P.s.mid p q h0 h1 h0' h1' e1
  rw [P.s.per_add hk] at e2
  exact ⟨P.star hv hu h0' h1' e2, k, hk⟩

/-- No triangle at the lower end has the names of one at the upper end. -/
theorem far {x d y e : ℤ × ℤ} (hd : d ∈ dirs) (he : e ∈ dirs) (h0 : 0 < height τ x) (h1 : height τ x < S)
    (h2 : height τ (x + d) ≤ 0) (h3 : (S : ℤ) ≤ height τ y) (h4 : 0 < height τ (y + e)) (h5 : height τ (y + e) < S)
    (e1 : lab x = lab y) (e2 : lab (x + d) = lab (y + e)) : False := by
  have hlt := P.s.lt
  have t : ∀ q, height τ (w - q) = S - height τ q := fun q => by rw [height_turn, P.hw]
  have heq : ∀ {q q' : ℤ × ℤ} {k : ℤ}, q = q' + k • τ → height τ q = height τ q' := fun h => by
    rw [h]; simp only [height, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have e3 : w - (y + e) + e = w - y := by abel
  have a := P.s.below hd h0 h2
  have b := P.s'.below (z := w - (y + e)) he (by rw [t]; omega) (by rw [e3, t]; omega)
  simp only [e3, sub_sub_cancel] at b
  rcases a with ⟨u, hu, a⟩ | ⟨q, a1, a2, a3, a4⟩
  · exact P.s.off u hu (y + e) h4 h5 (a.symm.trans e2)
  rcases b with ⟨u', hu', b⟩ | ⟨q', b1, b2, b3, b4⟩
  · exact P.s'.off u' hu' (w - x) (by rw [t]; omega) (by rw [t]; omega)
      (by simpa only [sub_sub_cancel] using b.symm.trans e1.symm)
  · obtain ⟨k, hk⟩ := P.s.mid q (y + e) a1 (by omega) h4 h5 (a3.symm.trans e2)
    obtain ⟨k', hk'⟩ := P.s.mid (w - q') x (by rw [t]; omega) (by rw [t]; omega) h0 h1 (b3.symm.trans e1.symm)
    have i1 := heq hk
    have i2 := heq hk'
    rw [t] at i2 b4
    omega

theorem fold_aux {p v q u : ℤ × ℤ} (hv : v ∈ dirs) (hu : u ∈ dirs) (h1 : Act τ S p v) (h2 : Act τ S q u)
    (l1 : height τ p ≤ 0 ∨ height τ (p + v) ≤ 0 ∨ height τ (p + rot v) ≤ 0)
    (e1 : lab p = lab q) (e2 : lab (p + v) = lab (q + u)) : Folded τ S p v q u := by
  have e3 := P.third hv hu h1 h2 e1 e2
  have hlt := P.s.lt
  -- corresponding corners in the open strip
  have m0 : 0 < height τ p → height τ p < S → 0 < height τ q → height τ q < S → Folded τ S p v q u :=
    fun a b c d => .inl (P.same_mid hv hu a b c d e1 e2)
  have m1 : 0 < height τ (p + v) → height τ (p + v) < S → 0 < height τ (q + u) → height τ (q + u) < S →
      Folded τ S p v q u := fun a b c d => by
    obtain ⟨k1, k, k2⟩ := P.same_mid (rot_mem (rot_mem hv)) (rot_mem (rot_mem hu)) a b c d e2
      (by rw [(shift p v).1, (shift q u).1, e3])
    obtain rfl := rot2_inj k1
    exact .inl ⟨rfl, k, by rw [add_right_comm] at k2; exact add_right_cancel k2⟩
  have m2 : 0 < height τ (p + rot v) → height τ (p + rot v) < S → 0 < height τ (q + rot u) → height τ (q + rot u) < S →
      Folded τ S p v q u := fun a b c d => by
    obtain ⟨k1, k, k2⟩ := P.same_mid (rot_mem (rot_mem (rot_mem (rot_mem hv)))) (rot_mem (rot_mem (rot_mem (rot_mem hu))))
      a b c d e3 (by rw [(shift3 p v).1, (shift3 q u).1, e1])
    obtain rfl := rot2_inj (rot2_inj k1)
    exact .inl ⟨rfl, k, by rw [add_right_comm] at k2; exact add_right_cancel k2⟩
  have a := h1.mid hv hlt
  have b := h2.mid hu hlt
  have sp := height_tri τ p hv
  have sq := height_tri τ q hu
  by_cases l2 : height τ q ≤ 0 ∨ height τ (q + u) ≤ 0 ∨ height τ (q + rot u) ≤ 0
  · exact P.s.fold_low hv hu h1 h2 l1 l2 e1 e2
  -- the edges between corners
  have g01 : p + v + -v = p := add_neg_cancel_right p v
  have g01' : q + u + -u = q := add_neg_cancel_right q u
  have g02 : p + rot v + -rot v = p := add_neg_cancel_right p _
  have g02' : q + rot u + -rot u = q := add_neg_cancel_right q _
  have g12 := (shift p v).1
  have g12' := (shift q u).1
  have g21 : p + rot v + -rot (rot v) = p + v := by rw [← g12]; abel
  have g21' : q + rot u + -rot (rot u) = q + u := by rw [← g12']; abel
  have rv := rot_mem hv
  have ru := rot_mem hu
  have rv2 := rot_mem rv
  have ru2 := rot_mem ru
  have F01 := P.far hv hu (x := p) (y := q)
  have F10 := P.far (neg_mem hv) (neg_mem hu) (x := p + v) (y := q + u)
  have F02 := P.far rv ru (x := p) (y := q)
  have F20 := P.far (neg_mem rv) (neg_mem ru) (x := p + rot v) (y := q + rot u)
  have F12 := P.far rv2 ru2 (x := p + v) (y := q + u)
  have F21 := P.far (neg_mem rv2) (neg_mem ru2) (x := p + rot v) (y := q + rot u)
  rw [g01, g01'] at F10
  rw [g02, g02'] at F20
  rw [g12, g12'] at F12
  rw [g21, g21'] at F21
  push Not at l2
  obtain ⟨l2a, l2b, l2c⟩ := l2
  have pS : height τ p < S ∧ height τ (p + v) < S ∧ height τ (p + rot v) < S := by
    clear F01 F10 F02 F20 F12 F21 m0 m1 m2; omega
  obtain ⟨s0, s1, s2⟩ := pS
  rcases a with a | a | a <;> rcases b with b | b | b
  · exact m0 a.1 a.2 b.1 b.2
  · by_cases k : height τ q < S
    · exact m0 a.1 a.2 l2a k
    by_cases k' : 0 < height τ (p + v)
    · exact m1 k' s1 b.1 b.2
    · exact (F01 a.1 a.2 (not_lt.mp k') (not_lt.mp k) b.1 b.2 e1 e2).elim
  · by_cases k : height τ q < S
    · exact m0 a.1 a.2 l2a k
    by_cases k' : 0 < height τ (p + rot v)
    · exact m2 k' s2 b.1 b.2
    · exact (F02 a.1 a.2 (not_lt.mp k') (not_lt.mp k) b.1 b.2 e1 e3).elim
  · by_cases k : height τ (q + u) < S
    · exact m1 a.1 a.2 l2b k
    by_cases k' : 0 < height τ p
    · exact m0 k' s0 b.1 b.2
    · exact (F10 a.1 a.2 (not_lt.mp k') (not_lt.mp k) b.1 b.2 e2 e1).elim
  · exact m1 a.1 a.2 b.1 b.2
  · by_cases k : height τ (q + u) < S
    · exact m1 a.1 a.2 l2b k
    by_cases k' : 0 < height τ (p + rot v)
    · exact m2 k' s2 b.1 b.2
    · exact (F12 a.1 a.2 (not_lt.mp k') (not_lt.mp k) b.1 b.2 e2 e3).elim
  · by_cases k : height τ (q + rot u) < S
    · exact m2 a.1 a.2 l2c k
    by_cases k' : 0 < height τ p
    · exact m0 k' s0 b.1 b.2
    · exact (F20 a.1 a.2 (not_lt.mp k') (not_lt.mp k) b.1 b.2 e3 e1).elim
  · by_cases k : height τ (q + rot u) < S
    · exact m2 a.1 a.2 l2c k
    by_cases k' : 0 < height τ (p + v)
    · exact m1 k' s1 b.1 b.2
    · exact (F21 a.1 a.2 (not_lt.mp k') (not_lt.mp k) b.1 b.2 e3 e2).elim
  · exact m2 a.1 a.2 b.1 b.2

omit P in
theorem _root_.Chambers.Folded.symm {p v q u : ℤ × ℤ} (h : Folded τ S p v q u) : Folded τ S q u p v := by
  rcases h with ⟨rfl, k, hk⟩ | h | h
  · exact .inl ⟨rfl, -k, by rw [hk]; simp⟩
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (by omega))

/-- **Folds are at the ends.** -/
theorem fold {p v q u : ℤ × ℤ} (hv : v ∈ dirs) (hu : u ∈ dirs) (h1 : Act τ S p v) (h2 : Act τ S q u)
    (e1 : lab p = lab q) (e2 : lab (p + v) = lab (q + u)) : Folded τ S p v q u := by
  by_cases l1 : height τ p ≤ 0 ∨ height τ (p + v) ≤ 0 ∨ height τ (p + rot v) ≤ 0
  · exact P.fold_aux hv hu h1 h2 l1 e1 e2
  by_cases l2 : height τ q ≤ 0 ∨ height τ (q + u) ≤ 0 ∨ height τ (q + rot u) ≤ 0
  · exact (P.fold_aux hu hv h2 h1 l2 e1.symm e2.symm).symm
  have t : ∀ q, height τ (w - q) = S - height τ q := fun q => by rw [height_turn, P.hw]
  have s1 : ∀ p v, w - p + -v = w - (p + v) := fun p v => by abel
  have back : ∀ {p v q u}, Folded τ S (w - p) (-v) (w - q) (-u) → Folded τ S p v q u := fun {p v q u} h => by
    unfold Folded at h
    rw [rot_neg, rot_neg, s1, s1, s1, s1, t, t, t, t, t, t] at h
    rcases h with ⟨k1, k, k2⟩ | h | h
    · refine .inl ⟨neg_injective k1, -k, ?_⟩
      have : w - (w - p) = w - (w - q + k • τ) := by rw [k2]
      rw [sub_sub_cancel] at this
      rw [this, neg_smul]; abel
    · exact .inr (.inr (by omega))
    · exact .inr (.inl (by omega))
  by_cases l3 : (S : ℤ) ≤ height τ p ∨ (S : ℤ) ≤ height τ (p + v) ∨ (S : ℤ) ≤ height τ (p + rot v)
  · refine back (P.symm.fold_aux (neg_mem hv) (neg_mem hu) (act_turn P.hw h1) (act_turn P.hw h2) ?_ ?_ ?_)
    · rw [rot_neg, s1, s1, t, t, t]; omega
    · simpa only [sub_sub_cancel] using e1
    · simpa only [s1, sub_sub_cancel] using e2
  by_cases l4 : (S : ℤ) ≤ height τ q ∨ (S : ℤ) ≤ height τ (q + u) ∨ (S : ℤ) ≤ height τ (q + rot u)
  · refine (back (P.symm.fold_aux (neg_mem hu) (neg_mem hv) (act_turn P.hw h2) (act_turn P.hw h1) ?_ ?_ ?_)).symm
    · rw [rot_neg, s1, s1, t, t, t]; omega
    · simpa only [sub_sub_cancel] using e1.symm
    · simpa only [s1, sub_sub_cancel] using e2.symm
  exact .inl (P.same_mid hv hu (by omega) (by omega) (by omega) (by omega) e1 e2)

end Pair

end Chambers
