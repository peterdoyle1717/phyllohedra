import Chambers.Tube.Fold

/-!
# The tube in the spliced net (spec notes/g1-specs/2026-12-16-splice-r2.md, §5)

For a `Pair` and the net `M` of `Pair.exists_net` the names make a tube of length `S` in `M` (`Pair.tube`); its end
pieces are the named end pieces of the two given tubes (`Pair.ends`), and the two ends look like the old ones
(`EndMap`). -/

namespace Chambers

open Classical Tube Net NetTube

variable {n n' m : ℕ} {N : Net n} {N' : Net n'} {M : Net m} {τ : ℤ × ℤ} {T T' S : ℕ} {ε ε' : ℤ} {K K₁ : Finset (Fin n)}
  {K' K₁' : Finset (Fin n')} {Z : NetTube N τ T ε} {Z' : NetTube N' τ T' ε'} {w : ℤ × ℤ} {lab : ℤ × ℤ → Fin m}
  {cap : Fin n → Fin m} {cap' : Fin n' → Fin m}

namespace Tube

/-- The point `P` with its image, by weights at the corners of a triangle. -/
structure Rep (φ : ℤ × ℤ → Fin m) (P : ℝ × ℝ) (p v : ℤ × ℤ) (α β γ : ℝ) : Prop where
  dir : v ∈ dirs
  h1 : 0 ≤ α
  h2 : 0 ≤ β
  h3 : 0 ≤ γ
  sum : α + β + γ = 1
  fst : P.1 = p.1 + β * v.1 + γ * (rot v).1
  snd : P.2 = p.2 + β * v.2 + γ * (rot v).2
  val : extend φ P = Pi.single (φ p) α + Pi.single (φ (p + v)) β + Pi.single (φ (p + rot v)) γ

variable {φ : ℤ × ℤ → Fin m} {P Q : ℝ × ℝ} {p v : ℤ × ℤ} {α β γ : ℝ}

theorem Rep.next (h : Rep φ P p v α β γ) : Rep φ P (p + v) (rot (rot v)) β γ α where
  dir := rot_mem (rot_mem h.dir)
  h1 := h.h2
  h2 := h.h3
  h3 := h.h1
  sum := by have := h.sum; linarith
  fst := by
    have := h.sum
    rw [h.fst]; simp only [rot, Prod.fst_add]; push_cast
    linear_combination (v.1 : ℝ) * this
  snd := by
    have := h.sum
    rw [h.snd]; simp only [rot, Prod.snd_add]; push_cast
    linear_combination (v.2 : ℝ) * this
  val := by rw [h.val, (shift p v).1, (shift p v).2]; abel

/-- A point of an edge, seen from the triangle on the other side. -/
theorem Rep.cross (h : Rep φ P p v α 0 γ) : Rep φ P p (rot v) α γ 0 where
  dir := rot_mem h.dir
  h1 := h.h1
  h2 := h.h3
  h3 := le_rfl
  sum := by have := h.sum; linarith
  fst := by rw [h.fst]; ring
  snd := by rw [h.snd]; ring
  val := by rw [h.val]; simp

theorem Rep.heightR_eq (h : Rep φ P p v α β γ) :
    heightR τ P = α * height τ p + β * height τ (p + v) + γ * height τ (p + rot v) := by
  have := h.sum
  simp only [heightR, h.fst, h.snd, height, rot, Prod.fst_add, Prod.snd_add]
  push_cast
  linear_combination (-((τ.2 : ℝ) * p.1 - τ.1 * p.2)) * this

theorem Rep.act (h : Rep φ P p v α β γ) (h0 : 0 < heightR τ P) (h1 : heightR τ P < S) : Act τ S p v := by
  have a1 := h.h1
  have a2 := h.h2
  have a3 := h.h3
  have hs := h.sum
  rw [h.heightR_eq] at h0 h1
  constructor
  · by_contra k
    push Not at k
    obtain ⟨k1, k2, k3⟩ := k
    have k1' : (S : ℝ) ≤ (height τ p : ℝ) := by exact_mod_cast k1
    have k2' : (S : ℝ) ≤ (height τ (p + v) : ℝ) := by exact_mod_cast k2
    have k3' : (S : ℝ) ≤ (height τ (p + rot v) : ℝ) := by exact_mod_cast k3
    have := mul_le_mul_of_nonneg_left k1' a1
    have := mul_le_mul_of_nonneg_left k2' a2
    have := mul_le_mul_of_nonneg_left k3' a3
    have : (S : ℝ) = α * S + β * S + γ * S := by rw [← add_mul, ← add_mul, hs, one_mul]
    linarith
  · by_contra k
    push Not at k
    obtain ⟨k1, k2, k3⟩ := k
    have k1' : (height τ p : ℝ) ≤ 0 := by exact_mod_cast k1
    have k2' : (height τ (p + v) : ℝ) ≤ 0 := by exact_mod_cast k2
    have k3' : (height τ (p + rot v) : ℝ) ≤ 0 := by exact_mod_cast k3
    have := mul_nonpos_of_nonneg_of_nonpos a1 k1'
    have := mul_nonpos_of_nonneg_of_nonpos a2 k2'
    have := mul_nonpos_of_nonneg_of_nonpos a3 k3'
    linarith

/-- Every point has weights at a triangle, positive at the first corner, and positive at the second if at the third. -/
theorem exists_rep (φ : ℤ × ℤ → Fin m) (P : ℝ × ℝ) :
    ∃ p v α β γ, Rep φ P p v α β γ ∧ 0 < α ∧ (β = 0 → γ = 0) := by
  obtain ⟨p, v, α, β, γ, h⟩ : ∃ p v α β γ, Rep φ P p v α β γ := by
    obtain ⟨x, y⟩ := P
    have f0 := Int.fract_nonneg x
    have f1 := Int.fract_lt_one x
    have g0 := Int.fract_nonneg y
    have g1 := Int.fract_lt_one y
    have ex := (Int.floor_add_fract x).symm
    have ey := (Int.floor_add_fract y).symm
    generalize ⌊x⌋ = i at ex
    generalize ⌊y⌋ = j at ey
    generalize Int.fract x = α at *
    generalize Int.fract y = β at *
    subst ex ey
    by_cases h : α + β ≤ 1
    · refine ⟨(i, j), (1, 0), 1 - α - β, α, β, by simp, by linarith, f0, g0, by ring, by simp [rot], by simp [rot], ?_⟩
      rw [extend_up φ i j f0 g0 h]; simp [rot]
    · push Not at h
      refine ⟨(i + 1, j + 1), (-1, 0), α + β - 1, 1 - α, 1 - β, by simp, by linarith, by linarith, by linarith, by ring,
        by simp [rot], by simp [rot], ?_⟩
      rw [extend_down φ i j f1.le g1.le h.le]; simp [rot]; abel
  have h' := h.next
  have h'' := h'.next
  have a1 := h.h1
  have a2 := h.h2
  have a3 := h.h3
  have hs := h.sum
  rcases a1.eq_or_lt with b1 | b1
  · rcases a2.eq_or_lt with b2 | b2
    · exact ⟨_, _, _, _, _, h'', by linarith, fun _ => b2.symm⟩
    · exact ⟨_, _, _, _, _, h', b2, fun _ => b1.symm⟩
  · rcases a2.eq_or_lt with b2 | b2
    · rcases a3.eq_or_lt with b3 | b3
      · exact ⟨_, _, _, _, _, h, b1, fun _ => b3.symm⟩
      · exact ⟨_, _, _, _, _, h'', b3, fun k => absurd k b1.ne'⟩
    · exact ⟨_, _, _, _, _, h, b1, fun k => absurd k b2.ne'⟩

end Tube

theorem single_three {x y z : Fin m} (h1 : x ≠ y) (h2 : y ≠ z) (h3 : z ≠ x) (α β γ : ℝ) :
    (Pi.single x α + Pi.single y β + Pi.single z γ : Fin m → ℝ) x = α ∧
      (Pi.single x α + Pi.single y β + Pi.single z γ : Fin m → ℝ) y = β ∧
      (Pi.single x α + Pi.single y β + Pi.single z γ : Fin m → ℝ) z = γ ∧
      ∀ t, t ≠ x → t ≠ y → t ≠ z → (Pi.single x α + Pi.single y β + Pi.single z γ : Fin m → ℝ) t = 0 := by
  refine ⟨?_, ?_, ?_, fun t k1 k2 k3 => ?_⟩ <;> simp [*, Ne.symm]

/-- A face has one orientation. -/
theorem srel_oriented {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {x y z : Fin m} (h : M.srel ε x y z) (h' : M.srel ε x z y) :
    False := by
  have hε0 : ε ≠ 0 := by rcases hε with h | h <;> rw [h] <;> decide
  obtain ⟨f, hf, k⟩ := h
  obtain ⟨g, hg, k'⟩ := h'
  obtain rfl : f = g := M.face_eq_of_verts hf hg (by
    rw [verts_of_match (by rw [k]; exact hε0), verts_of_match (by rw [k']; exact hε0), Finset.pair_comm y z])
  exact (srel_ne hε ⟨f, hf, k⟩).2.1 (match_unique hf hε k k').1

/-- **Lattice data embed the open strip.** Let `lab` send every lattice triangle that meets the open strip to a face, with
one sign. If two lattice points of the open strip with one image are equal modulo the period, and two such triangles with
one directed image edge are equal modulo the period or folded at an end (`Folded`), then `extend lab` embeds the open strip
modulo the period. -/
theorem embedded_of_folded {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {lab : ℤ × ℤ → Fin m}
    (hact : ∀ p v, v ∈ dirs → Act τ S p v → M.srel ε (lab p) (lab (p + v)) (lab (p + rot v)))
    (hmid : ∀ p q, 0 < height τ p → height τ p < S → 0 < height τ q → height τ q < S → lab p = lab q →
      ∃ k : ℤ, p = q + k • τ)
    (hfold : ∀ p v q u, v ∈ dirs → u ∈ dirs → Act τ S p v → Act τ S q u → lab p = lab q → lab (p + v) = lab (q + u) →
      Folded τ S p v q u) (A B : ℝ × ℝ) (hA0 : 0 < heightR τ A) (hA1 : heightR τ A < S) (hB0 : 0 < heightR τ B)
    (hB1 : heightR τ B < S) (he : extend lab A = extend lab B) :
    ∃ k : ℤ, A - B = (((k * τ.1 : ℤ) : ℝ), ((k * τ.2 : ℤ) : ℝ)) := by
  obtain ⟨p, v, α, β, γ, rA, a0, a1⟩ := exists_rep lab A
  obtain ⟨d1, d2, d3⟩ := srel_ne hε (hact _ _ rA.dir (rA.act hA0 hA1))
  obtain ⟨x1, x2, x3, -⟩ := single_three d1 d2 d3 α β γ
  rw [← rA.val, he] at x1 x2 x3
  -- a triangle for `B` with the first name of the one for `A`
  obtain ⟨q, u, α', β', γ', rB, e1⟩ : ∃ q u α' β' γ', Rep lab B q u α' β' γ' ∧ lab p = lab q := by
    obtain ⟨q, u, α', β', γ', rB, -⟩ := exists_rep lab B
    obtain ⟨f1, f2, f3⟩ := srel_ne hε (hact _ _ rB.dir (rB.act hB0 hB1))
    obtain ⟨-, -, -, y4⟩ := single_three f1 f2 f3 α' β' γ'
    rw [← rB.val] at y4
    by_cases k1 : lab p = lab q
    · exact ⟨_, _, _, _, _, rB, k1⟩
    by_cases k2 : lab p = lab (q + u)
    · exact ⟨_, _, _, _, _, rB.next, k2⟩
    by_cases k3 : lab p = lab (q + rot u)
    · exact ⟨_, _, _, _, _, rB.next.next, by rw [(shift q u).1]; exact k3⟩
    · rw [y4 _ k1 k2 k3] at x1
      exact absurd x1 a0.ne
  have sB := hact _ _ rB.dir (rB.act hB0 hB1)
  obtain ⟨f1, f2, f3⟩ := srel_ne hε sB
  obtain ⟨y1, y2, y3, y4⟩ := single_three f1 f2 f3 α' β' γ'
  rw [← rB.val] at y1 y2 y3 y4
  obtain rfl : α' = α := by rw [← y1, ← e1, x1]
  -- both triangles alike
  have fin : ∀ {u : ℤ × ℤ}, Rep lab B q u α' β γ → lab (p + v) = lab (q + u) →
      ∃ k : ℤ, A - B = (((k * τ.1 : ℤ) : ℝ), ((k * τ.2 : ℤ) : ℝ)) := fun {u} r e2 => by
    rcases hfold _ _ _ _ rA.dir r.dir (rA.act hA0 hA1) (r.act hB0 hB1) e1 e2 with ⟨rfl, k, hk⟩ | h | h
    · refine ⟨k, Prod.ext ?_ ?_⟩
      · rw [Prod.fst_sub, rA.fst, r.fst, hk]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; push_cast; ring
      · rw [Prod.snd_sub, rA.snd, r.snd, hk]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; push_cast; ring
    · exfalso
      obtain ⟨g1, g2, g3⟩ := h
      rw [rA.heightR_eq] at hA0
      rw [r.heightR_eq] at hB0
      have g1' : (height τ p : ℝ) + height τ q ≤ 0 := by exact_mod_cast g1
      have g2' : (height τ (p + v) : ℝ) + height τ (q + u) ≤ 0 := by exact_mod_cast g2
      have g3' : (height τ (p + rot v) : ℝ) + height τ (q + rot u) ≤ 0 := by exact_mod_cast g3
      have := mul_nonpos_of_nonneg_of_nonpos rA.h1 g1'
      have := mul_nonpos_of_nonneg_of_nonpos rA.h2 g2'
      have := mul_nonpos_of_nonneg_of_nonpos rA.h3 g3'
      linarith
    · exfalso
      obtain ⟨g1, g2, g3⟩ := h
      rw [rA.heightR_eq] at hA1
      rw [r.heightR_eq] at hB1
      have g1' : 2 * (S : ℝ) ≤ (height τ p : ℝ) + height τ q := by exact_mod_cast g1
      have g2' : 2 * (S : ℝ) ≤ (height τ (p + v) : ℝ) + height τ (q + u) := by exact_mod_cast g2
      have g3' : 2 * (S : ℝ) ≤ (height τ (p + rot v) : ℝ) + height τ (q + rot u) := by exact_mod_cast g3
      have := mul_le_mul_of_nonneg_left g1' rA.h1
      have := mul_le_mul_of_nonneg_left g2' rA.h2
      have := mul_le_mul_of_nonneg_left g3' rA.h3
      have : 2 * (S : ℝ) = α' * (2 * S) + β * (2 * S) + γ * (2 * S) := by rw [← add_mul, ← add_mul, rA.sum, one_mul]
      linarith
  have sA := rA.sum
  have sB' := rB.sum
  have pA2 := rA.h2
  rcases pA2.eq_or_lt with b | b
  · -- a lattice point
    have hγ := a1 b.symm
    have k1 : β' = 0 := by have := rB.h2; have := rB.h3; linarith
    have k2 : γ' = 0 := by linarith
    have hα : α' = 1 := by linarith
    have hA := rA.heightR_eq (τ := τ)
    have hB := rB.heightR_eq (τ := τ)
    rw [← b, hγ, hα] at hA
    rw [k1, k2, hα] at hB
    simp only [one_mul, zero_mul, add_zero] at hA hB
    rw [hA] at hA0 hA1
    rw [hB] at hB0 hB1
    obtain ⟨k, hk⟩ := hmid p q (by exact_mod_cast hA0) (by exact_mod_cast hA1) (by exact_mod_cast hB0)
      (by exact_mod_cast hB1) e1
    refine ⟨k, Prod.ext ?_ ?_⟩
    · rw [Prod.fst_sub, rA.fst, rB.fst, hk, ← b, hγ, k1, k2]
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; push_cast; ring
    · rw [Prod.snd_sub, rA.snd, rB.snd, hk, ← b, hγ, k1, k2]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; push_cast; ring
  by_cases k2 : lab (p + v) = lab (q + u)
  · obtain rfl : β' = β := by rw [← y2, ← k2, x2]
    obtain rfl : γ' = γ := by linarith
    exact fin rB k2
  by_cases k3 : lab (p + v) = lab (q + rot u)
  · obtain rfl : γ' = β := by rw [← y3, ← k3, x2]
    have hγ : β' = γ := by linarith
    rcases rA.h3.eq_or_lt with c | c
    · rw [← c] at hγ fin
      rw [hγ] at rB
      exact fin rB.cross k3
    · exfalso
      have k4 : lab (p + rot v) = lab (q + u) := by
        by_contra k4
        rw [y4 _ (by rw [← e1]; exact d3) k4 (by rw [← k3]; exact d2.symm)] at x3
        exact absurd x3 c.ne
      have := hact _ _ rA.dir (rA.act hA0 hA1)
      rw [e1, k3, k4] at this
      exact srel_oriented hε sB this
  · rw [y4 _ (by rw [← e1]; exact d1.symm) k2 k3] at x2
    exact absurd x2 b.ne

namespace Pair

variable (P : Pair Z Z' K K₁ K' K₁' S w lab cap cap') (hM : ∀ x y t, M.srel 1 x y t ↔ P.Rel x y t)
include P hM

theorem srel_act {p v : ℤ × ℤ} (hv : v ∈ dirs) (h : Act τ S p v) : M.srel 1 (lab p) (lab (p + v)) (lab (p + rot v)) :=
  (hM _ _ _).mpr (.inl ⟨p, v, hv, h, rfl, rfl, rfl⟩)

/-- **The names embed the open strip modulo the period.** -/
theorem embedded (A B : ℝ × ℝ) (hA0 : 0 < heightR τ A) (hA1 : heightR τ A < S) (hB0 : 0 < heightR τ B)
    (hB1 : heightR τ B < S) (he : extend lab A = extend lab B) :
    ∃ k : ℤ, A - B = (((k * τ.1 : ℤ) : ℝ), ((k * τ.2 : ℤ) : ℝ)) :=
  embedded_of_folded (.inl rfl) (fun _ _ hv h => P.srel_act hM hv h) P.s.mid
    (fun _ _ _ _ hv hu h1 h2 e1 e2 => P.fold hv hu h1 h2 e1 e2) A B hA0 hA1 hB0 hB1 he

omit hM in
/-- A vertex of `Z` on the end line with degree other than 6 keeps its degree. -/
theorem cone (hd : ∀ v ∈ K, (linkOf M.faces (cap v)).length = (linkOf N.faces v).length) :
    ∃ z, height τ z = 0 ∧ (linkOf M.faces (lab z)).length ≠ 6 := by
  obtain ⟨z, hz, h6⟩ := Z.end0
  obtain ⟨d, hdir, hup⟩ := exists_up Z.tau_ne
  have hT := Z.T_pos
  have hc : Corner τ T z := ⟨d, hdir, .inl (by omega), .inr (.inl (by rw [height_add]; omega))⟩
  have hi : ¬ Z.Inner (Z.φ z) := fun ⟨y, h0, h1, h2⟩ => Z.end_ne_inner (.inl hz) h0 h1 h2.symm
  have hK := P.s.ends.low hc hz.le hi
  exact ⟨z, hz, by rw [P.s.low z hc hz.le hK, hd _ hK]; exact h6⟩

/-- **The tube in the spliced net.** -/
def tube (hd : ∀ v ∈ K, (linkOf M.faces (cap v)).length = (linkOf N.faces v).length)
    (hd' : ∀ v ∈ K', (linkOf M.faces (cap' v)).length = (linkOf N'.faces v).length)
    (h6 : ∀ z, 0 < height τ z → height τ z < S → (linkOf M.faces (lab z)).length = 6) : NetTube M τ S 1 where
  φ := lab
  tau_ne := Z.tau_ne
  T_pos := by have := P.s.lt; omega
  eps := .inl rfl
  periodic := P.s.per
  faces Δ hΔ := by
    obtain ⟨v, hv, hT⟩ := exists_edge (Δ := Δ) (p := (Tube.corners Δ).1) (by simp)
    obtain ⟨f, hf, h⟩ := P.srel_act hM hv (hT.active.mp hΔ)
    exact ⟨f, hf, by rw [hT.match_eq]; exact h⟩
  embedded A B := P.embedded hM A B
  flat := h6
  end0 := P.cone hd
  end1 := by
    obtain ⟨z, h1, h2⟩ := P.symm.cone hd'
    exact ⟨w - z, by rw [height_turn, P.hw, h1, sub_zero], h2⟩

/-! ## The end pieces -/

omit hM in
/-- At a height at most 0 a name is that of a vertex of the end piece or of a point of the open strip. -/
theorem low_cases {z : ℤ × ℤ} (hc : Corner τ S z) (h0 : height τ z ≤ 0) :
    (Z.φ z ∈ K ∧ lab z = cap (Z.φ z)) ∨ ∃ q, 0 < height τ q ∧ height τ q < S ∧ lab q = lab z := by
  obtain ⟨v, hv, ha⟩ := hc
  have hT := Z.T_pos
  have hlt := P.s.lt
  rcases P.s.cases_low ⟨v, hv, .inl (by omega), ha.2⟩ h0 with h | ⟨-, q, h1, h2, -, h3⟩
  · exact .inl h
  · exact .inr ⟨q, h1, by omega, h3.symm⟩

theorem ends (W : NetTube M τ S 1) (hW : ∀ z, W.φ z = lab z) : W.Ends (K.image cap) (K'.image cap') where
  disjoint := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨v', hv', e⟩ := Finset.mem_image.mp h2
    exact P.apart v hv v' hv' e.symm
  cover x := by
    constructor
    · rintro (h | h) ⟨z, h0, h1, h2⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
        exact P.s.off v hv z h0 h1 (by rw [← h2, hW])
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
        exact P.s'.off v hv (w - z) (by rw [height_turn, P.hw]; omega) (by rw [height_turn, P.hw]; omega)
          (by simp only [sub_sub_cancel]; rw [← h2, hW])
    · intro h
      rcases P.surj x with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨z, h0, h1, rfl⟩
      · exact .inl (Finset.mem_image_of_mem _ hv)
      · exact .inr (Finset.mem_image_of_mem _ hv)
      · exact absurd ⟨z, h0, h1, hW z⟩ h
  near0 Δ hΔ z hz h0 hi := by
    obtain ⟨v, hv, hT⟩ := exists_edge hz
    rw [hW] at hi ⊢
    rcases P.low_cases ⟨v, hv, hT.active.mp hΔ⟩ h0 with ⟨h1, h2⟩ | ⟨q, h1, h2, h3⟩
    · rw [h2]; exact Finset.mem_image_of_mem _ h1
    · exact absurd ⟨q, h1, h2, (hW q).trans h3⟩ hi
  near1 Δ hΔ z hz h1 hi := by
    obtain ⟨v, hv, hT⟩ := exists_edge hz
    rw [hW] at hi ⊢
    rcases P.symm.low_cases (z := w - z) ⟨-v, neg_mem hv, act_turn P.hw (hT.active.mp hΔ)⟩
      (by rw [height_turn, P.hw]; omega) with ⟨k1, k2⟩ | ⟨q, k1, k2, k3⟩
    · simp only [sub_sub_cancel] at k2
      rw [k2]; exact Finset.mem_image_of_mem _ k1
    · simp only [sub_sub_cancel] at k3
      exact absurd ⟨w - q, by rw [height_turn, P.hw]; omega, by rw [height_turn, P.hw]; omega, (hW _).trans k3⟩ hi
  beyond f hf hc := by
    obtain ⟨x, y, t⟩ := f
    have h : M.srel 1 x y t := ⟨_, hf, by simp [faceMatch]⟩
    have hf' : Tri.verts (x, y, t) = {x, y, t} := rfl
    rw [hf']
    rcases (hM _ _ _).mp h with ⟨p, v, hv, ha, rfl, rfl, rfl⟩ | ⟨u₁, u₂, u₃, h1, h2, h3, -, rfl, rfl, rfl⟩ |
      ⟨u₁, u₂, u₃, h1, h2, h3, -, rfl, rfl, rfl⟩
    · obtain ⟨Δ, hΔ⟩ := exists_isTri p hv
      refine absurd ⟨Δ, hΔ.active.mpr ha, ?_⟩ hc
      rw [hΔ.match_eq, hW, hW, hW]; simp [faceMatch]
    · left
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2, Finset.mem_image_of_mem _ h3⟩
    · right
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2, Finset.mem_image_of_mem _ h3⟩

end Pair

/-! ## The map of an end -/

/-- `e` carries the end of the tube `Z` at height 0, with its piece `K`, to that of `W`, with its piece `L`: the piece
goes bijectively to the piece, with its degrees and the faces inside it; a corner, at a height at most 0, of a triangle
that meets the open strip goes to the corresponding vertex, and is folded onto the same points of the open strip
(`corner`); and the points it is folded onto are lower than the circumference (`low`). -/
structure EndMap {a b : ℕ} (Z : NetTube N ((a : ℤ), (b : ℤ)) T ε) (K : Finset (Fin n)) {σ : ℤ}
    (W : NetTube M ((a : ℤ), (b : ℤ)) S σ) (L : Finset (Fin m)) (e : Fin n → Fin m) : Prop where
  inj : Set.InjOn e K
  image : K.image e = L
  deg : ∀ v ∈ K, (linkOf M.faces (e v)).length = (linkOf N.faces v).length
  corner : ∀ Δ, Active ((a : ℤ), (b : ℤ)) T Δ → ∀ z ∈ [(corners Δ).1, (corners Δ).2.1, (corners Δ).2.2],
    height ((a : ℤ), (b : ℤ)) z ≤ 0 → (Z.φ z ∈ K → W.φ z = e (Z.φ z)) ∧ (W.φ z ∈ L → Z.φ z ∈ K) ∧
      ∀ z', 0 < height ((a : ℤ), (b : ℤ)) z' → height ((a : ℤ), (b : ℤ)) z' < T → height ((a : ℤ), (b : ℤ)) z' < S →
        (Z.φ z = Z.φ z' ↔ W.φ z = W.φ z')
  low : ∀ Δ, Active ((a : ℤ), (b : ℤ)) T Δ → ∀ z ∈ [(corners Δ).1, (corners Δ).2.1, (corners Δ).2.2],
    height ((a : ℤ), (b : ℤ)) z ≤ 0 → Z.Inner (Z.φ z) →
      ∃ z', 0 < height ((a : ℤ), (b : ℤ)) z' ∧ height ((a : ℤ), (b : ℤ)) z' < a + b ∧ Z.φ z = Z.φ z'
  faces : ∀ u v w, u ∈ K → v ∈ K → w ∈ K → ((∃ f ∈ N.faces, faceMatch (u, v, w) f = ε ∧ ¬ Z.Covers f) ↔
    ∃ f ∈ M.faces, faceMatch (e u, e v, e w) f = σ ∧ ¬ W.Covers f)

/-- The faces inside an end piece are not covered. -/
theorem NetTube.Ends.srel_iff {Z : NetTube N τ T ε} (h : Z.Ends K K₁) {u v t : Fin n} (hu : u ∈ K) (hv : v ∈ K) (ht : t ∈ K) :
    (∃ f ∈ N.faces, faceMatch (u, v, t) f = ε ∧ ¬ Z.Covers f) ↔ N.srel ε u v t := by
  have hε0 : ε ≠ 0 := by rcases Z.eps with h | h <;> rw [h] <;> decide
  constructor
  · rintro ⟨f, hf, h1, -⟩
    exact ⟨f, hf, h1⟩
  · rintro ⟨f, hf, h1⟩
    refine ⟨f, hf, h1, fun hc => (h.not_covers hc).1 ?_⟩
    rw [verts_of_match (by rw [h1]; exact hε0)]
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hu, hv, ht⟩

theorem Pair.endMap {a b : ℕ} {Z : NetTube N ((a : ℤ), (b : ℤ)) T ε} {Z' : NetTube N' ((a : ℤ), (b : ℤ)) T' ε'}
    (P : Pair Z Z' K K₁ K' K₁' S w lab cap cap') (hM : ∀ x y t, M.srel 1 x y t ↔ P.Rel x y t)
    (hd : ∀ v ∈ K, (linkOf M.faces (cap v)).length = (linkOf N.faces v).length)
    (W : NetTube M ((a : ℤ), (b : ℤ)) S 1) (hW : ∀ z, W.φ z = lab z) {L₁ : Finset (Fin m)}
    (hE : W.Ends (K.image cap) L₁) : EndMap Z K W (K.image cap) cap where
  inj := P.s.inj
  image := rfl
  deg := hd
  corner Δ hΔ z hz h0 := by
    obtain ⟨v, hv, hT⟩ := exists_edge hz
    have hc : Corner _ T z := ⟨v, hv, hT.active.mp hΔ⟩
    have hlt := P.s.lt
    simp only [hW]
    refine ⟨P.s.low z hc h0, fun h => ?_, fun z' h1 h2 h3 => ⟨P.s.fold z z' hc h0 h1 h2 h3, fun h => ?_⟩⟩
    · rcases P.s.cases_low hc h0 with h1 | ⟨-, q, h1, h2, -, h3⟩
      · exact h1.1
      · obtain ⟨u, hu, e⟩ := Finset.mem_image.mp h
        exact absurd (e.trans h3) (P.s.off u hu q h1 (by omega))
    · rcases P.s.cases_low hc h0 with ⟨k1, k2⟩ | ⟨-, q, k1, k2, k3, k4⟩
      · exact absurd (k2.symm.trans h) (P.s.off _ k1 z' h1 h3)
      · obtain ⟨k, hk⟩ := P.s.mid q z' k1 (by omega) h1 h3 (k4.symm.trans h)
        have := Z.per_smul hk 0
        rw [add_zero, add_zero] at this
        rw [k3, this]
  low Δ hΔ z hz h0 hi := by
    obtain ⟨v, hv, hT⟩ := exists_edge hz
    rcases P.s.cases_low ⟨v, hv, hT.active.mp hΔ⟩ h0 with ⟨h1, -⟩ | ⟨-, q, h1, h2, h3, -⟩
    · exact absurd hi ((P.s.ends.cover _).mp (.inl h1))
    · refine ⟨q, h1, ?_, h3⟩
      have : hexNorm ((a : ℤ), (b : ℤ)) = a + b := by simp only [hexNorm]; omega
      omega
  faces u v t hu hv ht := by
    rw [P.s.ends.srel_iff hu hv ht, hE.srel_iff (Finset.mem_image_of_mem _ hu) (Finset.mem_image_of_mem _ hv)
      (Finset.mem_image_of_mem _ ht), hM]
    constructor
    · exact fun h => .inr (.inl ⟨u, v, t, hu, hv, ht, h, rfl, rfl, rfl⟩)
    · intro h
      obtain ⟨x, y, h1, h2, h3⟩ := (P.rel_cap hu).mp h
      rwa [P.s.name_inj (.inl ⟨hv, rfl⟩) h2, P.s.name_inj (.inl ⟨ht, rfl⟩) h3]

end Chambers
