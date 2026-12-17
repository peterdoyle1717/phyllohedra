import Chambers.Tube.OneType

/-!
# No short balanced walk beside a long tube (spec notes/g1-specs/2026-12-16-converse-nobound-r0.md, r1)

A tube of circumference `c` and length more than `c² / 2` in a 6-net: the shortest balanced closed walk has length `c`, with no
bound on `c` or on the number of vertices (`NetTube.balLen_eq_of_long`). Suppose one has `g < c` steps. It has not both a low and a high
edge (`no_both`), and, beside a region of deficit 6, not neither (`cross`): without them it lifts to the open tube, closes up there, and
leaves both end pieces on one side. Take the walk without high edges and, round the upper end piece, the region with the fewest
faces (`Heavy`). Every turn is then 3, and the whole walk can be moved into the region, still without high edges (`no_short`). -/

namespace Chambers

open Classical Tube Net Grow Chambers.Disc

variable {n : ℕ} {N : Net n} {T c b g : ℕ} {Z : NetTube N (Strip.per c b) T 1} {K₀ K₁ : Finset (Fin n)}
  {ρ : ℤ → Fin n} {A : Finset (Tri n)}

/-! ## Walks that stay on the open tube -/

/-- The edges from column 0 to column 1 at the inner points of column 0: such an edge is `z → z + d` for exactly one of them if
`z` is in column 0 modulo `c` and `d` goes one column up, and for none otherwise. -/
theorem NetTube.gate_count (Z : NetTube N (Strip.per c b) T 1) (hc : 0 < c) {J : ℕ} (hJ : ∀ j : ℤ, c * (j + 1) < T ↔ j < J)
    {z d : ℤ × ℤ} (hd : d ∈ dirs) (h0 : 0 < height (Strip.per c b) z) (h1 : height (Strip.per c b) z < T) :
    (∑ j ∈ Finset.range J, ((if Z.φ z = Z.col 0 (-1 - j) ∧ Z.φ (z + d) = Z.col 1 (-1 - j + 1) then (1 : ℤ) else 0) +
      if Z.φ z = Z.col 0 (-1 - j) ∧ Z.φ (z + d) = Z.col 1 (-1 - j) then 1 else 0)) =
      if (c : ℤ) ∣ z.1 + z.2 ∧ d.1 + d.2 = 1 then 1 else 0 := by
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  have inner : ∀ j : ℕ, j < J → 0 < ht c b 0 (-1 - j) ∧ ht c b 0 (-1 - j) < T := fun j hj => by
    have := (hJ j).mpr (by exact_mod_cast hj)
    unfold ht; constructor <;> nlinarith
  have hz : ht c b (z.1 + z.2) z.2 = height (Strip.per c b) z := by rw [NetTube.ht_eq, add_sub_cancel_right]
  have ez : Z.col (z.1 + z.2) z.2 = Z.φ z := by rw [NetTube.col, add_sub_cancel_right]
  -- an edge of the list that is the given one
  have match' : ∀ j : ℕ, j < J → ∀ e : ℤ, e = 0 ∨ e = 1 → Z.φ z = Z.col 0 (-1 - j) → Z.φ (z + d) = Z.col 1 (-1 - j + e) →
      ∃ k : ℤ, z.1 + z.2 = k * c ∧ z.2 = -1 - j + k * b ∧ d = (1 - e, e) := by
    intro j hj e he k1 k2
    obtain ⟨i0, i1⟩ := inner j hj
    obtain ⟨k, e1, e2⟩ := Z.col_inj (by rw [hz]; exact h0) (by rw [hz]; exact h1) i0 i1 (ez.trans k1)
    rw [zero_add] at e1
    refine ⟨k, e1, e2, Z.star_inj (z := z) hd (by rcases he with rfl | rfl <;> simp) h0 h1 (k2.trans ?_)⟩
    rw [← Z.col_per 1 (-1 - j + e) k, NetTube.col]
    congr 1
    ext <;> simp <;> linarith
  split_ifs with h
  · obtain ⟨⟨k, hk⟩, hd1⟩ := h
    have hk' : z.1 + z.2 = k * c := by rw [hk, mul_comm]
    have hy : height (Strip.per c b) z = c * (k * b - z.2) := by rw [← hz, ht, hk']; ring
    obtain ⟨j, hj⟩ : ∃ j : ℕ, z.2 = -1 - j + k * b := by
      have : 0 < k * b - z.2 := by rw [hy] at h0; by_contra hn; nlinarith
      exact ⟨(k * b - z.2 - 1).toNat, by omega⟩
    have hjJ : j < J := by
      have := (hJ j).mp (by rw [hy, hj] at h1; linarith)
      exact_mod_cast this
    obtain ⟨e, he, hde⟩ : ∃ e : ℤ, (e = 0 ∨ e = 1) ∧ d = (1 - e, e) := by
      simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hd1
      · exact ⟨0, .inl rfl, by simp⟩
      · exact ⟨1, .inr rfl, by simp⟩
    have a0 : Z.φ z = Z.col 0 (-1 - j) := by
      rw [← Z.col_per 0 (-1 - j) k, ← ez]; congr 1
      · rw [hk', zero_add]
    have a1 : Z.φ (z + d) = Z.col 1 (-1 - j + e) := by
      rw [← Z.col_per 1 (-1 - j + e) k, NetTube.col, hde]
      congr 1
      ext <;> simp <;> linarith
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hjJ)]
    · rcases he with rfl | rfl
      · rw [if_neg, if_pos ⟨a0, by rw [a1, add_zero]⟩]; · rfl
        rintro ⟨-, k2⟩
        obtain ⟨-, -, -, k3⟩ := match' j hjJ 1 (.inr rfl) a0 k2
        rw [hde] at k3; simp at k3
      · rw [if_pos ⟨a0, a1⟩, if_neg]; · rfl
        rintro ⟨-, k2⟩
        obtain ⟨-, -, -, k3⟩ := match' j hjJ 0 (.inl rfl) a0 (by rw [add_zero]; exact k2)
        rw [hde] at k3; simp at k3
    · intro i hi hij
      have hne : ∀ e : ℤ, e = 0 ∨ e = 1 → ¬ (Z.φ z = Z.col 0 (-1 - i) ∧ Z.φ (z + d) = Z.col 1 (-1 - i + e)) := by
        rintro e he ⟨k1, k2⟩
        obtain ⟨k', e1, e2, -⟩ := match' i (Finset.mem_range.mp hi) e he k1 k2
        have : k' = k := mul_right_cancel₀ hc'.ne' (e1.symm.trans hk')
        subst this
        exact hij (by omega)
      rw [if_neg (hne 1 (.inr rfl)), if_neg fun h => hne 0 (.inl rfl) (by rwa [add_zero])]; rfl
  · refine Finset.sum_eq_zero fun j hj => ?_
    have hne : ∀ e : ℤ, e = 0 ∨ e = 1 → ¬ (Z.φ z = Z.col 0 (-1 - j) ∧ Z.φ (z + d) = Z.col 1 (-1 - j + e)) := by
      rintro e he ⟨k1, k2⟩
      obtain ⟨k, e1, -, e3⟩ := match' j (Finset.mem_range.mp hj) e he k1 k2
      exact h ⟨⟨k, by rw [e1, mul_comm]⟩, by rw [e3]; simp⟩
    rw [if_neg (hne 1 (.inr rfl)), if_neg fun h => hne 0 (.inl rfl) (by rwa [add_zero])]; rfl

/-- **A closed walk of fewer than `c` steps on the open tube** has the faces across the lower and the upper end line, between the
columns 0 and 1, on one side. -/
theorem cross (hb : b < c) (hc : 3 ≤ c) (hT : c < T) (hg : g < c) (hA : Bounds N g ρ A)
    (lift : ∀ s, ∃ z, ∃ d ∈ dirs, 0 < height (Strip.per c b) z ∧ height (Strip.per c b) z < T ∧
      0 < height (Strip.per c b) (z + d) ∧ height (Strip.per c b) (z + d) < T ∧ Z.φ z = ρ s ∧ Z.φ (z + d) = ρ (s + 1)) :
    rungFace N Z.col (true, 0, -1) ∈ A ↔ rungFace N Z.col (true, 0, win c b (T + c - 1) 0) ∈ A := by
  have hc0 : 0 < c := by omega
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc0
  have hD : Dev N c b Z.col 0 (T + c - 1) := Z.dev hb.le
  obtain ⟨w1, w2⟩ := ht_win (b := b) hc0 ((T : ℤ) + c - 1) 0
  set Y := win c b ((T : ℤ) + c - 1) 0 with hY
  have hTc : (c : ℤ) < T := by exact_mod_cast hT
  unfold ht at w1 w2
  obtain ⟨J, hJY⟩ : ∃ J : ℕ, Y = -1 - J := ⟨(-1 - Y).toNat, by
    have : Y < 0 := by by_contra h; push Not at h; nlinarith
    omega⟩
  have hJ : ∀ j : ℤ, c * (j + 1) < T ↔ j < J := fun j => by
    rw [hJY] at w1 w2
    constructor
    · intro h; by_contra h'; push Not at h'; nlinarith
    · intro h; nlinarith
  choose z d hd z0 z1 w0 w1' ez ew using lift
  -- the jumps from face to face
  set χ : Tri n → ℤ := fun f => if f ∈ A then 1 else 0 with hχ
  have jumps : ∀ m : ℕ, m ≤ J → χ (rungFace N Z.col (true, 0, -1)) - χ (rungFace N Z.col (true, 0, -1 - m)) =
      ∑ i ∈ Finset.range g, ∑ j ∈ Finset.range m,
        (((if ρ i = Z.col 0 (-1 - j) ∧ ρ (i + 1) = Z.col 1 (-1 - j + 1) then (1 : ℤ) else 0) +
          if ρ i = Z.col 0 (-1 - j) ∧ ρ (i + 1) = Z.col 1 (-1 - j) then 1 else 0) -
        ((if ρ (i + 1) = Z.col 0 (-1 - j) ∧ ρ i = Z.col 1 (-1 - j + 1) then (1 : ℤ) else 0) +
          if ρ (i + 1) = Z.col 0 (-1 - j) ∧ ρ i = Z.col 1 (-1 - j) then 1 else 0)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hmJ := (hJ m).mpr (by exact_mod_cast hm)
      have q0 : (0 : ℤ) < ht c b 0 (-1 - m) := by unfold ht; nlinarith
      have q1 : ht c b 0 (-1 - m) < T := by unfold ht; nlinarith
      have hb' : (b : ℤ) < c := by exact_mod_cast hb
      have hb0 : (0 : ℤ) ≤ b := by positivity
      obtain ⟨r1, -⟩ := hD.rung 0 (-1 - m) q0 (by omega)
      have u1 := ht_right (c := c) (b := b) 0 (-1 - m)
      have u2 := ht_pred (c := c) (b := b) 0 (-1 - m)
      obtain ⟨r3, -⟩ := hD.rung 0 (-1 - m - 1) (by rw [u2]; omega) (by rw [u2]; omega)
      rw [sub_add_cancel, zero_add] at r3
      rw [zero_add] at r1 u1
      obtain ⟨-, r2⟩ := hD.rung 1 (-1 - m) (by omega) (by
        rcases eq_or_ne m 0 with rfl | hm0
        · have : (b : ℤ) + c ≤ T + c - 1 := by omega
          rw [u1]; unfold ht; push_cast; linarith
        · rw [u1]
          have := (hJ m).mpr (by exact_mod_cast hm)
          omega)
      rw [sub_self] at r2
      have j1 := hA.jump r1.1
      have j2 := hA.jump r2.1
      have e1 : N.faceOf (Z.col 1 (-1 - m + 1)) (Z.col 0 (-1 - m)) = N.faceOf (Z.col 0 (-1 - m)) (Z.col 1 (-1 - m)) := by
        rw [← r2.faceOf_rot, ← r2.rot.faceOf_rot]
      have e2 : N.faceOf (Z.col 1 (-1 - m)) (Z.col 0 (-1 - m)) = N.faceOf (Z.col 0 (-1 - m - 1)) (Z.col 1 (-1 - m)) := by
        rw [← r3.faceOf_rot]
      rw [e1] at j1
      rw [e2] at j2
      have f1 : rungFace N Z.col (true, 0, -1 - m) = N.faceOf (Z.col 0 (-1 - m)) (Z.col 1 (-1 - m + 1)) := by simp [rungFace]
      have f2 : rungFace N Z.col (true, 0, -1 - ((m + 1 : ℕ) : ℤ)) = N.faceOf (Z.col 0 (-1 - m - 1)) (Z.col 1 (-1 - m)) := by
        rw [show (-1 - ((m + 1 : ℕ) : ℤ)) = -1 - m - 1 by push_cast; ring]
        simp [rungFace]
      have i1 := ih (by omega)
      simp only [hχ] at i1 ⊢
      rw [f1] at i1
      rw [f2]
      simp only [Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_sub_distrib] at i1 j1 j2 ⊢
      simp only [and_comm (a := ρ _ = Z.col 1 _)] at j1 j2
      linarith
  have h1 := jumps J le_rfl
  rw [← hJY] at h1
  -- the count for a step
  set S : ℤ → ℤ := fun s => (z s).1 + (z s).2 with hS
  set δ : ℤ → ℤ := fun s => (d s).1 + (d s).2 with hδ
  have dz : ∀ s, ∃ k : ℤ, S s + δ s = S (s + 1) + k * c ∧ (z s + d s) = z (s + 1) + k • Strip.per c b := fun s => by
    obtain ⟨k, hk⟩ := Z.inner_inj (w0 s) (w1' s) (z0 (s + 1)) (z1 (s + 1)) (by rw [ew, ez])
    refine ⟨k, ?_, hk⟩
    have a1 := congrArg Prod.fst hk
    have a2 := congrArg Prod.snd hk
    simp only [Strip.per, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at a1 a2
    simp only [hS, hδ]; linarith
  choose k hk hk' using dz
  have hδ1 : ∀ s, δ s = 0 ∨ δ s = 1 ∨ δ s = -1 := fun s => by
    have := hd s
    simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at this
    simp only [hδ]
    rcases this with h | h | h | h | h | h <;> rw [h] <;> simp
  set F : ℤ → ℤ := fun s => (S s + δ s - 1) / c - (S s - 1) / c with hF
  have count : ∀ s, (∑ j ∈ Finset.range J, (((if ρ s = Z.col 0 (-1 - j) ∧ ρ (s + 1) = Z.col 1 (-1 - j + 1) then (1 : ℤ) else 0) +
          if ρ s = Z.col 0 (-1 - j) ∧ ρ (s + 1) = Z.col 1 (-1 - j) then 1 else 0) -
        ((if ρ (s + 1) = Z.col 0 (-1 - j) ∧ ρ s = Z.col 1 (-1 - j + 1) then (1 : ℤ) else 0) +
          if ρ (s + 1) = Z.col 0 (-1 - j) ∧ ρ s = Z.col 1 (-1 - j) then 1 else 0))) = F s := by
    intro s
    have a1 := Z.gate_count hc0 hJ (hd s) (z0 s) (z1 s)
    have a2 := Z.gate_count hc0 hJ (z := z s + d s) (neg_mem (hd s)) (w0 s) (w1' s)
    rw [add_neg_cancel_right] at a2
    rw [ez, ew] at a1 a2
    rw [Finset.sum_sub_distrib, a1, a2]
    have e1 : (z s + d s).1 + (z s + d s).2 = S s + δ s := by simp only [hS, hδ, Prod.fst_add, Prod.snd_add]; ring
    have e2 : (-d s).1 + (-d s).2 = -δ s := by simp only [hδ, Prod.fst_neg, Prod.snd_neg]; ring
    rw [e1, e2]
    change (if (c : ℤ) ∣ S s ∧ δ s = 1 then (1 : ℤ) else 0) - _ = _
    have step : ∀ x : ℤ, x / c - (x - 1) / c = if (c : ℤ) ∣ x then 1 else 0 := by
      intro x
      have m0 := Int.emod_nonneg x hc'.ne'
      have m1 := Int.emod_lt_of_pos x hc'
      have m2 := Int.emod_add_mul_ediv x c
      split_ifs with h
      · have h0 := Int.emod_eq_zero_of_dvd h
        have : (x - 1) / c = x / c - 1 := by
          rw [Int.ediv_eq_iff_of_pos hc']; constructor <;> nlinarith
        omega
      · have h0 : x % c ≠ 0 := fun h0 => h (Int.dvd_of_emod_eq_zero h0)
        have : (x - 1) / c = x / c := by
          rw [Int.ediv_eq_iff_of_pos hc']; constructor <;> nlinarith [show 1 ≤ x % c by omega]
        omega
    simp only [hF]
    rcases hδ1 s with h | h | h
    · simp [h]
    · have := step (S s)
      rw [h, add_sub_cancel_right, this]; simp
    · have := step (S s - 1)
      rw [h, show S s + -1 - 1 = S s - 1 - 1 by ring, show S s + -1 = S s - 1 by ring]
      simp only [show ¬ ((-1 : ℤ) = 1) by norm_num, and_false, if_false, neg_neg, and_true]
      linarith
  replace h1 := h1.trans (Finset.sum_congr rfl fun (i : ℕ) _ => (by convert count i : _ = F i))
  -- the walk closes up
  have tele : ∀ m : ℕ, c * (∑ i ∈ Finset.range m, F i - (S m - 1) / c + (S 0 - 1) / c) = (∑ i ∈ Finset.range m, δ i) - S m + S 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have e := hk m
      have e1 : F m = (S (m + 1) - 1) / c + k m - (S m - 1) / c := by
        simp only [hF]
        rw [e, show S (↑m + 1) + k m * c - 1 = S (m + 1) - 1 + k m * c by ring, Int.add_mul_ediv_right _ _ hc'.ne']
      push_cast
      rw [e1]
      linear_combination ih - e
  obtain ⟨m, hm⟩ := Z.inner_inj (z0 g) (z1 g) (z0 0) (z1 0) (by rw [ez, ez]; have := hA.per 0; rwa [zero_add] at this)
  have hSg : S g = S 0 + m * c := by
    have a1 := congrArg Prod.fst hm
    have a2 := congrArg Prod.snd hm
    simp only [Strip.per, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at a1 a2
    simp only [hS]; linarith
  have hsum : |∑ i ∈ Finset.range g, δ i| ≤ g := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℤ)) fun i _ => ?_).trans (by simp)
    rcases hδ1 i with h | h | h <;> simp [h]
  have t := tele g
  rw [hSg, show S 0 + m * c - 1 = S 0 - 1 + m * c by ring, Int.add_mul_ediv_right _ _ hc'.ne'] at t
  have t' : c * ∑ i ∈ Finset.range g, F i = ∑ i ∈ Finset.range g, δ i := by linear_combination t
  have h0 : ∑ i ∈ Finset.range g, F i = 0 := by
    have hg' : (g : ℤ) < c := by exact_mod_cast hg
    rw [← t', abs_mul, abs_of_pos hc'] at hsum
    by_contra hne
    have := Int.one_le_abs hne
    nlinarith
  rw [h0, sub_eq_zero] at h1
  simp only [hχ] at h1
  by_cases x1 : rungFace N Z.col (true, 0, -1) ∈ A <;> by_cases x2 : rungFace N Z.col (true, 0, Y) ∈ A <;> simp [x1, x2] at h1 ⊢

/-! ## Regions round the upper end piece -/

theorem region_cross {d : ℕ} {r : Fin d → Fin n} {f : Tri n} {x y : Fin n} (hxy : (x, y) ∈ dirEdges N.faces)
    (hs : ¬ Net.SuppEdge r x y) (h : N.faceOf x y ∈ R188.regionFaces N r f) : N.faceOf y x ∈ R188.regionFaces N r f := by
  have hyx := N.dirEdges_symm _ hxy
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (N.faceOf_spec hyx).1, (Finset.mem_filter.mp h).2.tail
    ⟨(N.faceOf_spec hxy).1, (N.faceOf_spec hyx).1, (x, y), (N.faceOf_spec hxy).2, (N.faceOf_spec hyx).2, hs⟩⟩

/-- A winding is constant on a region. -/
theorem region_winding {d : ℕ} {r : Fin d → Fin n} {Q : Tri n → ℤ} (hQ : N.IsWinding r Q) {f g : Tri n}
    (hg : g ∈ R188.regionFaces N r f) : Q g = Q f := by
  induction (Finset.mem_filter.mp hg).2 with
  | refl => rfl
  | @tail x y hx hxy ih =>
    obtain ⟨hfx, hfy, e, he, he', hs⟩ := hxy
    rw [← ih (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hfx, hx⟩)]
    have hd := N.mem_dirEdges_of_mem_face hfx he
    have k := R180.winding_differences hQ (a := e.1) (b := e.2) hd
    rw [N.faceOf_eq_of_mem hfx he, N.faceOf_eq_of_mem hfy he'] at k
    have : Net.walkChain r (e.1, e.2) = 0 := by
      rw [Net.walkChain]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : r i = r (next i)
      · rw [hi]; exact SixNetLower.edgeVec_self _ _
      · have a1 : ¬ (r i = e.1 ∧ r (next i) = e.2) := fun h => hs ⟨i, hi, .inl h⟩
        have a2 : ¬ (r i = e.2 ∧ r (next i) = e.1) := fun h => hs ⟨i, hi, .inr h⟩
        simp only [edgeVec, Prod.mk.injEq]
        rw [if_neg fun h => a1 ⟨h.1.symm, h.2.symm⟩, if_neg fun h => a2 ⟨h.2.symm, h.1.symm⟩, sub_zero]
    omega

section

variable (hb : b < c) (hc : 3 ≤ c) (hT : c < T) (hE : Z.Ends K₀ K₁)
include hb hc hT hE

/-- The region of the upper end line, cut out by edges that are not high, has the upper end piece in its interior. -/
theorem top_interior {d : ℕ} {r : Fin d → Fin n} (hr : ∀ x y, Net.SuppEdge r x y → Z.hgt K₁ x + Z.hgt K₁ y < 2 * (T : ℤ) - c) :
    K₁ ⊆ interior N (R188.regionFaces N r (rungFace N Z.col (true, 0, win c b (T + c - 1) 0))) (Net.SuppEdge r) := by
  intro v hv
  have hself : rungFace N Z.col (true, 0, win c b (T + c - 1) 0) ∈ N.faces := by
    obtain ⟨w1, w2⟩ := ht_win (b := b) (by omega : 0 < c) ((T : ℤ) + c - 1) 0
    exact ((Z.dev hb.le).rung 0 _ (by omega) w2).1.face
  have hP : ∀ {x y : Fin n}, (x, y) ∈ dirEdges N.faces → 2 * (T : ℤ) - c ≤ Z.hgt K₁ x + Z.hgt K₁ y →
      (N.faceOf x y ∈ R188.regionFaces N r (rungFace N Z.col (true, 0, win c b (T + c - 1) 0)) ↔
        N.faceOf y x ∈ R188.regionFaces N r (rungFace N Z.col (true, 0, win c b (T + c - 1) 0))) := fun {x y} hxy hh =>
    ⟨region_cross hxy fun h => absurd (hr _ _ h) (by linarith),
      region_cross (N.dirEdges_symm _ hxy) fun h => absurd (hr _ _ h) (by linarith)⟩
  refine mem_interior.mpr ⟨fun f hf hvf => (top_side_of hb hc hT hE
    (P := (· ∈ R188.regionFaces N r (rungFace N Z.col (true, 0, win c b (T + c - 1) 0)))) hP hv hf hvf).mpr
      (R188.mem_regionFaces_self N r hself), fun w hw h => ?_⟩
  have k1 := abs_le.mp (NetTube.hgt_step hb hc hT hE hw)
  have k2 := NetTube.hgt_top hE hv
  have := hr _ _ h
  omega

/-- A closed walk without high edges is off the upper end piece. -/
theorem walk_off_top (hedge : ∀ s, (ρ s, ρ (s + 1)) ∈ dirEdges N.faces)
    (hlow : ∀ s, Z.hgt K₁ (ρ s) + Z.hgt K₁ (ρ (s + 1)) < 2 * (T : ℤ) - c) (s : ℤ) : ρ s ∉ K₁ := fun hs => by
  have k1 := abs_le.mp (NetTube.hgt_step hb hc hT hE (hedge s))
  have k2 := NetTube.hgt_top hE hs
  have := hlow s
  omega

/-- **The descent.** A walk with the region of the upper end line on its left, interior deficit 6, is pushed over some faces of it;
neither walk has a high edge. The new region is smaller, again with interior deficit 6. -/
theorem descend (h6 : N.SixNet) (hg : 0 < g) {σ : ℤ → Fin n} {M : Tri n → ℤ} (hA : Bounds N g ρ A)
    (hKA : K₁ ⊆ interior N A (Net.SuppEdge (row g ρ))) (hδ : ∑ v ∈ interior N A (Net.SuppEdge (row g ρ)), N.deficit v = 6)
    (hρ : ∀ s, Z.hgt K₁ (ρ s) + Z.hgt K₁ (ρ (s + 1)) < 2 * (T : ℤ) - c) (hP : Pushed N g ρ A σ M)
    (hσ : ∀ s, Z.hgt K₁ (σ s) + Z.hgt K₁ (σ (s + 1)) < 2 * (T : ℤ) - c) (hmv : ∀ s, σ s ≠ σ (s + 1)) (hpass : ∃ f ∈ A, M f ≠ 0) :
    ∃ r : Fin g → Fin n, N.IsRow r ∧ (∃ i, r i ≠ r (next i)) ∧
      (∀ x y, Net.SuppEdge r x y → Z.hgt K₁ x + Z.hgt K₁ y < 2 * (T : ℤ) - c) ∧
      ∑ v ∈ interior N (R188.regionFaces N r (rungFace N Z.col (true, 0, win c b (T + c - 1) 0))) (Net.SuppEdge r), N.deficit v = 6 ∧
      (R188.regionFaces N r (rungFace N Z.col (true, 0, win c b (T + c - 1) 0))).card < A.card := by
  have hedge : ∀ s, (σ s, σ (s + 1)) ∈ dirEdges N.faces := fun s => (hP.near s).resolve_left (hmv s)
  have hrow : N.IsRow (row g σ) := fun i => by rw [row_next hP.per]; exact hP.near i.val
  have hmove : ∀ i, row g σ i ≠ row g σ (next i) := fun i => by rw [row_next hP.per]; exact hmv i.val
  have hsupp : ∀ x y, Net.SuppEdge (row g σ) x y → Z.hgt K₁ x + Z.hgt K₁ y < 2 * (T : ℤ) - c := by
    rintro x y ⟨i, -, h⟩
    rw [row_next hP.per] at h
    have := hσ i.val
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this
    · rw [add_comm]; exact this
  have hin := top_interior hb hc hT hE hsupp
  set α := rungFace N Z.col (true, 0, win c b (T + c - 1) 0) with hα
  set R := R188.regionFaces N (row g σ) α with hR
  have off := walk_off_top hb hc hT hE hA.edge hρ
  have off' := walk_off_top hb hc hT hE hedge hσ
  have hK : ∑ v ∈ K₁, N.deficit v = 6 := by
    obtain ⟨-, L₀, L₁, hL, -, -, -, -, k⟩ := Z.exists_ends hb hc hT
    obtain ⟨rfl, rfl⟩ := hE.unique hL
    exact k
  obtain ⟨v, hv⟩ : K₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun e => by rw [e] at hK; simp at hK
  obtain ⟨f, hf, hvf⟩ := N.exists_face_of_vertex v
  -- the winding of the new walk is 1 on the new region
  have one : ∀ x ∈ R, x ∈ A ∧ M x = 0 := by
    intro x hx
    have hfR : f ∈ R := (mem_interior.mp (hin hv)).1 f hf hvf
    have hfA : f ∈ A := (mem_interior.mp (hKA hv)).1 f hf hvf
    have hfM : M f = 0 := by
      by_contra h0
      rcases hP.verts f hf h0 v hvf with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact off t hv
      · exact off' t hv
    have k := (region_winding hP.wind hx).trans (region_winding hP.wind hfR).symm
    simp only [if_pos hfA, hfM] at k
    have := hP.nonneg x (region_sub hx)
    by_cases hxA : x ∈ A
    · rw [if_pos hxA] at k; exact ⟨hxA, by omega⟩
    · rw [if_neg hxA] at k; omega
  have hsub : interior N R (Net.SuppEdge (row g σ)) ⊆ interior N A (Net.SuppEdge (row g ρ)) := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_interior.mp hx
    refine (hA.mem_interior_iff hg).mpr ⟨fun f hf hxf => (one f (h1 f hf hxf)).1, fun s hs => ?_⟩
    rcases hP.gone s with ⟨u, hu⟩ | ⟨f, hf, h3, h4⟩
    · obtain ⟨i, hi⟩ := exists_slot_eq hP.per hg u
      have e : row g σ i = x := by have := hi 0; rw [add_zero, add_zero] at this; exact this.symm.trans (hu.trans hs)
      refine h2 (row g σ (next i)) ?_ ⟨i, hmove i, .inl ⟨e, rfl⟩⟩
      rw [← e, row_next hP.per]; exact hedge i.val
    · exact h4 (one f (h1 f hf (hs ▸ h3))).2
  have pos := N.deficit_nonneg h6
  refine ⟨row g σ, hrow, ⟨⟨0, hg⟩, hmove _⟩, hsupp, le_antisymm ?_ ?_, Finset.card_lt_card ?_⟩
  · rw [← hδ]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => pos v
  · rw [← hK]; exact Finset.sum_le_sum_of_subset_of_nonneg hin fun v _ _ => pos v
  · obtain ⟨x, hx, hM⟩ := hpass
    exact (Finset.ssubset_iff_of_subset fun x hx => (one x hx).1).mpr ⟨x, hx, fun h => hM (one x h).2⟩

end

/-! ## Heights along a walk -/

theorem drift {f : ℤ → ℤ} (h1 : ∀ s, |f s - f (s + 1)| ≤ (c : ℤ)) {i j : ℤ} (hij : i ≤ j) : |f i - f j| ≤ c * (j - i) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = i + k := ⟨(j - i).toNat, by omega⟩
  clear hij
  induction k with
  | zero => simp
  | succ k ih =>
    have := h1 (i + k)
    push_cast
    rw [← add_assoc]
    rw [abs_le] at *
    constructor <;> nlinarith [ih.1, ih.2, this.1, this.2]

/-- The same slot, up to the period, in the period that starts at `i`. -/
theorem shift_slot {f : ℤ → ℤ} (hg : 0 < g) (hf : ∀ s, f (s + g) = f s) (i j : ℤ) :
    ∃ j', i ≤ j' ∧ j' < i + g ∧ f j' = f j ∧ f (j' + 1) = f (j + 1) := by
  have m1 := Int.emod_nonneg (j - i) (by omega : (g : ℤ) ≠ 0)
  have m2 := Int.emod_lt_of_pos (j - i) (by omega : (0 : ℤ) < g)
  have e := Int.emod_add_mul_ediv (j - i) g
  have e1 : i + (j - i) % g = j + -((j - i) / g) * g := by linarith
  refine ⟨i + (j - i) % g, by omega, by omega, ?_, ?_⟩
  · rw [e1, per_mul hf]
  · rw [e1, show j + -((j - i) / g) * (g : ℤ) + 1 = j + 1 + -((j - i) / g) * g by ring, per_mul hf]

/-- **Not both a low and a high edge.** -/
theorem no_both {f : ℤ → ℤ} (hg : 0 < g) (hgc : g < c) (hT2 : c ^ 2 < 2 * T) (hc : 3 ≤ c) (hf : ∀ s, f (s + g) = f s)
    (h1 : ∀ s, |f s - f (s + 1)| ≤ (c : ℤ)) {i j : ℤ} (hi : f i + f (i + 1) ≤ c) (hj : 2 * (T : ℤ) - c ≤ f j + f (j + 1)) : False := by
  obtain ⟨j', a1, a2, e1, e2⟩ := shift_slot hg hf i j
  rw [← e1, ← e2] at hj
  have q1 : (c : ℤ) * c < 2 * T := by have : (c : ℤ) ^ 2 < 2 * T := by exact_mod_cast hT2
                                      nlinarith
  have q2 : (g : ℤ) + 1 ≤ c := by exact_mod_cast hgc
  have q3 : (3 : ℤ) ≤ c := by exact_mod_cast hc
  rcases a1.eq_or_lt with rfl | h
  · nlinarith
  · have b1 := abs_le.mp (drift h1 (show i + 1 ≤ j' by omega))
    have b2 := abs_le.mp (drift h1 (show j' + 1 ≤ i + g by omega))
    rw [hf] at b2
    nlinarith [b1.1, b2.2]

/-! ## The two moves -/

section

variable (hb : b < c) (hc : 3 ≤ c) (hT2 : c ^ 2 < 2 * T) (hE : Z.Ends K₀ K₁) (hg3 : 3 ≤ g) (hgc : g < c)
include hb hc hT2 hE hg3 hgc

/-- A turn of 2 is pushed in without a high edge. -/
theorem push_low (hA : Bounds N g ρ A) {t : ℤ} (ht : Z.hgt K₁ (ρ t) + Z.hgt K₁ (ρ (t + 1)) ≤ c)
    (hρ : ∀ s, Z.hgt K₁ (ρ s) + Z.hgt K₁ (ρ (s + 1)) < 2 * (T : ℤ) - c) {s : ℤ} {w : Fin n} (w0 : (ρ s, w) ∈ dirEdges N.faces)
    (w1 : (ρ (s + 1), w) ∈ dirEdges N.faces) (w2 : (ρ (s - 1), w) ∈ dirEdges N.faces) (u : ℤ) :
    Z.hgt K₁ (push g ρ s w u) + Z.hgt K₁ (push g ρ s w (u + 1)) < 2 * (T : ℤ) - c := by
  have hT : c < T := by nlinarith
  set f : ℤ → ℤ := fun s => Z.hgt K₁ (ρ s) with hfdef
  have hf : ∀ s, f (s + g) = f s := fun s => by simp only [hfdef, hA.per]
  have h1 : ∀ s, |f s - f (s + 1)| ≤ (c : ℤ) := fun s => NetTube.hgt_step hb hc hT hE (hA.edge s)
  have q1 : (c : ℤ) * c < 2 * T := by have : (c : ℤ) ^ 2 < 2 * T := by exact_mod_cast hT2
                                      nlinarith
  have q2 : (g : ℤ) + 1 ≤ c := by exact_mod_cast hgc
  have q3 : (3 : ℤ) ≤ g := by exact_mod_cast hg3
  have q4 : (c : ℤ) * (g + 1) < 2 * T := by nlinarith
  have q5 : (c : ℤ) * 4 < 2 * T := by nlinarith
  have p0 := abs_le.mp (NetTube.hgt_step hb hc hT hE w0)
  have p1 := abs_le.mp (NetTube.hgt_step hb hc hT hE w1)
  have p2 := abs_le.mp (NetTube.hgt_step hb hc hT hE w2)
  obtain ⟨i, a1, a2, e1, e2⟩ := shift_slot (by omega : 0 < g) hf (s - 1) t
  have hlow : f i + f (i + 1) ≤ c := by rw [e1, e2]; exact ht
  have d0 := abs_le.mp (h1 s)
  have d1 := abs_le.mp (h1 (s - 1))
  rw [sub_add_cancel] at d1
  have hs1 : f (s - 1 + g) = f (s - 1) := hf _
  have far : s < i → f (s + 1) - f i ≤ c * (i - s - 1) ∧ f (s - 1) - f (i + 1) ≤ c * (s - 1 + g - i - 1) := fun h => by
    have b1 := abs_le.mp (drift h1 (show s + 1 ≤ i by omega))
    have b2 := abs_le.mp (drift h1 (show i + 1 ≤ s - 1 + g by omega))
    rw [hs1] at b2
    constructor <;> linarith [b1.2, b2.1]
  -- the two new edges
  have n1 : Z.hgt K₁ w + f (s + 1) < 2 * (T : ℤ) - c := by
    by_contra hh
    push Not at hh
    rcases (show i = s - 1 ∨ i = s ∨ s < i by omega) with rfl | rfl | h
    · rw [sub_add_cancel] at hlow
      simp only [hfdef] at *; linarith [p2.1, d0.1]
    · simp only [hfdef] at *; linarith [p0.1]
    · obtain ⟨b1, b2⟩ := far h
      simp only [hfdef] at *; nlinarith [p2.1]
  have n2 : f (s - 1) + Z.hgt K₁ w < 2 * (T : ℤ) - c := by
    by_contra hh
    push Not at hh
    rcases (show i = s - 1 ∨ i = s ∨ s < i by omega) with rfl | rfl | h
    · rw [sub_add_cancel] at hlow
      simp only [hfdef] at *; linarith [p0.1]
    · simp only [hfdef] at *; linarith [p1.1, d1.2]
    · obtain ⟨b1, b2⟩ := far h
      simp only [hfdef] at *; nlinarith [p1.1]
  by_cases ha : (g : ℤ) ∣ u - s
  · have hb' : ¬ (g : ℤ) ∣ u + 1 - s := fun h => by
      have := Int.dvd_sub h ha
      rw [show u + 1 - s - (u - s) = 1 by ring] at this
      have := Int.le_of_dvd one_pos this; omega
    rw [push_of_not hb', show push g ρ s w u = w from if_pos ha]
    obtain ⟨m, hm⟩ := ha
    have e : ρ (u + 1) = ρ (s + 1) := by rw [← per_mul hA.per (s + 1) m]; congr 1; linarith
    rw [e]; exact n1
  · rw [push_of_not ha]
    by_cases hb' : (g : ℤ) ∣ u + 1 - s
    · rw [show push g ρ s w (u + 1) = w from if_pos hb']
      obtain ⟨m, hm⟩ := hb'
      have e : ρ u = ρ (s - 1) := by rw [← per_mul hA.per (s - 1) m]; congr 1; linarith
      rw [e]; exact n2
    · rw [push_of_not hb']; exact hρ u

/-- The walk of the apexes has no high edge. -/
theorem apex_low (hA : Bounds N g ρ A) {t : ℤ} (ht : Z.hgt K₁ (ρ t) + Z.hgt K₁ (ρ (t + 1)) ≤ c) (u : ℤ) :
    Z.hgt K₁ (apex N ρ u) + Z.hgt K₁ (apex N ρ (u + 1)) < 2 * (T : ℤ) - c := by
  have hT : c < T := by nlinarith
  set f : ℤ → ℤ := fun s => Z.hgt K₁ (ρ s) with hfdef
  have hf : ∀ s, f (s + g) = f s := fun s => by simp only [hfdef, hA.per]
  have h1 : ∀ s, |f s - f (s + 1)| ≤ (c : ℤ) := fun s => NetTube.hgt_step hb hc hT hE (hA.edge s)
  have q1 : (c : ℤ) * c < 2 * T := by have : (c : ℤ) ^ 2 < 2 * T := by exact_mod_cast hT2
                                      nlinarith
  have q2 : (g : ℤ) + 1 ≤ c := by exact_mod_cast hgc
  have q3 : (3 : ℤ) ≤ g := by exact_mod_cast hg3
  have q4 : (c : ℤ) * (g + 1) < 2 * T := by nlinarith
  have q5 : (c : ℤ) * 4 < 2 * T := by nlinarith
  have p0 := abs_le.mp (NetTube.hgt_step hb hc hT hE (N.succAt_mem (hA.edge u)))
  have p1 := abs_le.mp (NetTube.hgt_step hb hc hT hE (dir_next (hA.edge u)))
  have r0 := abs_le.mp (NetTube.hgt_step hb hc hT hE (N.succAt_mem (hA.edge (u + 1))))
  have r1 := abs_le.mp (NetTube.hgt_step hb hc hT hE (dir_next (hA.edge (u + 1))))
  change _ ≤ Z.hgt K₁ _ - Z.hgt K₁ (apex N ρ u) ∧ _ at p0
  change _ ≤ Z.hgt K₁ _ - Z.hgt K₁ (apex N ρ u) ∧ _ at p1
  change _ ≤ Z.hgt K₁ _ - Z.hgt K₁ (apex N ρ (u + 1)) ∧ _ at r0
  change _ ≤ Z.hgt K₁ _ - Z.hgt K₁ (apex N ρ (u + 1)) ∧ _ at r1
  obtain ⟨i, a1, a2, e1, e2⟩ := shift_slot (by omega : 0 < g) hf u t
  have hlow : f i + f (i + 1) ≤ c := by rw [e1, e2]; exact ht
  by_contra hh
  push Not at hh
  rcases (show i = u ∨ i = u + 1 ∨ u + 2 ≤ i by omega) with rfl | rfl | h
  · simp only [hfdef] at *; linarith [p0.1, r0.1]
  · simp only [hfdef] at *; linarith [p1.1, r1.1]
  · have b1 := abs_le.mp (drift h1 h)
    have b2 := abs_le.mp (drift h1 (show i + 1 ≤ u + g by omega))
    rw [hf] at b2
    rw [show u + 2 = u + 1 + 1 by ring] at b1
    simp only [hfdef] at *; nlinarith [p0.1, r1.1, b1.2, b2.1]

end

/-- **A walk with every turn 3** is moved whole, over the faces at its left. -/
theorem apex_pushed {k : ℤ → ℕ} (hA : Bounds N g ρ A) (hs : Sectors N g ρ A k) (hg : 0 < g) (h3 : ∀ s, k s = 3) :
    ∃ M, Pushed N g ρ A (apex N ρ) M ∧ (∀ s, apex N ρ s ≠ apex N ρ (s + 1)) ∧ ∃ f ∈ A, M f ≠ 0 := by
  have tri : ∀ s, (ρ s, apex N ρ s) ∈ dirEdges N.faces ∧ N.succAt (ρ s) (apex N ρ s) = apex N ρ (s - 1) := fun s =>
    ⟨N.succAt_mem (hA.edge s), hs.apex_three hA (h3 s)⟩
  have back : ∀ s, (apex N ρ (s + 1), apex N ρ s) ∈ dirEdges N.faces := fun s => by
    obtain ⟨h1, h2⟩ := tri (s + 1)
    have := dir_next h1
    rwa [h2, add_sub_cancel_right] at this
  set m1 : ℤ → Tri n → ℤ := fun s => faceMatch (ρ s, ρ (s + 1), apex N ρ s) with hm1
  set m2 : ℤ → Tri n → ℤ := fun s => faceMatch (ρ s, apex N ρ s, apex N ρ (s - 1)) with hm2
  have f1 : ∀ s, Flap N (ρ s) (ρ (s + 1)) (apex N ρ s) := fun s => .inr ⟨hA.edge s, rfl⟩
  have f2 : ∀ s, Flap N (ρ s) (apex N ρ s) (apex N ρ (s - 1)) := fun s => .inr (tri s)
  have pos : ∀ s, ∀ f ∈ N.faces, 0 ≤ m1 s f + m2 s f := fun s f hf => add_nonneg ((f1 s).nonneg hf) ((f2 s).nonneg hf)
  set M : Tri n → ℤ := fun f => ∑ i ∈ Finset.range g, (m1 i f + m2 i f) with hM
  have hself : ∀ i ∈ Finset.range g, M (N.faceOf (ρ i) (ρ (i + 1))) ≠ 0 := fun i hi => by
    have hf := (N.faceOf_spec (hA.edge i)).1
    set f₀ := N.faceOf (ρ i) (ρ (i + 1)) with hf₀
    have a1 := Finset.single_le_sum (f := fun j : ℕ => m1 j f₀ + m2 j f₀) (fun j _ => pos j _ hf) hi
    have a2 : m1 i f₀ = 1 := faceMatch_faceOf (hA.edge i)
    have a3 : 0 ≤ m2 i f₀ := (f2 i).nonneg hf
    simp only [hM] at a1 ⊢
    omega
  refine ⟨M, ⟨hA.apex_per, fun t => .inr (N.dirEdges_symm _ (back t)), fun f hf => Finset.sum_nonneg fun i _ => pos i f hf,
    fun e => ?_, fun f hf h0 v hvf => ?_, fun t => ?_⟩, fun s => (ne_of_dir (back s)).symm, ?_⟩
  · have e3 := hA.wind e
    have e1 : ∀ s, ∑ f ∈ N.faces.toFinset, (m1 s f + m2 s f) * f.bdry e =
        edgeVec (ρ s) (ρ (s + 1)) e - edgeVec (apex N ρ (s - 1)) (apex N ρ s) e +
          (edgeVec (ρ (s + 1)) (apex N ρ s) e - edgeVec (ρ s) (apex N ρ (s - 1)) e) := fun s => by
      have a1 := SixNetLower.bdry_eq_sum N (x := (ρ s, ρ (s + 1), apex N ρ s)) ((f1 s).spans (hA.edge s)) e
      have a2 := SixNetLower.bdry_eq_sum N (x := (ρ s, apex N ρ s, apex N ρ (s - 1))) ((f2 s).spans (tri s).1) e
      rw [SixNetLower.bdry_mk] at a1 a2
      have : ∑ f ∈ N.faces.toFinset, (m1 s f + m2 s f) * f.bdry e =
          (∑ f ∈ N.faces.toFinset, m1 s f * f.bdry e) + ∑ f ∈ N.faces.toFinset, m2 s f * f.bdry e := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun f _ => by ring
      rw [this, ← a1, ← a2, SixNetLower.edgeVec_swap (apex N ρ s) (ρ s), SixNetLower.edgeVec_swap (apex N ρ s) (apex N ρ (s - 1)),
        SixNetLower.edgeVec_swap (apex N ρ (s - 1)) (ρ s)]
      ring
    have e4 : ∑ f ∈ N.faces.toFinset, M f * f.bdry e = ∑ i ∈ Finset.range g, ∑ f ∈ N.faces.toFinset, (m1 i f + m2 i f) * f.bdry e := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f _ => by rw [hM, Finset.sum_mul]
    have p1 := sum_period (c := g) (g := fun s : ℤ => edgeVec (apex N ρ (s - 1)) (apex N ρ s) e) (fun s => by
      simp only; rw [hA.apex_per, show s + (g : ℤ) - 1 = s - 1 + g by ring, hA.apex_per]) 1
    have p2 := sum_period (c := g) (g := fun s : ℤ => edgeVec (ρ s) (apex N ρ (s - 1)) e) (fun s => by
      simp only; rw [hA.per, show s + (g : ℤ) - 1 = s - 1 + g by ring, hA.apex_per]) 1
    rw [walkChain_row hA.per] at e3
    rw [walkChain_row hA.apex_per]
    have e5 : ∀ f ∈ N.faces.toFinset, ((if f ∈ A then (1 : ℤ) else 0) - M f) * f.bdry e =
        (if f ∈ A then 1 else 0) * f.bdry e - M f * f.bdry e := fun f _ => by ring
    rw [Finset.sum_congr rfl e5, Finset.sum_sub_distrib, e3, e4, Finset.sum_congr rfl (fun (i : ℕ) _ => e1 (i : ℤ)),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← p1, ← p2]
    simp only [add_comm (1 : ℤ), add_sub_cancel_right]
    ring
  · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    have key : ∀ x y z, faceMatch (x, y, z) f ≠ 0 → v = x ∨ v = y ∨ v = z := fun x y z h => by
      rw [← Tri.verts_of_faceMatch h] at hvf; simpa [Tri.verts] using hvf
    have : m1 i f ≠ 0 ∨ m2 i f ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hi (by rw [hcon.1, hcon.2]; rfl)
    rcases this with h' | h' <;> rcases key _ _ _ h' with rfl | rfl | rfl
    · exact .inl ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
  · obtain ⟨i, hi⟩ := exists_slot_eq hA.per hg t
    have e : ρ t = ρ i.val := by have := hi 0; rwa [add_zero, add_zero] at this
    exact .inr ⟨_, (N.faceOf_spec (hA.edge i.val)).1, by rw [e]; exact fst_mem_faceOf (hA.edge i.val),
      hself i.val (Finset.mem_range.mpr i.isLt)⟩
  · exact ⟨_, by have := hs.mem 0 0 (hs.pos 0); simpa using this, by
      have := hself 0 (Finset.mem_range.mpr hg); simpa using this⟩

/-! ## The theorem -/

section

variable (hb : b < c) (hc : 3 ≤ c) (hT2 : c ^ 2 < 2 * T) (hE : Z.Ends K₀ K₁) (hg3 : 3 ≤ g) (hgc : g < c)
include hb hc hT2 hE hg3 hgc

/-- A walk beside a region of interior deficit 6 that holds the upper end line, without high edges, has a low one. -/
theorem exists_low (h6 : N.SixNet) (hA : Bounds N g ρ A) (hα : rungFace N Z.col (true, 0, win c b (T + c - 1) 0) ∈ A)
    (hKA : K₁ ⊆ interior N A (Net.SuppEdge (row g ρ))) (hδ : ∑ v ∈ interior N A (Net.SuppEdge (row g ρ)), N.deficit v = 6)
    (hρ : ∀ s, Z.hgt K₁ (ρ s) + Z.hgt K₁ (ρ (s + 1)) < 2 * (T : ℤ) - c) : ∃ t, Z.hgt K₁ (ρ t) + Z.hgt K₁ (ρ (t + 1)) ≤ c := by
  have hT : c < T := by nlinarith
  by_contra hno
  push Not at hno
  have hbot := (cross hb hc hT hgc hA fun s => by
    rcases NetTube.hgt_edge hb hc hT hE (hA.edge s) with k | k | k
    · exact absurd k (not_le.mpr (hno s))
    · exact absurd k (not_le.mpr (hρ s))
    · exact k).mpr hα
  obtain ⟨w, hw⟩ := Z.exists_top
  have hE' := hE.turn w hw
  have hlow' : ∀ s, (Z.turn w hw).hgt K₀ (ρ s) + (Z.turn w hw).hgt K₀ (ρ (s + 1)) < 2 * (T : ℤ) - c := fun s => by
    rw [NetTube.hgt_turn hE, NetTube.hgt_turn hE]; linarith [hno s]
  have off := walk_off_top hb hc hT hE' hA.edge hlow'
  -- the lower face is an upper face of the turned tube
  have hT' : (c : ℤ) < T := by exact_mod_cast hT
  have hb' : (b : ℤ) < c := by exact_mod_cast hb
  obtain ⟨t, s, y, e1, k1, k2, -, -, k5, -⟩ := (Z.turn w hw).tri_rung hb (p := w - (1, -1)) (v := (0, -1)) (by simp) (by
    have : height (Strip.per c b) (w - (1, -1)) = T - c := by rw [height_turn, hw]; simp [height, Strip.per]
    exact ⟨.inl (by rw [this]; omega), .inl (by rw [this]; omega)⟩)
  have h0 : height (Strip.per c b) (w - (1, -1) + rot (0, -1)) = T := by
    have : (w - (1, -1) + rot (0, -1) : ℤ × ℤ) = w := by ext <;> simp [rot]
    rw [this, hw]
  have hy : win c b (T + c - 1) s = y := win_eq (by omega) (by omega) (by omega)
  have hface : rungFace N (Z.turn w hw).col (t, s, win c b (T + c - 1) s) = rungFace N Z.col (true, 0, -1) := by
    rw [hy, e1]
    have a1 : (Z.turn w hw).φ (w - (1, -1)) = Z.col 0 (-1) := by rw [NetTube.turn_φ, sub_sub_cancel]; rfl
    have a2 : (Z.turn w hw).φ (w - (1, -1) + (0, -1)) = Z.col (0 + 1) (-1 + 1) := by
      rw [NetTube.turn_φ, NetTube.col]; congr 1; ext <;> simp
    rw [a1, a2]; rfl
  have hα' := (top_const_of hb hc hT hE' (P := (· ∈ A)) (fun hxy hh => Bounds.high hA hlow' hxy hh) t s).mp (by
    rw [hface]; exact hbot)
  have hK0 : K₀ ⊆ interior N A (Net.SuppEdge (row g ρ)) := fun v hv =>
    (hA.mem_interior_iff (by omega)).mpr ⟨fun f hf hvf => (top_side hb hc hT hE' hA hlow' hv hf hvf).mpr hα',
      fun s e => off s (e ▸ hv)⟩
  have hd : ∑ v ∈ K₀, N.deficit v = 6 ∧ ∑ v ∈ K₁, N.deficit v = 6 := by
    obtain ⟨-, L₀, L₁, hL, -, -, -, k, k'⟩ := Z.exists_ends hb hc hT
    obtain ⟨rfl, rfl⟩ := hE.unique hL
    exact ⟨k, k'⟩
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hK0 hKA) fun v _ _ => N.deficit_nonneg h6 v
  rw [Finset.sum_union hE.disjoint, hd.1, hd.2, hδ] at this
  omega

/-- **There is no balanced walk of `g` steps without high edges**, if `g` is the least length of a balanced walk. -/
theorem no_short (h6 : N.SixNet) (hl : N.balLen = g) {r : Fin g → Fin n} (hr : N.Balanced r) (hm : ∀ i, r i ≠ r (next i))
    (hlow : ∀ x y, Net.SuppEdge r x y → Z.hgt K₁ x + Z.hgt K₁ y < 2 * (T : ℤ) - c) : False := by
  have hT : c < T := by nlinarith
  have hg0 : 0 < g := by omega
  have pos := N.deficit_nonneg h6
  have hK : ∑ v ∈ K₁, N.deficit v = 6 := by
    obtain ⟨-, L₀, L₁, hL, -, -, -, -, k⟩ := Z.exists_ends hb hc hT
    obtain ⟨rfl, rfl⟩ := hE.unique hL
    exact k
  have hαN : rungFace N Z.col (true, 0, win c b (T + c - 1) 0) ∈ N.faces := by
    obtain ⟨w1, w2⟩ := ht_win (b := b) (by omega : 0 < c) ((T : ℤ) + c - 1) 0
    exact ((Z.dev hb.le).rung 0 _ (by omega) w2).1.face
  set α := rungFace N Z.col (true, 0, win c b (T + c - 1) 0) with hα
  -- the smallest region round the upper end line
  have hex : ∃ m, ∃ r : Fin g → Fin n, N.IsRow r ∧ (∃ i, r i ≠ r (next i)) ∧
      (∀ x y, Net.SuppEdge r x y → Z.hgt K₁ x + Z.hgt K₁ y < 2 * (T : ℤ) - c) ∧
      ∑ v ∈ interior N (R188.regionFaces N r α) (Net.SuppEdge r), N.deficit v = 6 ∧ (R188.regionFaces N r α).card = m := by
    refine ⟨_, r, hr.1, ⟨⟨0, hg0⟩, hm _⟩, hlow, le_antisymm ?_ ?_, rfl⟩
    · obtain ⟨hrow, Q, hQ, hlev⟩ := hr
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => pos v).trans (hlev (Q α))
      obtain ⟨h1, h2⟩ := mem_interior.mp hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_, fun f hf hvf => region_winding hQ (h1 f hf hvf)⟩
      have hs := suppEdge_slot hm i
      rw [hi] at hs
      exact h2 _ (R205.suppEdge_dir hrow hs) hs
    · rw [← hK]
      exact Finset.sum_le_sum_of_subset_of_nonneg (top_interior hb hc hT hE hlow) fun v _ _ => pos v
  obtain ⟨r, hr, hm, hlow, hδ, hcard⟩ := Nat.find_spec hex
  have hmin := fun m (hm : m < (R188.regionFaces N r α).card) => Nat.find_min hex (hcard ▸ hm)
  have hpc : (frontier N (R188.regionFaces N r α) (Net.SuppEdge r)).card = g := by
    refine le_antisymm ?_ ?_
    · obtain ⟨s, -, hs⟩ := region_tour hr hm hαN
      refine hs.trans ?_
      rw [Net.rowLen]
      exact (Finset.card_filter_le _ _).trans (by simp)
    · have := balLen_le_region h6 hr hm hαN hδ
      rw [hl] at this; exact_mod_cast this
  have hKA := top_interior hb hc hT hE hlow
  obtain ⟨ρ, k, hA, hs, hsupp, hint⟩ := exists_sectors hr hm hαN hg0 hpc
  have hself := R188.mem_regionFaces_self N r hαN
  rw [← hα] at hKA
  rw [← hint] at hδ hKA
  set R := R188.regionFaces N r α with hR
  have hρ : ∀ s, Z.hgt K₁ (ρ s) + Z.hgt K₁ (ρ (s + 1)) < 2 * (T : ℤ) - c := fun s => hlow _ _ (hsupp _ _ (hA.supp_step hg0 s))
  obtain ⟨t, ht⟩ := exists_low hb hc hT2 hE hg3 hgc h6 hA hself hKA hδ hρ
  -- no smaller region
  have stop : ∀ {σ : ℤ → Fin n} {M : Tri n → ℤ}, Pushed N g ρ R σ M →
      (∀ s, Z.hgt K₁ (σ s) + Z.hgt K₁ (σ (s + 1)) < 2 * (T : ℤ) - c) → (∀ s, σ s ≠ σ (s + 1)) → (∃ f ∈ R, M f ≠ 0) → False := by
    intro σ M hP hσ hmv hpass
    obtain ⟨r', h1, h2, h3, h4, h5⟩ := descend hb hc hT hE h6 hg0 hA hKA hδ hρ hP hσ hmv hpass
    exact hmin _ h5 ⟨r', h1, h2, h3, h4, rfl⟩
  have ne2 : ∀ s, k s ≠ 2 := by
    intro s h2
    have hw : (ρ s, apex N ρ s) ∈ dirEdges N.faces := N.succAt_mem (hA.edge s)
    have hF1 : Flap N (ρ s) (apex N ρ s) (ρ (s - 1)) := .inr ⟨hw, by have := hs.turn s; rw [h2] at this; exact this⟩
    have hP := hA.pushed.push (by omega) ⟨s, rfl⟩ (w := apex N ρ s) hw (hA.edge s) hF1 (.inr ⟨hA.edge s, rfl⟩)
      (.inr (.inl (ne_of_dir (dir_next (hA.edge s)))))
    refine stop hP (push_low hb hc hT2 hE hg3 hgc hA ht hρ hw (dir_next (hA.edge s)) ?_) (fun u => hP.ne hA hg0 h6 hδ hl u) ?_
    · have := N.succAt_mem (hA.edge (s - 1))
      change (ρ (s - 1), apex N ρ (s - 1)) ∈ _ at this
      rwa [hs.apex_two hA h2] at this
    · refine ⟨N.faceOf (ρ s) (ρ (s + 1)), by simpa using hs.mem s 0 (hs.pos s), ?_⟩
      have a1 := hF1.nonneg (N.faceOf_spec (hA.edge s)).1
      have a2 : faceMatch (ρ s, ρ (s + 1), apex N ρ s) (N.faceOf (ρ s) (ρ (s + 1))) = 1 := faceMatch_faceOf (hA.edge s)
      simp only [Pushed.mult, a2]
      omega
  have ge3 : ∀ s, 3 ≤ k s := fun s => by
    have := hs.pos s; have := hs.ne_one hA h6 hl hδ (by omega) s; have := ne2 s; omega
  have eq3 : ∀ s, k s = 3 := by
    intro s
    by_contra hne
    obtain ⟨i, hi⟩ := exists_slot_eq (hs.per hA hg0) hg0 s
    have e : k s = k i.val := by have := hi 0; rwa [add_zero, add_zero] at this
    have h1 := hs.sum_le hA hδ hg0
    have h2 : ∑ _i ∈ Finset.range g, 3 < ∑ i ∈ Finset.range g, k i :=
      Finset.sum_lt_sum (fun i _ => ge3 i) ⟨i.val, Finset.mem_range.mpr i.isLt, by have := ge3 s; omega⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
    omega
  obtain ⟨M, hP, hmv, hpass⟩ := apex_pushed hA hs hg0 eq3
  exact stop hP (apex_low hb hc hT2 hE hg3 hgc hA ht) hmv hpass

end

/-- **A long tube has the circumference of the net**: in a 6-net with a tube of period `(c − b, b)`, `b < c`, of length more than
`c² / 2`, the shortest balanced closed walk has length `c`. -/
theorem NetTube.balLen_eq_of_long (Z : NetTube N (Strip.per c b) T 1) (hb : b < c) (hT2 : c ^ 2 < 2 * T) (h6 : N.SixNet) :
    N.balLen = c := by
  have hc := Z.three_le hb hT2
  have hT : c < T := by nlinarith
  obtain ⟨A₀, K₀, K₁, hE, -, -, -, d₀, d₁⟩ := Z.exists_ends hb hc hT
  refine le_antisymm (NetTube.balLen_le Z hb hc hT) ?_
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨g, hg⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  rw [← hg] at hlt
  have hgc : g < c := by exact_mod_cast hlt
  have h5 : 5 ≤ n := by
    have hcard := hE.card
    have k₀ : 0 < K₀.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun e => by rw [e] at d₀; simp at d₀)
    have k₁ : 0 < K₁.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun e => by rw [e] at d₁; simp at d₁)
    set d := Int.gcd (Strip.per c b).1 (Strip.per c b).2 with hd
    have hdT : d ∣ T := Z.gcd_dvd
    have hdc : d ∣ c := by
      have h1 : (d : ℤ) ∣ (Strip.per c b).1 + (Strip.per c b).2 := dvd_add (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)
      have h2 : (Strip.per c b).1 + (Strip.per c b).2 = c := by simp only [Strip.per]; ring
      rw [h2] at h1; exact_mod_cast h1
    have hdle := Nat.le_of_dvd (by omega) hdc
    rcases hc.eq_or_lt with rfl | hc4
    · obtain ⟨k, rfl⟩ := hdT
      interval_cases d <;> omega
    · obtain ⟨e, rfl⟩ : ∃ e, c = e + 4 := ⟨c - 4, by omega⟩
      have : (e + 4) ^ 2 = e * e + 8 * e + 16 := by ring
      rw [this] at hT2
      have : 0 ≤ e * e := Nat.zero_le _
      omega
  have h3 : 3 ≤ g := by have := N.three_le_balLen h5; rw [← hg] at this; exact_mod_cast this
  -- a shortest balanced walk
  obtain ⟨m, r, F, hbal, hlen, hm, -⟩ := routeContour N h6
  have hmg : m = g := by
    have : Net.rowLen r = m := by
      rw [Net.rowLen, Finset.filter_true_of_mem fun i _ => hm i, Finset.card_univ, Fintype.card_fin]
    rw [← hg, this] at hlen; exact_mod_cast hlen
  subst hmg
  have hg0 : 0 < m := by omega
  obtain ⟨σ, hσ, hσr⟩ := exists_periodic r hg0
  have hnext : ∀ i : Fin m, σ (i.val + 1) = r (next i) := fun i => by rw [← apply_next hσ, hσr]
  have hedge : ∀ s, (σ s, σ (s + 1)) ∈ dirEdges N.faces := fun s => by
    obtain ⟨i, hi⟩ := exists_slot_eq hσ hg0 s
    have h0 := hi 0
    rw [add_zero, add_zero, hσr] at h0
    rw [h0, hi 1, hnext]
    exact R205.suppEdge_dir hbal.1 (suppEdge_slot hm i)
  have hper : ∀ s, Z.hgt K₁ (σ (s + m)) = Z.hgt K₁ (σ s) := fun s => by rw [hσ]
  have hstep : ∀ s, |Z.hgt K₁ (σ s) - Z.hgt K₁ (σ (s + 1))| ≤ (c : ℤ) := fun s => NetTube.hgt_step hb hc hT hE (hedge s)
  by_cases hhigh : ∃ j, 2 * (T : ℤ) - c ≤ Z.hgt K₁ (σ j) + Z.hgt K₁ (σ (j + 1))
  · -- no low edge: turn the tube
    obtain ⟨j, hj⟩ := hhigh
    obtain ⟨w, hw⟩ := Z.exists_top
    refine no_short (Z := Z.turn w hw) hb hc hT2 (hE.turn w hw) h3 hgc h6 hg.symm hbal hm ?_
    have key : ∀ i : Fin m, (c : ℤ) < Z.hgt K₁ (r i) + Z.hgt K₁ (r (next i)) := fun i => by
      rw [← hσr, ← hnext]
      exact not_le.mp fun h => no_both hg0 hgc hT2 hc (f := fun s => Z.hgt K₁ (σ s)) hper hstep h hj
    rintro x y ⟨i, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> rw [NetTube.hgt_turn hE, NetTube.hgt_turn hE] <;> linarith [key i]
  · push Not at hhigh
    refine no_short hb hc hT2 hE h3 hgc h6 hg.symm hbal hm ?_
    have key : ∀ i : Fin m, Z.hgt K₁ (r i) + Z.hgt K₁ (r (next i)) < 2 * (T : ℤ) - c := fun i => by
      rw [← hσr, ← hnext]; exact hhigh _
    rintro x y ⟨i, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> linarith [key i]

/-- **The circumference of a phyllohedron** of type `(a, b)` is `a + b`: its shortest balanced closed walk has this length. -/
theorem phyllohedron_balLen_eq {a b : ℕ} (h : N.Phyllohedron a b) : N.balLen = (a + b : ℕ) := by
  obtain ⟨-, b', hb', -, T, hT, ⟨Z⟩⟩ := h.exists_tube
  exact Z.balLen_eq_of_long hb' hT h.1

/-- The same for the least length of a sweepout by edge loops. -/
theorem phyllohedron_cDisc_eq {a b : ℕ} (h : N.Phyllohedron a b) : cDisc N = (a + b : ℕ) := by
  rw [(N.sixNet h.1).2]; exact phyllohedron_balLen_eq h

/-- **A 6-net is a phyllohedron of at most one type.** -/
theorem phyllohedron_one_type {a b a' b' : ℕ} (h : N.Phyllohedron a b) (h' : N.Phyllohedron a' b') : a = a' ∧ b = b' :=
  phyllohedron_type h h' (by
    have := (phyllohedron_balLen_eq h).symm.trans (phyllohedron_balLen_eq h')
    exact_mod_cast this)

end Chambers
