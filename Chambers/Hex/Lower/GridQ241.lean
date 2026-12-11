import Chambers.Hex.Lower.RunQ241

/-!
# The sampled sequences and the final count (round 241, Opus seat)

`Pt M xs σ i`: after `σ = a M + j` moves, slots `< j` are at row `a + 1` and slots `≥ j` at row `a`.
PROVED: periodicity, the move changes one slot, the four points of a move, and the final count: the sum of the move
chains over `T M` moves is minus the grid count of the labels with the diagonal `true` at every slot but the last.
-/

namespace Chambers.Q241

open Chambers.Lat Chambers.Ch240 Chambers.Net

variable {n : ℕ}

/-- The point sequence after `σ` moves. -/
def Pt {X : Type*} (M : ℕ) (xs : ℕ → ℕ → X) (σ i : ℕ) : X :=
  if i % M < σ % M then xs (σ / M + 1) (i % M) else xs (σ / M) (i % M)

section Index
variable {X : Type*} {M : ℕ} (xs : ℕ → ℕ → X)

theorem Pt_period (σ i : ℕ) : Pt M xs σ (i + M) = Pt M xs σ i := by
  simp [Pt, Nat.add_mod_right]

theorem succ_divmod (hM : 0 < M) (σ : ℕ) :
    (σ % M + 1 < M → (σ + 1) / M = σ / M ∧ (σ + 1) % M = σ % M + 1) ∧
    (σ % M + 1 = M → (σ + 1) / M = σ / M + 1 ∧ (σ + 1) % M = 0) := by
  have e : σ + 1 = (σ % M + 1) + M * (σ / M) := by have := Nat.mod_add_div σ M; omega
  constructor
  · intro h
    rw [e, Nat.add_mul_div_left _ _ hM, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    simp
  · intro h
    rw [e, Nat.add_mul_div_left _ _ hM, Nat.add_mul_mod_self_left, h, Nat.div_self hM, Nat.mod_self]
    omega

theorem Pt_succ_of_ne (hM : 0 < M) {σ i : ℕ} (h : i % M ≠ σ % M) : Pt M xs (σ + 1) i = Pt M xs σ i := by
  have hj := Nat.mod_lt σ hM
  have hi := Nat.mod_lt i hM
  obtain ⟨h1, h2⟩ := succ_divmod (M := M) hM σ
  by_cases hc : σ % M + 1 < M
  · obtain ⟨e1, e2⟩ := h1 hc
    unfold Pt; rw [e1, e2]
    by_cases hlt : i % M < σ % M
    · simp [hlt, show i % M < σ % M + 1 by omega]
    · simp [hlt, show ¬ i % M < σ % M + 1 by omega]
  · obtain ⟨e1, e2⟩ := h2 (by omega)
    unfold Pt; rw [e1, e2]
    simp [show i % M < σ % M by omega]

theorem mod_shift (hM : 0 < M) (σ c : ℕ) : (σ + c) % M = (σ % M + c) % M := by
  rw [Nat.add_mod, Nat.add_mod (σ % M) c M, Nat.mod_mod]

theorem mod_of_lt2 {x : ℕ} (h1 : M ≤ x) (h2 : x < 2 * M) : x % M = x - M := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

/-- The four points of the move after `σ` moves (`M = m + 3`, head `σ + m + 2`). -/
theorem Pt_move (m σ : ℕ) :
    Pt (m + 3) xs σ (σ + m + 2) =
      (if σ % (m + 3) = 0 then xs (σ / (m + 3)) (m + 2) else xs (σ / (m + 3) + 1) (σ % (m + 3) - 1)) ∧
    Pt (m + 3) xs σ (σ + m + 2 + 1) = xs (σ / (m + 3)) (σ % (m + 3)) ∧
    Pt (m + 3) xs (σ + 1) (σ + m + 2 + 1) = xs (σ / (m + 3) + 1) (σ % (m + 3)) ∧
    Pt (m + 3) xs σ (σ + m + 2 + 2) =
      (if σ % (m + 3) + 1 = m + 3 then xs (σ / (m + 3) + 1) 0 else xs (σ / (m + 3)) (σ % (m + 3) + 1)) := by
  have hM : 0 < m + 3 := by omega
  have hj := Nat.mod_lt σ hM
  obtain ⟨h1, h2⟩ := succ_divmod (M := m + 3) hM σ
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Pt
    rw [show σ + m + 2 = σ + (m + 2) by omega, mod_shift hM σ (m + 2)]
    by_cases h0 : σ % (m + 3) = 0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (show m + 2 < m + 3 by omega)]; simp
    · rw [mod_of_lt2 (by omega) (by omega)]
      rw [if_pos (by omega), if_neg h0, show σ % (m + 3) + (m + 2) - (m + 3) = σ % (m + 3) - 1 by omega]
  · unfold Pt
    rw [show σ + m + 2 + 1 = σ + (m + 3) by omega, Nat.add_mod_right, if_neg (lt_irrefl _)]
  · unfold Pt
    rw [show σ + m + 2 + 1 = σ + (m + 3) by omega, Nat.add_mod_right]
    by_cases hc : σ % (m + 3) + 1 < m + 3
    · obtain ⟨e1, e2⟩ := h1 hc; rw [e1, e2, if_pos (by omega)]
    · obtain ⟨e1, e2⟩ := h2 (by omega); rw [e1, e2, if_neg (by omega)]
  · unfold Pt
    rw [show σ + m + 2 + 2 = σ + (m + 3 + 1) by omega, mod_shift hM σ (m + 3 + 1)]
    by_cases hc : σ % (m + 3) + 1 = m + 3
    · rw [show σ % (m + 3) + (m + 3 + 1) = 2 * (m + 3) by omega, Nat.mul_mod_left, if_pos hc, if_pos (by omega)]
    · rw [mod_of_lt2 (by omega) (by omega), show σ % (m + 3) + (m + 3 + 1) - (m + 3) = σ % (m + 3) + 1 by omega,
        if_neg hc, if_neg (by omega)]

theorem Pt_zero (i : ℕ) : Pt M xs 0 i = xs 0 (i % M) := by simp [Pt]

theorem Pt_end (hM : 0 < M) (T i : ℕ) : Pt M xs (T * M) i = xs T (i % M) := by
  simp [Pt, Nat.mul_mod_left, Nat.mul_div_cancel _ hM]

theorem Pt_row (hM : 0 < M) (σ i : ℕ) : ∃ r, (r = σ / M ∨ r = σ / M + 1) ∧ Pt M xs σ i = xs r (i % M) := by
  unfold Pt
  split_ifs
  · exact ⟨_, Or.inr rfl, rfl⟩
  · exact ⟨_, Or.inl rfl, rfl⟩

end Index

/-! ## The final count -/

section Count
variable {N : Net n}

theorem faceMatch_rot (x y z : Fin n) (f : Tri n) : faceMatch (x, y, z) f = faceMatch (y, z, x) f := by
  obtain ⟨p, q, r⟩ := f
  simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  split_ifs <;> grind

theorem sum_range_mul (F : ℕ → ℤ) (M : ℕ) : ∀ T, ∑ σ ∈ Finset.range (T * M), F σ =
    ∑ a ∈ Finset.range T, ∑ j ∈ Finset.range M, F (a * M + j)
  | 0 => by simp
  | T + 1 => by
    rw [Finset.sum_range_succ, ← sum_range_mul F M T, Nat.succ_mul, Finset.sum_range_add]

/-- The move chain after `σ = a M + j` moves, in terms of the labels of the grid. -/
def mcGrid (M : ℕ) (lab : ℕ → ℕ → Fin n) (a j : ℕ) : Tri n → ℤ :=
  moveChain (if j = 0 then lab a (M - 1) else lab (a + 1) (j - 1)) (lab a j) (lab (a + 1) j)
    (if j + 1 = M then lab (a + 1) 0 else lab a (j + 1))

/-- **One row of moves is minus one row of squares.** -/
theorem row_count {M : ℕ} (hM : 2 ≤ M) (lab : ℕ → ℕ → Fin n) (hper : ∀ a, lab a M = lab a 0) (a : ℕ)
    {g : Tri n} (hg : g ∈ N.faces) :
    ∑ j ∈ Finset.range M, mcGrid M lab a j g =
      -∑ i ∈ Finset.range M, R237.squareCount (lab a i) (lab a (i + 1)) (lab (a + 1) (i + 1)) (lab (a + 1) i)
        (decide (i + 1 < M)) g := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  simp only [mcGrid, moveChain, Finset.sum_add_distrib]
  have s1 : ∑ j ∈ Finset.range (m + 1), faceMatch ((if j = 0 then lab a (m + 1 - 1) else lab (a + 1) (j - 1)),
      lab (a + 1) j, lab a j) g = faceMatch (lab a m, lab (a + 1) 0, lab a 0) g +
        ∑ i ∈ Finset.range m, -faceMatch (lab a (i + 1), lab (a + 1) (i + 1), lab (a + 1) i) g := by
    rw [Finset.sum_range_succ', add_comm]
    simp only [if_true, Nat.add_sub_cancel]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
    have r1 := faceMatch_rot (lab (a + 1) i) (lab (a + 1) (i + 1)) (lab a (i + 1)) g
    have r2 := faceMatch_rot (lab (a + 1) (i + 1)) (lab a (i + 1)) (lab (a + 1) i) g
    have r3 := R239.area_swap hg (lab a (i + 1)) (lab (a + 1) (i + 1)) (lab (a + 1) i)
    omega
  have s2 : ∑ j ∈ Finset.range (m + 1), faceMatch (lab (a + 1) j,
      (if j + 1 = m + 1 then lab (a + 1) 0 else lab a (j + 1)), lab a j) g =
      (∑ i ∈ Finset.range m, -faceMatch (lab a i, lab a (i + 1), lab (a + 1) i) g) +
        faceMatch (lab (a + 1) m, lab (a + 1) 0, lab a m) g := by
    rw [Finset.sum_range_succ, if_pos rfl]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [if_neg (by omega)]
    have r1 := faceMatch_rot (lab (a + 1) i) (lab a (i + 1)) (lab a i) g
    have r2 := faceMatch_rot (lab a (i + 1)) (lab a i) (lab (a + 1) i) g
    have r3 := R239.area_swap hg (lab a i) (lab a (i + 1)) (lab (a + 1) i)
    omega
  have s3 : ∑ i ∈ Finset.range (m + 1), R237.squareCount (lab a i) (lab a (i + 1)) (lab (a + 1) (i + 1))
      (lab (a + 1) i) (decide (i + 1 < m + 1)) g =
      (∑ i ∈ Finset.range m, (faceMatch (lab a i, lab a (i + 1), lab (a + 1) i) g +
        faceMatch (lab a (i + 1), lab (a + 1) (i + 1), lab (a + 1) i) g)) +
      (faceMatch (lab a m, lab a 0, lab (a + 1) 0) g + faceMatch (lab a m, lab (a + 1) 0, lab (a + 1) m) g) := by
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      simp [R237.squareCount, squareTriangles, show i + 1 < m + 1 by omega]
    · simp [R237.squareCount, squareTriangles, hper]
  rw [s1, s2, s3]
  have h1 := R239.area_swap hg (lab a m) (lab a 0) (lab (a + 1) 0)
  have r1 := faceMatch_rot (lab (a + 1) m) (lab (a + 1) 0) (lab a m) g
  have r2 := faceMatch_rot (lab (a + 1) 0) (lab a m) (lab (a + 1) m) g
  have h2 := R239.area_swap hg (lab a m) (lab (a + 1) 0) (lab (a + 1) m)
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib]
  omega

/-- **The final count.** -/
theorem total_count {M : ℕ} (hM : 2 ≤ M) (lab : ℕ → ℕ → Fin n) (hper : ∀ a, lab a M = lab a 0) (T : ℕ)
    {g : Tri n} (hg : g ∈ N.faces) :
    ∑ σ ∈ Finset.range (T * M), mcGrid M lab (σ / M) (σ % M) g =
      -R239.gridCount (fun (t : Fin (T + 1)) (i : Fin (M + 1)) => lab t i)
        (fun (t : Fin T) (i : Fin M) => decide (i.val + 1 < M)) g := by
  have hM0 : 0 < M := by omega
  rw [sum_range_mul _ M T]
  have : ∀ a j, j ∈ Finset.range M → (a * M + j) / M = a ∧ (a * M + j) % M = j := by
    intro a j hj
    simp at hj
    rw [show a * M + j = j + M * a by ring, Nat.add_mul_div_left _ _ hM0, Nat.add_mul_mod_self_left,
      Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
    simp
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j hj => by rw [(this a j hj).1, (this a j hj).2]]
  rw [Finset.sum_congr rfl fun a _ => row_count hM lab hper a hg]
  unfold R239.gridCount
  rw [Finset.sum_neg_distrib]
  rw [← Fin.sum_univ_eq_sum_range (fun a => ∑ i ∈ Finset.range M, R237.squareCount (lab a i) (lab a (i + 1))
    (lab (a + 1) (i + 1)) (lab (a + 1) i) (decide (i + 1 < M)) g)]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun i => R237.squareCount (lab t i) (lab t (i + 1))
    (lab (t + 1) (i + 1)) (lab (t + 1) i) (decide (i + 1 < M)) g)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

end Count

end Chambers.Q241
