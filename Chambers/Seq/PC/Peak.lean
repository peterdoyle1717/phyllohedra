import Chambers.Seq.PC.Lists

/-!
# Peak compression, part 5: the joining strip at a row of the greatest length

A lazy closed walk `M` of length `c + 1` has an insertion behind it (`M` minus its entry `1`, read from entry `2`, is
the bottom row `stripP`) and a deletion ahead (`M` minus its entry `j + 1`, the top row `stripQ`). One strip of `c`
slots joins the two rows; its triangles count as the two moves (§b.11 step 2).
-/

namespace Chambers.PC

variable {n : ℕ} {N : Net n} {c : ℕ}

/-- The bottom row of the joining strip: slot `i` holds entry `i + 2` of `M`, read cyclically. For `M = []`, every
slot holds `N.v0`; for `c = 0`, the row has no slots. -/
def stripP (M : List (Fin n)) : Fin c → Fin n := fun i => ix N M (i.val + 2)

/-- The top row of the joining strip: slot `i` holds entry `i + 1` of `M` below slot `j`, entry `i + 2` from slot `j`
on (read cyclically). When `M.length = c + 1` and `1 ≤ j ≤ c`, this lists `M` cyclically from entry `1`, omitting
occurrence `(j + 1) mod M.length`. For `M = []`, every slot holds `N.v0`; for `c = 0`, the row has no slots. -/
def stripQ (M : List (Fin n)) (j : ℕ) : Fin c → Fin n :=
  fun i => if i.val < j then ix N M (i.val + 1) else ix N M (i.val + 2)

theorem strip_step {M : List (Fin n)} (hlen : M.length = c + 1) (hc : 2 ≤ c) (hM : CycNear N M) {j : ℕ}
    (hj1 : 1 ≤ j) (hjc : j ≤ c) (hins : N.Spans (ix N M 0) (ix N M 2) (ix N M 1))
    (hdel : N.Spans (ix N M j) (ix N M (j + 1)) (ix N M (j + 2))) :
    GStep N (stripP (N := N) (c := c) M) (stripQ (N := N) M j) (fun _ => false) ∧
      Equiv N (stepTris (stripP (N := N) (c := c) M) (stripQ (N := N) M j) fun _ => false)
        ([(ix N M j, ix N M (j + 1), ix N M (j + 2))] ++ [(ix N M 0, ix N M 2, ix N M 1)]) := by
  have gper : ∀ a, ix N M (a + (c + 1)) = ix N M a := fun a => by
    rw [← hlen]; exact ix_add_len M a
  have gn : ∀ a, N.Near (ix N M a) (ix N M (a + 1)) := hM
  have g0 : ix N M (c + 1) = ix N M 0 := by simpa using gper 0
  obtain ⟨i02, i21, i10⟩ := spans_near hins
  obtain ⟨d01, d12, d20⟩ := spans_near hdel
  -- the values of the rows
  have hP : ∀ i : Fin c, stripP (N := N) M i = ix N M (i.val + 2) := fun i => rfl
  have hQlt : ∀ i : Fin c, i.val < j → stripQ (N := N) M j i = ix N M (i.val + 1) := fun i h => if_pos h
  have hQge : ∀ i : Fin c, j ≤ i.val → stripQ (N := N) M j i = ix N M (i.val + 2) := fun i h => if_neg (by omega)
  obtain ⟨z, hz⟩ : ∃ z : Fin c, z.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hPlast : ∀ i : Fin c, i.val + 1 = c → stripP (N := N) M i = ix N M 0 := fun i h => by
    rw [hP, show i.val + 2 = 0 + (c + 1) by omega, gper]
  have hQ0 : stripQ (N := N) M j z = ix N M 1 := by rw [hQlt z (by omega), hz]
  have hP0 : stripP (N := N) M z = ix N M 2 := by rw [hP, hz]
  -- vertical edges
  have hV : ∀ i : Fin c, N.Near (stripP (N := N) M i) (stripQ (N := N) M j i) := by
    intro i
    by_cases h : i.val < j
    · rw [hP, hQlt i h]; exact near_symm (gn _)
    · rw [hP, hQge i (by omega)]; exact near_refl _
  -- rows
  have hRP : N.IsRow (stripP (N := N) (c := c) M) := by
    intro i
    by_cases hlt : i.val + 1 < c
    · rw [hP, hP, next_val_lt hlt]; exact gn _
    · have hn : next i = z := Fin.ext (by rw [next_val_last (by omega)]; omega)
      rw [hPlast i (by omega), hn, hP0]; exact i02
  have hRQ : N.IsRow (stripQ (N := N) (c := c) M j) := by
    intro i
    by_cases hlt : i.val + 1 < c
    · have hn := next_val_lt hlt
      by_cases h1 : i.val + 1 < j
      · rw [hQlt i (by omega), hQlt (next i) (by omega), hn]; exact gn _
      · by_cases h2 : i.val + 1 = j
        · rw [hQlt i (by omega), hQge (next i) (by omega), hn, h2]
          exact near_symm d20
        · rw [hQge i (by omega), hQge (next i) (by omega), hn]; exact gn _
    · have hn : next i = z := Fin.ext (by rw [next_val_last (by omega)]; omega)
      rw [hn, hQ0]
      by_cases hjc' : j = c
      · rw [hQlt i (by omega), show i.val + 1 = j by omega]
        have := d20
        rw [show j + 2 = 1 + (c + 1) by omega, gper] at this
        exact near_symm this
      · rw [hQge i (by omega), show i.val + 2 = 0 + (c + 1) by omega, gper]; exact gn 0
  -- the squares
  have hsq : ∀ i : Fin c,
      (AllDS N (squareTriangles (stripP (N := N) M i) (stripP (N := N) M (next i)) (stripQ (N := N) M j (next i))
        (stripQ (N := N) M j i) false) ∧ i.val + 1 ≠ j ∧ i.val + 1 < c) ∨
      (i.val + 1 = j ∧ i.val + 1 < c ∧
        squareTriangles (stripP (N := N) M i) (stripP (N := N) M (next i)) (stripQ (N := N) M j (next i))
          (stripQ (N := N) M j i) false =
          [(ix N M (j + 1), ix N M (j + 2), ix N M (j + 2)), (ix N M (j + 1), ix N M (j + 2), ix N M j)]) ∨
      (i.val + 1 = c ∧ j < c ∧
        squareTriangles (stripP (N := N) M i) (stripP (N := N) M (next i)) (stripQ (N := N) M j (next i))
          (stripQ (N := N) M j i) false =
          [(ix N M 0, ix N M 2, ix N M 1), (ix N M 0, ix N M 1, ix N M 0)]) ∨
      (i.val + 1 = c ∧ j = c ∧
        squareTriangles (stripP (N := N) M i) (stripP (N := N) M (next i)) (stripQ (N := N) M j (next i))
          (stripQ (N := N) M j i) false =
          [(ix N M 0, ix N M 2, ix N M 1), (ix N M 0, ix N M 1, ix N M j)]) := by
    intro i
    by_cases hlt : i.val + 1 < c
    · have hn := next_val_lt hlt
      by_cases h1 : i.val + 1 < j
      · left
        refine ⟨ds_false_CA ?_ (hRP i) ?_, by omega, hlt⟩
        · rw [hQlt (next i) (by omega), hn, hP]
        · rw [hP, hQlt i (by omega)]; exact near_symm (gn _)
      · by_cases h2 : i.val + 1 = j
        · right; left
          refine ⟨h2, hlt, ?_⟩
          rw [hP, hP, hQge (next i) (by omega), hQlt i (by omega), hn, show i.val + 2 = j + 1 by omega,
            show i.val + 1 + 2 = j + 2 by omega, show i.val + 1 = j by omega]
          rfl
        · left
          refine ⟨ds_false_eq ?_ ?_ (hRP i), h2, hlt⟩
          · rw [hP, hQge (next i) (by omega)]
          · rw [hP, hQge i (by omega)]
    · have hn : next i = z := Fin.ext (by rw [next_val_last (by omega)]; omega)
      by_cases hjc' : j = c
      · right; right; right
        refine ⟨by omega, hjc', ?_⟩
        rw [hn, hPlast i (by omega), hP0, hQ0, hQlt i (by omega), show i.val + 1 = j by omega]
        rfl
      · right; right; left
        refine ⟨by omega, by omega, ?_⟩
        rw [hn, hPlast i (by omega), hP0, hQ0, hQge i (by omega), show i.val + 2 = 0 + (c + 1) by omega, gper]
        rfl
  have hdelrot : N.Spans (ix N M (j + 1)) (ix N M (j + 2)) (ix N M j) := spans_rot hdel
  refine ⟨gstep_of hRP hRQ hV fun i x hx => ?_, ?_⟩
  · rcases hsq i with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, hj4, h⟩
    · exact (h x hx).2
    · rw [h] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact spans_of_degen (Or.inr (Or.inl rfl)) d12 (near_refl _) (near_symm d12)
      · exact hdelrot
    · rw [h] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hins
      · exact spans_of_degen (Or.inr (Or.inr rfl)) (near_symm i10) i10 (near_refl _)
    · rw [h] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hins
      · have := spans_rot hdel
        rwa [show j + 2 = 1 + (c + 1) by omega, gper, show j + 1 = 0 + (c + 1) by omega, gper] at this
  · -- the counts, slot by slot
    obtain ⟨jm, hjm⟩ : ∃ jm : Fin c, jm.val + 1 = j := ⟨⟨j - 1, by omega⟩, Nat.sub_add_cancel hj1⟩
    obtain ⟨e, he⟩ : ∃ e : Fin c, e.val + 1 = c := ⟨⟨c - 1, by omega⟩, Nat.sub_add_cancel (by omega)⟩
    have hiff1 : ∀ i : Fin c, i.val + 1 = j ↔ i = jm := fun i =>
      ⟨fun h => Fin.ext (by omega), fun h => by rw [h]; exact hjm⟩
    have hiff2 : ∀ i : Fin c, i.val + 1 = c ↔ i = e := fun i =>
      ⟨fun h => Fin.ext (by omega), fun h => by rw [h]; exact he⟩
    refine (equiv_stepTris (fun i => (if i = jm then [(ix N M j, ix N M (j + 1), ix N M (j + 2))] else []) ++
      (if i = e then [(ix N M 0, ix N M 2, ix N M 1)] else [])) fun i => ?_).trans ?_
    · dsimp only
      rcases hsq i with ⟨h, h1, h2⟩ | ⟨h1, h2, h⟩ | ⟨h1, h2, h⟩ | ⟨h1, h2, h⟩
      · rw [if_neg (fun h' => h1 ((hiff1 i).mpr h')), if_neg (fun h' => by have := (hiff2 i).mpr h'; omega)]
        exact h.equiv
      · rw [if_pos ((hiff1 i).mp h1), if_neg (fun h' => by have := (hiff2 i).mpr h'; omega), h]
        have h3 := (equiv_nil_of_degen (N := N)
          (xs := [(ix N M (j + 1), ix N M (j + 2), ix N M (j + 2))]) (by simp)).append
          (equiv_rot (N := N) (ix N M j) (ix N M (j + 1)) (ix N M (j + 2)))
        simpa using h3
      · rw [if_neg (fun h' => by have := (hiff1 i).mpr h'; omega), if_pos ((hiff2 i).mp h1), h]
        have h3 := (Equiv.refl (N := N) [(ix N M 0, ix N M 2, ix N M 1)]).append
          (equiv_nil_of_degen (N := N) (xs := [(ix N M 0, ix N M 1, ix N M 0)]) (by simp))
        simpa using h3
      · rw [if_pos ((hiff1 i).mp (by omega)), if_pos ((hiff2 i).mp h1), h]
        have h3 := (Equiv.refl (N := N) [(ix N M 0, ix N M 2, ix N M 1)]).append
          (equiv_rot (N := N) (ix N M j) (ix N M 0) (ix N M 1))
        have h4 : Equiv N [(ix N M j, ix N M 0, ix N M 1)] [(ix N M j, ix N M (j + 1), ix N M (j + 2))] := by
          rw [show j + 2 = 1 + (c + 1) by omega, gper, show j + 1 = 0 + (c + 1) by omega, gper]
          exact Equiv.refl _
        exact (h3.trans ((Equiv.refl _).append h4)).trans (Equiv.comm _ _)
    · refine (equiv_flatMap_append _ _ _).trans ?_
      rw [flatMap_single, flatMap_single]
      exact Equiv.refl _

/-! ## Shifts, and the whole peak -/

/-- Shifting a row `s` times: grid steps from `R` to `i ↦ R ((i + s) mod c)`, with degenerate triangles only. -/
theorem shift_path (hc : 2 ≤ c) {R : Fin c → Fin n} (hR : N.IsRow R) (s : ℕ) :
    ∃ xs, GPath N R (fun i => R ⟨(i.val + s) % c, Nat.mod_lt _ (by omega)⟩) xs ∧ Equiv N xs [] := by
  induction s with
  | zero =>
    refine ⟨[], ?_, Equiv.refl _⟩
    have e : (fun i : Fin c => R ⟨(i.val + 0) % c, Nat.mod_lt _ (by omega)⟩) = R :=
      funext fun i => congrArg R (Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt]))
    rw [e]; exact .refl _ hR
  | succ s ih =>
    obtain ⟨xs, hp, he⟩ := ih
    obtain ⟨h1, h2⟩ := shift_step hc hp.isRow_right
    have e : shift (fun i : Fin c => R ⟨(i.val + s) % c, Nat.mod_lt _ (by omega)⟩) =
        fun i : Fin c => R ⟨(i.val + (s + 1)) % c, Nat.mod_lt _ (by omega)⟩ :=
      funext fun i => congrArg R (Fin.ext (by
        simp only [next_val']
        rw [Nat.mod_add_mod, show i.val + 1 + s = i.val + (s + 1) by omega]))
    have hp2 := hp.trans (GPath.single h1)
    rw [e] at hp2 h2
    exact ⟨_, hp2, by simpa using he.append h2⟩

theorem mod_two_lt {a m : ℕ} (h : a < 2 * m) : a % m = if a < m then a else a - m := by
  split_ifs with ha
  · exact Nat.mod_eq_of_lt ha
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- A peak: the lazy closed walk `M = a₀ x a₁ …` of length `c + 1` is reached from `a₀ a₁ …` by inserting `x`, and,
after a rotation by `k`, left by deleting the second entry `y` of `b₀ y b₁ …`. Grid steps of `c` slots join
`a₀ a₁ …` to `b₀ b₁ …`; their triangles count as the two moves, up to a pair cancelling with opposite signs. -/
theorem peak_join (hc : 2 ≤ c) {a0 x a1 : Fin n} {r0 : List (Fin n)} (hlen : (a0 :: x :: a1 :: r0).length = c + 1)
    (hM : CycNear N (a0 :: x :: a1 :: r0)) (hins : N.Spans a0 a1 x) (k : ℕ) {b0 y b1 : Fin n} {r1 : List (Fin n)}
    (hk : (a0 :: x :: a1 :: r0).rotate k = b0 :: y :: b1 :: r1) (hdel : N.Spans b0 y b1) :
    ∃ xs, GPath N (padRow N c (a0 :: a1 :: r0)) (padRow N c (b0 :: b1 :: r1)) xs ∧
      Agree N xs [(a0, a1, x), (b0, y, b1)] := by
  have hr0 : r0.length + 2 = c := by simp at hlen; omega
  set M := a0 :: x :: a1 :: r0 with hMdef
  have gper : ∀ a, ix N M (a + (c + 1)) = ix N M a := fun a => by
    rw [← hlen]; exact ix_add_len M a
  have geq : ∀ a b, (a = b ∨ a = b + (c + 1) ∨ b = a + (c + 1)) → ix N M a = ix N M b := by
    rintro a b (rfl | rfl | rfl)
    · rfl
    · exact gper b
    · exact (gper a).symm
  have hM0 : ix N M 0 = a0 := ix_cons_zero _ _
  have hM1 : ix N M 1 = x := ix_one _ _ _
  have hM2 : ix N M 2 = a1 := by rw [ix_lt (by rw [hlen]; omega)]; simp [M]
  set j := k % (c + 1) with hj
  have hjc : j ≤ c := by have := Nat.mod_lt k (show 0 < c + 1 by omega); omega
  have gk : ∀ a, ix N M (a + k) = ix N M (a + j) := fun a => ix_eq_of_mod (by rw [hlen, hj, Nat.add_mod_mod])
  have hB : ∀ a, ix N (b0 :: y :: b1 :: r1) a = ix N M (a + j) := fun a => by rw [← hk, ix_rotate, gk]
  have hb0 : b0 = ix N M j := by have := hB 0; rw [ix_cons_zero, zero_add] at this; exact this
  have hy : y = ix N M (j + 1) := by have := hB 1; rw [ix_one, add_comm] at this; exact this
  have hb1 : b1 = ix N M (j + 2) := by
    have e2 : ix N (b0 :: y :: b1 :: r1) 2 = b1 := by rw [ix_lt (by simp)]; rfl
    have := hB 2; rw [e2, add_comm] at this; exact this
  have hlenB : (b0 :: y :: b1 :: r1).length = c + 1 := by rw [← hk, List.length_rotate, hlen]
  have hlenA : (a0 :: a1 :: r0).length = c := by simp; omega
  have hr1 : r1.length + 2 = c := by simp at hlenB; omega
  have hlenB' : (b0 :: b1 :: r1).length = c := by simp; omega
  -- the rows
  have hAc : CycNear N (a0 :: a1 :: r0) := cycNear_del hM (spans_near hins).1
  have hRA := isRow_padRow (c := c) hAc (by simp) (by omega)
  have hpA : ∀ i : Fin c, padRow N c (a0 :: a1 :: r0) i = ix N (a0 :: a1 :: r0) i.val := fun i => by
    simp only [padRow, hlenA, min_eq_left (show i.val ≤ c - 1 by omega)]
  have hP : shift (padRow N c (a0 :: a1 :: r0)) = stripP (N := N) M := by
    funext i
    simp only [shift, stripP, hpA, next_val']
    by_cases hlt : i.val + 1 < c
    · rw [Nat.mod_eq_of_lt hlt, ix_ins a0 x (a1 :: r0) (by omega) (by simp; omega),
        show i.val + 2 - 1 = i.val + 1 by omega]
    · rw [show i.val + 1 = c by omega, Nat.mod_self, show i.val + 2 = 0 + (c + 1) by omega, gper, hM0,
        ix_cons_zero]
  obtain ⟨hs1, hs1e⟩ := shift_step hc hRA
  rw [hP] at hs1 hs1e
  -- from the bottom row of the strip to its top row
  obtain ⟨ys, hys, hyse⟩ : ∃ ys, GPath N (stripP (N := N) (c := c) M) (stripQ (N := N) M j) ys ∧
      Agree N ys [(ix N M j, ix N M (j + 1), ix N M (j + 2)), (ix N M 0, ix N M 2, ix N M 1)] := by
    by_cases hj0 : j = 0
    · have e : stripQ (N := N) (c := c) M j = stripP (N := N) M := funext fun i => by
        simp only [stripQ, stripP, hj0, Nat.not_lt_zero, if_false]
      rw [e]
      refine ⟨[], .refl _ hs1.2.1, fun f hf => ⟨?_, by simp [cov]⟩⟩
      rw [hj0, zero_add, hM0, hM1, hM2]
      have h1 := faceMatch_rev (x := a1) (y := x) (z := a0) hf
      have h2 := faceMatch_rot a0 a1 x f
      simp only [sgn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1, h2]
      ring
    · have hins' : N.Spans (ix N M 0) (ix N M 2) (ix N M 1) := by rw [hM0, hM1, hM2]; exact hins
      have hdel' : N.Spans (ix N M j) (ix N M (j + 1)) (ix N M (j + 2)) := by
        rw [← hb0, ← hy, ← hb1]; exact hdel
      obtain ⟨h, he⟩ := strip_step hlen hc hM (by omega) hjc hins' hdel'
      exact ⟨_, GPath.single h, he.agree⟩
  -- from the top row of the strip to the row after the deletion
  set s := if j = 0 then c - 1 else j - 1 with hs
  have hsc : s < c := by rw [hs]; split_ifs <;> omega
  obtain ⟨zs, hzs, hzse⟩ := shift_path hc hys.isRow_right s
  have hQB : (fun i : Fin c => stripQ (N := N) M j ⟨(i.val + s) % c, Nat.mod_lt _ (by omega)⟩) =
      padRow N c (b0 :: b1 :: r1) := by
    funext i
    have hBi : padRow N c (b0 :: b1 :: r1) i = ix N M ((if i.val = 0 then 0 else i.val + 1) + j) := by
      simp only [padRow, hlenB', min_eq_left (show i.val ≤ c - 1 by omega)]
      split_ifs with hi0
      · rw [hi0, ix_cons_zero, zero_add, ← hb0]
      · rw [← hB, ix_ins b0 y (b1 :: r1) (by omega) (by simp; omega)]
        all_goals congr 1
    rw [hBi]
    simp only [stripQ]
    rw [mod_two_lt (by omega)]
    by_cases hj0 : j = 0
    · have hs' : s = c - 1 := by rw [hs, if_pos hj0]
      rw [hs', hj0]
      split_ifs <;> exact geq _ _ (by omega)
    · have hs' : s = j - 1 := by rw [hs, if_neg hj0]
      rw [hs']
      split_ifs <;> exact geq _ _ (by omega)
  rw [hQB] at hzs
  refine ⟨_, (GPath.single hs1).trans (hys.trans hzs), ?_⟩
  have h1 : Agree N (stepTris (padRow N c (a0 :: a1 :: r0)) (stripP M) (fun _ => true) ++ (ys ++ zs))
      ([] ++ ([(ix N M j, ix N M (j + 1), ix N M (j + 2)), (ix N M 0, ix N M 2, ix N M 1)] ++ [])) :=
    hs1e.agree.append (hyse.append hzse.agree)
  simp only [List.nil_append, List.append_nil] at h1
  rw [hM0, hM1, hM2, ← hb0, ← hy, ← hb1] at h1
  refine h1.trans ?_
  have := (Equiv.comm (N := N) [(b0, y, b1)] [(a0, a1, x)]).agree
  simpa using this

end Chambers.PC
