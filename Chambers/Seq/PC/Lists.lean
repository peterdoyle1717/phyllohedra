import Chambers.Seq.PC.Steps

/-!
# Peak compression, part 4: the grid steps of the elementary moves on padded rows
-/

namespace Chambers.PC

variable {n : ℕ} {N : Net n} {c : ℕ}

theorem cycNear_of_lt {l : List (Fin n)} (h : ∀ k < l.length, N.Near (ix N l k) (ix N l (k + 1))) :
    CycNear N l := by
  intro i
  rcases Nat.eq_zero_or_pos l.length with h0 | hpos
  · have hl : l = [] := List.eq_nil_of_length_eq_zero h0
    subst hl
    simp only [ix, List.getD_nil]
    exact near_refl _
  · have := h (i % l.length) (Nat.mod_lt _ hpos)
    rwa [ix_eq_of_mod (i := i % l.length) (j := i) (Nat.mod_mod _ _),
      ix_eq_of_mod (i := i % l.length + 1) (j := i + 1) (by rw [Nat.mod_add_mod])] at this

theorem ix_ins (a x : Fin n) (t : List (Fin n)) {k : ℕ} (h2 : 2 ≤ k) (hk : k ≤ t.length + 1) :
    ix N (a :: x :: t) k = ix N (a :: t) (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [ix_lt (by simp; omega), ix_lt (by simp; omega)]
  simp

theorem ix_one (a x : Fin n) (t : List (Fin n)) : ix N (a :: x :: t) 1 = x := by
  rw [ix_lt (by simp)]; simp

theorem ix_len (l : List (Fin n)) : ix N l l.length = ix N l 0 := by
  simpa using ix_add_len (N := N) l 0

theorem cycNear_ins {a b x : Fin n} {r : List (Fin n)} (hl : CycNear N (a :: b :: r)) (hs : N.Spans a b x) :
    CycNear N (a :: x :: b :: r) := by
  obtain ⟨hab, hbx, hxa⟩ := spans_near hs
  apply cycNear_of_lt
  intro k hk
  simp only [List.length_cons] at hk
  rcases Nat.lt_trichotomy k 1 with h | rfl | h
  · obtain rfl : k = 0 := by omega
    rw [ix_cons_zero, ix_one]; exact near_symm hxa
  · rw [ix_one, ix_ins a x (b :: r) le_rfl (by simp)]
    simp only [Nat.add_one_sub_one]
    rw [ix_lt (by simp)]; exact near_symm hbx
  · by_cases hk' : k + 1 ≤ r.length + 2
    · rw [ix_ins a x (b :: r) (by omega) (by simp; omega), ix_ins a x (b :: r) (by omega) (by simp; omega)]
      have := hl (k - 1)
      rwa [show k - 1 + 1 = k + 1 - 1 by omega] at this
    · have hk2 : k = r.length + 2 := by omega
      rw [ix_ins a x (b :: r) (by omega) (by simp; omega)]
      have e1 : ix N (a :: x :: b :: r) (k + 1) = a := by
        rw [show k + 1 = (a :: x :: b :: r).length by simp; omega, ix_len, ix_cons_zero]
      rw [e1]
      have := hl (k - 1)
      rwa [show k - 1 + 1 = (a :: b :: r).length by simp; omega, ix_len, ix_cons_zero] at this

theorem cycNear_del {a b x : Fin n} {r : List (Fin n)} (hl : CycNear N (a :: x :: b :: r)) (hab : N.Near a b) :
    CycNear N (a :: b :: r) := by
  apply cycNear_of_lt
  intro k hk
  simp only [List.length_cons] at hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [ix_cons_zero, ix_lt (by simp)]; exact hab
  · have e1 : ix N (a :: b :: r) k = ix N (a :: x :: b :: r) (k + 1) := by
      rw [ix_ins a x (b :: r) (by omega) (by simp; omega)]; rfl
    have e2 : ix N (a :: b :: r) (k + 1) = ix N (a :: x :: b :: r) (k + 2) := by
      by_cases hk' : k + 1 ≤ r.length + 1
      · rw [ix_ins a x (b :: r) (by omega) (by simp; omega)]; rfl
      · rw [show k + 1 = (a :: b :: r).length by simp; omega, ix_len, ix_cons_zero,
          show k + 2 = (a :: x :: b :: r).length by simp; omega, ix_len, ix_cons_zero]
    rw [e1, e2]
    exact hl (k + 1)

/-- Insertion of `x` between the first two entries `a`, `b` of a lazy closed walk of length at most `c - 1`: one grid
step, its triangles counting as `(a, b, x)`. -/
theorem ins_pad {a b x : Fin n} {r : List (Fin n)} (hl : CycNear N (a :: b :: r))
    (hc : (a :: b :: r).length + 1 ≤ c) (hs : N.Spans a b x) :
    GStep N (padRow N c (a :: b :: r)) (padRow N c (a :: x :: b :: r)) (fun _ => false) ∧
      Equiv N (stepTris (padRow N c (a :: b :: r)) (padRow N c (a :: x :: b :: r)) fun _ => false) [(a, b, x)] := by
  simp only [List.length_cons] at hc
  have hl' := cycNear_ins hl hs
  have hR := isRow_padRow (c := c) hl (by simp) (by simp; omega)
  have hR' := isRow_padRow (c := c) hl' (by simp) (by simp; omega)
  have v0 : ∀ i : Fin c, i.val = 0 → padRow N c (a :: b :: r) i = a := by
    intro i hi; simp only [padRow, hi, Nat.zero_min, ix_cons_zero]
  have v1 : ∀ i : Fin c, i.val = 1 → padRow N c (a :: b :: r) i = b := by
    intro i hi; simp only [padRow, hi, List.length_cons]
    rw [min_eq_left (by omega), ix_lt (by simp)]; simp
  have w1 : ∀ i : Fin c, i.val = 1 → padRow N c (a :: x :: b :: r) i = x := by
    intro i hi; simp only [padRow, hi, List.length_cons]
    rw [min_eq_left (by omega), ix_one]
  have k0 : ∀ i : Fin c, i.val = 0 → padRow N c (a :: x :: b :: r) i = padRow N c (a :: b :: r) i := by
    intro i hi; simp only [padRow, hi, Nat.zero_min, ix_cons_zero]
  have ksh : ∀ i j : Fin c, 1 ≤ i.val → j.val = i.val + 1 →
      padRow N c (a :: x :: b :: r) j = padRow N c (a :: b :: r) i := by
    intro i j hi hj
    simp only [padRow, hj, List.length_cons]
    rw [ix_ins a x (b :: r) (by omega) (by simp only [List.length_cons]; omega)]
    all_goals (congr 1; omega)
  have kpad : ∀ i j : Fin c, i.val + 2 = c → j.val + 1 = c →
      padRow N c (a :: b :: r) i = padRow N c (a :: b :: r) j := by
    intro i j hi hj
    simp only [padRow, List.length_cons]
    congr 1
    omega
  obtain ⟨h, he⟩ := ins_rows (by omega) hR hR' k0 ksh kpad
    (fun i j hi hj => by rw [v0 i hi, v1 j hj, w1 j hj]; exact hs)
  refine ⟨h, ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin c, i₀.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin c, i₁.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have := he i₀ i₁ hi₀ hi₁
  rwa [v0 i₀ hi₀, v1 i₁ hi₁, w1 i₁ hi₁] at this

/-- Deletion of the second entry `x` of a lazy closed walk `a x b …` of length at most `c`: one grid step, its
triangles counting as `(a, x, b)`. -/
theorem del_pad {a b x : Fin n} {r : List (Fin n)} (hl : CycNear N (a :: x :: b :: r))
    (hc : (a :: x :: b :: r).length ≤ c) (hs : N.Spans a x b) :
    GStep N (padRow N c (a :: x :: b :: r)) (padRow N c (a :: b :: r)) (fun _ => true) ∧
      Equiv N (stepTris (padRow N c (a :: x :: b :: r)) (padRow N c (a :: b :: r)) fun _ => true) [(a, x, b)] := by
  have hs' : N.Spans a b x := spans_rot (spans_rot (spans_rev hs))
  have hab : N.Near a b := (spans_near hs').1
  obtain ⟨h, he⟩ := ins_pad (c := c) (cycNear_del hl hab) (by simp at hc ⊢; omega) hs'
  obtain ⟨h', he'⟩ := h.rev
  simp only [Bool.not_false] at h' he'
  exact ⟨h', he'.trans (he.map_revT.trans (equiv_rot (N := N) a x b))⟩

theorem padRow_len {l : List (Fin n)} (_h1 : 1 ≤ l.length) (i : Fin c) (hi : l.length - 1 ≤ i.val) :
    padRow N c l i = ix N l (l.length - 1) := by
  simp only [padRow, min_eq_right hi]

/-- Rotation by one of a lazy closed walk of length `2` to `c`: one grid step, with degenerate triangles only. -/
theorem rot_pad {l : List (Fin n)} (hl : CycNear N l) (h2 : 2 ≤ l.length) (hc : l.length ≤ c) :
    GStep N (padRow N c l) (padRow N c (l.rotate 1)) (fun _ => true) ∧
      Equiv N (stepTris (padRow N c l) (padRow N c (l.rotate 1)) fun _ => true) [] := by
  have hR := isRow_padRow (c := c) hl (by omega) hc
  refine rot_rows (by omega) (m := l.length - 1) (by omega) hR (fun i j hi hj => ?_) (fun i j hi hj => ?_)
    (fun i j hi hj => ?_)
  · simp only [padRow, List.length_rotate, ix_rotate, hj]
    congr 1; omega
  · simp only [padRow, List.length_rotate, ix_rotate, hj, Nat.zero_min, min_eq_right hi]
    rw [show l.length - 1 + 1 = l.length by omega, ix_len]
  · rw [padRow_len (by omega) i hi, padRow_len (by omega) j hj]

/-- A point `[u]` grows the spike `[u, v]`, `u` and `v` equal or adjacent: one grid step, degenerate triangles only. -/
theorem spikePt_pad (hc : 2 ≤ c) {u v : Fin n} (huv : N.Near u v) (d : Fin c → Bool) :
    GStep N (padRow N c [u]) (padRow N c [u, v]) d ∧ Equiv N (stepTris (padRow N c [u]) (padRow N c [u, v]) d) [] := by
  have hc0 : _ := hc
  refine two_rows huv (fun i => Or.inl ?_) (fun i => ?_) d
  · simp [padRow, ix]
  · simp only [padRow, List.length_cons, List.length_nil]
    rcases Nat.eq_zero_or_pos i.val with h | h
    · left; rw [h, Nat.zero_min, ix_cons_zero]
    · right; rw [min_eq_right (by omega), ix_one]

theorem unspikePt_pad (_hc : 2 ≤ c) {u v : Fin n} (huv : N.Near u v) (d : Fin c → Bool) :
    GStep N (padRow N c [u, v]) (padRow N c [u]) d ∧ Equiv N (stepTris (padRow N c [u, v]) (padRow N c [u]) d) [] := by
  refine two_rows huv (fun i => ?_) (fun i => Or.inl ?_) d
  · simp only [padRow, List.length_cons, List.length_nil]
    rcases Nat.eq_zero_or_pos i.val with h | h
    · left; rw [h, Nat.zero_min, ix_cons_zero]
    · right; rw [min_eq_right (by omega), ix_one]
  · simp [padRow, ix]

end Chambers.PC
