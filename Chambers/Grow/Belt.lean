import Chambers.Grow.Simple

/-!
# Two triangles of a cyclic row with one face (spec notes/g1-specs/2026-12-16-strip-r1.md, S8)

The row of triangles between two neighbouring paths is crossed by the edges `e i`, `i ∈ ℤ`, with upper end `p i` and
lower end `q i`; the triangle `i` lies between `e i` and `e (i + 1)`, which have one end in common, the upper one when
`L i` holds. `P i` and `Q i` are the heights of the ends. If the triangles `i` and `k` are different but have the same
face, an edge of one is an edge of the other run backwards (`Belt.exists_flip`). Following the row from there in
opposite directions, one comes to a place where both triangles have their third corner on the lower path; so the heights of
corresponding corners add up to at most `2 l`, where `l` bounds the heights on the lower path (`Belt.sum_le`). -/

namespace Chambers.Grow

open Classical PC Chambers.Disc

variable {n : ℕ} {N : Net n}

/-- The corners of a face, counterclockwise, are determined up to rotation. -/
theorem Ccw.same {x y z x' y' z' : Fin n} (h : Ccw N x y z) (h' : Ccw N x' y' z')
    (hf : N.faceOf x y = N.faceOf x' y') :
    (x' = x ∧ y' = y ∧ z' = z) ∨ (x' = y ∧ y' = z ∧ z' = x) ∨ (x' = z ∧ y' = x ∧ z' = y) := by
  have e := (N.faceOf_spec h'.1).2
  rw [← hf] at e
  have k : N.faceOf x y = (x, y, z) ∨ N.faceOf x y = (y, z, x) ∨ N.faceOf x y = (z, x, y) := by
    have := faceOf_cases h.1; rwa [h.2] at this
  have e' : (x' = x ∧ y' = y) ∨ (x' = y ∧ y' = z) ∨ (x' = z ∧ y' = x) := by
    rcases k with k | k | k <;> rw [k] at e <;>
      simp only [Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at e <;> tauto
  rcases e' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl, h'.2.symm.trans h.2⟩
  · exact .inr (.inl ⟨rfl, rfl, h'.2.symm.trans h.rot.2⟩)
  · exact .inr (.inr ⟨rfl, rfl, h'.2.symm.trans h.rot.rot.2⟩)

/-- A cyclic row of `2 c` triangles between two paths. -/
structure Belt (N : Net n) (c b : ℕ) (p q : ℤ → Fin n) (P Q : ℤ → ℤ) (L : ℤ → Prop) (l : ℤ) : Prop where
  perp : ∀ i, p (i + 2 * c) = p i
  perq : ∀ i, q (i + 2 * c) = q i
  low : ∀ i, L i → p (i + 1) = p i ∧ P (i + 1) = P i ∧ Ccw N (p i) (q (i + 1)) (q i)
  high : ∀ i, ¬ L i → q (i + 1) = q i ∧ Q (i + 1) = Q i ∧ Ccw N (p i) (p (i + 1)) (q i)
  alt : ∀ s, L (2 * s + 1) ↔ ¬ L (2 * s)
  drop_even : ∀ s, P (2 * s) - Q (2 * s) = c
  drop_low : ∀ s, L (2 * s) → P (2 * s + 1) - Q (2 * s + 1) = c - b
  drop_high : ∀ s, ¬ L (2 * s) → P (2 * s + 1) - Q (2 * s + 1) = b
  le : ∀ i, Q i ≤ l
  uniq : ∀ i k, N.faceOf (q i) (p i) = N.faceOf (q k) (p k) →
    p i = p k ∨ p i = p (k + 1) ∨ p (i + 1) = p k ∨ p (i + 1) = p (k + 1) → 2 * (c : ℤ) ∣ k - i

namespace Belt

variable {c b : ℕ} {p q : ℤ → Fin n} {P Q : ℤ → ℤ} {L : ℤ → Prop} {l : ℤ}

/-- The column of the lower end of an edge less that of its upper end. -/
noncomputable def off (L : ℤ → Prop) (i : ℤ) : ℤ := if i % 2 = 0 then 0 else if L (i - 1) then 1 else -1

/-- The edge `e i` is the edge `e j` run backwards. -/
def Flip (p q : ℤ → Fin n) (i j : ℤ) : Prop := p i = q j ∧ q i = p j

theorem Flip.symm {i j : ℤ} (h : Flip p q i j) : Flip p q j i := ⟨h.2.symm, h.1.symm⟩

variable (h : Belt N c b p q P Q L l)
include h

omit h in
theorem even_or (i : ℤ) : ∃ s, i = 2 * s ∨ i = 2 * s + 1 := ⟨i / 2, by omega⟩

omit h in
theorem off_even (s : ℤ) : off L (2 * s) = 0 := by unfold off; rw [if_pos (by omega)]

omit h in
theorem off_odd (s : ℤ) : off L (2 * s + 1) = if L (2 * s) then 1 else -1 := by
  unfold off; rw [if_neg (by omega), add_sub_cancel_right]

omit h in
theorem off_bound (i : ℤ) : -1 ≤ off L i ∧ off L i ≤ 1 := by unfold off; split_ifs <;> omega

theorem off_low {i : ℤ} (hL : L i) : off L (i + 1) = off L i + 1 := by
  obtain ⟨s, rfl | rfl⟩ := even_or i
  · rw [off_even, off_odd, if_pos hL]; rfl
  · rw [off_odd, if_neg ((h.alt s).mp hL), show 2 * s + 1 + 1 = 2 * (s + 1) by ring, off_even]; rfl

theorem off_high {i : ℤ} (hL : ¬ L i) : off L (i + 1) = off L i - 1 := by
  obtain ⟨s, rfl | rfl⟩ := even_or i
  · rw [off_even, off_odd, if_neg hL]; rfl
  · have : L (2 * s) := by by_contra h'; exact hL ((h.alt s).mpr h')
    rw [off_odd, if_pos this, show 2 * s + 1 + 1 = 2 * (s + 1) by ring, off_even]; rfl

/-- The height of an edge depends on its offset only. -/
theorem drop (i : ℤ) : P i - Q i = if off L i = 0 then (c : ℤ) else if off L i = 1 then c - b else b := by
  obtain ⟨s, rfl | rfl⟩ := even_or i
  · rw [off_even, if_pos rfl, h.drop_even]
  · rw [off_odd]
    by_cases hL : L (2 * s)
    · rw [if_pos hL, h.drop_low s hL]; norm_num
    · rw [if_neg hL, h.drop_high s hL]; norm_num

/-- The triangle `i` seen from its first edge. -/
theorem first (i : ℤ) : Ccw N (q i) (p i) (if L i then q (i + 1) else p (i + 1)) := by
  split_ifs with hL
  · exact (h.low i hL).2.2.rot.rot
  · exact (h.high i hL).2.2.rot.rot

/-- The triangle `i` seen from its last edge. -/
theorem last (i : ℤ) : Ccw N (p (i + 1)) (q (i + 1)) (if L i then q i else p i) := by
  split_ifs with hL
  · obtain ⟨h1, -, h3⟩ := h.low i hL; rw [h1]; exact h3
  · obtain ⟨h1, -, h3⟩ := h.high i hL; rw [h1]; exact h3.rot

theorem face_last (i : ℤ) : N.faceOf (p (i + 1)) (q (i + 1)) = N.faceOf (q i) (p i) := by
  by_cases hL : L i
  · obtain ⟨h1, -, h3⟩ := h.low i hL; rw [h1, h3.rot.rot.faceOf_rot]
  · obtain ⟨h1, -, h3⟩ := h.high i hL; rw [h1, h3.faceOf_rot, h3.rot.rot.faceOf_rot]

theorem ne (i : ℤ) : p i ≠ q i := (h.first i).ne.symm

theorem perp_mul (i m : ℤ) : p (i + 2 * c * m) = p i := by
  have := per_mul (c := 2 * c) (g := p) (fun s => by push_cast; exact h.perp s) i m
  rw [← this]; congr 1; push_cast; ring

theorem perq_mul (i m : ℤ) : q (i + 2 * c * m) = q i := by
  have := per_mul (c := 2 * c) (g := q) (fun s => by push_cast; exact h.perq s) i m
  rw [← this]; congr 1; push_cast; ring

/-- Two edges with a common end are not the reverses of each other. -/
theorem not_flip_next (i : ℤ) : ¬ Flip p q i (i + 1) := by
  rintro ⟨h1, h2⟩
  by_cases hL : L i
  · rw [(h.low i hL).1] at h2; exact h.ne i h2.symm
  · rw [(h.high i hL).1] at h1; exact h.ne i h1

/-- **One step.** Reversed edges lead on to reversed edges, unless both third corners are on the lower path. -/
theorem step {i j : ℤ} (hf : Flip p q i (j + 1)) :
    (¬ (L i ∧ L j) → Flip p q (i + 1) j) ∧ (L i ∨ L j) ∧
      (if L i then q (i + 1) else p (i + 1)) = if L j then q j else p j := by
  have h1 := h.first i
  have h2 := h.last j
  rw [← hf.1, ← hf.2] at h2
  have h3 : (if L i then q (i + 1) else p (i + 1)) = if L j then q j else p j := h1.2.symm.trans h2.2
  have h4 : L i ∨ L j := by
    by_contra hcon
    push Not at hcon
    rw [if_neg hcon.1, if_neg hcon.2] at h3
    have h5 : N.faceOf (q i) (p i) = N.faceOf (q j) (p j) := by rw [← h.face_last j, hf.1, hf.2]
    obtain ⟨m, hm⟩ := h.uniq i j h5 (.inr (.inr (.inl h3)))
    refine h.not_flip_next i ?_
    rw [show j + 1 = i + 1 + 2 * c * m by linarith] at hf
    unfold Flip at hf ⊢
    rwa [h.perp_mul, h.perq_mul] at hf
  refine ⟨fun hn => ?_, h4, h3⟩
  by_cases a : L i <;> by_cases b : L j
  · exact absurd ⟨a, b⟩ hn
  · rw [if_pos a, if_neg b] at h3
    exact ⟨by rw [(h.low i a).1, hf.1, (h.high j b).1], h3⟩
  · rw [if_neg a, if_pos b] at h3
    exact ⟨h3, by rw [(h.high i a).1, hf.2, (h.low j b).1]⟩
  · exact absurd h4 (by tauto)

/-- **The stop.** Going on from a pair of reversed edges one comes to a pair whose next corners are both on the lower
path; the difference of the offsets does not change. -/
theorem exists_stop (hc : 0 < c) {i j : ℤ} (hf : Flip p q i j) : ∃ m : ℕ, Flip p q (i + m) (j - m) ∧ L (i + m) ∧
    L (j - m - 1) ∧ ∀ r : ℕ, r ≤ m → Flip p q (i + r) (j - r) ∧ off L (i + r) - off L (j - r) = off L i - off L j := by
  by_contra hcon
  push Not at hcon
  have key : ∀ m : ℕ, ∀ r : ℕ, r ≤ m → Flip p q (i + r) (j - r) ∧
      off L (i + r) - off L (j - r) = off L i - off L j := by
    intro m
    induction m with
    | zero => intro r hr; obtain rfl : r = 0 := by omega
              simpa using hf
    | succ m ih =>
      intro r hr
      rcases hr.lt_or_eq with h1 | rfl
      · exact ih r (by omega)
      · obtain ⟨h2, h3⟩ := ih m le_rfl
        have h4 : ¬ (L (i + m) ∧ L (j - m - 1)) := fun ⟨a, b⟩ => by
          obtain ⟨r, hr, h5⟩ := hcon m h2 a b
          exact h5 (ih r hr).1 (ih r hr).2
        have h2' : Flip p q (i + m) (j - m - 1 + 1) := by rwa [sub_add_cancel]
        obtain ⟨h5, h6, -⟩ := h.step h2'
        push_cast
        rw [show i + ((m : ℤ) + 1) = i + m + 1 by ring, show j - ((m : ℤ) + 1) = j - m - 1 by ring]
        refine ⟨h5 h4, ?_⟩
        rcases h6 with h6 | h6
        · have h7 : ¬ L (j - m - 1) := fun h' => h4 ⟨h6, h'⟩
          have a1 := h.off_low h6
          have a2 := h.off_high h7
          rw [sub_add_cancel] at a2; omega
        · have h7 : ¬ L (i + m) := fun h' => h4 ⟨h', h6⟩
          have a1 := h.off_high h7
          have a2 := h.off_low h6
          rw [sub_add_cancel] at a2; omega
  have hc2 : (0 : ℤ) < 2 * c := by omega
  have e1 := Int.emod_nonneg (j - i) hc2.ne'
  have e2 := Int.emod_add_mul_ediv (j - i) (2 * c)
  set d := (j - i) % (2 * c) with hd
  set m : ℕ := (d / 2).toNat with hm
  have hm' : (m : ℤ) = d / 2 := Int.toNat_of_nonneg (by omega)
  have hF := (key m m le_rfl).1
  rcases Int.emod_two_eq_zero_or_one d with h0 | h0
  · rw [show j - (m : ℤ) = i + m + 2 * c * ((j - i) / (2 * c)) by omega] at hF
    unfold Flip at hF
    rw [h.perp_mul, h.perq_mul] at hF
    exact h.ne _ hF.1
  · rw [show j - (m : ℤ) = i + m + 1 + 2 * c * ((j - i) / (2 * c)) by omega] at hF
    unfold Flip at hF
    rw [h.perp_mul, h.perq_mul] at hF
    exact h.not_flip_next _ hF

theorem off_eq (hc : 0 < c) {i j : ℤ} (hf : Flip p q i j) : off L i = off L j := by
  have key : ∀ {i j : ℤ}, Flip p q i j → off L i ≤ off L j := fun {i j} hf => by
    obtain ⟨m, -, h1, h2, h3⟩ := h.exists_stop hc hf
    have h4 := (h3 m le_rfl).2
    have a1 := h.off_low h1
    have a2 := h.off_low h2
    have a3 := off_bound (L := L) (i + m + 1)
    have a4 := off_bound (L := L) (j - m - 1)
    rw [sub_add_cancel] at a2
    omega
  exact le_antisymm (key hf) (key hf.symm)

/-- **Reversed edges are low:** the heights of their corresponding ends have the same sum, at most `2 l`. -/
theorem flip_sum (hc : 0 < c) {i j : ℤ} (hf : Flip p q i j) : P i + Q j = Q i + P j ∧ P i + Q j ≤ 2 * l := by
  have heq : ∀ {i j : ℤ}, Flip p q i j → P i + Q j = Q i + P j := fun {i j} hf => by
    have a := h.drop i
    rw [h.off_eq hc hf, ← h.drop j] at a
    linarith
  refine ⟨heq hf, ?_⟩
  obtain ⟨m, -, h1, h2, h3⟩ := h.exists_stop hc hf
  have hconst : ∀ r : ℕ, r ≤ m → P (i + r) + Q (j - r) = P i + Q j := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have k0 := ih (by omega)
      have f0 := (h3 r (by omega)).1
      have f1 := (h3 (r + 1) hr).1
      have g0 := heq f0
      have g1 := heq f1
      push_cast at f1 g1 ⊢
      rw [show i + ((r : ℤ) + 1) = i + r + 1 by ring, show j - ((r : ℤ) + 1) = j - r - 1 by ring] at *
      have f0' : Flip p q (i + r) (j - r - 1 + 1) := by rwa [sub_add_cancel]
      rcases (h.step f0').2.1 with hL | hL
      · have a1 := (h.low _ hL).2.1
        by_cases hL' : L (j - r - 1)
        · exfalso
          have := h.off_low hL
          have := h.off_low hL'
          have o1 := h.off_eq hc f0
          have o2 := h.off_eq hc f1
          rw [sub_add_cancel] at *; omega
        · have a2 := (h.high _ hL').2.1
          rw [sub_add_cancel] at a2; omega
      · have a2 := (h.low _ hL).2.1
        rw [sub_add_cancel] at a2
        by_cases hL' : L (i + r)
        · exfalso
          have := h.off_low hL
          have := h.off_low hL'
          have o1 := h.off_eq hc f0
          have o2 := h.off_eq hc f1
          rw [sub_add_cancel] at *; omega
        · have a1 := (h.high _ hL').2.1
          omega
  rw [← hconst m le_rfl]
  set i' := i + (m : ℤ)
  set j' := j - (m : ℤ)
  have o : off L i' = off L j' := h.off_eq hc (h3 m le_rfl).1
  have a1 : off L (i' + 1) = off L i' + 1 := h.off_low h1
  have a2 : off L (j' - 1 + 1) = off L (j' - 1) + 1 := h.off_low h2
  rw [sub_add_cancel] at a2
  have b1 := off_bound (L := L) (i' + 1)
  have b2 := off_bound (L := L) (j' - 1)
  have d1 := h.drop (i' + 1)
  have d2 := h.drop (j' - 1)
  have d3 := h.drop j'
  rw [show off L (i' + 1) = 1 by omega] at d1
  rw [show off L (j' - 1) = -1 by omega] at d2
  rw [show off L j' = 0 by omega] at d3
  norm_num at d1 d2 d3
  have e1 : P (i' + 1) = P i' := (h.low _ h1).2.1
  have e2 : P (j' - 1 + 1) = P (j' - 1) := (h.low _ h2).2.1
  rw [sub_add_cancel] at e2
  have l1 := h.le (i' + 1)
  have l2 := h.le (j' - 1)
  omega

/-- Two different triangles with the same face have a pair of reversed edges. -/
theorem exists_flip {i k : ℤ} (hne : ¬ 2 * (c : ℤ) ∣ k - i) (hf : N.faceOf (q i) (p i) = N.faceOf (q k) (p k)) :
    Flip p q i (k + 1) ∨ Flip p q (i + 1) k := by
  have hnot : ¬ (p i = p k ∨ p i = p (k + 1) ∨ p (i + 1) = p k ∨ p (i + 1) = p (k + 1)) :=
    fun h' => hne (h.uniq i k hf h')
  simp only [not_or] at hnot
  obtain ⟨n1, n2, n3, n4⟩ := hnot
  rcases (h.first i).same (h.first k) hf with ⟨a, b, -⟩ | ⟨a, b, -⟩ | ⟨a, b, d⟩
  · exact absurd b.symm n1
  · by_cases hL : L i
    · rw [if_pos hL] at b
      exact .inr ⟨by rw [(h.low i hL).1, a], b.symm⟩
    · rw [if_neg hL] at b; exact absurd b.symm n3
  · by_cases hL : L k
    · rw [if_pos hL] at d
      exact .inl ⟨d.symm, by rw [(h.low k hL).1, b]⟩
    · rw [if_neg hL] at d; exact absurd d.symm n2

omit h in
/-- `x`, at height `H`, is a corner of the triangle `i`. -/
def Corner (p q : ℤ → Fin n) (P Q : ℤ → ℤ) (i : ℤ) (x : Fin n) (H : ℤ) : Prop :=
  (x = p i ∧ H = P i) ∨ (x = q i ∧ H = Q i) ∨ (x = p (i + 1) ∧ H = P (i + 1)) ∨ (x = q (i + 1) ∧ H = Q (i + 1))

/-- **The fold is low.** If two different triangles of the row have the same face, the heights of corresponding corners
add up to at most `2 l`. -/
theorem sum_le (hc : 0 < c) {i k : ℤ} (hne : ¬ 2 * (c : ℤ) ∣ k - i) (hf : N.faceOf (q i) (p i) = N.faceOf (q k) (p k))
    {x : Fin n} {H H' : ℤ} (h1 : Corner p q P Q i x H) (h2 : Corner p q P Q k x H') : H + H' ≤ 2 * l := by
  have key : ∀ {i k : ℤ} {x : Fin n} {H H' : ℤ}, Flip p q i (k + 1) → Corner p q P Q i x H → Corner p q P Q k x H' →
      H + H' ≤ 2 * l := by
    intro i k x H H' hF h1 h2
    obtain ⟨s1, s2, s3⟩ := h.step hF
    obtain ⟨m1, m2⟩ := h.flip_sum hc hF
    have hfi := h.first i
    have d1 := hfi.ne
    have d2 := hfi.rot.ne
    have d3 := hfi.rot.rot.ne
    obtain ⟨f1, f2⟩ := hF
    have c1 : (x = p i ∧ H = P i) ∨ (x = q i ∧ H = Q i) ∨
        (x = (if L i then q (i + 1) else p (i + 1)) ∧ H = if L i then Q (i + 1) else P (i + 1)) := by
      by_cases hL : L i
      · obtain ⟨a1, a2, -⟩ := h.low i hL
        simp only [if_pos hL]
        rcases h1 with h1 | h1 | h1 | h1
        · exact .inl h1
        · exact .inr (.inl h1)
        · rw [a1, a2] at h1; exact .inl h1
        · exact .inr (.inr h1)
      · obtain ⟨a1, a2, -⟩ := h.high i hL
        simp only [if_neg hL]
        rcases h1 with h1 | h1 | h1 | h1
        · exact .inl h1
        · exact .inr (.inl h1)
        · exact .inr (.inr h1)
        · rw [a1, a2] at h1; exact .inr (.inl h1)
    have c2 : (x = q i ∧ H' = P (k + 1)) ∨ (x = p i ∧ H' = Q (k + 1)) ∨
        (x = (if L i then q (i + 1) else p (i + 1)) ∧ H' = if L k then Q k else P k) := by
      rw [s3, f1, f2]
      by_cases hL : L k
      · obtain ⟨a1, a2, -⟩ := h.low k hL
        simp only [if_pos hL]
        rcases h2 with h1 | h1 | h1 | h1
        · rw [← a1, ← a2] at h1; exact .inl h1
        · exact .inr (.inr h1)
        · exact .inl h1
        · exact .inr (.inl h1)
      · obtain ⟨a1, a2, -⟩ := h.high k hL
        simp only [if_neg hL]
        rcases h2 with h1 | h1 | h1 | h1
        · exact .inr (.inr h1)
        · rw [← a1, ← a2] at h1; exact .inr (.inl h1)
        · exact .inl h1
        · exact .inr (.inl h1)
    rcases c1 with ⟨x1, rfl⟩ | ⟨x1, rfl⟩ | ⟨x1, rfl⟩ <;> rcases c2 with ⟨x2, rfl⟩ | ⟨x2, rfl⟩ | ⟨x2, rfl⟩
    · exact absurd (x2.symm.trans x1) d1
    · exact m2
    · exact absurd (x1.symm.trans x2) d2
    · omega
    · exact absurd (x1.symm.trans x2) d1
    · exact absurd (x2.symm.trans x1) d3
    · exact absurd (x1.symm.trans x2) d3
    · exact absurd (x2.symm.trans x1) d2
    · by_cases a : L i <;> by_cases b : L k
      · rw [if_pos a, if_pos b]; have := h.le (i + 1); have := h.le k; omega
      · rw [if_pos a, if_neg b]; have := h.flip_sum hc (s1 (by tauto)); omega
      · rw [if_neg a, if_pos b]; exact (h.flip_sum hc (s1 (by tauto))).2
      · tauto
  rcases h.exists_flip hne hf with h3 | h3
  · exact key h3 h1 h2
  · rw [add_comm]; exact key h3.symm h2 h1

end Belt

end Chambers.Grow
