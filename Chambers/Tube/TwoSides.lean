import Chambers.Tube.Edge

/-!
# The two sides of a tube (spec notes/g1-specs/2026-12-16-converse-r1.md, §3)

A tube of period `(c − b, b)`, `b < c`, `3 ≤ c`, sign 1 and length `T > c`. The walk `ring` runs through the lattice
points with heights in `(0, c]`. It has winding 1 on a set of faces, its low side, and 0 off it: a triangle of the tube is
on the low side exactly when its highest corner has height at most `c` (`exists_low`). -/

namespace Chambers

open Classical Tube Net NetTube Grow Chambers.Disc

variable {n : ℕ} {N : Net n} {T c b : ℕ}

namespace NetTube

/-- The vertex map by columns: the lattice point `(x, y)` is in the column `x + y`. -/
def col (Z : NetTube N (Strip.per c b) T 1) (s y : ℤ) : Fin n := Z.φ (s - y, y)

theorem ht_eq (s y : ℤ) : ht c b s y = height (Strip.per c b) (s - y, y) := by
  simp only [ht, height, Strip.per]; ring

/-- The walk through the lattice points with heights in `(0, c]`. -/
def ring (Z : NetTube N (Strip.per c b) T 1) : ℤ → Fin n := path Z.col (win c b c)

variable (Z : NetTube N (Strip.per c b) T 1)

theorem col_inj {s y s' y' : ℤ} (h1 : 0 < ht c b s y) (h2 : ht c b s y < T) (h3 : 0 < ht c b s' y')
    (h4 : ht c b s' y' < T) (h : Z.col s y = Z.col s' y') : ∃ k : ℤ, s = s' + k * c ∧ y = y' + k * b := by
  rw [ht_eq] at h1 h2 h3 h4
  obtain ⟨k, hk⟩ := Z.inner_inj h1 h2 h3 h4 h
  simp only [Strip.per, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq] at hk
  exact ⟨k, by linarith [hk.1, hk.2], hk.2⟩

theorem col_per (s y k : ℤ) : Z.col (s + k * c) (y + k * b) = Z.col s y := by
  have := Z.periodic_mul (s - y, y) k
  rw [← col] at this
  rw [← this, col]; congr 1
  ext <;> simp only [Strip.per, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] <;> ring

variable (hb : b < c) (hc : 3 ≤ c) (hT : c < T)
include hc

theorem ring_ht (s : ℤ) : 0 < ht c b s (win c b c s) ∧ ht c b s (win c b c s) ≤ c := by
  have := ht_win (b := b) (by omega : 0 < c) c s
  constructor <;> omega

include hb hT

/-- An edge of the tube from a column to the next one has the image of a step of the ring only as that step. -/
theorem ring_step {s y e t : ℤ} (he : e = 0 ∨ e = 1) (h0 : 0 < ht c b s y ∨ 0 < ht c b (s + 1) (y + e))
    (h1 : ht c b s y < T ∨ ht c b (s + 1) (y + e) < T) (k1 : Z.col s y = Z.ring t)
    (k2 : Z.col (s + 1) (y + e) = Z.ring (t + 1)) :
    ∃ k : ℤ, s = t + k * c ∧ win c b c s = y ∧ win c b c (s + 1) = y + e := by
  have hc0 : 0 < c := by omega
  obtain ⟨a1, a2⟩ := ring_ht (b := b) hc t
  obtain ⟨b1, b2⟩ := ring_ht (b := b) hc (t + 1)
  have hst := win_stair hc0 hb.le (c : ℤ)
  obtain ⟨e', he', hw⟩ : ∃ e', (e' = 0 ∨ e' = 1) ∧ win c b c (t + 1) = win c b c t + e' := by
    rcases hst.step t with h | h
    · exact ⟨0, .inl rfl, by omega⟩
    · exact ⟨1, .inr rfl, h⟩
  have dir : ∀ e : ℤ, e = 0 ∨ e = 1 → ((1 - e, e) : ℤ × ℤ) ∈ dirs := by rintro e (rfl | rfl) <;> simp
  have pt : ∀ s y e : ℤ, ((s - y, y) : ℤ × ℤ) + (1 - e, e) = (s + 1 - (y + e), y + e) := fun s y e => by
    ext <;> simp only [Prod.mk_add_mk]; ring
  rw [hw] at b1 b2
  obtain ⟨hve, k, hk⟩ := Z.edge_inner (p := (s - y, y)) (q := (t - win c b c t, win c b c t)) (dir e he) (dir e' he')
    (by rw [pt, ← ht_eq, ← ht_eq]; exact h0) (by rw [pt, ← ht_eq, ← ht_eq]; exact h1) (by rw [← ht_eq]; exact a1)
    (by rw [← ht_eq]; omega) (by rw [pt, ← ht_eq]; exact b1) (by rw [pt, ← ht_eq]; omega) k1
    (by rw [pt, pt, ← hw]; exact k2)
  simp only [Prod.mk.injEq] at hve
  simp only [Strip.per, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq] at hk
  have es : s = t + k * c := by linarith [hk.1, hk.2]
  refine ⟨k, es, ?_, ?_⟩
  · rw [es, hst.per_mul, hk.2]
  · rw [es, show t + k * (c : ℤ) + 1 = t + 1 + k * c by ring, hst.per_mul, hw, hk.2, hve.2]; ring

/-- The ring runs over none of its edges both ways. -/
theorem ring_oneway {s y e t : ℤ} (he : e = 0 ∨ e = 1) (h0 : 0 < ht c b s y ∨ 0 < ht c b (s + 1) (y + e))
    (h1 : ht c b s y < T ∨ ht c b (s + 1) (y + e) < T) (k1 : Z.col s y = Z.ring (t + 1))
    (k2 : Z.col (s + 1) (y + e) = Z.ring t) : False := by
  have hc0 : 0 < c := by omega
  obtain ⟨a1, a2⟩ := ring_ht (b := b) hc t
  obtain ⟨b1, b2⟩ := ring_ht (b := b) hc (t + 1)
  obtain ⟨e', he', hw⟩ : ∃ e', (e' = 0 ∨ e' = 1) ∧ win c b c (t + 1) = win c b c t + e' := by
    rcases (win_stair hc0 hb.le (c : ℤ)).step t with h | h
    · exact ⟨0, .inl rfl, by omega⟩
    · exact ⟨1, .inr rfl, h⟩
  have dir : ∀ e : ℤ, e = 0 ∨ e = 1 → ((1 - e, e) : ℤ × ℤ) ∈ dirs := by rintro e (rfl | rfl) <;> simp
  have pt : ∀ s y e : ℤ, ((s - y, y) : ℤ × ℤ) + (1 - e, e) = (s + 1 - (y + e), y + e) := fun s y e => by
    ext <;> simp only [Prod.mk_add_mk]; ring
  have pt' : ((t + 1 - win c b c (t + 1), win c b c (t + 1)) : ℤ × ℤ) + -(1 - e', e') = (t - win c b c t, win c b c t) := by
    rw [hw]; ext <;> simp only [Prod.neg_mk, Prod.mk_add_mk] <;> ring
  obtain ⟨hve, -⟩ := Z.edge_inner (p := (s - y, y)) (q := (t + 1 - win c b c (t + 1), win c b c (t + 1))) (dir e he)
    (neg_mem (dir e' he'))
    (by rw [pt, ← ht_eq, ← ht_eq]; exact h0) (by rw [pt, ← ht_eq, ← ht_eq]; exact h1) (by rw [← ht_eq]; exact b1)
    (by rw [← ht_eq]; omega) (by rw [pt', ← ht_eq]; exact a1) (by rw [pt', ← ht_eq]; omega) k1
    (by rw [pt, pt']; exact k2)
  simp only [Prod.neg_mk, Prod.mk.injEq] at hve
  omega

omit hT in
theorem ring_per (s : ℤ) : Z.ring (s + c) = Z.ring s := (Z.dev hb.le).path_per (by omega) hb.le c s

/-- The chain of the ring on an edge of the tube from a column to the next one. -/
theorem ring_chain {s y e : ℤ} (he : e = 0 ∨ e = 1) (h0 : 0 < ht c b s y ∨ 0 < ht c b (s + 1) (y + e))
    (h1 : ht c b s y < T ∨ ht c b (s + 1) (y + e) < T) :
    Net.walkChain (row c Z.ring) (Z.col s y, Z.col (s + 1) (y + e)) =
      if win c b c s = y ∧ win c b c (s + 1) = y + e then 1 else 0 := by
  have hc0 : 0 < c := by omega
  rw [walkChain_row (Z.ring_per hb hc)]
  have hrev : ∀ i : ℤ, (Z.col s y, Z.col (s + 1) (y + e)) ≠ (Z.ring (i + 1), Z.ring i) := fun i h => by
    rw [Prod.mk.injEq] at h
    exact Z.ring_oneway hb hc hT he h0 h1 h.1 h.2
  have hfor : ∀ i : ℤ, (Z.col s y, Z.col (s + 1) (y + e)) = (Z.ring i, Z.ring (i + 1)) ↔
      (win c b c s = y ∧ win c b c (s + 1) = y + e) ∧ ∃ k : ℤ, s = i + k * c := by
    intro i
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨k1, k2⟩
      obtain ⟨k, k3, k4, k5⟩ := Z.ring_step hb hc hT he h0 h1 k1 k2
      exact ⟨⟨k4, k5⟩, k, k3⟩
    · rintro ⟨⟨k4, k5⟩, k, rfl⟩
      have hm := per_mul (g := Z.ring) (Z.ring_per hb hc)
      constructor
      · rw [← hm i k, ← k4]; rfl
      · rw [← hm (i + 1) k, show i + 1 + k * (c : ℤ) = i + k * c + 1 by ring, ← k5]; rfl
  simp only [edgeVec, hrev, if_false, sub_zero, hfor]
  split_ifs with h
  · simp only [h, true_and]
    have hc' : (c : ℤ) ≠ 0 := by omega
    have r1 := Int.emod_nonneg s hc'
    have r2 := Int.emod_lt_of_pos s (by omega : (0 : ℤ) < c)
    have r3 := Int.emod_add_mul_ediv s c
    rw [Finset.sum_eq_single (s % c).toNat]
    · rw [if_pos ⟨s / c, by rw [Int.toNat_of_nonneg r1]; linarith⟩]
    · intro j hj hne
      rw [if_neg]
      rintro ⟨k, hk⟩
      apply hne
      have hj' := Finset.mem_range.mp hj
      have : s % c = j := by
        rw [hk, Int.add_mul_emod_self_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
      omega
    · intro h'; exact absurd (Finset.mem_range.mpr (by omega)) h'
  · simp [h]

/-- The chain of the ring vanishes on the edges inside a column. -/
theorem ring_chain_col {s y : ℤ} (h0 : 0 < ht c b s y) (h1 : ht c b s (y + 1) < T) :
    Net.walkChain (row c Z.ring) (Z.col s y, Z.col s (y + 1)) = 0 := by
  have hc0 : 0 < c := by omega
  rw [walkChain_row (Z.ring_per hb hc)]
  have dir : ∀ e : ℤ, e = 0 ∨ e = 1 → ((1 - e, e) : ℤ × ℤ) ∈ dirs := by rintro e (rfl | rfl) <;> simp
  have pt : ((s - y, y) : ℤ × ℤ) + (-1, 1) = (s - (y + 1), y + 1) := by
    ext <;> simp only [Prod.mk_add_mk]; ring
  have key : ∀ i : ℤ, (Z.col s y, Z.col s (y + 1)) ≠ (Z.ring i, Z.ring (i + 1)) ∧
      (Z.col s y, Z.col s (y + 1)) ≠ (Z.ring (i + 1), Z.ring i) := by
    intro t
    obtain ⟨a1, a2⟩ := ring_ht (b := b) hc t
    obtain ⟨b1, b2⟩ := ring_ht (b := b) hc (t + 1)
    obtain ⟨e', he', hw⟩ : ∃ e', (e' = 0 ∨ e' = 1) ∧ win c b c (t + 1) = win c b c t + e' := by
      rcases (win_stair hc0 hb.le (c : ℤ)).step t with h | h
      · exact ⟨0, .inl rfl, by omega⟩
      · exact ⟨1, .inr rfl, h⟩
    have q1 : ((t - win c b c t, win c b c t) : ℤ × ℤ) + (1 - e', e') = (t + 1 - win c b c (t + 1), win c b c (t + 1)) := by
      rw [hw]; ext <;> simp only [Prod.mk_add_mk]; ring
    have q2 : ((t + 1 - win c b c (t + 1), win c b c (t + 1)) : ℤ × ℤ) + -(1 - e', e') = (t - win c b c t, win c b c t) := by
      rw [← q1]; abel
    constructor <;> intro h <;> rw [Prod.mk.injEq] at h
    · obtain ⟨hve, -⟩ := Z.edge_inner (p := (s - y, y)) (v := (-1, 1)) (q := (t - win c b c t, win c b c t)) (by simp)
        (dir e' he') (.inl (by rw [← ht_eq]; exact h0)) (.inr (by rw [pt, ← ht_eq]; exact h1)) (by rw [← ht_eq]; exact a1)
        (by rw [← ht_eq]; omega) (by rw [q1, ← ht_eq]; exact b1) (by rw [q1, ← ht_eq]; omega) h.1
        (by rw [pt, q1]; exact h.2)
      simp only [Prod.mk.injEq] at hve; omega
    · obtain ⟨hve, -⟩ := Z.edge_inner (p := (s - y, y)) (v := (-1, 1)) (q := (t + 1 - win c b c (t + 1), win c b c (t + 1)))
        (by simp) (neg_mem (dir e' he')) (.inl (by rw [← ht_eq]; exact h0)) (.inr (by rw [pt, ← ht_eq]; exact h1))
        (by rw [← ht_eq]; exact b1) (by rw [← ht_eq]; omega) (by rw [q2, ← ht_eq]; exact a1) (by rw [q2, ← ht_eq]; omega) h.1
        (by rw [pt, q2]; exact h.2)
      simp only [Prod.neg_mk, Prod.mk.injEq] at hve; omega
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [edgeVec, if_neg (key i).1, if_neg (key i).2, sub_zero]

/-- The values of a winding function of the ring on the triangles of the tube. -/
theorem sides {Q : Tri n → ℤ} (hQ : N.IsWinding (row c Z.ring) Q) : ∃ q, ∀ t s y, 0 < ht c b s y → ht c b s y < T + c →
    Q (rungFace N Z.col (t, s, y)) = if ht c b s y ≤ c then q else q - 1 := by
  have hc0 : 0 < c := by omega
  have hb' : (b : ℤ) < c := by exact_mod_cast hb
  have hT' : (c : ℤ) < T := by exact_mod_cast hT
  have hd : Dev N c b Z.col 0 (T + c - 1) := Z.dev hb.le
  have inw : ∀ {s y : ℤ}, win c b c s = y ↔ 0 < ht c b s y ∧ ht c b s y ≤ c := fun {s y} =>
    ⟨fun h => h ▸ ring_ht hc s, fun h => win_eq hc0 (by omega) h.2⟩
  -- the two triangles of a rung
  have e1 : ∀ s y, 0 < ht c b s y → ht c b s y < T + c →
      Q (rungFace N Z.col (true, s, y)) = Q (rungFace N Z.col (false, s, y)) := by
    intro s y h1 h2
    obtain ⟨r1, r2⟩ := hd.rung s y h1 (by omega)
    have k := R180.winding_differences hQ r2.rot.1
    rw [Z.ring_chain_col hb hc hT h1 (by rw [ht_succ]; omega), r2.faceOf_rot, ← r1.rot.rot.faceOf_rot,
      ← r1.rot.rot.rot.faceOf_rot] at k
    simp only [rungFace]
    rw [← r1.faceOf_rot, ← r1.rot.faceOf_rot] at *
    linarith
  set F : ℤ → ℤ → ℤ := fun s y => Q (rungFace N Z.col (true, s, y)) + if ht c b s y ≤ c then 0 else 1 with hF
  -- across the two edges that go from a column to the next one
  have e2 : ∀ s y, 0 < ht c b s y → ht c b (s + 1) y < T + c → F (s + 1) y = F s y := by
    intro s y h1 h2
    rw [ht_right] at h2
    obtain ⟨r1, -⟩ := hd.rung s y h1 (by omega)
    obtain ⟨-, r2⟩ := hd.rung (s + 1) y (by rw [ht_right]; omega) (by rw [ht_right]; omega)
    rw [add_sub_cancel_right] at r2
    have k := R180.winding_differences hQ r1.1
    rw [Z.ring_chain hb hc hT (.inr rfl) (.inl h1) (.inr (by rw [ht_succ, ht_right]; omega)), r2.rot.rot.faceOf_rot.symm] at k
    have k2 := e1 (s + 1) y (by rw [ht_right]; omega) (by rw [ht_right]; omega)
    simp only [hF, rungFace, add_sub_cancel_right] at k2 ⊢
    rw [k2, ht_right]
    simp only [inw, ht_succ, ht_right] at k
    split_ifs at k ⊢ <;> omega
  have e3 : ∀ s y, 0 < ht c b (s + 1) (y + 1) → ht c b s y < T + c → F (s + 1) (y + 1) = F s y := by
    intro s y h1 h2
    rw [ht_succ, ht_right] at h1
    obtain ⟨r1, -⟩ := hd.rung s y (by omega) (by omega)
    obtain ⟨-, r2⟩ := hd.rung (s + 1) (y + 1) (by rw [ht_succ, ht_right]; omega) (by rw [ht_succ, ht_right]; omega)
    rw [add_sub_cancel_right] at r2
    have k := R180.winding_differences hQ r2.1
    have hch := Z.ring_chain hb hc hT (s := s) (y := y + 1) (e := 0) (.inl rfl) (.inr (by rw [add_zero, ht_succ, ht_right]; omega))
      (.inl (by rw [ht_succ]; omega))
    rw [add_zero] at hch
    rw [hch, r1.faceOf_rot] at k
    have k2 := e1 (s + 1) (y + 1) (by rw [ht_succ, ht_right]; omega) (by rw [ht_succ, ht_right]; omega)
    simp only [hF, rungFace, add_sub_cancel_right] at k2 ⊢
    rw [k2, ht_succ, ht_right]
    simp only [inw, ht_succ, ht_right] at k
    split_ifs at k ⊢ <;> omega
  -- along a window path
  have path_const : ∀ m : ℤ, c ≤ m → m < T + c → ∀ s, F s (win c b m s) = F 0 (win c b m 0) := by
    intro m h1 h2
    have step : ∀ s, F (s + 1) (win c b m (s + 1)) = F s (win c b m s) := by
      intro s
      obtain ⟨a1, a2⟩ := ht_win (b := b) hc0 m s
      obtain ⟨b1, b2⟩ := ht_win (b := b) hc0 m (s + 1)
      rcases (win_stair hc0 hb.le m).step s with h | h <;> rw [h] at b1 b2 ⊢
      · exact e2 _ _ (by omega) (by omega)
      · exact e3 _ _ (by omega) (by omega)
    intro s
    induction s using Int.induction_on with
    | zero => rfl
    | succ s ih => rw [step, ih]
    | pred s ih => rw [← ih, ← step (-(s : ℤ) - 1), sub_add_cancel]
  -- from a window path to the next one
  have next_const : ∀ k : ℕ, (c : ℤ) + k < T + c → F 0 (win c b (c + k) 0) = F 0 (win c b c 0) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      push_cast at hk ⊢
      rw [← ih (by omega)]
      by_cases hex : ∃ s y, ht c b s y = c + k + 1
      · obtain ⟨s, y, hs⟩ := hex
        have w1 : win c b (c + (k + 1)) s = y := win_eq hc0 (by omega) (by omega)
        have w2 : win c b (c + k) (s + 1) = y + 1 :=
          win_eq hc0 (by rw [ht_succ, ht_right]; omega) (by rw [ht_succ, ht_right]; omega)
        rw [← path_const _ (by omega) (by omega) s, w1, ← path_const (c + k) (by omega) (by omega) (s + 1), w2]
        exact (e3 s y (by rw [ht_succ, ht_right]; omega) (by omega)).symm
      · obtain ⟨a1, a2⟩ := ht_win (b := b) hc0 (c + (k + 1)) 0
        have hne : ht c b 0 (win c b (c + (k + 1)) 0) ≠ c + k + 1 := fun h => hex ⟨_, _, h⟩
        rw [win_eq hc0 (m := c + k) (s := 0) (y := win c b (c + (k + 1)) 0) (by omega) (by omega)]
  have all : ∀ s y, 0 < ht c b s y → ht c b s y < T + c → F s y = F 0 (win c b c 0) := by
    intro s y h1 h2
    obtain ⟨k, hk⟩ : ∃ k : ℕ, max (c : ℤ) (ht c b s y) = c + k := ⟨(max (c : ℤ) (ht c b s y) - c).toNat, by omega⟩
    have e : win c b (c + k) s = y := win_eq hc0 (by omega) (by omega)
    rw [← next_const k (by omega), ← path_const (c + k) (by omega) (by omega) s, e]
  refine ⟨F 0 (win c b c 0), fun t s y h1 h2 => ?_⟩
  have k := all s y h1 h2
  have k' : Q (rungFace N Z.col (t, s, y)) = Q (rungFace N Z.col (true, s, y)) := by
    cases t
    · exact (e1 s y h1 h2).symm
    · rfl
  rw [k', ← k]
  simp only [hF]
  split_ifs <;> ring

end NetTube

end Chambers
