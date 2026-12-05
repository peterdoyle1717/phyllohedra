import Chambers.RowChain

/-!
# Caps

A band witness carries the lanes and the sweep times of a witness of no retreat, without the condition that the lanes
do not cross. Around a vertex `v`, the gaps of the bands at `v` get even keys and the ports of the passages at `v` odd
keys, in one circular order. The time-`t` bit of a gap, whether its time is at most `t`, changes across a port exactly
when the port's passage is in row `t`, and is unchanged between consecutive bands (the flip lemma). If every turn of
every row is a cap, and the bits of the caps at a vertex never go from `0` to `1` as the row grows, the lanes do not
cross (the Cap Lemma).
-/

namespace Chambers

variable {n : ℕ}

namespace EdgeSweep

variable {N : Net n} {c : ℕ} (S : EdgeSweep N c)

/-- The fields of the committed `NRWitness σ` other than `noncross`. -/
structure BandWitness (σ : ℤ) where
  lane : S.Pass → ℕ
  tauF : Tri n → ℕ
  tauG : Fin n → Fin n → ℕ → ℕ
  lane_lt : ∀ p, lane p < S.passCount p.edge.1 p.edge.2
  lane_inj : ∀ p q, p.edge = q.edge → lane p = lane q → p = q
  tau_face : ∀ f ∈ N.faces, ∀ t : Fin (S.T + 1), (S.coveredBefore t f ↔ tauF f ≤ (t : ℕ))
  tau_left : ∀ f ∈ N.faces, ∀ a b, a < b → (a, b) ∈ f.dirEdges → tauG a b 0 = tauF f
  tau_right : ∀ f ∈ N.faces, ∀ a b, a < b → (b, a) ∈ f.dirEdges → tauG a b (S.passCount a b) = tauF f
  tau_lane : ∀ p, tauG p.edge.1 p.edge.2 (inGap σ p (lane p)) = (p.1.1 : ℕ) ∧
    tauG p.edge.1 p.edge.2 (outGap σ p (lane p)) = (p.1.1 : ℕ) + 1

variable {S}

/-- A band witness whose lanes do not cross is a witness. -/
def BandWitness.toNRWitness {σ : ℤ} (w : S.BandWitness σ) (h : S.Noncross w.lane) : S.NRWitness σ :=
  { w with noncross := h }

variable (S)

/-- The key of gap `k` of the band `{v, x}` around `v`: the even number `2 (nbrPos v x · M + j)`, `M = c (T + 1) + 1`,
with `j = passCount − k` if `v < x` and `j = k` otherwise (keys descend with the lane when `v < x`, as in `portKey`).
For `k ≤ passCount` it lies next to the odd keys `2 * portKey + 1` of the lanes beside gap `k`, where there are such
lanes. -/
def gapKey (v x : Fin n) (k : ℕ) : ℕ :=
  2 * (N.nbrPos v x * (c * (S.T + 1) + 1) + (if v < x then S.passCount (min v x) (max v x) - k else k))

/-- The gap beside lane `ℓ` of the band `{v, w}` around `v`: on the side of the larger keys if `up`, else the
smaller. -/
def sideGap (v w : Fin n) (ℓ : ℕ) (up : Bool) : ℕ := if decide (v < w) = up then ℓ else ℓ + 1

/-- G3: the turn `p` (arriving at `v = p.dst`, leaving by `nextPass p`) is a `κ`-cap: one of the two arcs of the
circle of keys at `v` between its two ports (`inside`: the keys strictly between them) holds no port of another
passage of row `p.1.1` at `v`, and `κ` is the time-`p.1.1` bit of the gap beside `p` on that arc's side. -/
def IsCap {σ : ℤ} (w : S.BandWitness σ) (p : S.Pass) (κ : Bool) : Prop :=
  let v := p.dst
  let a := S.portKey w.lane v p
  let b := S.portKey w.lane v (S.nextPass p)
  ∃ inside : Bool,
    (∀ q : S.Pass, q.1.1 = p.1.1 → (q.src = v ∨ q.dst = v) → q ≠ p → q ≠ S.nextPass p →
      decide (min a b < S.portKey w.lane v q ∧ S.portKey w.lane v q < max a b) ≠ inside) ∧
    κ = decide (w.tauG p.edge.1 p.edge.2 (sideGap p.dst p.src (w.lane p) (inside == decide (a < b))) ≤ (p.1.1 : ℕ))

/-- The gap of the band `{v, x}` with rank `j` in the order of the keys around `v`: `gapKey v x k` is
`2 (nbrPos v x · M + gapAt v x k)`, and `gapAt v x` is its own inverse on `[0, passCount]`. -/
private def gapAt (v x : Fin n) (j : ℕ) : ℕ := if v < x then S.passCount (min v x) (max v x) - j else j

variable {S}

/-! ## Keys around a vertex -/

private theorem of_decide_ne_false {P : Prop} [Decidable P] (h : decide P ≠ false) : P := by
  by_contra hP
  exact h (decide_eq_false hP)

private theorem not_of_decide_ne_true {P : Prop} [Decidable P] (h : decide P ≠ true) : ¬ P :=
  fun hP => h (decide_eq_true hP)

private theorem decide_eq_of_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    decide P = decide Q := by
  by_cases hP : P
  · rw [decide_eq_true hP, decide_eq_true (h.mp hP)]
  · rw [decide_eq_false hP, decide_eq_false (fun hQ => hP (h.mpr hQ))]

private theorem iff_of_decide_eq {P Q : Prop} [Decidable P] [Decidable Q] (h : decide P = decide Q) : P ↔ Q :=
  ⟨fun hP => of_decide_eq_true (h ▸ decide_eq_true hP), fun hQ => of_decide_eq_true (h ▸ decide_eq_true hQ)⟩

/-- Times `T` and `T + 1`, in either order, lie on different sides of `t` exactly when `T = t`. -/
private theorem flip_iff {a b t T : ℕ} (h : (a = T ∧ b = T + 1) ∨ (a = T + 1 ∧ b = T)) :
    (decide (a ≤ t) ≠ decide (b ≤ t)) ↔ T = t := by
  constructor
  · intro hne
    by_contra hT
    exact hne (decide_eq_of_iff (by omega))
  · intro hT hdec
    have hab := iff_of_decide_eq hdec
    omega

private theorem eq_of_min_max {v a b : Fin n} (h1 : min v a = min v b) (h2 : max v a = max v b) : a = b := by
  rcases le_total v a with ha | ha <;> rcases le_total v b with hb | hb
  · rwa [max_eq_right ha, max_eq_right hb] at h2
  · rw [min_eq_left ha, min_eq_right hb] at h1
    rw [max_eq_right ha, max_eq_left hb] at h2
    exact h2.trans h1
  · rw [min_eq_right ha, min_eq_left hb] at h1
    rw [max_eq_left ha, max_eq_right hb] at h2
    exact h1.trans h2
  · rwa [min_eq_right ha, min_eq_right hb] at h1

/-- A passage with an end at `v` runs along an edge `{v, x}`. -/
private theorem exists_other (π : S.Pass) {v : Fin n} (hv : π.src = v ∨ π.dst = v) :
    ∃ x, π.edge = (min v x, max v x) := by
  rcases hv with h | h
  · exact ⟨π.dst, by rw [Pass.edge, h]⟩
  · exact ⟨π.src, by rw [Pass.edge, h, min_comm π.src v, max_comm π.src v]⟩

/-- The end other than `v` of a passage along `{v, x}` is `x`. -/
private theorem other_eq {π : S.Pass} {v x : Fin n} (h : π.edge = (min v x, max v x)) :
    (if π.src = v then π.dst else π.src) = x := by
  have hend := π.end_of_edge h
  simp only [Pass.edge, Prod.mk.injEq] at h
  split_ifs with hs
  · rw [hs] at h
    exact eq_of_min_max h.1 h.2
  · have hd : π.dst = v := hend.resolve_left hs
    rw [hd, min_comm π.src v, max_comm π.src v] at h
    exact eq_of_min_max h.1 h.2

private theorem mem_dirEdges_of_edge (hS : S.ValidFamily) {π : S.Pass} {v x : Fin n}
    (h : π.edge = (min v x, max v x)) : (v, x) ∈ dirEdges N.faces := by
  have hx := other_eq h
  have hm := Pass.mem_dirEdges hS π
  split_ifs at hx with hs
  · rw [hs, hx] at hm
    exact hm
  · have hd : π.dst = v := (π.end_of_edge h).resolve_left hs
    rw [hd, hx] at hm
    exact N.dirEdges_symm _ hm

/-- The port key at `v` of a passage along `{v, x}`. -/
private theorem portKey_of_edge (lane : S.Pass → ℕ) {π : S.Pass} {v x : Fin n}
    (h : π.edge = (min v x, max v x)) :
    S.portKey lane v π = N.nbrPos v x * (c * (S.T + 1) + 1) +
      (if v < x then S.passCount (min v x) (max v x) - 1 - lane π else lane π) := by
  simp only [portKey, other_eq h]

private theorem passCount_lt (a b : Fin n) : S.passCount a b < c * (S.T + 1) + 1 := by
  have h : S.passCount a b ≤ Fintype.card (Fin (S.T + 1) × Fin c) :=
    (Finset.card_le_univ _).trans (Fintype.card_subtype_le _)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm] at h
  omega

private theorem mul_add_lt {i i' j M : ℕ} (hj : j < M) (h : i < i') : i * M + j < i' * M := by
  have h' : (i + 1) * M ≤ i' * M := Nat.mul_le_mul h (le_refl M)
  rw [Nat.add_mul, Nat.one_mul] at h'
  omega

private theorem lex_of_le {i i' j j' M : ℕ} (hj' : j' < M) (h : i * M + j ≤ i' * M + j') :
    i < i' ∨ (i = i' ∧ j ≤ j') := by
  rcases lt_trichotomy i i' with h1 | h1 | h1
  · exact Or.inl h1
  · subst h1
    exact Or.inr ⟨rfl, by omega⟩
  · have := mul_add_lt hj' h1
    exact absurd h (by omega)

private theorem eq_of_mul_add_eq {i i' j j' M : ℕ} (hj : j < M) (hj' : j' < M)
    (h : i * M + j = i' * M + j') : i = i' ∧ j = j' := by
  rcases lex_of_le hj' h.le with h1 | ⟨h1, -⟩
  · have := mul_add_lt hj h1
    exact absurd h (by omega)
  · subst h1
    exact ⟨rfl, by omega⟩

/-- The lanes of a band fill `[0, n_e)`. -/
private theorem BandWitness.exists_lane {σ : ℤ} (w : S.BandWitness σ) {a b : Fin n} {k : ℕ}
    (hk : k < S.passCount a b) : ∃ p : S.Pass, p.edge = (a, b) ∧ w.lane p = k := by
  classical
  have hmem : ∀ p : S.Pass, p ∈ Finset.univ.filter (fun p : S.Pass => p.edge = (a, b)) ↔ p.edge = (a, b) := by
    intro p
    simp
  have hinj : Set.InjOn w.lane (Finset.univ.filter fun p : S.Pass => p.edge = (a, b)) := by
    intro p hp q hq hpq
    have hp' := (hmem p).mp hp
    have hq' := (hmem q).mp hq
    exact w.lane_inj p q (hp'.trans hq'.symm) hpq
  have hsub : (Finset.univ.filter fun p : S.Pass => p.edge = (a, b)).image w.lane ⊆
      Finset.range (S.passCount a b) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have hp' := (hmem p).mp hp
    have := w.lane_lt p
    rw [hp'] at this
    exact Finset.mem_range.mpr this
  have hcard : ((Finset.univ.filter fun p : S.Pass => p.edge = (a, b)).image w.lane).card = S.passCount a b := by
    rw [Finset.card_image_of_injOn hinj]
    rfl
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
  have hk' : k ∈ (Finset.univ.filter fun p : S.Pass => p.edge = (a, b)).image w.lane := by
    rw [heq]
    exact Finset.mem_range.mpr hk
  obtain ⟨p, hp, hpk⟩ := Finset.mem_image.mp hk'
  exact ⟨p, (hmem p).mp hp, hpk⟩

/-- The two gaps beside the lane of a passage of row `t` have times `t` and `t + 1`. -/
private theorem BandWitness.gap_times {σ : ℤ} (w : S.BandWitness σ) (p : S.Pass) :
    (w.tauG p.edge.1 p.edge.2 (w.lane p) = p.1.1 ∨ w.tauG p.edge.1 p.edge.2 (w.lane p) = (p.1.1 : ℕ) + 1) ∧
      (w.tauG p.edge.1 p.edge.2 (w.lane p + 1) = p.1.1 ∨
        w.tauG p.edge.1 p.edge.2 (w.lane p + 1) = (p.1.1 : ℕ) + 1) := by
  obtain ⟨h1, h2⟩ := w.tau_lane p
  unfold inGap at h1
  unfold outGap at h2
  split_ifs at h1 h2
  · exact ⟨Or.inr h2, Or.inl h1⟩
  · exact ⟨Or.inl h1, Or.inr h2⟩

private theorem BandWitness.lane_lt' {σ : ℤ} (w : S.BandWitness σ) {π : S.Pass} {v x : Fin n}
    (h : π.edge = (min v x, max v x)) : w.lane π < S.passCount (min v x) (max v x) := by
  have := w.lane_lt π
  rw [h] at this
  exact this

/-- G2 at a port: the time-`t` bits of the two gaps beside a lane differ iff the lane's row is `t`. -/
theorem BandWitness.port_flip {σ : ℤ} (w : S.BandWitness σ) (p : S.Pass) (t : ℕ) :
    (decide (w.tauG p.edge.1 p.edge.2 (w.lane p) ≤ t) ≠ decide (w.tauG p.edge.1 p.edge.2 (w.lane p + 1) ≤ t)) ↔
      (p.1.1 : ℕ) = t := by
  obtain ⟨h1, h2⟩ := w.tau_lane p
  unfold inGap at h1
  unfold outGap at h2
  split_ifs at h1 h2
  · exact flip_iff (Or.inr ⟨h2, h1⟩)
  · exact flip_iff (Or.inl ⟨h1, h2⟩)

/-- G2 at a corner: the gap at the largest key of band `{v, x}` and the gap at the smallest key of band
`{v, succAt v x}` have the same time (both `τF (faceOf v x)`). -/
theorem BandWitness.corner {σ : ℤ} (w : S.BandWitness σ) {v x : Fin n} (hx : (v, x) ∈ dirEdges N.faces) :
    w.tauG (min v x) (max v x) (if v < x then 0 else S.passCount (min v x) (max v x)) =
      w.tauG (min v (N.succAt v x)) (max v (N.succAt v x))
        (if v < N.succAt v x then S.passCount (min v (N.succAt v x)) (max v (N.succAt v x)) else 0) := by
  obtain ⟨hf, hvx⟩ := N.faceOf_spec hx
  have hy := N.succAt_mem hx
  have hyv' : (N.succAt v x, v) ∈ dirEdges N.faces := N.dirEdges_symm _ hy
  have hyv : (N.succAt v x, v) ∈ (N.faceOf v x).dirEdges := by
    have h := (N.faceOf_spec hyv').2
    rwa [N.faceOf_succAt hx] at h
  have hxne : v ≠ x := by
    intro h
    have h' := hx
    rw [h] at h'
    exact N.not_mem_dirEdges_self x h'
  have hyne : v ≠ N.succAt v x := by
    intro h
    have h' := hy
    rw [← h] at h'
    exact N.not_mem_dirEdges_self v h'
  have hl : w.tauG (min v x) (max v x) (if v < x then 0 else S.passCount (min v x) (max v x)) =
      w.tauF (N.faceOf v x) := by
    by_cases h : v < x
    · rw [if_pos h, min_eq_left h.le, max_eq_right h.le]
      exact w.tau_left _ hf v x h hvx
    · have h' : x < v := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hxne)
      rw [if_neg h, min_eq_right h'.le, max_eq_left h'.le]
      exact w.tau_right _ hf x v h' hvx
  have hr : w.tauG (min v (N.succAt v x)) (max v (N.succAt v x))
      (if v < N.succAt v x then S.passCount (min v (N.succAt v x)) (max v (N.succAt v x)) else 0) =
      w.tauF (N.faceOf v x) := by
    by_cases h : v < N.succAt v x
    · rw [if_pos h, min_eq_left h.le, max_eq_right h.le]
      exact w.tau_right _ hf v _ h hyv
    · have h' : N.succAt v x < v := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hyne)
      rw [if_neg h, min_eq_right h'.le, max_eq_left h'.le]
      exact w.tau_left _ hf _ v h' hyv
  rw [hl, hr]

/-! ## Walking along the keys -/

private theorem gapAt_le {v x : Fin n} {k : ℕ} (hk : k ≤ S.passCount (min v x) (max v x)) :
    S.gapAt v x k ≤ S.passCount (min v x) (max v x) := by
  unfold gapAt
  split_ifs <;> omega

private theorem gapAt_gapAt {v x : Fin n} {k : ℕ} (hk : k ≤ S.passCount (min v x) (max v x)) :
    S.gapAt v x (S.gapAt v x k) = k := by
  unfold gapAt
  split_ifs <;> omega

/-- One step within a band: the gaps of ranks `j` and `j + 1` have the same time-`t` bit unless the port between
them, of key `nbrPos v x · M + j`, is of row `t`. -/
private theorem BandWitness.band_step {σ : ℤ} (w : S.BandWitness σ) (t : ℕ) {v x : Fin n} {j : ℕ}
    (hj : j < S.passCount (min v x) (max v x))
    (hfree : ∀ q : S.Pass, (q.1.1 : ℕ) = t → (q.src = v ∨ q.dst = v) →
      S.portKey w.lane v q ≠ N.nbrPos v x * (c * (S.T + 1) + 1) + j) :
    decide (w.tauG (min v x) (max v x) (S.gapAt v x j) ≤ t) =
      decide (w.tauG (min v x) (max v x) (S.gapAt v x (j + 1)) ≤ t) := by
  obtain ⟨π, hπe, hπl⟩ := w.exists_lane (a := min v x) (b := max v x)
    (k := if v < x then S.passCount (min v x) (max v x) - 1 - j else j) (by split_ifs <;> omega)
  have hkey : S.portKey w.lane v π = N.nbrPos v x * (c * (S.T + 1) + 1) + j := by
    rw [portKey_of_edge w.lane hπe, hπl]
    split_ifs <;> omega
  have hrow : (π.1.1 : ℕ) ≠ t := fun h => hfree π h (π.end_of_edge hπe) hkey
  have hflip : decide (w.tauG π.edge.1 π.edge.2 (w.lane π) ≤ t) =
      decide (w.tauG π.edge.1 π.edge.2 (w.lane π + 1) ≤ t) := by
    by_contra hne
    exact hrow ((w.port_flip π t).mp hne)
  rw [hπe, hπl] at hflip
  dsimp only at hflip
  unfold gapAt
  by_cases hvx : v < x
  · rw [if_pos hvx] at hflip
    rw [if_pos hvx, if_pos hvx,
      show S.passCount (min v x) (max v x) - j = S.passCount (min v x) (max v x) - 1 - j + 1 by omega,
      show S.passCount (min v x) (max v x) - (j + 1) = S.passCount (min v x) (max v x) - 1 - j by omega]
    exact hflip.symm
  · rw [if_neg hvx] at hflip
    rw [if_neg hvx, if_neg hvx]
    exact hflip

/-- Within a band: no port of row `t` between the gaps of ranks `j` and `j + d` keeps their time-`t` bits equal. -/
private theorem BandWitness.band_const {σ : ℤ} (w : S.BandWitness σ) (t : ℕ) {v x : Fin n} (j : ℕ) :
    ∀ d : ℕ, j + d ≤ S.passCount (min v x) (max v x) →
      (∀ q : S.Pass, (q.1.1 : ℕ) = t → (q.src = v ∨ q.dst = v) →
        ¬ (2 * (N.nbrPos v x * (c * (S.T + 1) + 1) + j) < 2 * S.portKey w.lane v q + 1 ∧
          2 * S.portKey w.lane v q + 1 < 2 * (N.nbrPos v x * (c * (S.T + 1) + 1) + (j + d)))) →
      decide (w.tauG (min v x) (max v x) (S.gapAt v x j) ≤ t) =
        decide (w.tauG (min v x) (max v x) (S.gapAt v x (j + d)) ≤ t) := by
  intro d
  induction d with
  | zero =>
    intro _ _
    rfl
  | succ d ih =>
    intro hd hfree
    rw [ih (by omega) (fun q hq hqv h => hfree q hq hqv ⟨h.1, by omega⟩), show j + (d + 1) = j + d + 1 by omega]
    exact w.band_step t (by omega) (fun q hq hqv h => hfree q hq hqv ⟨by omega, by omega⟩)

/-- Across bands: the gap of rank `j` of band `{v, x}` and the gap of rank `j'` of band `{v, y}`, `y` being `d` steps
after `x` around `v`, have the same time-`t` bit if no port of row `t` lies between their keys. -/
private theorem BandWitness.bit_rank {σ : ℤ} (w : S.BandWitness σ) (t : ℕ) {v : Fin n} :
    ∀ d : ℕ, ∀ x y : Fin n, (v, x) ∈ dirEdges N.faces → (v, y) ∈ dirEdges N.faces →
      N.nbrPos v y = N.nbrPos v x + d → ∀ j j' : ℕ, j ≤ S.passCount (min v x) (max v x) →
      j' ≤ S.passCount (min v y) (max v y) → (d = 0 → j ≤ j') →
      (∀ q : S.Pass, (q.1.1 : ℕ) = t → (q.src = v ∨ q.dst = v) →
        ¬ (2 * (N.nbrPos v x * (c * (S.T + 1) + 1) + j) < 2 * S.portKey w.lane v q + 1 ∧
          2 * S.portKey w.lane v q + 1 < 2 * (N.nbrPos v y * (c * (S.T + 1) + 1) + j'))) →
      decide (w.tauG (min v x) (max v x) (S.gapAt v x j) ≤ t) =
        decide (w.tauG (min v y) (max v y) (S.gapAt v y j') ≤ t) := by
  intro d
  induction d with
  | zero =>
    intro x y hx hy hxy j j' _ hj' hjj' hfree
    have hjj := hjj' rfl
    have hxy' : x = y := N.nbrPos_inj hx hy (by omega)
    rw [← hxy'] at hj' hfree ⊢
    have h := w.band_const t (v := v) (x := x) j (j' - j) (by omega)
      (fun q hq hqv h => hfree q hq hqv ⟨h.1, by omega⟩)
    rwa [Nat.add_sub_of_le hjj] at h
  | succ d ih =>
    intro x y hx hy hxy j j' hj hj' _ hfree
    have hdeg := N.nbrPos_lt hy
    have hx' := N.succAt_mem hx
    have hpos : N.nbrPos v (N.succAt v x) = N.nbrPos v x + 1 := by
      rw [N.nbrPos_succAt hx]
      exact Nat.mod_eq_of_lt (by omega)
    have hPx := passCount_lt (S := S) (min v x) (max v x)
    have hlt1 := mul_add_lt (M := c * (S.T + 1) + 1) hPx (show N.nbrPos v x < N.nbrPos v y by omega)
    have hlt2 := mul_add_lt (M := c * (S.T + 1) + 1) (show j < c * (S.T + 1) + 1 by omega)
      (show N.nbrPos v x < N.nbrPos v (N.succAt v x) by omega)
    have h1 := w.band_const t (v := v) (x := x) j (S.passCount (min v x) (max v x) - j) (by omega)
      (fun q hq hqv h => hfree q hq hqv ⟨h.1, by omega⟩)
    rw [Nat.add_sub_of_le hj] at h1
    have h2 : decide (w.tauG (min v x) (max v x) (S.gapAt v x (S.passCount (min v x) (max v x))) ≤ t) =
        decide (w.tauG (min v (N.succAt v x)) (max v (N.succAt v x)) (S.gapAt v (N.succAt v x) 0) ≤ t) := by
      unfold gapAt
      rw [Nat.sub_self, Nat.sub_zero, w.corner hx]
    have h3 := ih (N.succAt v x) y hx' hy (by omega) 0 j' (Nat.zero_le _) hj' (fun _ => Nat.zero_le _)
      (fun q hq hqv h => hfree q hq hqv ⟨by omega, h.2⟩)
    rw [h1, h2, h3]

/-- G2, the flip lemma: two gaps at `v` with no port of row `t` between their keys have the same time-`t` bit. -/
theorem BandWitness.bit_const (hS : S.ValidFamily) {σ : ℤ} (w : S.BandWitness σ) (t : ℕ) {v x y : Fin n}
    {k k' : ℕ} (hx : (v, x) ∈ dirEdges N.faces) (hy : (v, y) ∈ dirEdges N.faces)
    (hk : k ≤ S.passCount (min v x) (max v x)) (hk' : k' ≤ S.passCount (min v y) (max v y))
    (hle : S.gapKey v x k ≤ S.gapKey v y k')
    (hfree : ∀ q : S.Pass, (q.1.1 : ℕ) = t → (q.src = v ∨ q.dst = v) →
      ¬ (S.gapKey v x k < 2 * S.portKey w.lane v q + 1 ∧ 2 * S.portKey w.lane v q + 1 < S.gapKey v y k')) :
    decide (w.tauG (min v x) (max v x) k ≤ t) = decide (w.tauG (min v y) (max v y) k' ≤ t) := by
  have _ := hS
  have hjx := gapAt_le hk
  have hjy := gapAt_le hk'
  have hPx := passCount_lt (S := S) (min v x) (max v x)
  have hPy := passCount_lt (S := S) (min v y) (max v y)
  have hle' : 2 * (N.nbrPos v x * (c * (S.T + 1) + 1) + S.gapAt v x k) ≤
      2 * (N.nbrPos v y * (c * (S.T + 1) + 1) + S.gapAt v y k') := hle
  have hlex : N.nbrPos v x < N.nbrPos v y ∨ (N.nbrPos v x = N.nbrPos v y ∧ S.gapAt v x k ≤ S.gapAt v y k') :=
    lex_of_le (M := c * (S.T + 1) + 1) (by omega) (by omega)
  have h := w.bit_rank t (N.nbrPos v y - N.nbrPos v x) x y hx hy (by omega) (S.gapAt v x k) (S.gapAt v y k')
    hjx hjy (fun hd => by omega) hfree
  rwa [gapAt_gapAt hk, gapAt_gapAt hk'] at h

/-- G2, the flip lemma across the wrap of the circle of keys: no port of row `t` below the first key or above the
second. -/
theorem BandWitness.bit_const_wrap (hS : S.ValidFamily) {σ : ℤ} (w : S.BandWitness σ) (t : ℕ) {v x y : Fin n}
    {k k' : ℕ} (hx : (v, x) ∈ dirEdges N.faces) (hy : (v, y) ∈ dirEdges N.faces)
    (hk : k ≤ S.passCount (min v x) (max v x)) (hk' : k' ≤ S.passCount (min v y) (max v y))
    (hle : S.gapKey v x k ≤ S.gapKey v y k')
    (hfree : ∀ q : S.Pass, (q.1.1 : ℕ) = t → (q.src = v ∨ q.dst = v) →
      ¬ (2 * S.portKey w.lane v q + 1 < S.gapKey v x k ∨ S.gapKey v y k' < 2 * S.portKey w.lane v q + 1)) :
    decide (w.tauG (min v x) (max v x) k ≤ t) = decide (w.tauG (min v y) (max v y) k' ≤ t) := by
  have _ := hS
  have _ := hle
  have hd3 := (N.link v).1
  obtain ⟨z, hz⟩ : ∃ z, (N.succAt v)^[(linkOf N.faces v).length - 1]
      (((linkOf N.faces v).head?.map Prod.fst).getD v) = z := ⟨_, rfl⟩
  have hzm : (v, z) ∈ dirEdges N.faces := by
    rw [← hz]
    exact N.mem_linkSupport_iff.mp (N.iterate_mem_linkSupport v _)
  have hzp : N.nbrPos v z = (linkOf N.faces v).length - 1 := N.nbrPos_eq (by omega) hz
  have hz0m := N.succAt_mem hzm
  have hz0p : N.nbrPos v (N.succAt v z) = 0 := by
    rw [N.nbrPos_succAt hzm, hzp, Nat.sub_add_cancel (show 1 ≤ (linkOf N.faces v).length by omega), Nat.mod_self]
  have hjx := gapAt_le hk
  have hjy := gapAt_le hk'
  have hylt := N.nbrPos_lt hy
  have h1 := w.bit_rank t (N.nbrPos v x) (N.succAt v z) x hz0m hx (by omega) 0 (S.gapAt v x k) (Nat.zero_le _)
    hjx (fun _ => Nat.zero_le _) (fun q hq hqv h => hfree q hq hqv (Or.inl h.2))
  have h2 := w.bit_rank t ((linkOf N.faces v).length - 1 - N.nbrPos v y) y z hy hzm (by omega) (S.gapAt v y k')
    (S.passCount (min v z) (max v z)) hjy le_rfl
    (fun hd => by
      have hyz : y = z := N.nbrPos_inj hy hzm (by omega)
      subst hyz
      exact hjy)
    (fun q hq hqv h => hfree q hq hqv (Or.inr h.1))
  have h3 : decide (w.tauG (min v z) (max v z) (S.gapAt v z (S.passCount (min v z) (max v z))) ≤ t) =
      decide (w.tauG (min v (N.succAt v z)) (max v (N.succAt v z)) (S.gapAt v (N.succAt v z) 0) ≤ t) := by
    unfold gapAt
    rw [Nat.sub_self, Nat.sub_zero, w.corner hzm]
  rw [gapAt_gapAt hk] at h1
  rw [gapAt_gapAt hk'] at h2
  exact h1.symm.trans (h3.symm.trans h2.symm)

/-! ## Caps -/

private theorem BandWitness.sideGap_le {σ : ℤ} (w : S.BandWitness σ) {π : S.Pass} {v x : Fin n}
    (h : π.edge = (min v x, max v x)) (up : Bool) :
    sideGap v x (w.lane π) up ≤ S.passCount (min v x) (max v x) := by
  have hl := w.lane_lt' h
  unfold sideGap
  split_ifs <;> omega

/-- The gap above a port: its key is the port's odd key plus one. -/
private theorem BandWitness.gapKey_sideGap_true {σ : ℤ} (w : S.BandWitness σ) {π : S.Pass} {v x : Fin n}
    (h : π.edge = (min v x, max v x)) :
    S.gapKey v x (sideGap v x (w.lane π) true) = 2 * S.portKey w.lane v π + 2 := by
  have hl := w.lane_lt' h
  rw [portKey_of_edge w.lane h]
  unfold gapKey sideGap
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

/-- The gap below a port: its key is the port's odd key minus one. -/
private theorem BandWitness.gapKey_sideGap_false {σ : ℤ} (w : S.BandWitness σ) {π : S.Pass} {v x : Fin n}
    (h : π.edge = (min v x, max v x)) :
    S.gapKey v x (sideGap v x (w.lane π) false) = 2 * S.portKey w.lane v π := by
  have hl := w.lane_lt' h
  rw [portKey_of_edge w.lane h]
  unfold gapKey sideGap
  simp only [decide_eq_false_iff_not]
  split_ifs <;> omega

/-- The time-`t` bit of either gap beside the lane of a passage `r` of a row other than `t` is `r.1.1 < t`. -/
private theorem BandWitness.side_bit {σ : ℤ} (w : S.BandWitness σ) {r : S.Pass} {v z : Fin n}
    (h : r.edge = (min v z, max v z)) {t : ℕ} (hrow : (r.1.1 : ℕ) ≠ t) (up : Bool) :
    decide (w.tauG (min v z) (max v z) (sideGap v z (w.lane r) up) ≤ t) = decide ((r.1.1 : ℕ) < t) := by
  obtain ⟨h1, h2⟩ := w.gap_times r
  rw [h] at h1 h2
  dsimp only at h1 h2
  unfold sideGap
  split_ifs
  · rcases h1 with h1 | h1 <;> rw [h1] <;> exact decide_eq_of_iff (by omega)
  · rcases h2 with h2 | h2 <;> rw [h2] <;> exact decide_eq_of_iff (by omega)

/-- Two passages with an end at `v` and the same port key at `v` are equal. -/
private theorem BandWitness.key_inj (hS : S.ValidFamily) {σ : ℤ} (w : S.BandWitness σ) {v : Fin n}
    {π π' : S.Pass} (hπ : π.src = v ∨ π.dst = v) (hπ' : π'.src = v ∨ π'.dst = v)
    (h : S.portKey w.lane v π = S.portKey w.lane v π') : π = π' := by
  obtain ⟨x, hx⟩ := exists_other π hπ
  obtain ⟨x', hx'⟩ := exists_other π' hπ'
  have hl := w.lane_lt' hx
  have hl' := w.lane_lt' hx'
  have hP := passCount_lt (S := S) (min v x) (max v x)
  have hP' := passCount_lt (S := S) (min v x') (max v x')
  rw [portKey_of_edge w.lane hx, portKey_of_edge w.lane hx'] at h
  obtain ⟨h1, h2⟩ := eq_of_mul_add_eq (by split_ifs <;> omega) (by split_ifs <;> omega) h
  have hxx : x = x' := N.nbrPos_inj (mem_dirEdges_of_edge hS hx) (mem_dirEdges_of_edge hS hx') h1
  subst hxx
  refine w.lane_inj π π' (hx.trans hx'.symm) ?_
  split_ifs at h2 <;> omega

private theorem ne_of_dst_src {π π' : S.Pass} (h : π.dst = π'.src) : π ≠ π' := by
  rintro rfl
  exact π.2 h.symm

private theorem nextPass_row (p : S.Pass) : (S.nextPass p).1.1 = p.1.1 := rfl

private theorem mod_two {m d : ℕ} (h : m < 2 * d) : m % d = if m < d then m else m - d := by
  split_ifs with hm
  · exact Nat.mod_eq_of_lt hm
  · rw [Nat.mod_eq_sub_mod (show m ≥ d by omega), Nat.mod_eq_of_lt (show m - d < d by omega)]

private theorem nextOffset_le (p : S.Pass) : S.nextOffset p ≤ c := by
  unfold nextOffset
  cases h : (List.range' 1 c).find? fun k =>
      decide (S.row p.1.1 (slotAdd p.1.2 k) ≠ S.row p.1.1 (next (slotAdd p.1.2 k))) with
  | none => simp
  | some k =>
    have hk := List.mem_range'_1.mp (List.mem_of_find?_eq_some h)
    simp only [Option.getD_some]
    omega

/-- Distinct passages of a row have distinct next passages. -/
private theorem nextPass_inj {p q : S.Pass} (h : S.nextPass p = S.nextPass q) : p = q := by
  have hrow : p.1.1 = q.1.1 := by
    have h' := congrArg (fun r : S.Pass => r.1.1) h
    exact h'
  have hslot : (p.1.2.val + S.nextOffset p) % c = (q.1.2.val + S.nextOffset q) % c := by
    have h' := congrArg (fun r : S.Pass => r.1.2.val) h
    exact h'
  obtain ⟨hp1, hpp⟩ := S.nextOffset_spec p
  obtain ⟨hq1, hqp⟩ := S.nextOffset_spec q
  have hpc := nextOffset_le p
  have hqc := nextOffset_le q
  have hi := p.1.2.isLt
  have hj := q.1.2.isLt
  rw [mod_two (show p.1.2.val + S.nextOffset p < 2 * c by omega),
    mod_two (show q.1.2.val + S.nextOffset q < 2 * c by omega)] at hslot
  rcases lt_trichotomy (S.nextOffset p) (S.nextOffset q) with hlt | heq | hgt
  · exfalso
    have hpause := hqp (S.nextOffset q - S.nextOffset p) (by omega) (by omega)
    have hs : slotAdd q.1.2 (S.nextOffset q - S.nextOffset p) = p.1.2 := by
      apply Fin.ext
      show (q.1.2.val + (S.nextOffset q - S.nextOffset p)) % c = p.1.2.val
      rw [mod_two (show q.1.2.val + (S.nextOffset q - S.nextOffset p) < 2 * c by omega)]
      split_ifs at hslot ⊢ <;> omega
    rw [hs, ← hrow] at hpause
    exact p.2 hpause
  · apply Subtype.ext
    apply Prod.ext hrow
    apply Fin.ext
    split_ifs at hslot <;> omega
  · exfalso
    have hpause := hpp (S.nextOffset p - S.nextOffset q) (by omega) (by omega)
    have hs : slotAdd p.1.2 (S.nextOffset p - S.nextOffset q) = q.1.2 := by
      apply Fin.ext
      show (p.1.2.val + (S.nextOffset p - S.nextOffset q)) % c = q.1.2.val
      rw [mod_two (show p.1.2.val + (S.nextOffset p - S.nextOffset q) < 2 * c by omega)]
      split_ifs at hslot ⊢ <;> omega
    rw [hs, hrow] at hpause
    exact q.2 hpause

/-- The four ports at `v` of two turns at `v` have distinct keys. -/
private theorem BandWitness.keys_ne4 (hS : S.ValidFamily) {σ : ℤ} (w : S.BandWitness σ) {v : Fin n}
    {p q : S.Pass} (hpq : p ≠ q) (hpv : p.dst = v) (hqv : q.dst = v) :
    S.portKey w.lane v p ≠ S.portKey w.lane v q ∧
      S.portKey w.lane v p ≠ S.portKey w.lane v (S.nextPass q) ∧
      S.portKey w.lane v (S.nextPass p) ≠ S.portKey w.lane v q ∧
      S.portKey w.lane v (S.nextPass p) ≠ S.portKey w.lane v (S.nextPass q) := by
  have hpe : p.src = v ∨ p.dst = v := Or.inr hpv
  have hpe' : (S.nextPass p).src = v ∨ (S.nextPass p).dst = v := Or.inl ((S.src_nextPass p).trans hpv)
  have hqe : q.src = v ∨ q.dst = v := Or.inr hqv
  have hqe' : (S.nextPass q).src = v ∨ (S.nextPass q).dst = v := Or.inl ((S.src_nextPass q).trans hqv)
  refine ⟨fun h => hpq (w.key_inj hS hpe hqe h), fun h => ?_, fun h => ?_,
    fun h => hpq (nextPass_inj (w.key_inj hS hpe' hqe' h))⟩
  · exact ne_of_dst_src ((hpv.trans hqv.symm).trans (S.src_nextPass q).symm) (w.key_inj hS hpe hqe' h)
  · exact ne_of_dst_src ((hqv.trans hpv.symm).trans (S.src_nextPass p).symm) (w.key_inj hS hpe' hqe h).symm

private theorem interleave_symm {a b x y : ℕ} (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (h : Interleave a b x y) : Interleave x y a b := by
  unfold Interleave at h ⊢
  omega

/-- If the chords `ab` and `xy` cross, one of `x`, `y` lies on each of the two arcs between `a` and `b`. -/
private theorem arc_of_interleave {a b x y : ℕ} (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (h : Interleave a b x y) (inside : Bool) :
    ((inside = true → min a b < x ∧ x < max a b) ∧ (inside = false → x < min a b ∨ max a b < x)) ∨
      ((inside = true → min a b < y ∧ y < max a b) ∧ (inside = false → y < min a b ∨ max a b < y)) := by
  unfold Interleave at h
  cases inside
  · have h' : (x < min a b ∨ max a b < x) ∨ (y < min a b ∨ max a b < y) := by omega
    rcases h' with h' | h'
    · exact Or.inl ⟨fun h'' => absurd h'' (by decide), fun _ => h'⟩
    · exact Or.inr ⟨fun h'' => absurd h'' (by decide), fun _ => h'⟩
  · have h' : (min a b < x ∧ x < max a b) ∨ (min a b < y ∧ y < max a b) := by omega
    rcases h' with h' | h'
    · exact Or.inl ⟨fun _ => h', fun h'' => absurd h'' (by decide)⟩
    · exact Or.inr ⟨fun _ => h', fun h'' => absurd h'' (by decide)⟩

/-- The bit of a cap against a port on its arc: if the port at `v` of a passage `r` of another row lies on the arc of
the cap of `p`, the time-`p.1.1` bit of the gap beside `p` on that arc's side is `r.1.1 < p.1.1`. -/
private theorem BandWitness.cap_bit (hS : S.ValidFamily) {σ : ℤ} (w : S.BandWitness σ) {v : Fin n}
    {p r : S.Pass} (hpv : p.dst = v) {inside : Bool} {a b : ℕ}
    (ha : S.portKey w.lane v p = a) (hb : S.portKey w.lane v (S.nextPass p) = b)
    (hcap : ∀ q : S.Pass, q.1.1 = p.1.1 → (q.src = v ∨ q.dst = v) → q ≠ p → q ≠ S.nextPass p →
      decide (min a b < S.portKey w.lane v q ∧ S.portKey w.lane v q < max a b) ≠ inside)
    (hr : r.src = v ∨ r.dst = v) (hrow : (r.1.1 : ℕ) ≠ p.1.1)
    (harc : (inside = true → min a b < S.portKey w.lane v r ∧ S.portKey w.lane v r < max a b) ∧
      (inside = false → S.portKey w.lane v r < min a b ∨ max a b < S.portKey w.lane v r)) :
    decide (w.tauG p.edge.1 p.edge.2 (sideGap v p.src (w.lane p) (inside == decide (a < b))) ≤ (p.1.1 : ℕ)) =
      decide ((r.1.1 : ℕ) < p.1.1) := by
  have hpe : p.edge = (min v p.src, max v p.src) := by
    rw [Pass.edge, hpv, min_comm p.src v, max_comm p.src v]
  have hpx := mem_dirEdges_of_edge hS hpe
  obtain ⟨z, hz⟩ := exists_other r hr
  have hrz := mem_dirEdges_of_edge hS hz
  have hGpT := w.gapKey_sideGap_true hpe
  have hGpF := w.gapKey_sideGap_false hpe
  have hGrT := w.gapKey_sideGap_true hz
  have hGrF := w.gapKey_sideGap_false hz
  rw [ha] at hGpT hGpF
  have hcf : ∀ q : S.Pass, (q.1.1 : ℕ) = p.1.1 → (q.src = v ∨ q.dst = v) →
      S.portKey w.lane v q ≠ a → S.portKey w.lane v q ≠ b →
      (inside = true → min a b < S.portKey w.lane v q ∧ S.portKey w.lane v q < max a b) →
      (inside = false → S.portKey w.lane v q < min a b ∨ max a b < S.portKey w.lane v q) → False := by
    intro q hq hqv hqa hqb hin hout
    have h := hcap q (Fin.ext hq) hqv (fun h => hqa (by rw [h]; exact ha)) (fun h => hqb (by rw [h]; exact hb))
    cases inside
    · exact h (decide_eq_false (by have := hout rfl; omega))
    · exact h (decide_eq_true (hin rfl))
  obtain ⟨hin, hout⟩ := harc
  rw [hpe]
  dsimp only
  cases inside <;> by_cases hab : a < b
  · -- the outer arc, `a < b`: the gap below `p`
    rw [show (false == decide (a < b)) = false by rw [decide_eq_true hab]; rfl]
    rcases hout rfl with hlo | hhi
    · have h := w.bit_const hS (p.1.1 : ℕ) (x := z) (y := p.src) (k := sideGap v z (w.lane r) true)
        (k' := sideGap v p.src (w.lane p) false) hrz hpx (w.sideGap_le hz true) (w.sideGap_le hpe false)
        (by omega) (fun q hq hqv h => hcf q hq hqv (by omega) (by omega) (fun h' => absurd h' (by decide))
          (fun _ => by omega))
      exact h.symm.trans (w.side_bit hz hrow true)
    · have h := w.bit_const_wrap hS (p.1.1 : ℕ) (x := p.src) (y := z) (k := sideGap v p.src (w.lane p) false)
        (k' := sideGap v z (w.lane r) true) hpx hrz (w.sideGap_le hpe false) (w.sideGap_le hz true)
        (by omega) (fun q hq hqv h => hcf q hq hqv (by omega) (by omega) (fun h' => absurd h' (by decide))
          (fun _ => by omega))
      exact h.trans (w.side_bit hz hrow true)
  · -- the outer arc, `b ≤ a`: the gap above `p`
    rw [show (false == decide (a < b)) = true by rw [decide_eq_false hab]; rfl]
    rcases hout rfl with hlo | hhi
    · have h := w.bit_const_wrap hS (p.1.1 : ℕ) (x := z) (y := p.src) (k := sideGap v z (w.lane r) false)
        (k' := sideGap v p.src (w.lane p) true) hrz hpx (w.sideGap_le hz false) (w.sideGap_le hpe true)
        (by omega) (fun q hq hqv h => hcf q hq hqv (by omega) (by omega) (fun h' => absurd h' (by decide))
          (fun _ => by omega))
      exact h.symm.trans (w.side_bit hz hrow false)
    · have h := w.bit_const hS (p.1.1 : ℕ) (x := p.src) (y := z) (k := sideGap v p.src (w.lane p) true)
        (k' := sideGap v z (w.lane r) false) hpx hrz (w.sideGap_le hpe true) (w.sideGap_le hz false)
        (by omega) (fun q hq hqv h => hcf q hq hqv (by omega) (by omega) (fun h' => absurd h' (by decide))
          (fun _ => by omega))
      exact h.trans (w.side_bit hz hrow false)
  · -- the inner arc, `a < b`: the gap above `p`
    rw [show (true == decide (a < b)) = true by rw [decide_eq_true hab]; rfl]
    have hk := hin rfl
    have h := w.bit_const hS (p.1.1 : ℕ) (x := p.src) (y := z) (k := sideGap v p.src (w.lane p) true)
      (k' := sideGap v z (w.lane r) false) hpx hrz (w.sideGap_le hpe true) (w.sideGap_le hz false)
      (by omega) (fun q hq hqv h => hcf q hq hqv (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩)
        (fun h' => absurd h' (by decide)))
    exact h.trans (w.side_bit hz hrow false)
  · -- the inner arc, `b ≤ a`: the gap below `p`
    rw [show (true == decide (a < b)) = false by rw [decide_eq_false hab]; rfl]
    have hk := hin rfl
    have h := w.bit_const hS (p.1.1 : ℕ) (x := z) (y := p.src) (k := sideGap v z (w.lane r) true)
      (k' := sideGap v p.src (w.lane p) false) hrz hpx (w.sideGap_le hz true) (w.sideGap_le hpe false)
      (by omega) (fun q hq hqv h => hcf q hq hqv (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩)
        (fun h' => absurd h' (by decide)))
    exact h.symm.trans (w.side_bit hz hrow true)

/-- Two turns of one row at `v` whose chords cross contradict the cap of the first. -/
private theorem BandWitness.same_row {σ : ℤ} (w : S.BandWitness σ) (κ : S.Pass → Bool)
    (hcap : ∀ p, S.IsCap w p (κ p)) {v : Fin n} {p q : S.Pass} (hpq : p ≠ q) (hpv : p.dst = v)
    (hqv : q.dst = v) (hrow : p.1.1 = q.1.1)
    (hI : Interleave (S.portKey w.lane v p) (S.portKey w.lane v (S.nextPass p)) (S.portKey w.lane v q)
      (S.portKey w.lane v (S.nextPass q))) : False := by
  obtain ⟨inside, hfree, -⟩ := hcap p
  subst hpv
  have h1 := hfree q hrow.symm (Or.inr hqv) (Ne.symm hpq) (ne_of_dst_src (hqv.trans (S.src_nextPass p).symm))
  have h2 := hfree (S.nextPass q) hrow.symm (Or.inl ((S.src_nextPass q).trans hqv))
    (ne_of_dst_src ((S.src_nextPass q).trans hqv).symm).symm (fun h => hpq (nextPass_inj h).symm)
  unfold Interleave at hI
  cases inside
  · exact hI ⟨fun _ => of_decide_ne_false h2, fun _ => of_decide_ne_false h1⟩
  · exact hI ⟨fun h => absurd h (not_of_decide_ne_true h1), fun h => absurd h (not_of_decide_ne_true h2)⟩

/-- Two turns at `v` in rows `t_p < t_q` whose chords cross give `κ p = 0` and `κ q = 1`. -/
private theorem BandWitness.rows_cross (hS : S.ValidFamily) {σ : ℤ} (w : S.BandWitness σ) (κ : S.Pass → Bool)
    (hcap : ∀ p, S.IsCap w p (κ p))
    (hmono : ∀ p q : S.Pass, p.dst = q.dst → (p.1.1 : ℕ) < q.1.1 → κ p = false → κ q = false)
    {v : Fin n} {p q : S.Pass} (hpq : p ≠ q) (hpv : p.dst = v) (hqv : q.dst = v) (hlt : (p.1.1 : ℕ) < q.1.1)
    (hI : Interleave (S.portKey w.lane v p) (S.portKey w.lane v (S.nextPass p)) (S.portKey w.lane v q)
      (S.portKey w.lane v (S.nextPass q))) : False := by
  obtain ⟨hax, hay, hbx, hby⟩ := w.keys_ne4 hS hpq hpv hqv
  have hκp : κ p = false := by
    obtain ⟨inside, hfree, hκ⟩ := hcap p
    rw [hpv] at hfree hκ
    rw [hκ]
    rcases arc_of_interleave hax hay hbx hby hI inside with harc | harc
    · exact (w.cap_bit hS hpv rfl rfl hfree (Or.inr hqv) (by omega) harc).trans (decide_eq_false (by omega))
    · exact (w.cap_bit hS hpv rfl rfl hfree (Or.inl ((S.src_nextPass q).trans hqv))
        (by rw [nextPass_row]; omega) harc).trans (decide_eq_false (by rw [nextPass_row]; omega))
  have hκq : κ q = true := by
    obtain ⟨inside, hfree, hκ⟩ := hcap q
    rw [hqv] at hfree hκ
    rw [hκ]
    rcases arc_of_interleave hax.symm hbx.symm hay.symm hby.symm (interleave_symm hax hay hbx hby hI) inside
      with harc | harc
    · exact (w.cap_bit hS hqv rfl rfl hfree (Or.inr hpv) (by omega) harc).trans (decide_eq_true hlt)
    · exact (w.cap_bit hS hqv rfl rfl hfree (Or.inl ((S.src_nextPass p).trans hpv))
        (by rw [nextPass_row]; omega) harc).trans (decide_eq_true (by rw [nextPass_row]; omega))
  have h := hmono p q (hpv.trans hqv.symm) hlt hκp
  exact absurd (hκq.symm.trans h) (by decide)

/-- G3, the Cap Lemma: if every turn is a `κ`-cap and `κ` never goes from `0` to `1` at one vertex as the row grows,
the lanes do not cross. -/
theorem noncross_of_caps (hS : S.ValidFamily) {σ : ℤ} (w : S.BandWitness σ) (κ : S.Pass → Bool)
    (hcap : ∀ p, S.IsCap w p (κ p))
    (hmono : ∀ p q : S.Pass, p.dst = q.dst → (p.1.1 : ℕ) < q.1.1 → κ p = false → κ q = false) :
    S.Noncross w.lane := by
  intro v p q hpq hpv hqv hI
  rcases lt_trichotomy (p.1.1 : ℕ) q.1.1 with hlt | heq | hgt
  · exact w.rows_cross hS κ hcap hmono hpq hpv hqv hlt hI
  · exact w.same_row κ hcap hpq hpv hqv (Fin.ext heq) hI
  · obtain ⟨hax, hay, hbx, hby⟩ := w.keys_ne4 hS hpq hpv hqv
    exact w.rows_cross hS κ hcap hmono (Ne.symm hpq) hqv hpv hgt (interleave_symm hax hay hbx hby hI)

end EdgeSweep

end Chambers
