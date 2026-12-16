import Chambers.Tube.Side

/-!
# The two ends of the splice and the net (spec notes/g1-specs/2026-12-16-splice-r2.md, §4)

`Pair` holds the names at both ends of a strip of length `S`, the upper end being read through the half turn `z ↦ w − z`.
`Pair.exists_net`: the triples of names are the corner triples of a net. -/

namespace Chambers

open Classical Tube Net NetTube

variable {n n' : ℕ} {N : Net n} {N' : Net n'} {τ : ℤ × ℤ} {T T' S : ℕ} {ε ε' : ℤ} {K K₁ : Finset (Fin n)}
  {K' K₁' : Finset (Fin n')} {β : Type*}

/-- The names at the two ends of the splice. -/
structure Pair (Z : NetTube N τ T ε) (Z' : NetTube N' τ T' ε') (K K₁ : Finset (Fin n)) (K' K₁' : Finset (Fin n')) (S : ℕ)
    (w : ℤ × ℤ) (lab : ℤ × ℤ → β) (cap : Fin n → β) (cap' : Fin n' → β) : Prop where
  s : Side Z K K₁ S lab cap
  s' : Side Z' K' K₁' S (fun z => lab (w - z)) cap'
  hw : height τ w = S
  apart : ∀ v ∈ K, ∀ v' ∈ K', cap v ≠ cap' v'
  surj : ∀ x, (∃ v ∈ K, cap v = x) ∨ (∃ v ∈ K', cap' v = x) ∨ ∃ z, 0 < height τ z ∧ height τ z < S ∧ lab z = x

/-- The corner triples of the spliced net. -/
def SpliceRel (N : Net n) (N' : Net n') (ε ε' : ℤ) (τ : ℤ × ℤ) (K : Finset (Fin n)) (K' : Finset (Fin n')) (S : ℕ)
    (lab : ℤ × ℤ → β) (cap : Fin n → β) (cap' : Fin n' → β) (x y t : β) : Prop :=
  TriRel τ S lab x y t ∨ CapRel N ε K cap x y t ∨ CapRel N' ε' K' cap' x y t

theorem act_turn {w p v : ℤ × ℤ} (hw : height τ w = S) (h : Act τ S p v) : Act τ S (w - p) (-v) := by
  unfold Act at h ⊢
  rw [rot_neg, show w - p + -v = w - (p + v) by abel, show w - p + -rot v = w - (p + rot v) by abel, height_turn,
    height_turn, height_turn, hw]
  omega

theorem triRel_turn {w : ℤ × ℤ} (hw : height τ w = S) {lab : ℤ × ℤ → β} {x y t : β} :
    TriRel τ S (fun z => lab (w - z)) x y t ↔ TriRel τ S lab x y t := by
  constructor
  · rintro ⟨p, v, hv, ha, h1, h2, h3⟩
    refine ⟨w - p, -v, neg_mem hv, act_turn hw ha, h1, ?_, ?_⟩
    · rw [← h2]; congr 1; abel
    · rw [← h3, rot_neg]; congr 1; abel
  · rintro ⟨p, v, hv, ha, h1, h2, h3⟩
    refine ⟨w - p, -v, neg_mem hv, act_turn hw ha, ?_, ?_, ?_⟩
    · rw [← h1]; change lab _ = _; congr 1; abel
    · rw [← h2]; change lab _ = _; congr 1; abel
    · rw [← h3, rot_neg]; change lab _ = _; congr 1; abel

theorem triRel_rot {lab : ℤ × ℤ → β} {x y t : β} (h : TriRel τ S lab x y t) : TriRel τ S lab y t x := by
  obtain ⟨p, v, hv, ha, h1, h2, h3⟩ := h
  exact ⟨p + v, _, rot_mem (rot_mem hv), ha.next, h2, by rw [(shift p v).1, h3], by rw [(shift p v).2, h1]⟩

theorem capRel_rot {cap : Fin n → β} {x y t : β} (h : CapRel N ε K cap x y t) : CapRel N ε K cap y t x := by
  obtain ⟨u₁, u₂, u₃, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨u₂, u₃, u₁, h2, h3, h1, srel_rot h4, h6, h7, h5⟩

theorem spliceRel_rot {lab : ℤ × ℤ → β} {cap : Fin n → β} {cap' : Fin n' → β} {x y t : β}
    (h : SpliceRel N N' ε ε' τ K K' S lab cap cap' x y t) : SpliceRel N N' ε ε' τ K K' S lab cap cap' y t x :=
  h.imp triRel_rot (Or.imp capRel_rot capRel_rot)

/-- What `Corners` asks at one vertex. -/
structure Loc {m : ℕ} (R : Fin m → Fin m → Fin m → Prop) (v : Fin m) : Prop where
  next : ∀ {x y y'}, R v x y → R v x y' → y = y'
  prev : ∀ {x y}, R v x y → ∃ z, R v z x
  succ : ∀ {x y}, R v x y → ∃ z, R v y z
  three : 3 ≤ (nbrs R v).card
  link : ∀ x ∈ nbrs R v, ∀ y ∈ nbrs R v, Relation.ReflTransGen (R v) x y

namespace Pair

variable {Z : NetTube N τ T ε} {Z' : NetTube N' τ T' ε'} {w : ℤ × ℤ} {lab : ℤ × ℤ → β} {cap : Fin n → β} {cap' : Fin n' → β}

theorem symm (P : Pair Z Z' K K₁ K' K₁' S w lab cap cap') : Pair Z' Z K' K₁' K K₁ S w (fun z => lab (w - z)) cap' cap where
  s := P.s'
  s' := by simpa only [sub_sub_cancel] using P.s
  hw := P.hw
  apart v hv v' hv' h := P.apart v' hv' v hv h.symm
  surj x := by
    rcases P.surj x with h | h | ⟨z, h1, h2, h3⟩
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr ⟨w - z, by rw [height_turn, P.hw]; omega, by rw [height_turn, P.hw]; omega,
        by simpa only [sub_sub_cancel] using h3⟩)

variable (P : Pair Z Z' K K₁ K' K₁' S w lab cap cap')
include P

theorem rel_symm : SpliceRel N' N ε' ε τ K' K S (fun z => lab (w - z)) cap' cap = SpliceRel N N' ε ε' τ K K' S lab cap cap' := by
  funext x y t
  simp only [SpliceRel, triRel_turn P.hw, eq_iff_iff]
  tauto

/-! ## At a point of the open strip -/

theorem rel_mid {z : ℤ × ℤ} (h0 : 0 < height τ z) (h1 : height τ z < S) {x y : β} :
    SpliceRel N N' ε ε' τ K K' S lab cap cap' (lab z) x y ↔ ∃ v ∈ dirs, lab (z + v) = x ∧ lab (z + rot v) = y := by
  constructor
  · rintro (⟨p, v, hv, ha, h2, rfl, rfl⟩ | ⟨u, -, -, hu, -, -, -, h2, -⟩ | ⟨u, -, -, hu, -, -, -, h2, -⟩)
    · by_cases p0 : height τ p ≤ 0
      · obtain ⟨v', hv', e1, e2⟩ := P.s.mid_low hv ha p0 h0 h1 h2
        exact ⟨v', hv', e1.symm, e2.symm⟩
      by_cases p1 : height τ p < S
      · obtain ⟨k, hk⟩ := P.s.mid p z (by omega) p1 h0 h1 h2
        exact ⟨v, hv, (P.s.per_add hk v).symm, (P.s.per_add hk _).symm⟩
      · obtain ⟨v', hv', e1, e2⟩ := P.s'.mid_low (p := w - p) (z := w - z) (neg_mem hv) (act_turn P.hw ha)
          (by rw [height_turn, P.hw]; omega) (by rw [height_turn, P.hw]; omega) (by rw [height_turn, P.hw]; omega)
          (by simpa only [sub_sub_cancel] using h2)
        refine ⟨-v', neg_mem hv', ?_, ?_⟩
        · convert e1.symm using 2 <;> abel
        · rw [rot_neg] at e2 ⊢
          convert e2.symm using 2 <;> abel
    · exact absurd h2 (P.s.off u hu z h0 h1)
    · exact absurd (by simpa only [sub_sub_cancel] using h2)
        (P.s'.off u hu (w - z) (by rw [height_turn, P.hw]; omega) (by rw [height_turn, P.hw]; omega))
  · rintro ⟨v, hv, rfl, rfl⟩
    exact .inl ⟨z, v, hv, act_of_inner h0 h1, rfl, rfl, rfl⟩

/-- One neighbour at each end: their names differ. -/
theorem star_far {z v v' : ℤ × ℤ} (hv : v ∈ dirs) (hv' : v' ∈ dirs) (h0 : 0 < height τ z) (h1 : height τ z < S)
    (h2 : height τ (z + v) ≤ 0) (h3 : (S : ℤ) ≤ height τ (z + v')) : lab (z + v) ≠ lab (z + v') := by
  intro he
  have hlt := P.s.lt
  have e1 : w - (w - z + -v') = z + v' := by abel
  have t : ∀ q, height τ (w - q) = S - height τ q := fun q => by rw [height_turn, P.hw]
  have a := P.s.below hv h0 h2
  have b := P.s'.below (z := w - z) (neg_mem hv') (by rw [t]; omega)
    (by rw [show w - z + -v' = w - (z + v') by abel, t]; omega)
  simp only [e1] at b
  rcases a with ⟨u, hu, a⟩ | ⟨q, a1, a2, a3, a4⟩ <;> rcases b with ⟨u', hu', b⟩ | ⟨q', b1, b2, b3, b4⟩
  · exact P.apart u hu u' hu' (a.symm.trans (he.trans b))
  · exact P.s.off u hu (w - q') (by rw [t]; omega) (by rw [t]; omega) (a.symm.trans (he.trans b3))
  · exact P.s'.off u' hu' (w - q) (by rw [t]; omega) (by rw [t]; omega)
      (by simpa only [sub_sub_cancel] using b.symm.trans (he.symm.trans a3))
  · obtain ⟨k, hk⟩ := P.s.mid q (w - q') a1 (by omega) (by rw [t]; omega) (by rw [t]; omega) (a3.symm.trans (he.trans b3))
    have e2 : height τ q = height τ (w - q') := by
      rw [hk]; simp only [height, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [t] at e2 b4
    omega

/-- **The six neighbours of a point of the open strip have different names.** -/
theorem star {z v v' : ℤ × ℤ} (hv : v ∈ dirs) (hv' : v' ∈ dirs) (h0 : 0 < height τ z) (h1 : height τ z < S)
    (he : lab (z + v) = lab (z + v')) : v = v' := by
  have t : ∀ q, height τ (w - q) = S - height τ q := fun q => by rw [height_turn, P.hw]
  have e : ∀ u, w - z + -u = w - (z + u) := fun u => by abel
  have up : ∀ {v v'}, v ∈ dirs → v' ∈ dirs → lab (z + v) = lab (z + v') → (S : ℤ) ≤ height τ (z + v) →
      0 < height τ (z + v') → v = v' := fun {v v'} hv hv' he h2 h3 => by
    have := P.s'.star (z := w - z) (neg_mem hv) (neg_mem hv') (by rw [t]; omega) (by rw [e, t]; omega)
      (.inl (by rw [e, t]; omega)) (by simpa only [e, sub_sub_cancel] using he)
    exact neg_injective this
  by_cases a0 : height τ (z + v) ≤ 0
  · by_cases b1 : height τ (z + v') < S
    · exact P.s.star hv hv' h0 b1 (.inl a0) he
    · exact absurd he (P.star_far hv hv' h0 h1 a0 (by omega))
  by_cases a1 : height τ (z + v) < S
  · by_cases b0 : height τ (z + v') ≤ 0
    · exact (P.s.star hv' hv h0 a1 (.inl b0) he.symm).symm
    by_cases b1 : height τ (z + v') < S
    · exact P.s.star hv hv' h0 b1 (.inr ⟨by omega, a1⟩) he
    · exact (up hv' hv he.symm (by omega) (by omega)).symm
  · by_cases b0 : height τ (z + v') ≤ 0
    · exact absurd he.symm (P.star_far hv' hv h0 h1 b0 (by omega))
    · exact up hv hv' he (by omega) (by omega)

/-! ## At a vertex of an end piece -/

theorem rel_cap {v : Fin n} (hv : v ∈ K) {X Y : β} : SpliceRel N N' ε ε' τ K K' S lab cap cap' (cap v) X Y ↔
    ∃ x y, N.srel ε v x y ∧ Side.Name Z K lab cap v x X ∧ Side.Name Z K lab cap v y Y := by
  constructor
  · rintro (⟨p, u, hu, ha, h2, rfl, rfl⟩ | h | ⟨u, -, -, hu, -, -, -, h2, -⟩)
    · by_cases p1 : height τ p < S
      · obtain ⟨-, -, -, h3, h4, h5⟩ := P.s.srel_of_tri hv hu ha p1 h2
        exact ⟨_, _, h3, h4, h5⟩
      · exfalso
        have t : height τ (w - p) ≤ 0 := by rw [height_turn, P.hw]; omega
        have ha' := act_turn P.hw ha
        have c : Corner τ T' (w - p) := ⟨-u, neg_mem hu, ⟨.inl (by have := Z'.T_pos; omega), ha'.2⟩⟩
        have hlt := P.s.lt
        rcases P.s'.cases_low c t with ⟨a1, a2⟩ | ⟨-, q, a1, a2, -, a3⟩
        · simp only [sub_sub_cancel] at a2
          exact P.apart v hv _ a1 (h2.symm.trans a2)
        · simp only [sub_sub_cancel] at a3
          exact P.s.off v hv (w - q) (by rw [height_turn, P.hw]; omega) (by rw [height_turn, P.hw]; omega)
            (h2.symm.trans a3)
    · exact P.s.srel_of_cap hv h
    · exact absurd h2.symm (P.apart v hv u hu)
  · rintro ⟨x, y, h1, h2, h3⟩
    obtain ⟨X', Y', k2, k3, k4⟩ := P.s.cap_of_srel hv h1
    rw [P.s.name_unique h2 k2, P.s.name_unique h3 k3]
    exact k4.imp_right .inl

end Pair

end Chambers
