import Chambers.Grow.Descend

/-!
# The strip between two cones (spec notes/g1-specs/2026-12-16-strip-r1.md, J and S6)

`Strip N c b φ l u A B`: the map `φ` is developed on the rungs with upper ends at heights in `(l, u + c − 1]`, that is on
all lattice triangles that meet the open strip `l < h < u`. The vertices inside have degree 6, and there is a vertex of
smaller degree at each of the heights `l` and `u`. `A` is the set of faces left of the walk through `(l, l + c]`, and `B`
the set of those right of the walk through `[u − c, u)`. The faces of the net are those of `A`, those of `B`, and the
different faces of the rungs with upper ends in `(l + c, u)`; and `A` and `B` have just the faces of the rungs with upper
ends in `[u, l + c]` in common. The reversal of the lattice turns a strip into a strip (`Strip.reverse`).

`exists_strip` joins the extension of the core row downward with that upward, and `Strip.long` shows `u ≥ l + c`. -/

namespace Chambers.Grow

open Classical PC Chambers.Disc

variable {n c b : ℕ} {N : Net n} {φ Ψ Φ Φ' : ℤ → ℤ → Fin n} {m l l' u : ℤ} {A B A₀ : Finset (Tri n)}

/-- The map `φ` seen from the other side. -/
def rev (φ : ℤ → ℤ → Fin n) : ℤ → ℤ → Fin n := fun s y => φ (-s) (-y)

theorem rev_rev : rev (rev φ) = φ := by funext s y; simp [rev]

/-- Two rungs with a triangle each are the same up to the period. -/
def Same (c b : ℕ) (i i' : Bool × ℤ × ℤ) : Prop := i.1 = i'.1 ∧ ∃ k : ℤ, i'.2.1 = i.2.1 + k * c ∧ i'.2.2 = i.2.2 + k * b

theorem Same.symm {i i' : Bool × ℤ × ℤ} (h : Same c b i i') : Same c b i' i := by
  obtain ⟨h1, k, h2, h3⟩ := h
  exact ⟨h1.symm, -k, by rw [h2]; ring, by rw [h3]; ring⟩

theorem Same.trans {i i' i'' : Bool × ℤ × ℤ} (h : Same c b i i') (h' : Same c b i' i'') : Same c b i i'' := by
  obtain ⟨h1, k, h2, h3⟩ := h
  obtain ⟨h1', k', h2', h3'⟩ := h'
  exact ⟨h1.trans h1', k + k', by rw [h2', h2]; ring, by rw [h3', h3]; ring⟩

theorem ht_mul (k s y : ℤ) : ht c b (s + k * c) (y + k * b) = ht c b s y := by unfold ht; ring

/-- A strip of flat triangles between a vertex of degree less than 6 at the height `l` and one at the height `u`. -/
structure Strip (N : Net n) (c b : ℕ) (φ : ℤ → ℤ → Fin n) (l u : ℤ) (A B : Finset (Tri n)) : Prop where
  lt : l < u
  dev : Dev N c b φ l (u + c - 1)
  flat : ∀ s y, l < ht c b s y → ht c b s y < u → (linkOf N.faces (φ s y)).length = 6
  cone0 : ∃ s y, ht c b s y = l ∧ (linkOf N.faces (φ s y)).length ≠ 6
  cone1 : ∃ s y, ht c b s y = u ∧ (linkOf N.faces (φ s y)).length ≠ 6
  low : Bounds N c (path φ (win c b (l + c))) A
  high : Bounds N c (path (rev φ) (win c b (-u + c))) B
  defA : ∑ v ∈ side N c (path φ (win c b (l + c))) A, N.deficit v = 6
  defB : ∑ v ∈ side N c (path (rev φ) (win c b (-u + c))) B, N.deficit v = 6
  both : ∀ t s y, u ≤ ht c b s y → ht c b s y ≤ l + c → rungFace N φ (t, s, y) ∈ A ∧ rungFace N φ (t, s, y) ∈ B
  inter : ∀ f ∈ A, f ∈ B → ∃ t s y, u ≤ ht c b s y ∧ ht c b s y ≤ l + c ∧ rungFace N φ (t, s, y) = f
  mid : ∀ t s y, l + c < ht c b s y → ht c b s y < u → rungFace N φ (t, s, y) ∉ A ∧ rungFace N φ (t, s, y) ∉ B
  cover : ∀ f ∈ N.faces, f ∈ A ∨ f ∈ B ∨ ∃ t s y, l + c < ht c b s y ∧ ht c b s y < u ∧ rungFace N φ (t, s, y) = f
  inj : ∀ t s y t' s' y', rungFace N φ (t, s, y) = rungFace N φ (t', s', y') →
    ((u ≤ ht c b s y ∧ ht c b s y ≤ l + c) ∧ u ≤ ht c b s' y' ∧ ht c b s' y' ≤ l + c) ∨
      ((l + c < ht c b s y ∧ ht c b s y < u) ∧ l + c < ht c b s' y' ∧ ht c b s' y' < u) →
    Same c b (t, s, y) (t', s', y')
  cardA : A.card ≤ if b = 0 then c ^ 2 + 2 * c - 4 else c ^ 2 - 2
  cardB : B.card ≤ if b = 0 then c ^ 2 + 2 * c - 4 else c ^ 2 - 2
  area : 2 * (n : ℤ) - 4 = A.card + B.card + 2 * ∑ s ∈ Finset.Ico (0 : ℤ) c, (win c b (l + c) s - win c b (u - 1) s)

/-- The rung of `rev φ` at the height `c − H` that has the same face. -/
theorem rungFace_rev {s y : ℤ} (h : Rung N φ s y) (t : Bool) :
    rungFace N (rev φ) (!t, -s, -y - 1) = rungFace N φ (t, s, y) := rungFace_reverse h t

theorem ht_rev (s y : ℤ) : ht c b (-s) (-y - 1) = c - ht c b s y := by rw [ht_pred, ht_neg]; ring

theorem sum_win_rev (hc : 0 < c) (hb : b ≤ c) (p q : ℤ) :
    ∑ s ∈ Finset.Ico (0 : ℤ) c, (win c b (-q - 1 + c) s - win c b (-p - 1 + c) s) =
      ∑ s ∈ Finset.Ico (0 : ℤ) c, (win c b p s - win c b q s) := by
  rw [Finset.sum_congr rfl fun s _ => show win c b (-q - 1 + c) s - win c b (-p - 1 + c) s =
    (fun s => win c b p s - win c b q s) (-s) by rw [win_reverse hc, win_reverse hc]; ring]
  refine sum_mul_period (g := fun s => win c b p s - win c b q s) fun s => ?_
  simp only [(win_stair hc hb p).per, (win_stair hc hb q).per]; ring

theorem Strip.reverse (h : Strip N c b φ l u A B) (hc : 0 < c) (hb : b ≤ c) :
    Strip N c b (rev φ) (-u) (-l) B A := by
  have hlt := h.lt
  -- a rung of `rev φ` as a rung of `φ`
  have hrung : ∀ t s y, l < c - ht c b s y → c - ht c b s y ≤ u + c - 1 →
      rungFace N (rev φ) (t, s, y) = rungFace N φ (!t, -s, -y - 1) := fun t s y h1 h2 => by
    have := rungFace_rev (h.dev.rung (-s) (-y - 1) (by rw [ht_rev]; exact h1) (by rw [ht_rev]; exact h2)) (!t)
    rwa [Bool.not_not, neg_neg, show -(-y - 1) - 1 = y by ring] at this
  have hheight : ∀ s y, ht c b (-s) (-y - 1) = c - ht c b s y := ht_rev
  refine ⟨by omega, ?_, fun s y h1 h2 => h.flat _ _ ?_ ?_, ?_, ?_, h.high, ?_, h.defB, ?_, fun t s y h1 h2 => ?_,
    fun f h1 h2 => ?_, fun t s y h1 h2 => ?_, fun f hf => ?_, fun t s y t' s' y' he hs => ?_, h.cardB, h.cardA, ?_⟩
  · have := h.dev.reverse
    rw [show (c : ℤ) - (u + c - 1) - 1 = -u by ring, show (c : ℤ) - l - 1 = -l + c - 1 by ring] at this
    exact this
  · rw [ht_neg]; omega
  · rw [ht_neg]; omega
  · obtain ⟨s, y, h1, h2⟩ := h.cone1
    exact ⟨-s, -y, by rw [ht_neg, h1], by simpa [rev] using h2⟩
  · obtain ⟨s, y, h1, h2⟩ := h.cone0
    exact ⟨-s, -y, by rw [ht_neg, h1], by simpa [rev] using h2⟩
  · rw [rev_rev, neg_neg]; exact h.low
  · rw [rev_rev, neg_neg]; exact h.defA
  · rw [hrung _ _ _ (by omega) (by omega)]
    exact (h.both _ _ _ (by rw [hheight]; omega) (by rw [hheight]; omega)).symm
  · obtain ⟨t, s, y, k1, k2, rfl⟩ := h.inter f h2 h1
    exact ⟨!t, -s, -y - 1, by rw [hheight]; omega, by rw [hheight]; omega,
      rungFace_rev (h.dev.rung s y (by omega) (by omega)) t⟩
  · rw [hrung _ _ _ (by omega) (by omega)]
    exact (h.mid _ _ _ (by rw [hheight]; omega) (by rw [hheight]; omega)).symm
  · rcases h.cover f hf with k | k | ⟨t, s, y, k1, k2, rfl⟩
    · exact .inr (.inl k)
    · exact .inl k
    · exact .inr (.inr ⟨!t, -s, -y - 1, by rw [hheight]; omega, by rw [hheight]; omega,
        rungFace_rev (h.dev.rung s y (by omega) (by omega)) t⟩)
  · rw [hrung _ _ _ (by omega) (by omega), hrung _ _ _ (by omega) (by omega)] at he
    obtain ⟨k1, k, k2, k3⟩ := h.inj _ _ _ _ _ _ he (by rw [hheight, hheight]; omega)
    refine ⟨by simpa using k1, -k, ?_, ?_⟩ <;> simp only at k2 k3 ⊢ <;> linarith
  · have := sum_win_rev hc hb (l + c) (u - 1)
    rw [show -(u - 1) - 1 + (c : ℤ) = -u + c by ring, show -(l + c) - 1 + (c : ℤ) = -l - 1 by ring] at this
    rw [this, h.area]; ring

/-! ## Joining the two extensions -/

/-- The map equal to `Φ` at heights at most `m` and to the reversed map `Φ'` above. -/
noncomputable def join (c b : ℕ) (m : ℤ) (Φ Φ' : ℤ → ℤ → Fin n) : ℤ → ℤ → Fin n :=
  fun s y => if ht c b s y ≤ m then Φ s y else rev Φ' s y

theorem rung_congr (hb : b ≤ c) {s y : ℤ} (h : Rung N Φ s y)
    (he : ∀ s' y', ht c b s y - c ≤ ht c b s' y' → ht c b s' y' ≤ ht c b s y → φ s' y' = Φ s' y') : Rung N φ s y := by
  have hb' : (b : ℤ) ≤ c := by exact_mod_cast hb
  unfold Rung
  rw [he s y (by omega) le_rfl, he (s + 1) (y + 1) (by rw [ht_succ, ht_right]; omega) (by rw [ht_succ, ht_right]; omega),
    he s (y + 1) (by rw [ht_succ]) (by rw [ht_succ]; omega), he (s - 1) y (by rw [ht_left]; omega) (by rw [ht_left]; omega)]
  exact h

theorem rungFace_eq (hb : b ≤ c) {t : Bool} {s y : ℤ}
    (he : ∀ s' y', ht c b s y - c ≤ ht c b s' y' → ht c b s' y' ≤ ht c b s y → φ s' y' = Φ s' y') :
    rungFace N φ (t, s, y) = rungFace N Φ (t, s, y) :=
  rungFace_congr fun _ hz => he _ _ (pts_ht (c := c) hb hz).1 (pts_ht (c := c) hb hz).2

/-- Rungs with the same face are the same up to the period, when the faces of one period are different. -/
theorem same_of_inj (hc : 0 < c) {p q : ℤ} (hper : ∀ s y, Φ (s + c) (y + b) = Φ s y)
    (hinj : Set.InjOn (rungFace N Φ) (between c (win c b p) (win c b q))) {t t' : Bool} {s y s' y' : ℤ}
    (h1 : q < ht c b s y) (h2 : ht c b s y ≤ p) (h1' : q < ht c b s' y') (h2' : ht c b s' y' ≤ p)
    (he : rungFace N Φ (t, s, y) = rungFace N Φ (t', s', y')) : Same c b (t, s, y) (t', s', y') := by
  have key : ∀ t s y, q < ht c b s y → ht c b s y ≤ p → ∃ i ∈ between c (win c b p) (win c b q),
      Same c b (t, s, y) i ∧ rungFace N Φ i = rungFace N Φ (t, s, y) := fun t s y h1 h2 => by
    have hc' : (0 : ℤ) < c := by exact_mod_cast hc
    have e1 := Int.emod_nonneg s hc'.ne'
    have e2 := Int.emod_lt_of_pos s hc'
    have e3 : s + -(s / c) * c = s % c := by have := Int.emod_add_mul_ediv s c; linarith
    refine ⟨(t, s + -(s / c) * c, y + -(s / c) * b), (mem_between_win hc).mpr ⟨by rw [e3]; exact ⟨e1, e2⟩, ?_, ?_⟩,
      ⟨rfl, _, rfl, rfl⟩, rungFace_per hper _ _ _ _⟩ <;> rw [ht_mul] <;> assumption
  obtain ⟨i, hi, hs, hf⟩ := key t s y h1 h2
  obtain ⟨i', hi', hs', hf'⟩ := key t' s' y' h1' h2'
  have := hinj hi hi' (by rw [hf, hf', he])
  subst this
  exact hs.trans hs'.symm

theorem same_rev {t t' : Bool} {s y s' y' : ℤ} (h : Same c b (!t, -s, -y - 1) (!t', -s', -y' - 1)) :
    Same c b (t, s, y) (t', s', y') := by
  obtain ⟨h1, k, h2, h3⟩ := h
  refine ⟨by simpa using h1, -k, ?_, ?_⟩ <;> simp only at h2 h3 ⊢ <;> linarith

theorem Same.ht_eq {t t' : Bool} {s y s' y' : ℤ} (h : Same c b (t, s, y) (t', s', y')) : ht c b s' y' = ht c b s y := by
  obtain ⟨-, k, h2, h3⟩ := h
  simp only at h2 h3
  rw [h2, h3, ht_mul]

namespace Down

variable (h : Down N c b Ψ m A₀ Φ l) (hC : Core N c b Ψ m A₀) (hc : 0 < c) (hb : b ≤ c) {t : Bool} {s y : ℤ}
include h hc hb

omit hc in
theorem core_eq (h1 : m < ht c b s y) : rungFace N Φ (t, s, y) = rungFace N Ψ (t, s, y) :=
  rungFace_eq hb fun _ _ k _ => h.agree _ _ (by omega)

include hC

/-- The faces of the core row that are not used are those of the rungs with upper ends at heights at most `l + c`. -/
theorem core_mem (h1 : m < ht c b s y) (h2 : ht c b s y ≤ m + c) :
    rungFace N Ψ (t, s, y) ∈ rest N c b m A₀ Φ l ↔ ht c b s y ≤ l + c := by
  have hle := h.le
  constructor
  · intro h3
    by_contra h4
    exact (Finset.mem_sdiff.mp h3).2 ((mem_used_win hc hb h.dev.per).mpr ⟨t, s, y, not_le.mp h4, h2, h.core_eq hb h1⟩)
  · intro h3
    refine Finset.mem_sdiff.mpr ⟨hC.sub ((mem_used_win hc hb hC.dev.per).mpr ⟨t, s, y, h1, h2, rfl⟩), fun h4 => ?_⟩
    obtain ⟨t', s', y', k1, k2, k3⟩ := (mem_used_win hc hb h.dev.per).mp h4
    by_cases k4 : m < ht c b s' y'
    · rw [h.core_eq hb k4] at k3
      have := (same_of_inj hc hC.dev.per hC.inj k4 k2 h1 h2 k3).ht_eq
      omega
    · omega

/-- The faces of the rungs used below the core row are in `A₀` and not in the core row. -/
theorem deep (h1 : l + c < ht c b s y) (h2 : ht c b s y ≤ m) :
    rungFace N Φ (t, s, y) ∈ A₀ ∧ rungFace N Φ (t, s, y) ∉ used N c Ψ (win c b (m + c)) (win c b m) := by
  have hle := h.le
  refine ⟨h.sub ((mem_used_win hc hb h.dev.per).mpr ⟨t, s, y, h1, by omega, rfl⟩), fun h4 => ?_⟩
  obtain ⟨t', s', y', k1, k2, k3⟩ := (mem_used_win hc hb hC.dev.per).mp h4
  rw [← h.core_eq hb k1] at k3
  have := (same_of_inj hc h.dev.per h.inj (by omega) k2 h1 (by omega) k3).ht_eq
  omega

omit hC hb in
theorem card_rest : ((rest N c b m A₀ Φ l).card : ℤ) +
    2 * ∑ s ∈ Finset.Ico (0 : ℤ) c, (win c b (l + c) s - win c b (m + c) s) = A₀.card := by
  have hle := h.le
  have h1 := card_used (win_mono (b := b) hc (by omega : l + c ≤ m + c)) h.inj
  have h2 := Finset.card_sdiff_add_card_eq_card h.sub
  rw [← h1, rest]
  exact_mod_cast h2

end Down

/-- **The joined strip.** -/
theorem exists_strip (hC : Core N c b Ψ m A₀) (h3 : 3 ≤ c) (hbc : b < c) (h6 : N.SixNet) (hc6 : c ≤ 6)
    (hl : N.balLen = c) : ∃ φ l u A B, Strip N c b φ l u A B := by
  have hc : 0 < c := by omega
  set U := used N c Ψ (win c b (m + c)) (win c b m) with hU
  set A₁ := N.faces.toFinset \ (A₀ \ U) with hA₁
  have hR : Core N c b (rev Ψ) (-m - 1) A₁ := hC.reverse hc hbc.le
  have hU' : used N c (rev Ψ) (win c b (-m - 1 + c)) (win c b (-m - 1)) = U := by
    have := used_reverse hc hbc.le hC.dev
    rw [show (c : ℤ) - m - 1 = -m - 1 + c by ring, show (c : ℤ) - (m + c) - 1 = -m - 1 by ring] at this
    exact this
  obtain ⟨l, Φ, h, s₀, y₀, hz, hcone⟩ := exists_down hC hc hbc h6 hc6 hl
  obtain ⟨l', Φ', h', s₁, y₁, hz', hcone'⟩ := exists_down hR hc hbc h6 hc6 hl
  have hle := h.le
  have hle' := h'.le
  obtain ⟨u, rfl⟩ : ∃ u, l' = -u := ⟨-l', by ring⟩
  set φ := join c b m Φ Φ' with hφ
  -- the joined map is the lower map at heights at most `m + c`, and the upper one above `m − c`
  have low : ∀ s y, ht c b s y ≤ m + c → φ s y = Φ s y := fun s y k => by
    rw [hφ, join]
    split_ifs with k1
    · rfl
    · rw [rev, h'.agree _ _ (by rw [ht_neg]; omega), h.agree _ _ (by omega)]; simp [rev]
  have high : ∀ s y, m - c < ht c b s y → φ s y = rev Φ' s y := fun s y k => by
    rw [hφ, join]
    split_ifs with k1
    · rw [rev, h'.agree _ _ (by rw [ht_neg]; omega), h.agree _ _ (by omega)]; simp [rev]
    · rfl
  have hrev : ∀ s y, ht c b s y < c - m → rev φ s y = Φ' s y := fun s y k => by
    rw [rev, high _ _ (by rw [ht_neg]; omega), rev, neg_neg, neg_neg]
  have hd' : Dev N c b (rev Φ') m (u + c - 1) := by
    have := h'.dev.reverse
    rw [show (c : ℤ) - (-m - 1 + c) - 1 = m by ring, show (c : ℤ) - -u - 1 = u + c - 1 by ring] at this
    exact this
  -- the faces of the rungs
  have flow : ∀ t s y, ht c b s y ≤ m + c → rungFace N φ (t, s, y) = rungFace N Φ (t, s, y) := fun t s y k =>
    rungFace_eq hbc.le fun _ _ _ k2 => low _ _ (by omega)
  have fhigh : ∀ t s y, m < ht c b s y → ht c b s y ≤ u + c - 1 →
      rungFace N φ (t, s, y) = rungFace N Φ' (!t, -s, -y - 1) := fun t s y k k2 => by
    rw [rungFace_eq (Φ := rev Φ') hbc.le fun _ _ k1 _ => high _ _ (by omega), ← rungFace_rev (hd'.rung s y k k2), rev_rev]
  have fcore : ∀ t s y, m < ht c b s y → ht c b s y ≤ m + c → rungFace N φ (t, s, y) = rungFace N Ψ (t, s, y) :=
    fun t s y k k2 => (flow t s y k2).trans (h.core_eq hbc.le k)
  have fcore' : ∀ t s y, m < ht c b s y → ht c b s y ≤ m + c →
      rungFace N φ (t, s, y) = rungFace N (rev Ψ) (!t, -s, -y - 1) := fun t s y k k2 =>
    (fcore t s y k k2).trans (rungFace_rev (hC.dev.rung s y k k2) t).symm
  -- membership in the faces left
  have inA : ∀ t s y, m < ht c b s y → ht c b s y ≤ m + c →
      (rungFace N φ (t, s, y) ∈ rest N c b m A₀ Φ l ↔ ht c b s y ≤ l + c) := fun t s y k k2 => by
    rw [fcore t s y k k2]; exact h.core_mem hC hc hbc.le k k2
  have inB : ∀ t s y, m < ht c b s y → ht c b s y ≤ m + c →
      (rungFace N φ (t, s, y) ∈ rest N c b (-m - 1) A₁ Φ' (-u) ↔ u ≤ ht c b s y) := fun t s y k k2 => by
    rw [fcore' t s y k k2, h'.core_mem hR hc hbc.le (by rw [ht_rev]; omega) (by rw [ht_rev]; omega), ht_rev]
    constructor <;> intro <;> omega
  have deepA : ∀ t s y, l + c < ht c b s y → ht c b s y ≤ m →
      rungFace N φ (t, s, y) ∈ A₀ ∧ rungFace N φ (t, s, y) ∉ U := fun t s y k k2 => by
    rw [flow t s y (by omega)]; exact h.deep hC hc hbc.le k k2
  have deepB : ∀ t s y, m + c < ht c b s y → ht c b s y < u →
      rungFace N φ (t, s, y) ∉ A₀ ∧ rungFace N φ (t, s, y) ∉ U := fun t s y k k2 => by
    have := h'.deep hR hc hbc.le (t := !t) (s := -s) (y := -y - 1) (by rw [ht_rev]; omega) (by rw [ht_rev]; omega)
    rw [hU', ← fhigh t s y (by omega) (by omega)] at this
    exact ⟨fun k3 => (Finset.mem_sdiff.mp this.1).2 (Finset.mem_sdiff.mpr ⟨k3, this.2⟩), this.2⟩
  have same' : ∀ t s y t' s' y', m < ht c b s y → ht c b s y < u → m < ht c b s' y' → ht c b s' y' < u →
      rungFace N φ (t, s, y) = rungFace N φ (t', s', y') → Same c b (t, s, y) (t', s', y') :=
    fun t s y t' s' y' k1 k2 k1' k2' he => by
      rw [fhigh _ _ _ k1 (by omega), fhigh _ _ _ k1' (by omega)] at he
      exact same_rev (same_of_inj hc h'.dev.per h'.inj (by rw [ht_rev]; omega) (by rw [ht_rev]; omega)
        (by rw [ht_rev]; omega) (by rw [ht_rev]; omega) he)
  have pA : path φ (win c b (l + c)) = path Φ (win c b (l + c)) := funext fun s => by
    have := (ht_win (b := b) hc (l + c) s).2
    exact low _ _ (by omega)
  have pB : path (rev φ) (win c b (-u + c)) = path Φ' (win c b (-u + c)) := funext fun s => by
    have := (ht_win (b := b) hc (-u + c) s).2
    exact hrev _ _ (by omega)
  have hcard : (A₀.card : ℤ) + A₁.card = N.faces.toFinset.card + 2 * c := by
    have a1 := Finset.card_sdiff_add_card_eq_card (fun f hf =>
      List.mem_toFinset.mpr (hC.bounds.sub f (Finset.mem_sdiff.mp hf).1) : A₀ \ U ⊆ N.faces.toFinset)
    have a2 := Finset.card_sdiff_add_card_eq_card hC.sub
    have a3 := card_used (win_mono (b := b) hc (by omega : m ≤ m + c)) hC.inj
    rw [sum_win_succ hc] at a3
    rw [← hU] at a2 a3
    rw [← hA₁] at a1
    omega
  refine ⟨φ, l, u, rest N c b m A₀ Φ l, rest N c b (-m - 1) A₁ Φ' (-u), by omega, ⟨fun s y => ?_, fun s y k1 k2 => ?_⟩,
    fun s y k1 k2 => ?_, ⟨s₀, y₀, hz, by rwa [low _ _ (by omega)]⟩, ⟨-s₁, -y₁, by rw [ht_neg, hz', neg_neg], ?_⟩,
    pA ▸ h.bounds hC hc hbc, pB ▸ h'.bounds hR hc hbc, pA ▸ h.deficit hC hc hbc h6, pB ▸ h'.deficit hR hc hbc h6,
    fun t s y k1 k2 => ⟨(inA t s y (by omega) (by omega)).mpr k2, (inB t s y (by omega) (by omega)).mpr k1⟩,
    fun f k1 k2 => ?_, fun t s y k1 k2 => ?_, fun f hf => ?_, fun t s y t' s' y' he hs => ?_,
    h.area hC h3 hbc h6 hc6 hl hz hcone, h'.area hR h3 hbc h6 hc6 hl hz' hcone', ?_⟩
  · simp only [hφ, join, ht_per, h.dev.per, hd'.per]
  · by_cases k : ht c b s y ≤ m + c
    · exact rung_congr hbc.le (h.dev.rung s y k1 k) fun _ _ _ k3 => low _ _ (by omega)
    · exact rung_congr hbc.le (hd'.rung s y (by omega) k2) fun _ _ k3 _ => high _ _ (by omega)
  · by_cases k : ht c b s y ≤ m
    · rw [low _ _ (by omega)]; exact h.flat s y k1 k
    · rw [high _ _ (by omega)]; exact h'.flat (-s) (-y) (by rw [ht_neg]; omega) (by rw [ht_neg]; omega)
  · rw [high _ _ (by rw [ht_neg, hz']; omega), rev, neg_neg, neg_neg]; exact hcone'
  · have a1 := (Finset.mem_sdiff.mp k1).1
    have a2 := (Finset.mem_sdiff.mp k2).1
    have a3 : f ∈ U := by
      by_contra a3
      exact (Finset.mem_sdiff.mp a2).2 (Finset.mem_sdiff.mpr ⟨a1, a3⟩)
    obtain ⟨t, s, y, b1, b2, rfl⟩ := (mem_used_win hc hbc.le hC.dev.per).mp a3
    rw [← fcore t s y b1 b2] at k1 k2
    exact ⟨t, s, y, (inB t s y b1 b2).mp k2, (inA t s y b1 b2).mp k1, fcore t s y b1 b2⟩
  · constructor
    · by_cases k : m < ht c b s y
      · by_cases k' : ht c b s y ≤ m + c
        · rw [inA t s y k k']; omega
        · exact fun k3 => (deepB t s y (by omega) k2).1 (Finset.mem_sdiff.mp k3).1
      · rw [flow t s y (by omega)]; exact h.mem_rest_row hc hbc k1 (by omega)
    · by_cases k : m < ht c b s y
      · rw [fhigh t s y k (by omega)]
        exact h'.mem_rest_row hc hbc (by rw [ht_rev]; omega) (by rw [ht_rev]; omega)
      · exact fun k3 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp k3).1).2
          (Finset.mem_sdiff.mpr (deepA t s y k1 (by omega)))
  · by_cases k : f ∈ A₀ \ U
    · by_cases k' : f ∈ rest N c b m A₀ Φ l
      · exact .inl k'
      · have k2 : f ∈ used N c Φ (win c b (m + c)) (win c b (l + c)) := by
          by_contra k2
          exact k' (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp k).1, k2⟩)
        obtain ⟨t, s, y, b1, b2, rfl⟩ := (mem_used_win hc hbc.le h.dev.per).mp k2
        rw [← flow t s y b2]
        by_cases b3 : ht c b s y < u
        · exact .inr (.inr ⟨t, s, y, b1, b3, rfl⟩)
        · exact .inr (.inl ((inB t s y (by omega) b2).mpr (by omega)))
    · have k0 : f ∈ A₁ := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hf, k⟩
      by_cases k' : f ∈ rest N c b (-m - 1) A₁ Φ' (-u)
      · exact .inr (.inl k')
      · have k2 : f ∈ used N c Φ' (win c b (-m - 1 + c)) (win c b (-u + c)) := by
          by_contra k2
          exact k' (Finset.mem_sdiff.mpr ⟨k0, k2⟩)
        obtain ⟨t, s, y, b1, b2, rfl⟩ := (mem_used_win hc hbc.le h'.dev.per).mp k2
        have b3 := ht_rev (c := c) (b := b) s y
        have b4 := fhigh (!t) (-s) (-y - 1) (by omega) (by omega)
        rw [Bool.not_not, neg_neg, show -(-y - 1) - 1 = y by ring] at b4
        rw [← b4]
        by_cases b5 : l + c < ht c b (-s) (-y - 1)
        · exact .inr (.inr ⟨!t, -s, -y - 1, b5, by omega, rfl⟩)
        · exact .inl ((inA _ _ _ (by omega) (by omega)).mpr (by omega))
  · rcases hs with ⟨⟨a1, a2⟩, a3, a4⟩ | ⟨⟨a1, a2⟩, a3, a4⟩
    · rw [fcore _ _ _ (by omega) (by omega), fcore _ _ _ (by omega) (by omega)] at he
      exact same_of_inj hc hC.dev.per hC.inj (by omega) (by omega) (by omega) (by omega) he
    · by_cases b1 : ht c b s y ≤ m <;> by_cases b2 : ht c b s' y' ≤ m
      · rw [flow _ _ _ (by omega), flow _ _ _ (by omega)] at he
        exact same_of_inj hc h.dev.per h.inj (by omega) (by omega) (by omega) (by omega) he
      · by_cases b3 : ht c b s' y' ≤ m + c
        · rw [flow _ _ _ (by omega), flow _ _ _ (by omega)] at he
          exact same_of_inj hc h.dev.per h.inj (by omega) (by omega) (by omega) (by omega) he
        · exact absurd (he ▸ (deepA t s y a1 b1).1) (deepB t' s' y' (by omega) a4).1
      · by_cases b3 : ht c b s y ≤ m + c
        · rw [flow _ _ _ (by omega), flow _ _ _ (by omega)] at he
          exact same_of_inj hc h.dev.per h.inj (by omega) (by omega) (by omega) (by omega) he
        · exact absurd (he ▸ (deepA t' s' y' a3 b2).1) (deepB t s y (by omega) a2).1
      · exact same' _ _ _ _ _ _ (by omega) a2 (by omega) a4 he
  · have a1 := h.card_rest hc
    have a2 := h'.card_rest hc
    have a3 := N.faces_add_four
    have a4 : N.faces.toFinset.card = N.faces.length := List.toFinset_card_of_nodup N.nodup_faces
    have a5 := sum_win_rev hc hbc.le m (u - 1)
    have a6 := sum_win_succ (b := b) hc m
    rw [show -(u - 1) - 1 + (c : ℤ) = -u + c by ring] at a5
    rw [a5] at a2
    simp only [Finset.sum_sub_distrib] at a1 a2 a6 ⊢
    omega

/-! ## The length -/

namespace Strip

variable (h : Strip N c b φ l u A B) (hc : 3 ≤ c) (hbc : b < c) (hn : (if c = 3 then 9 else c ^ 2 - 1) ≤ n)
include h hc hbc hn

/-- If the cones are close, all points at the heights in `[u, l + c]` are equal up to the period (`b > 0`). -/
theorem close (hb : b ≠ 0) {s y s' y' : ℤ} (h1 : u ≤ ht c b s y) (h2 : ht c b s y ≤ l + c) (h1' : u ≤ ht c b s' y')
    (h2' : ht c b s' y' ≤ l + c) : Same c b (true, s, y) (true, s', y') := by
  have hc0 : 0 < c := by omega
  have hlu : u - 1 ≤ l + c := by omega
  have hA := h.cardA
  have hB := h.cardB
  rw [if_neg hb] at hA hB
  have ha := h.area
  have h9 : 9 ≤ c ^ 2 := by nlinarith
  have hk := card_between (c := c) (win_mono (b := b) hc0 hlu)
  have hneg : ∑ s ∈ Finset.Ico (0 : ℤ) c, (win c b (u - 1) s - win c b (l + c) s) =
      -∑ s ∈ Finset.Ico (0 : ℤ) c, (win c b (l + c) s - win c b (u - 1) s) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hneg] at hk
  have hcard : (between c (win c b (l + c)) (win c b (u - 1))).card ≤ 2 := by
    split_ifs at hn with h3
    · subst h3; omega
    · omega
  -- the points of one period
  set S := ((between c (win c b (l + c)) (win c b (u - 1))).filter fun i => i.1 = true) with hS
  have hS1 : S.card ≤ 1 := by
    have h1 : (S.image fun i => (false, i.2)).card = S.card := Finset.card_image_of_injOn (by
      rintro ⟨t, p⟩ hi ⟨t', p'⟩ hi' he
      have e1 := (Finset.mem_filter.mp hi).2
      have e2 := (Finset.mem_filter.mp hi').2
      simp only [Prod.mk.injEq, true_and] at e1 e2 he ⊢
      exact ⟨e1.trans e2.symm, he⟩)
    have h2 : Disjoint S (S.image fun i => (false, i.2)) := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi'
      simpa using (Finset.mem_filter.mp hi).2
    have h3 : S ∪ S.image (fun i => (false, i.2)) ⊆ between c (win c b (l + c)) (win c b (u - 1)) := by
      refine Finset.union_subset (Finset.filter_subset _ _) fun i hi => ?_
      obtain ⟨⟨t, s, y⟩, hj, rfl⟩ := Finset.mem_image.mp hi
      have := (Finset.mem_filter.mp hj).1
      rw [mem_between] at this ⊢
      exact this
    have h4 := Finset.card_le_card h3
    rw [Finset.card_union_of_disjoint h2, h1] at h4
    omega
  have key : ∀ s y, u ≤ ht c b s y → ht c b s y ≤ l + c → ∃ i ∈ S, Same c b (true, s, y) i := fun s y h1 h2 => by
    have hc' : (0 : ℤ) < c := by exact_mod_cast hc0
    have e1 := Int.emod_nonneg s hc'.ne'
    have e2 := Int.emod_lt_of_pos s hc'
    have e3 : s + -(s / c) * c = s % c := by have := Int.emod_add_mul_ediv s c; linarith
    refine ⟨(true, s + -(s / c) * c, y + -(s / c) * b), Finset.mem_filter.mpr ⟨(mem_between_win hc0).mpr
      ⟨by rw [e3]; exact ⟨e1, e2⟩, ?_, ?_⟩, rfl⟩, ⟨rfl, _, rfl, rfl⟩⟩ <;> rw [ht_mul] <;> omega
  obtain ⟨i, hi, hs⟩ := key s y h1 h2
  obtain ⟨i', hi', hs'⟩ := key s' y' h1' h2'
  obtain rfl := Finset.card_le_one.mp hS1 i hi i' hi'
  exact hs.trans hs'.symm

/-- **The strip is at least as long as its circumference.** -/
theorem long : l + c ≤ u := by
  by_contra hcon
  obtain ⟨s, y, h1, -⟩ := h.cone0
  obtain ⟨s', y', h2, -⟩ := h.cone1
  have hlt := h.lt
  by_cases hb : b = 0
  · subst hb
    have hmul : ∀ s y, ht c 0 s y = c * -y := fun s y => by unfold ht; push_cast; ring
    rw [hmul] at h1 h2
    have h3 : (c : ℤ) * -y < c * -y' := by omega
    have h4 : (c : ℤ) * -y' < c * (-y + 1) := by rw [mul_add]; omega
    have h5 := lt_of_mul_lt_mul_left h3 (by omega)
    have h6 := lt_of_mul_lt_mul_left h4 (by omega)
    omega
  · have := (h.close hc hbc hn hb (s := s) (y := y - 1) (s' := s') (y' := y') (by rw [ht_pred]; omega)
      (by rw [ht_pred]; omega) (by omega) (by omega)).ht_eq
    rw [ht_pred] at this
    omega

end Strip

end Chambers.Grow
