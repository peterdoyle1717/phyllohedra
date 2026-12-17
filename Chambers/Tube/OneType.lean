import Chambers.Tube.Converse

/-!
# A phyllohedron has one type (spec notes/g1-specs/2026-12-16-one-type-r0.md, r1)

Two tubes `Z` and `X` of one circumference `c`, both longer than `c² / 2`, in a 6-net have the same period. Otherwise every row of
`X` has a low or a high edge for the heights of `Z`, a row has not both, and the mark does not change from one row to the
next; so the rows of `X` are all on one side of an end piece of `Z`, which then holds all the deficit of an end piece of `X`
and misses one of its cones. -/

namespace Chambers

open Classical Tube Net Grow Chambers.Disc

variable {n : ℕ} {N : Net n}

/-! ## Closed walks of heights -/

/-- A closed walk of `g` steps with a low and a high edge is at least as long as the way from the bottom to the top and back. -/
theorem variation {f : ℤ → ℤ} {g : ℕ} {c T : ℤ} (hg : 2 ≤ g) (hc : 0 ≤ c) (hf : ∀ s, f (s + g) = f s)
    (h1 : ∀ s, |f (s + 1) - f s| ≤ c) {i j : ℤ} (hi : f i + f (i + 1) ≤ c) (hj : 2 * T - c ≤ f j + f (j + 1)) : 2 * T ≤ c * g := by
  have hg' : (2 : ℤ) ≤ g := by exact_mod_cast hg
  have walk : ∀ (k : ℕ) (s : ℤ), |f (s + k) - f s| ≤ c * k := by
    intro k s
    induction k with
    | zero => simp
    | succ k ih =>
      have := h1 (s + k)
      push_cast
      rw [← add_assoc]
      rw [abs_le] at *
      constructor <;> linarith [ih.1, ih.2, this.1, this.2]
  -- `j` in the period that starts at `i`
  obtain ⟨j, hj0, hj1, hj⟩ : ∃ j, i ≤ j ∧ j < i + g ∧ 2 * T - c ≤ f j + f (j + 1) := by
    have m1 := Int.emod_nonneg (j - i) (by omega : (g : ℤ) ≠ 0)
    have m2 := Int.emod_lt_of_pos (j - i) (by omega : (0 : ℤ) < g)
    have e := Int.emod_add_mul_ediv (j - i) g
    refine ⟨i + (j - i) % g, by omega, by omega, ?_⟩
    have p := fun s => per_mul hf s (-((j - i) / g))
    have e1 : i + (j - i) % g = j + -((j - i) / g) * g := by linarith
    rw [e1, p, show j + -((j - i) / g) * (g : ℤ) + 1 = j + 1 + -((j - i) / g) * g by ring, p]
    exact hj
  rcases eq_or_lt_of_le hj0 with rfl | hlt
  · nlinarith
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, j = i + 1 + k := ⟨(j - i - 1).toNat, by omega⟩
    obtain ⟨k', hk'⟩ : ∃ k' : ℕ, i + g = j + 1 + k' := ⟨(i + g - j - 1).toNat, by omega⟩
    have a1 := (abs_le.mp (walk k (i + 1))).2
    have a2 := (abs_le.mp (walk k' (j + 1))).1
    rw [← hk', hf] at a2
    rw [← hk] at a1
    have e : c * (k : ℤ) + c * k' = c * (g - 2) := by rw [← mul_add]; congr 1; omega
    linarith

/-- Two closed walks that differ at the places `E`, no two of them consecutive; one has a low edge and no high one, the other a
high edge and no low one. Then this happens at one place, or the walks are long. -/
theorem exchange {f f' : ℤ → ℤ} {E : ℤ → Prop} {g : ℕ} {c T : ℤ} (hg : 2 ≤ g) (hc : 0 ≤ c) (hT : c * g < 2 * T)
    (hf : ∀ s, f (s + g) = f s) (hf' : ∀ s, f' (s + g) = f' s) (hE : ∀ s, E (s + g) ↔ E s) (h0 : ∀ s, ¬ E s → f' s = f s)
    (hn : ∀ s, E s → ¬ E (s + 1)) (h1 : ∀ s, |f (s + 1) - f s| ≤ c) (h1' : ∀ s, |f' (s + 1) - f' s| ≤ c)
    (hlow : ∀ s, c < f' s + f' (s + 1)) (hhigh : ∀ s, f s + f (s + 1) < 2 * T - c)
    {i j : ℤ} (hi : f i + f (i + 1) ≤ c) (hj : 2 * T - c ≤ f' j + f' (j + 1)) :
    ∃ e, (f (e - 1) + f e ≤ c ∨ f e + f (e + 1) ≤ c) ∧ (2 * T - c ≤ f (e - 1) + f' e ∨ 2 * T - c ≤ f' e + f (e + 1)) ∧
      f' (e - 1) = f (e - 1) ∧ f' (e + 1) = f (e + 1) := by
  have hg0 : (g : ℤ) ≠ 0 := by omega
  have hn' : ∀ s, E s → ¬ E (s - 1) := fun s hs k => hn _ k (by rwa [sub_add_cancel])
  -- the exchanged ends of the two edges
  obtain ⟨p, hp, hpi⟩ : ∃ p, E p ∧ (p = i ∨ p = i + 1) := by
    by_contra hno
    push Not at hno
    have a := h0 i fun k => (hno i k).1 rfl
    have b := h0 (i + 1) fun k => (hno _ k).2 rfl
    have := hlow i
    rw [a, b] at this; omega
  obtain ⟨q, hq, hqj⟩ : ∃ q, E q ∧ (q = j ∨ q = j + 1) := by
    by_contra hno
    push Not at hno
    have a := h0 j fun k => (hno j k).1 rfl
    have b := h0 (j + 1) fun k => (hno _ k).2 rfl
    have := hhigh j
    rw [← a, ← b] at this; omega
  have hEm : ∀ s k : ℤ, E (s + k * g) ↔ E s := fun s k => by
    have := per_mul (c := g) (g := E) (fun s => propext (hE s)) s k
    rw [this]
  by_cases hpq : ∃ k : ℤ, p = q + k * g
  · obtain ⟨k, rfl⟩ := hpq
    refine ⟨q + k * g, ?_, ?_, h0 _ (hn' _ hp), h0 _ (hn _ hp)⟩
    · rcases hpi with e | e
      · right; rw [e]; exact hi
      · left; rw [e, add_sub_cancel_right]; exact hi
    · rw [← h0 _ (hn' _ hp), ← h0 _ (hn _ hp), show q + k * (g : ℤ) - 1 = q - 1 + k * g by ring,
        show q + k * (g : ℤ) + 1 = q + 1 + k * g by ring, per_mul hf', per_mul hf', per_mul hf']
      rcases hqj with e | e
      · right; rw [e]; exact hj
      · left; rw [e, add_sub_cancel_right]; exact hj
  · -- the walk `f` with the vertex at `q` exchanged has both edges
    exfalso
    push Not at hpq
    set R : ℤ → Prop := fun s => ∃ k : ℤ, s = q + k * g with hR
    have hRE : ∀ s, R s → E s := by rintro _ ⟨k, rfl⟩; exact (hEm q k).mpr hq
    have hRp : ∀ s, R (s + g) ↔ R s := fun s =>
      ⟨fun ⟨k, hk⟩ => ⟨k - 1, by linarith⟩, fun ⟨k, hk⟩ => ⟨k + 1, by rw [hk]; ring⟩⟩
    set w : ℤ → ℤ := fun s => if R s then f' s else f s with hw
    have w1 : ∀ s, R s ∨ ¬ E s → w s = f' s := fun s h => by
      simp only [hw]; split_ifs with k
      · rfl
      · exact (h0 s (h.resolve_left k)).symm
    have w2 : ∀ s, ¬ R s → w s = f s := fun s h => if_neg h
    refine absurd (variation (f := w) hg hc (fun s => ?_) (fun s => ?_) (i := i) (j := j) ?_ ?_) (not_le.mpr hT)
    · simp only [hw, hRp, hf, hf']
    · by_cases a : R s
      · rw [w1 s (.inl a), w1 (s + 1) (.inr (hn s (hRE s a)))]; exact h1' s
      by_cases a' : R (s + 1)
      · have := hn' _ (hRE _ a')
        rw [add_sub_cancel_right] at this
        rw [w1 s (.inr this), w1 (s + 1) (.inl a')]; exact h1' s
      · rw [w2 s a, w2 _ a']; exact h1 s
    · have hpR : ¬ R p := fun ⟨k, hk⟩ => hpq k hk
      rcases hpi with rfl | rfl
      · rw [w2 _ hpR, w2 _ fun k => hn _ hp (hRE _ k)]; exact hi
      · have := hn' _ hp
        rw [add_sub_cancel_right] at this
        rw [w2 _ hpR, w2 _ fun k => this (hRE _ k)]; exact hi
    · have hqR : R q := ⟨0, by ring⟩
      rcases hqj with rfl | rfl
      · rw [w1 _ (.inl hqR), w1 _ (.inr (hn _ hq))]; exact hj
      · have := hn' _ hq
        rw [add_sub_cancel_right] at this
        rw [w1 _ (.inl hqR), w1 _ (.inr this)]; exact hj

/-! ## Two periods of one circumference -/

/-- If `(c − b', b')`, turned, is a multiple of `(c − b, b)`, then `b = b'`. -/
theorem eq_of_turn {c b b' : ℕ} (hb : b < c) (hb' : b' < c) {e : ℤ × ℤ} (he : e ∈ dirs) {m : ℤ}
    (h : ((c : ℤ) - b') • e + (b' : ℤ) • rot e = m • Strip.per c b) : b = b' := by
  have k1 := congrArg Prod.fst h
  have k2 := congrArg Prod.snd h
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at he
  have hbZ : (b : ℤ) < c := by exact_mod_cast hb
  have hbZ' : (b' : ℤ) < c := by exact_mod_cast hb'
  have b0 : (0 : ℤ) ≤ b := by positivity
  have b0' : (0 : ℤ) ≤ b' := by positivity
  have hm : m = 0 ∨ m = 1 ∨ m = -1 ∨ 2 ≤ m ∨ m ≤ -2 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [rot, Strip.per, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at k1 k2 <;>
    rcases hm with rfl | rfl | rfl | hm | hm <;> first | omega | (exfalso; nlinarith)

/-- The places where the row `m + 1` differs from the row `m` are not consecutive. -/
theorem win_next {m : ℤ} {c' b' : ℕ} (hb0 : 0 < b') (hbc : b' < c') (s : ℤ)
    (h : win c' b' (m + 1) s ≠ win c' b' m s) : win c' b' (m + 1) (s + 1) = win c' b' m (s + 1) := by
  have hc0 : 0 < c' := by omega
  have key : ∀ s, win c' b' (m + 1) s ≠ win c' b' m s → ht c' b' s (win c' b' m s) = m + 1 - c' := fun s h => by
    obtain ⟨a1, a2⟩ := ht_win (b := b') hc0 m s
    by_contra hne
    exact h (win_eq hc0 (by omega) (by omega))
  by_contra h'
  have a := key s h
  have a' := key (s + 1) h'
  unfold ht at a a'
  have e : (b' : ℤ) = c' * (win c' b' m (s + 1) - win c' b' m s) := by linarith
  have hb0' : (0 : ℤ) < b' := by exact_mod_cast hb0
  have hbc' : (b' : ℤ) < c' := by exact_mod_cast hbc
  rcases le_or_gt (win c' b' m (s + 1) - win c' b' m s) 0 with k | k <;> nlinarith

namespace NetTube

variable {T T' c b b' : ℕ} (Z : NetTube N (Strip.per c b) T 1) (X : NetTube N (Strip.per c b') T' 1) {K₀ K₁ : Finset (Fin n)}

/-- For the period `(3, 0)` the heights are multiples of 3. -/
theorem hgt_three (Z : NetTube N (Strip.per 3 0) T 1) (hE : Z.Ends K₀ K₁) : (3 : ℤ) ∣ T ∧ ∀ v, (3 : ℤ) ∣ Z.hgt K₁ v := by
  have hT : (3 : ℤ) ∣ T := by
    have := Z.gcd_dvd
    simp only [Strip.per] at this
    exact_mod_cast this
  refine ⟨hT, fun v => ?_⟩
  rcases hgt_cases hE v with ⟨-, h⟩ | ⟨-, h⟩ | ⟨z, -, -, -, h⟩ <;> rw [h]
  · exact dvd_zero _
  · exact hT
  · exact ⟨-z.2, by simp only [height, Strip.per]; push_cast; ring⟩

/-- **The rows of `X` are all on one side of `Z`.** -/
theorem rows_side (hb : b < c) (hb0 : 0 < b') (hb' : b' < c) (hne : b ≠ b') (hc : 3 ≤ c) (h34 : 4 ≤ c ∨ b = 0) (hT : c ^ 2 < 2 * T)
    (hT' : c ^ 2 < 2 * T') (hE : Z.Ends K₀ K₁) :
    (∀ m, (c : ℤ) - 1 ≤ m → m ≤ T' → ∀ s, Z.hgt K₁ (path X.col (win c b' m) s) + Z.hgt K₁ (path X.col (win c b' m) (s + 1)) <
      2 * (T : ℤ) - c) ∨
    ∀ m, (c : ℤ) - 1 ≤ m → m ≤ T' → ∀ s, (c : ℤ) <
      Z.hgt K₁ (path X.col (win c b' m) s) + Z.hgt K₁ (path X.col (win c b' m) (s + 1)) := by
  have hcT : c < T := by nlinarith
  have hcT' : c < T' := by nlinarith
  have hD : Dev N c b' X.col 0 ((T' : ℤ) + c - 1) := X.dev hb'.le
  have hcone : ∃ s y, ht c b' s y = 0 ∧ (linkOf N.faces (X.col s y)).length ≠ 6 := by
    obtain ⟨z, h0, h1⟩ := X.end0
    refine ⟨z.1 + z.2, z.2, ?_, ?_⟩
    · rw [ht_eq, add_sub_cancel_right]; exact h0
    · rw [col, add_sub_cancel_right]; exact h1
  set H : ℤ → ℤ → ℤ := fun m s => Z.hgt K₁ (path X.col (win c b' m) s) with hH
  have hper : ∀ m s, H m (s + c) = H m s := fun m s => by simp only [hH, row_per hD hb' hc m s]
  have hstep : ∀ m, (c : ℤ) - 1 ≤ m → m ≤ T' → ∀ s, |H m (s + 1) - H m s| ≤ c := fun m h1 h2 s => by
    rw [abs_sub_comm]; exact hgt_step hb hc hcT hE (row_edge hD hb' hc (by omega) h2 s)
  have hnear : ∀ m, (c : ℤ) - 1 ≤ m → m + 1 ≤ T' → ∀ s, |H (m + 1) s - H m s| ≤ c := fun m h1 h2 s => by
    rcases (row_next_near hD hb' hc (by omega) h2 s).1 with k | k
    · simp only [hH, k, sub_self, abs_zero]; positivity
    · exact hgt_step hb hc hcT hE k
  have hc0 : (0 : ℤ) ≤ c := by positivity
  have hcc : (c : ℤ) * c < 2 * T := by have : (c : ℤ) ^ 2 < 2 * T := by exact_mod_cast hT
                                       nlinarith
  have one : ∀ m, (c : ℤ) - 1 ≤ m → m ≤ T' → ∀ i j, H m i + H m (i + 1) ≤ c → ¬ 2 * (T : ℤ) - c ≤ H m j + H m (j + 1) :=
    fun m h1 h2 i j hi hj => absurd (variation (by omega) hc0 (hper m) (hstep m h1 h2) hi hj) (not_le.mpr hcc)
  -- no exchange of one vertex turns a low row into a high one
  have key : ∀ f f' : ℤ → ℤ, ∀ e, (∀ s, |f (s + 1) - f s| ≤ c) → (∀ s, |f' (s + 1) - f' s| ≤ c) → (∀ s, |f' s - f s| ≤ c) →
      (∀ s, (c : ℤ) < f' s + f' (s + 1)) → (∀ s, f s + f (s + 1) < 2 * (T : ℤ) - c) →
      (c = 3 → (3 : ℤ) ∣ T ∧ (∀ s, 0 ≤ f s ∧ (3 : ℤ) ∣ f s) ∧ ∀ s, f' s ≤ T ∧ (3 : ℤ) ∣ f' s) →
      (f (e - 1) + f e ≤ c ∨ f e + f (e + 1) ≤ c) → (2 * (T : ℤ) - c ≤ f (e - 1) + f' e ∨ 2 * (T : ℤ) - c ≤ f' e + f (e + 1)) →
      f' (e - 1) = f (e - 1) → f' (e + 1) = f (e + 1) → False := by
    intro f f' e s1 s2 s3 nl nh h3 k1 k2 k3 k4
    have a1 := abs_le.mp (s1 (e - 1))
    have a2 := abs_le.mp (s1 e)
    have a3 := abs_le.mp (s2 (e - 1))
    have a4 := abs_le.mp (s2 e)
    have a5 := abs_le.mp (s3 e)
    have b1 := nl (e - 1)
    have b2 := nl e
    have b3 := nh (e - 1)
    have b4 := nh e
    rw [sub_add_cancel] at a1 a3 b1 b3
    rw [k3] at a3 b1
    rw [k4] at a4 b2
    have h4 : 2 * (T : ℤ) ≤ 4 * c := by rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;> omega
    have hc3 : c = 3 := by
      by_contra hne
      have : (4 : ℤ) ≤ c := by exact_mod_cast (by omega : 4 ≤ c)
      nlinarith
    obtain ⟨⟨t, ht⟩, hf, hf'⟩ := h3 hc3
    obtain ⟨u0, u, hu⟩ := hf (e - 1)
    obtain ⟨v0, v, hv⟩ := hf e
    obtain ⟨w0, w, hw⟩ := hf (e + 1)
    obtain ⟨x0, x, hx⟩ := hf' e
    have : (c : ℤ) = 3 := by exact_mod_cast hc3
    rw [this] at *
    rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;> omega
  have h3 : c = 3 → (3 : ℤ) ∣ T ∧ ∀ m s, (3 : ℤ) ∣ H m s := by
    rintro rfl
    obtain rfl : b = 0 := by omega
    obtain ⟨k1, k2⟩ := Z.hgt_three hE
    exact ⟨k1, fun m s => k2 _⟩
  have range : ∀ m s, 0 ≤ H m s ∧ H m s ≤ T := fun m s => hgt_range hE _
  -- the places of exchange
  set E : ℤ → ℤ → Prop := fun m s => win c b' (m + 1) s ≠ win c b' m s with hEdef
  have hc1 : 0 < c := by omega
  have E1 : ∀ m s, E m (s + c) ↔ E m s := fun m s => by
    simp only [hEdef, (win_stair hc1 hb'.le (m + 1)).per, (win_stair hc1 hb'.le m).per]; omega
  have E2 : ∀ m s, ¬ E m s → H (m + 1) s = H m s := fun m s h => by
    simp only [hEdef, not_not] at h; simp only [hH, path, h]
  have E3 : ∀ m s, E m s → ¬ E m (s + 1) := fun m s h => by
    simp only [hEdef, not_not]; exact win_next hb0 hb' s h
  have mark : ∀ m, (c : ℤ) - 1 ≤ m → m ≤ T' → (∃ s, H m s + H m (s + 1) ≤ c) ∨ ∃ s, 2 * (T : ℤ) - c ≤ H m s + H m (s + 1) :=
    fun m h1 h2 => by
      obtain ⟨s, k | k⟩ := row_marked hD hb' hc hb hc hcT hE hcone (fun e he m h => hne (eq_of_turn hb hb' he h)) (by omega) h2
      · exact .inl ⟨s, k⟩
      · exact .inr ⟨s, k⟩
  have up : ∀ m, (c : ℤ) - 1 ≤ m → m + 1 ≤ T' → ∀ i j, H m i + H m (i + 1) ≤ c →
      ¬ 2 * (T : ℤ) - c ≤ H (m + 1) j + H (m + 1) (j + 1) := by
    intro m h1 h2 i j hi hj
    have nl : ∀ s, (c : ℤ) < H (m + 1) s + H (m + 1) (s + 1) := fun s => not_le.mp fun k => one _ (by omega) h2 s j k hj
    have nh : ∀ s, H m s + H m (s + 1) < 2 * (T : ℤ) - c := fun s => not_le.mp fun k => one _ h1 (by omega) i s hi k
    obtain ⟨e, k1, k2, k3, k4⟩ := exchange (E := E m) (by omega) hc0 hcc (hper m) (hper (m + 1)) (E1 m) (E2 m) (E3 m)
      (hstep m h1 (by omega)) (hstep (m + 1) (by omega) h2) nl nh hi hj
    exact key (H m) (H (m + 1)) e (hstep m h1 (by omega)) (hstep (m + 1) (by omega) h2) (hnear m h1 h2) nl nh
      (fun h => ⟨(h3 h).1, fun s => ⟨(range m s).1, (h3 h).2 m s⟩, fun s => ⟨(range _ s).2, (h3 h).2 _ s⟩⟩) k1 k2 k3 k4
  have down : ∀ m, (c : ℤ) - 1 ≤ m → m + 1 ≤ T' → ∀ i j, H (m + 1) i + H (m + 1) (i + 1) ≤ c →
      ¬ 2 * (T : ℤ) - c ≤ H m j + H m (j + 1) := by
    intro m h1 h2 i j hi hj
    have nl : ∀ s, (c : ℤ) < H m s + H m (s + 1) := fun s => not_le.mp fun k => one _ h1 (by omega) s j k hj
    have nh : ∀ s, H (m + 1) s + H (m + 1) (s + 1) < 2 * (T : ℤ) - c := fun s => not_le.mp fun k => one _ (by omega) h2 i s hi k
    obtain ⟨e, k1, k2, k3, k4⟩ := exchange (E := E m) (by omega) hc0 hcc (hper (m + 1)) (hper m) (E1 m)
      (fun s h => (E2 m s h).symm) (E3 m) (hstep (m + 1) (by omega) h2) (hstep m h1 (by omega)) nl nh hi hj
    exact key (H (m + 1)) (H m) e (hstep (m + 1) (by omega) h2) (hstep m h1 (by omega))
      (fun s => by rw [abs_sub_comm]; exact hnear m h1 h2 s) nl nh
      (fun h => ⟨(h3 h).1, fun s => ⟨(range _ s).1, (h3 h).2 _ s⟩, fun s => ⟨(range _ s).2, (h3 h).2 _ s⟩⟩) k1 k2 k3 k4
  rcases spread (P := fun m => ∃ i, H m i + H m (i + 1) ≤ c) (Q := fun m => ∃ j, 2 * (T : ℤ) - c ≤ H m j + H m (j + 1))
    (m₀ := (c : ℤ) - 1) (u := T') (by omega) mark (fun m h1 h2 ⟨i, hi⟩ ⟨j, hj⟩ => one m h1 h2 i j hi hj)
    (fun m h1 h2 ⟨i, hi⟩ ⟨j, hj⟩ => up m h1 h2 i j hi hj) (fun m h1 h2 ⟨j, hj⟩ ⟨i, hi⟩ => down m h1 h2 i j hi hj) with k | k
  · exact .inl fun m h1 h2 s => not_le.mp fun hs => k m h1 h2 ⟨s, hs⟩
  · exact .inr fun m h1 h2 s => not_le.mp fun hs => k m h1 h2 ⟨s, hs⟩

/-- **No long tube has its rows off the upper end piece of another.** -/
theorem no_side (h6 : N.SixNet) (hb : b < c) (hb' : b' < c) (hc : 3 ≤ c) (hcT : c < T) (hcT' : c < T') (hE : Z.Ends K₀ K₁)
    (hrow : ∀ m, (c : ℤ) - 1 ≤ m → m ≤ T' → ∀ s, Z.hgt K₁ (path X.col (win c b' m) s) +
      Z.hgt K₁ (path X.col (win c b' m) (s + 1)) < 2 * (T : ℤ) - c) : False := by
  have hD : Dev N c b' X.col 0 ((T' : ℤ) + c - 1) := X.dev hb'.le
  have hc1 : 0 < c := by omega
  have off : ∀ m, (c : ℤ) - 1 ≤ m → m ≤ T' → ∀ s, path X.col (win c b' m) s ∉ K₁ := fun m h1 h2 =>
    row_off_top hD hb' hc hb hc hcT hE (by omega) h2 (hrow m h1 h2)
  obtain ⟨A, L₀, L₁, hL, hA, l0, -, d0, d1⟩ := X.exists_ends hb' hc hcT'
  have hK : ∑ v ∈ K₁, N.deficit v = 6 := by
    obtain ⟨-, M₀, M₁, hM, -, -, -, -, k⟩ := Z.exists_ends hb hc hcT
    obtain ⟨rfl, rfl⟩ := hE.unique hM
    exact k
  have pos : ∀ v, 0 ≤ N.deficit v := fun v => by have := h6 v; unfold Net.deficit; omega
  have pos' : ∀ {v}, (linkOf N.faces v).length ≠ 6 → 0 < N.deficit v := fun {v} hv => by
    have := h6 v; unfold Net.deficit; omega
  have flat : ∀ {v}, X.Inner v → (linkOf N.faces v).length = 6 := by
    rintro _ ⟨z, k1, k2, rfl⟩; exact X.flat z k1 k2
  -- a cone of `X` at a height `t` of a row is off `K₁`
  have cone : ∀ z : ℤ × ℤ, ∀ m, (c : ℤ) - 1 ≤ m → m ≤ T' → m - c < height (Strip.per c b') z → height (Strip.per c b') z ≤ m →
      X.φ z ∉ K₁ := fun z m h1 h2 h3 h4 => by
    have e : ht c b' (z.1 + z.2) z.2 = height (Strip.per c b') z := by rw [ht_eq, add_sub_cancel_right]
    have := off m h1 h2 (z.1 + z.2)
    rwa [path, win_eq hc1 (by rw [e]; exact h3) (by rw [e]; exact h4), col, add_sub_cancel_right] at this
  have hrow' := hrow c (by omega) (by omega)
  have hoff' := off c (by omega) (by omega)
  have side : ∀ v ∈ K₁, ∀ f ∈ N.faces, v ∈ f.verts →
      (f ∈ A ↔ rungFace N Z.col (true, 0, win c b (T + c - 1) 0) ∈ A) := fun v hv f hf hvf =>
    top_side hb hc hcT hE hA hrow' hoff' hv hf hvf
  -- an end piece of `X` that holds the cones of `K₁` has all its cones in `K₁`
  have full : ∀ {L : Finset (Fin n)}, ∑ v ∈ L, N.deficit v = 6 → (∀ v ∈ K₁, (linkOf N.faces v).length ≠ 6 → v ∈ L) →
      ∀ v ∈ L, (linkOf N.faces v).length ≠ 6 → v ∈ K₁ := by
    intro L hd hsub v hv hv6
    by_contra hvK
    have h1 : ∑ x ∈ K₁.filter (fun x => (linkOf N.faces x).length ≠ 6), N.deficit x = 6 := by
      rw [← hK, Finset.sum_filter_of_ne]
      intro x _ hx h
      exact hx (by rw [Net.deficit, h]; norm_num)
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := N.deficit)
      (show insert v (K₁.filter fun x => (linkOf N.faces x).length ≠ 6) ⊆ L from
        Finset.insert_subset hv fun x hx => hsub x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2) fun x _ _ => pos x
    rw [Finset.sum_insert (fun h => hvK (Finset.mem_filter.mp h).1), h1, hd] at h2
    linarith [pos' hv6]
  by_cases hα : rungFace N Z.col (true, 0, win c b (T + c - 1) 0) ∈ A
  · obtain ⟨z, hz, hz6⟩ := X.end0
    refine cone z (c - 1) le_rfl (by omega) (by omega) (by omega) (full d0 (fun v hv _ => ?_) _ ?_ hz6)
    · exact (l0 v).mpr ⟨fun f hf hvf => (side v hv f hf hvf).mpr hα, fun s e => hoff' s (by subst e; exact hv)⟩
    · obtain ⟨Δ, hΔ⟩ := exists_isTri z (v := (0, -1)) (by simp)
      refine hL.near0 Δ (hΔ.active.mpr ?_) _ (hΔ.mem.mpr (.inl rfl)) hz.le fun h => hz6 (flat h)
      have e : height (Strip.per c b') (0, -1) = c - b' := by simp [height, Strip.per]
      refine ⟨.inl (by omega), .inr (.inl ?_)⟩
      rw [height_add, hz, e]; omega
  · obtain ⟨z, hz, hz6⟩ := X.end1
    refine cone z T' (by omega) le_rfl (by omega) (by omega) (full d1 (fun v hv hv6 => ?_) _ ?_ hz6)
    · refine ((hL.cover _).mpr fun h => hv6 (flat h)).resolve_left fun h => ?_
      obtain ⟨f, hf, hvf⟩ := N.exists_face_of_vertex v
      exact hα ((side v hv f hf hvf).mp (((l0 v).mp h).1 f hf hvf))
    · obtain ⟨Δ, hΔ⟩ := exists_isTri z (v := (0, 1)) (by simp)
      refine hL.near1 Δ (hΔ.active.mpr ?_) _ (hΔ.mem.mpr (.inl rfl)) hz.ge fun h => hz6 (flat h)
      have e : height (Strip.per c b') (0, 1) = b' - c := by simp [height, Strip.per]
      refine ⟨.inr (.inl ?_), .inl (by omega)⟩
      rw [height_add, hz, e]; omega

/-- **Two long tubes of one circumference have one period**; for circumference 3, if one of the periods is `(3, 0)`. -/
theorem period_eq (Z : NetTube N (Strip.per c b) T 1) (X : NetTube N (Strip.per c b') T' 1) (h6 : N.SixNet)
    (hb : b < c) (hb0 : 0 < b') (hb' : b' < c) (hc : 3 ≤ c) (h34 : 4 ≤ c ∨ b = 0) (hT : c ^ 2 < 2 * T) (hT' : c ^ 2 < 2 * T') : b = b' := by
  by_contra hne
  have hcT : c < T := by nlinarith
  have hcT' : c < T' := by nlinarith
  obtain ⟨-, K₀, K₁, hE, -⟩ := Z.exists_ends hb hc hcT
  rcases Z.rows_side X hb hb0 hb' hne hc h34 hT hT' hE with k | k
  · exact Z.no_side X h6 hb hb' hc hcT hcT' hE k
  · obtain ⟨w, hw⟩ := Z.exists_top
    refine (Z.turn w hw).no_side X h6 hb hb' hc hcT hcT' (hE.turn w hw) fun m h1 h2 s => ?_
    rw [hgt_turn hE, hgt_turn hE]
    linarith [k m h1 h2 s]

end NetTube

/-- A phyllohedron of type `(a, b)` has a long tube of period `(a, b)`, or `(b, a)` with `b > 0`, with sign 1. -/
theorem Net.Phyllohedron.exists_tube {a b : ℕ} (h : N.Phyllohedron a b) : b ≤ a ∧ ∃ b' < a + b, (b' = b ∨ b' = a ∧ 0 < b) ∧
    ∃ T, (a + b) ^ 2 < 2 * T ∧ Nonempty (NetTube N (Strip.per (a + b) b') T 1) := by
  obtain ⟨-, τ, T, ε, ht, ⟨Z⟩, hT⟩ := h
  obtain ⟨a', b', hab, ⟨Y⟩⟩ := Z.exists_normal_type ht
  refine ⟨ht.1, ?_⟩
  have hs : a' + b' = a + b := by omega
  rcases Nat.eq_zero_or_pos a' with rfl | ha
  · have hb' : 0 < b' := Nat.pos_of_ne_zero fun e => Y.tau_ne (by rw [e]; rfl)
    have hba := ht.1
    have e : (((0 : ℕ) : ℤ), (b' : ℤ)) = rot (Strip.per (a + b) 0) := by simp [rot, Strip.per, ← hs]
    rw [e] at Y
    exact ⟨0, by omega, by omega, T, hT, ⟨Y.rotate⟩⟩
  · have e : ((a' : ℤ), (b' : ℤ)) = Strip.per (a + b) b' := by simp [Strip.per, ← hs]
    rw [e] at Y
    exact ⟨b', by omega, by omega, T, hT, ⟨Y⟩⟩

/-- **A phyllohedron has one type for each circumference.** -/
theorem phyllohedron_type {a b a' b' : ℕ} (h : N.Phyllohedron a b) (h' : N.Phyllohedron a' b') (hs : a + b = a' + b') :
    a = a' ∧ b = b' := by
  obtain ⟨hba, x, hx, hxb, T, hT, ⟨Z⟩⟩ := h.exists_tube
  obtain ⟨hba', y, hy, hyb, T', hT', ⟨X⟩⟩ := h'.exists_tube
  rw [← hs] at hy hT' X
  have hc := Z.three_le hx hT
  by_cases hxy : x = y
  · omega
  by_cases h3 : a + b = 3 ∧ 0 < x ∧ 0 < y
  · omega
  rcases Nat.eq_zero_or_pos y with hy0 | hy0
  · exact absurd (NetTube.period_eq X Z h.1 hy (by omega) hx hc (.inr hy0) hT' hT) (Ne.symm hxy)
  · exact absurd (NetTube.period_eq Z X h.1 hx hy0 hy hc (by omega) hT hT') hxy

/-- **A phyllohedron has one type**, for circumference at most 7 and nets with enough vertices. -/
theorem phyllohedron_unique {a b a' b' : ℕ} (h : N.Phyllohedron a b) (h' : N.Phyllohedron a' b') (hc : a + b ≤ 7)
    (hc' : a' + b' ≤ 7) (hn : (a + b - 1) ^ 2 - 1 ≤ n) (hn' : (a' + b' - 1) ^ 2 - 1 ≤ n) : a = a' ∧ b = b' :=
  phyllohedron_type h h' (by
    have := (phyllohedron_balLen h hc hn).symm.trans (phyllohedron_balLen h' hc' hn')
    exact_mod_cast this)

end Chambers
