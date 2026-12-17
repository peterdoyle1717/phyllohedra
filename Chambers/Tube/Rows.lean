import Chambers.Tube.Height

/-!
# Rows of a shorter strip in a long tube (spec notes/g1-specs/2026-12-16-converse-r1.md, §5)

A long tube of circumference `c` and a strip of circumference `g < c` in the same net. A row of the strip is a closed
walk of length `g`. Every row has a low or a high edge, for the heights of the long tube (`row_marked`), since a closed
walk of length `g` on the open tube has no way round it. No row has both, and consecutive rows do not have one of each
(`cyclic_bound`). -/

namespace Chambers

open Classical Tube Net Grow Chambers.Disc

variable {n : ℕ} {N : Net n}

/-! ## Neighbours of an inner point -/

namespace NetTube

variable {τ : ℤ × ℤ} {T : ℕ} (Z : NetTube N τ T 1)

/-- The neighbours of an inner point follow one another as in the lattice. -/
theorem spin {p v : ℤ × ℤ} (hv : v ∈ dirs) (h1 : 0 < height τ p) (h2 : height τ p < T) (j : ℕ) :
    rot^[j] v ∈ dirs ∧ (N.succAt (Z.φ p))^[j] (Z.φ (p + v)) = Z.φ (p + rot^[j] v) := by
  induction j with
  | zero => exact ⟨hv, rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.2]
    exact ⟨rot_mem ih.1, (Z.ccw ih.1 ⟨.inl h2, .inl h1⟩).2⟩

end NetTube

/-! ## Cyclic sequences -/

/-- The sequences `f`, `f'` of period `g ≥ 3` have steps at most `c` along `f`, and `f' s` is at most `c` above `f s` and
`f (s + 1)`. If some two consecutive terms of `f` add to at most `c` and some two of `f'` to at least `2T − c`, then
`2T ≤ c (g + 1)`. -/
theorem cyclic_bound {f f' : ℤ → ℤ} {g : ℕ} {c T : ℤ} (hg : 3 ≤ g) (hc : 0 ≤ c) (hf : ∀ s, f (s + g) = f s)
    (hf' : ∀ s, f' (s + g) = f' s) (h1 : ∀ s, |f (s + 1) - f s| ≤ c) (h2 : ∀ s, f' s ≤ f s + c)
    (h3 : ∀ s, f' s ≤ f (s + 1) + c) {i j : ℤ} (hi : f i + f (i + 1) ≤ c) (hj : 2 * T - c ≤ f' j + f' (j + 1)) :
    2 * T ≤ c * (g + 1) := by
  have hg' : (3 : ℤ) ≤ g := by exact_mod_cast hg
  -- `j` in the period that starts at `i`
  obtain ⟨j, hj0, hj1, hj⟩ : ∃ j, i ≤ j ∧ j < i + g ∧ 2 * T - c ≤ f' j + f' (j + 1) := by
    have m1 := Int.emod_nonneg (j - i) (by omega : (g : ℤ) ≠ 0)
    have m2 := Int.emod_lt_of_pos (j - i) (by omega : (0 : ℤ) < g)
    have m3 := Int.emod_add_mul_ediv (j - i) g
    refine ⟨i + (j - i) % g, by omega, by omega, ?_⟩
    have e1 : f' (i + (j - i) % g) = f' j := by
      rw [← per_mul hf' _ ((j - i) / g)]; congr 1; linarith
    have e2 : f' (i + (j - i) % g + 1) = f' (j + 1) := by
      rw [← per_mul hf' _ ((j - i) / g)]; congr 1; linarith
    rw [e1, e2]; exact hj
  have walk : ∀ (k : ℕ) s, f (s + k) ≤ f s + c * k ∧ f s ≤ f (s + k) + c * k := by
    intro k
    induction k with
    | zero => intro s; simp
    | succ k ih =>
      intro s
      have a := ih s
      have b := abs_le.mp (h1 (s + k))
      push_cast
      rw [← add_assoc]
      constructor <;> linarith [a.1, a.2, b.1, b.2]
  have hcg : 2 * c ≤ c * (g - 1) := by nlinarith
  rcases eq_or_lt_of_le hj0 with rfl | hlt
  · linarith [h2 i, h2 (i + 1)]
  · by_cases hend : j + 1 = i + g
    · have a1 := h3 j
      have a2 := h3 (j + 1)
      rw [hend, hf] at a1
      rw [hend, show i + (g : ℤ) + 1 = i + 1 + g by ring, hf, hf'] at a2
      rw [hend, hf'] at hj
      linarith
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, j = i + 1 + k := ⟨(j - i - 1).toNat, by omega⟩
      obtain ⟨k', hk'⟩ : ∃ k' : ℕ, i + g = j + 1 + 1 + k' := ⟨(i + g - j - 2).toNat, by omega⟩
      have a1 := (walk k (i + 1)).1
      have a2 := (walk k' (j + 1 + 1)).2
      rw [← hk', hf] at a2
      rw [← hk] at a1
      have a3 := h2 j
      have a4 := h3 (j + 1)
      have e : c * (k : ℤ) + c * k' = c * (g - 3) := by rw [← mul_add]; congr 1; omega
      linarith

/-- If every row is marked one way and not both, and the mark does not change from one row to the next, then one of the two
marks does not occur. -/
theorem spread {P Q : ℤ → Prop} {m₀ u : ℤ} (hu : m₀ ≤ u) (mark : ∀ m, m₀ ≤ m → m ≤ u → P m ∨ Q m)
    (one : ∀ m, m₀ ≤ m → m ≤ u → P m → ¬ Q m) (up : ∀ m, m₀ ≤ m → m + 1 ≤ u → P m → ¬ Q (m + 1))
    (down : ∀ m, m₀ ≤ m → m + 1 ≤ u → Q m → ¬ P (m + 1)) :
    (∀ m, m₀ ≤ m → m ≤ u → ¬ Q m) ∨ ∀ m, m₀ ≤ m → m ≤ u → ¬ P m := by
  have go : ∀ {P Q : ℤ → Prop}, (∀ m, m₀ ≤ m → m ≤ u → P m ∨ Q m) → (∀ m, m₀ ≤ m → m + 1 ≤ u → P m → ¬ Q (m + 1)) →
      P m₀ → ∀ k : ℕ, m₀ + k ≤ u → P (m₀ + k) := by
    intro P Q mark up h0 k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hk
      push_cast at hk ⊢
      rw [← add_assoc] at hk ⊢
      exact (mark _ (by omega) hk).resolve_right (up _ (by omega) hk (ih (by omega)))
  have nat : ∀ m, m₀ ≤ m → ∃ k : ℕ, m = m₀ + k := fun m h => ⟨(m - m₀).toNat, by omega⟩
  rcases mark m₀ le_rfl hu with h0 | h0
  · left
    intro m h1 h2
    obtain ⟨k, rfl⟩ := nat m h1
    exact one _ h1 h2 (go mark up h0 k h2)
  · right
    intro m h1 h2 hP
    obtain ⟨k, rfl⟩ := nat m h1
    exact one _ h1 h2 hP (go (fun m a b => (mark m a b).symm) down h0 k h2)

/-! ## The rows -/

/-- The rotation `rot` on the six edge vectors. -/
theorem rot_cases : ∀ x ∈ dirs, ∀ y ∈ dirs, (rot^[3] x = -y → x = y) ∧ (rot^[4] x = -y → y = rot x) ∧
    (rot^[2] x = -y → x = rot y) := by decide

theorem rot_five : ∀ x ∈ dirs, rot^[5] (rot x) = x ∧ rot (rot^[5] x) = x ∧ rot^[5] x ∈ dirs := by decide

/-- No multiple of the period `(c − b, b)` is `(g − b') e + b' rot e`, for an edge vector `e` and `0 < g < c`. -/
theorem no_turn {c b g b' : ℕ} (hb : b < c) (hb' : b' < g) (hg : g < c) {e : ℤ × ℤ} (he : e ∈ dirs) {m : ℤ}
    (h : ((g : ℤ) - b') • e + (b' : ℤ) • rot e = m • Strip.per c b) : False := by
  have k1 := congrArg Prod.fst h
  have k2 := congrArg Prod.snd h
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at he
  have hbZ : (b : ℤ) < c := by exact_mod_cast hb
  have hbZ' : (b' : ℤ) < g := by exact_mod_cast hb'
  have hgZ : (g : ℤ) < c := by exact_mod_cast hg
  have b0 : (0 : ℤ) ≤ b := by positivity
  have b0' : (0 : ℤ) ≤ b' := by positivity
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [rot, Strip.per, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at k1 k2 <;>
    rcases lt_trichotomy m 0 with hm | rfl | hm <;> nlinarith

variable {T c b : ℕ} {Z : NetTube N (Strip.per c b) T 1} {K₀ K₁ : Finset (Fin n)} {g b' : ℕ} {ψ : ℤ → ℤ → Fin n} {l u : ℤ}
  {A B : Finset (Tri n)}

section Rows

variable (hD : Dev N g b' ψ l (u + g - 1)) (hbg : b' < g) (hg : 3 ≤ g)
include hD hbg hg

/-- Consecutive vertices of a row are adjacent. -/
theorem row_edge {m : ℤ} (h1 : l + g - 1 ≤ m) (h2 : m ≤ u) (s : ℤ) :
    (path ψ (win g b' m) s, path ψ (win g b' m) (s + 1)) ∈ dirEdges N.faces := by
  obtain ⟨a1, a2⟩ := ht_win (b := b') (by omega : 0 < g) m s
  obtain ⟨b1, b2⟩ := ht_win (b := b') (by omega : 0 < g) m (s + 1)
  rcases (win_stair (by omega : 0 < g) hbg.le m).step s with e | e <;> simp only [path, e] <;> rw [e] at b1 b2
  · by_cases hz : l < ht g b' (s + 1) (win g b' m s)
    · exact (Dev.right (hD.rung _ _ hz (by omega))).1
    · rw [ht_right] at b1 b2 hz
      have := (hD.rung s (win g b' m s - 1) (by rw [ht_pred]; omega) (by rw [ht_pred]; omega)).1.rot.1
      rw [sub_add_cancel] at this
      exact N.dirEdges_symm _ this
  · rw [ht_succ, ht_right] at b1 b2
    exact (hD.rung s (win g b' m s) (by omega) (by omega)).1.1

/-- A row and the next one: in each column the vertices are equal or adjacent, and so are the new one and the old one of
the next column. -/
theorem row_next_near {m : ℤ} (h1 : l + g - 1 ≤ m) (h2 : m + 1 ≤ u) (s : ℤ) :
    (path ψ (win g b' (m + 1)) s = path ψ (win g b' m) s ∨
      (path ψ (win g b' (m + 1)) s, path ψ (win g b' m) s) ∈ dirEdges N.faces) ∧
    (path ψ (win g b' (m + 1)) s, path ψ (win g b' m) (s + 1)) ∈ dirEdges N.faces := by
  have hg0 : 0 < g := by omega
  obtain ⟨a1, a2⟩ := ht_win (b := b') hg0 m s
  obtain ⟨b1, b2⟩ := ht_win (b := b') hg0 m (s + 1)
  by_cases hz : m + 1 - g < ht g b' s (win g b' m s)
  · have e : win g b' (m + 1) s = win g b' m s := win_eq hg0 hz (by omega)
    have e' : path ψ (win g b' (m + 1)) s = path ψ (win g b' m) s := by simp only [path, e]
    rw [e']
    exact ⟨.inl rfl, row_edge hD hbg hg h1 (by omega) s⟩
  · have e : win g b' (m + 1) s = win g b' m s - 1 := win_eq hg0 (by rw [ht_pred]; omega) (by rw [ht_pred]; omega)
    have e2 : win g b' m (s + 1) = win g b' m s := win_eq hg0 (by rw [ht_right]; omega) (by rw [ht_right]; omega)
    obtain ⟨r1, r2⟩ := hD.rung s (win g b' m s - 1) (by rw [ht_pred]; omega) (by rw [ht_pred]; omega)
    rw [sub_add_cancel] at r1 r2
    simp only [path, e, e2]
    exact ⟨.inr r2.rot.1, r1.1⟩

theorem row_per (m s : ℤ) : path ψ (win g b' m) (s + g) = path ψ (win g b' m) s :=
  hD.path_per (by omega) hbg.le m s

variable (hb : b < c) (hc : 3 ≤ c) (hT : c < T) (hE : Z.Ends K₀ K₁)
include hb hc hT hE

/-- **Every row has a low or a high edge**, unless its period is a turned multiple of that of the long tube. -/
theorem row_marked (hcone : ∃ s y, ht g b' s y = l ∧ (linkOf N.faces (ψ s y)).length ≠ 6)
    (hne : ∀ e ∈ dirs, ∀ m : ℤ, ((g : ℤ) - b') • e + (b' : ℤ) • rot e ≠ m • Strip.per c b) {m : ℤ} (h1 : l + g - 1 ≤ m) (h2 : m ≤ u) : ∃ s,
    Z.hgt K₁ (path ψ (win g b' m) s) + Z.hgt K₁ (path ψ (win g b' m) (s + 1)) ≤ c ∨
      2 * (T : ℤ) - c ≤ Z.hgt K₁ (path ψ (win g b' m) s) + Z.hgt K₁ (path ψ (win g b' m) (s + 1)) := by
  by_contra hno
  push Not at hno
  have hg0 : 0 < g := by omega
  -- every step of the row lifts to the open tube
  have lift : ∀ s, ∃ z, ∃ d ∈ dirs, 0 < height (Strip.per c b) z ∧ height (Strip.per c b) z < T ∧
      0 < height (Strip.per c b) (z + d) ∧ height (Strip.per c b) (z + d) < T ∧ Z.φ z = path ψ (win g b' m) s ∧
      Z.φ (z + d) = path ψ (win g b' m) (s + 1) := by
    intro s
    rcases NetTube.hgt_edge hb hc hT hE (row_edge hD hbg hg h1 h2 s) with k | k | k
    · exact absurd k (not_le.mpr (hno s).1)
    · exact absurd k (not_le.mpr (hno s).2)
    · exact k
  -- so the row has no vertex of degree less than 6, and is not the first one
  have hdeg : ∀ s, (linkOf N.faces (path ψ (win g b' m) s)).length = 6 := fun s => by
    obtain ⟨z, d, -, k1, k2, -, -, e, -⟩ := lift s
    rw [← e]; exact Z.flat z k1 k2
  have hm : l + g ≤ m := by
    by_contra hlt
    obtain ⟨s, y, hy, hcone⟩ := hcone
    have e : win g b' m s = y := win_eq hg0 (by omega) (by omega)
    exact hcone (by have := hdeg s; simpa only [path, e] using this)
  choose z d hd z0 z1 w0 w1 ez ew using lift
  set Y := win g b' m with hY
  have hst : Stair g b' Y := win_stair hg0 hbg.le m
  -- consecutive lifts fit, up to the period
  have fit : ∀ s, ∃ k : ℤ, z s + d s = z (s + 1) + k • Strip.per c b := fun s =>
    Z.inner_inj (w0 s) (w1 s) (z0 (s + 1)) (z1 (s + 1)) (by rw [ew, ez])
  -- the turn of the lift is that of the row
  have turns : ∀ s, rot^[Grow.turn Y (s + 1)] (d (s + 1)) = -d s := by
    intro s
    have k1 : LeftTurn N (path ψ Y) (Grow.turn Y (s + 1)) (s + 1) :=
      hD.leftTurn hg0 hbg.le (by omega) (by omega) (s + 1)
    unfold LeftTurn at k1
    rw [← ez (s + 1), ← ew (s + 1), (Z.spin (hd (s + 1)) (z0 (s + 1)) (z1 (s + 1)) _).2, add_sub_cancel_right, ← ez s] at k1
    obtain ⟨k, hk⟩ := fit s
    refine Z.star_inj (Z.spin (hd (s + 1)) (z0 (s + 1)) (z1 (s + 1)) _).1 (neg_mem (hd s)) (z0 (s + 1)) (z1 (s + 1)) (k1.trans ?_)
    rw [← Z.periodic_mul (z (s + 1) + -d s) k]
    congr 1
    rw [add_right_comm, ← hk]; abel
  -- one edge vector `e` for the whole row
  set E : ℤ → ℤ × ℤ := fun s => if Y (s + 1) = Y s then d s else rot^[5] (d s) with hEdef
  have hstep : ∀ s, E (s + 1) = E s := by
    intro s
    have t := turns s
    have a1 := hst.step s
    have a2 := hst.step (s + 1)
    obtain ⟨r1, r2, r3⟩ := rot_cases _ (hd (s + 1)) _ (hd s)
    simp only [hEdef]
    rcases a1 with e1 | e1 <;> rcases a2 with e2 | e2
    · have ht : Grow.turn Y (s + 1) = 3 := by unfold Grow.turn; rw [add_sub_cancel_right]; omega
      rw [ht] at t
      rw [if_pos e2, if_pos e1]; exact r1 t
    · have ht : Grow.turn Y (s + 1) = 2 := by unfold Grow.turn; rw [add_sub_cancel_right]; omega
      rw [ht] at t
      rw [if_neg (by omega), if_pos e1, r3 t]; exact (rot_five _ (hd s)).1
    · have ht : Grow.turn Y (s + 1) = 4 := by unfold Grow.turn; rw [add_sub_cancel_right]; omega
      rw [ht] at t
      rw [if_pos e2, if_neg (by omega), r2 t]; exact (rot_five _ (hd (s + 1))).1.symm
    · have ht : Grow.turn Y (s + 1) = 3 := by unfold Grow.turn; rw [add_sub_cancel_right]; omega
      rw [ht] at t
      rw [if_neg (by omega), if_neg (by omega), r1 t]
  have hE0 : ∀ k : ℕ, E k = E 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => push_cast; rw [hstep, ih]
  have hmem : E 0 ∈ dirs := by
    simp only [hEdef]; split_ifs
    · exact hd _
    · exact (rot_five _ (hd 0)).2.2
  have hdE : ∀ k : ℕ, d k = if Y (k + 1) = Y k then E 0 else rot (E 0) := by
    intro k
    rw [← hE0 k]
    simp only [hEdef]
    split_ifs with e
    · rfl
    · exact (rot_five _ (hd k)).2.1.symm
  -- the lift of the row
  have hpos : ∀ k : ℕ, ∃ q : ℤ, z k = z 0 + ((k : ℤ) - (Y k - Y 0)) • E 0 + (Y k - Y 0) • rot (E 0) + q • Strip.per c b := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      obtain ⟨q', hq'⟩ := fit k
      refine ⟨q - q', ?_⟩
      have e1 : z ((k + 1 : ℕ) : ℤ) = z k + d k - q' • Strip.per c b := by push_cast; rw [hq']; abel
      rw [e1, hq, hdE k]
      push_cast
      rcases hst.step k with e | e
      · rw [if_pos e, e]; module
      · rw [if_neg (by omega), e]; module
  obtain ⟨q, hq⟩ := hpos g
  have hYg : Y g = Y 0 + b' := by have := hst.per 0; rwa [zero_add] at this
  obtain ⟨q', hq'⟩ := Z.inner_inj (z0 g) (z1 g) (z0 0) (z1 0) (by
    rw [ez, ez]; have := row_per hD hbg hg m 0; rwa [zero_add] at this)
  refine hne _ hmem (q' - q) ?_
  have e : z 0 + q' • Strip.per c b = z 0 + ((g : ℤ) - b') • E 0 + (b' : ℤ) • rot (E 0) + q • Strip.per c b := by
    rw [← hq', hq, hYg, add_sub_cancel_left]
  have e' : ((g : ℤ) - b') • E 0 + (b' : ℤ) • rot (E 0) =
      (z 0 + ((g : ℤ) - b') • E 0 + (b' : ℤ) • rot (E 0) + q • Strip.per c b) - z 0 - q • Strip.per c b := by abel
  rw [e', ← e]; module

/-- A row without high edges has no vertex in the upper end piece. -/
theorem row_off_top {m : ℤ} (h1 : l + g - 1 ≤ m) (h2 : m ≤ u)
    (hlow : ∀ s, Z.hgt K₁ (path ψ (win g b' m) s) + Z.hgt K₁ (path ψ (win g b' m) (s + 1)) < 2 * (T : ℤ) - c) (s : ℤ) :
    path ψ (win g b' m) s ∉ K₁ := by
  intro hs
  have k0 := NetTube.hgt_range hE (path ψ (win g b' m) (s + 1))
  rcases NetTube.hgt_edge hb hc hT hE (row_edge hD hbg hg h1 h2 s) with k | k | ⟨z, d, -, z0, z1, -, -, e, -⟩
  · rw [NetTube.hgt_top hE hs] at k; omega
  · exact absurd k (not_le.mpr (hlow s))
  · exact (hE.cover _).mp (.inr hs) ⟨z, z0, z1, e⟩

end Rows

section StripRows

variable (h : Strip N g b' ψ l u A B) (hL : Strip.Long N g b') (hb : b < c) (hc : 3 ≤ c) (hT : c < T) (hE : Z.Ends K₀ K₁)
include h hL hb hc hT hE

/-- **The rows are all on one side**: none has a high edge, or none has a low one. -/
theorem rows_one_side (hgc : g < c) (hT2 : c ^ 2 < 2 * T) :
    (∀ m, l + g - 1 ≤ m → m ≤ u → ∀ s, Z.hgt K₁ (path ψ (win g b' m) s) + Z.hgt K₁ (path ψ (win g b' m) (s + 1)) <
      2 * (T : ℤ) - c) ∨
    ∀ m, l + g - 1 ≤ m → m ≤ u → ∀ s, (c : ℤ) <
      Z.hgt K₁ (path ψ (win g b' m) s) + Z.hgt K₁ (path ψ (win g b' m) (s + 1)) := by
  set H : ℤ → ℤ → ℤ := fun m s => Z.hgt K₁ (path ψ (win g b' m) s) with hH
  have hper : ∀ m s, H m (s + g) = H m s := fun m s => by simp only [hH, row_per h.dev hL.lt hL.le m s]
  have hstep : ∀ m, l + g - 1 ≤ m → m ≤ u → ∀ s, |H m (s + 1) - H m s| ≤ c := fun m h1 h2 s => by
    rw [abs_sub_comm]; exact NetTube.hgt_step hb hc hT hE (row_edge h.dev hL.lt hL.le h1 h2 s)
  have hnear : ∀ m, l + g - 1 ≤ m → m + 1 ≤ u → ∀ s, |H (m + 1) s - H m s| ≤ c ∧ |H (m + 1) s - H m (s + 1)| ≤ c := by
    intro m h1 h2 s
    obtain ⟨k1, k2⟩ := row_next_near h.dev hL.lt hL.le h1 h2 s
    refine ⟨?_, NetTube.hgt_step hb hc hT hE k2⟩
    rcases k1 with k1 | k1
    · simp only [hH, k1, sub_self, abs_zero]; positivity
    · exact NetTube.hgt_step hb hc hT hE k1
  have hlt : ¬ 2 * (T : ℤ) ≤ c * (g + 1) := by
    intro hle
    have h1 : (g : ℤ) + 1 ≤ c := by exact_mod_cast hgc
    have h2 : (c : ℤ) ^ 2 < 2 * T := by exact_mod_cast hT2
    nlinarith
  have hc0 : (0 : ℤ) ≤ c := by positivity
  have one : ∀ m, l + g - 1 ≤ m → m ≤ u → ∀ i j, H m i + H m (i + 1) ≤ c → ¬ 2 * (T : ℤ) - c ≤ H m j + H m (j + 1) :=
    fun m h1 h2 i j hi hj => hlt (cyclic_bound hL.le hc0 (hper m) (hper m) (hstep m h1 h2) (fun s => by linarith)
      (fun s => by linarith [(abs_le.mp (hstep m h1 h2 s)).1]) hi hj)
  have up : ∀ m, l + g - 1 ≤ m → m + 1 ≤ u → ∀ i j, H m i + H m (i + 1) ≤ c →
      ¬ 2 * (T : ℤ) - c ≤ H (m + 1) j + H (m + 1) (j + 1) := fun m h1 h2 i j hi hj =>
    hlt (cyclic_bound hL.le hc0 (hper m) (hper (m + 1)) (hstep m h1 (by omega))
      (fun s => by linarith [(abs_le.mp (hnear m h1 h2 s).1).2]) (fun s => by linarith [(abs_le.mp (hnear m h1 h2 s).2).2]) hi hj)
  have down : ∀ m, l + g - 1 ≤ m → m + 1 ≤ u → ∀ i j, H (m + 1) i + H (m + 1) (i + 1) ≤ c →
      ¬ 2 * (T : ℤ) - c ≤ H m j + H m (j + 1) := fun m h1 h2 i j hi hj => by
    have hrev : ∀ m s, H m (-(s + g)) = H m (-s) := fun m s => by
      rw [← hper m (-(s + g))]; congr 1; ring
    refine hlt (cyclic_bound (f := fun s => H (m + 1) (-s)) (f' := fun s => H m (-s)) (i := -i - 1) (j := -j - 1) hL.le hc0
      (hrev (m + 1)) (hrev m) (fun s => ?_) (fun s => ?_) (fun s => ?_) ?_ ?_)
    · have := hstep (m + 1) (by omega) h2 (-(s + 1))
      rw [show -(s + 1) + 1 = -s by ring] at this
      rw [abs_sub_comm]; exact this
    · have := abs_le.mp (hnear m h1 h2 (-s)).1
      simp only; linarith [this.1]
    · have := abs_le.mp (hnear m h1 h2 (-(s + 1))).2
      rw [show -(s + 1) + 1 = -s by ring] at this
      simp only; linarith [this.1]
    · simp only; rw [show -(-i - 1) = i + 1 by ring, show -(-i - 1 + 1) = i by ring]; linarith
    · simp only; rw [show -(-j - 1) = j + 1 by ring, show -(-j - 1 + 1) = j by ring]; linarith
  have mark : ∀ m, l + g - 1 ≤ m → m ≤ u → (∃ s, H m s + H m (s + 1) ≤ c) ∨ ∃ s, 2 * (T : ℤ) - c ≤ H m s + H m (s + 1) :=
    fun m h1 h2 => by
      obtain ⟨s, k | k⟩ := row_marked h.dev hL.lt hL.le hb hc hT hE h.cone0 (fun e he m => no_turn hb hL.lt hgc he) h1 h2
      · exact .inl ⟨s, k⟩
      · exact .inr ⟨s, k⟩
  have hu := h.long' hL
  rcases spread (P := fun m => ∃ i, H m i + H m (i + 1) ≤ c) (Q := fun m => ∃ j, 2 * (T : ℤ) - c ≤ H m j + H m (j + 1))
    (m₀ := l + g - 1) (u := u) (by omega) mark (fun m h1 h2 ⟨i, hi⟩ ⟨j, hj⟩ => one m h1 h2 i j hi hj)
    (fun m h1 h2 ⟨i, hi⟩ ⟨j, hj⟩ => up m h1 h2 i j hi hj) (fun m h1 h2 ⟨j, hj⟩ ⟨i, hi⟩ => down m h1 h2 i j hi hj) with k | k
  · exact .inl fun m h1 h2 s => not_le.mp fun hs => k m h1 h2 ⟨s, hs⟩
  · exact .inr fun m h1 h2 s => not_le.mp fun hs => k m h1 h2 ⟨s, hs⟩

end StripRows

end Chambers
