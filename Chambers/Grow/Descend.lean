import Chambers.Grow.Fringe

/-!
# Going down from the core row (spec notes/g1-specs/2026-12-16-strip-r1.md, P, D and B)

`Down N c b Ψ m A₀ Φ j`: the map `Ψ` of the core row is extended to a map `Φ` developed on the rungs with upper ends at
heights in `(j, m + c]`; the vertices at heights in `(j, m]` have degree 6; and the rungs with upper ends at heights in
`(j + c, m + c]` go to different faces of `A₀`. Then the other faces of `A₀` are on the left of the walk through the
window `(j, j + c]` and have interior deficit 6 (`Down.deficit`). As long as all vertices of height `j` have degree 6,
one goes down by one level (`Down.step`), and this ends (`exists_down`). At a level `l` with a vertex of degree less
than 6 at most `c² − 2` faces are left if `b > 0`, and at most `c² + 2 c − 4` if `b = 0` (`Down.area`). -/

namespace Chambers.Grow

open Classical PC Chambers.Disc

variable {n c b : ℕ} {N : Net n} {Ψ Φ : ℤ → ℤ → Fin n} {m j l u : ℤ} {A A₀ B : Finset (Tri n)} {ρ σ : ℤ → Fin n}

/-- The map `Φ` extends that of the core row down to the level `j`. -/
structure Down (N : Net n) (c b : ℕ) (Ψ : ℤ → ℤ → Fin n) (m : ℤ) (A₀ : Finset (Tri n)) (Φ : ℤ → ℤ → Fin n) (j : ℤ) :
    Prop where
  le : j ≤ m
  dev : Dev N c b Φ j (m + c)
  agree : ∀ s y, m - c < ht c b s y → Φ s y = Ψ s y
  flat : ∀ s y, j < ht c b s y → ht c b s y ≤ m → (linkOf N.faces (Φ s y)).length = 6
  inj : Set.InjOn (rungFace N Φ) (between c (win c b (m + c)) (win c b (j + c)))
  sub : used N c Φ (win c b (m + c)) (win c b (j + c)) ⊆ A₀

/-- The faces of `A₀` not yet used. -/
noncomputable def rest (N : Net n) (c b : ℕ) (m : ℤ) (A₀ : Finset (Tri n)) (Φ : ℤ → ℤ → Fin n) (j : ℤ) :
    Finset (Tri n) :=
  A₀ \ used N c Φ (win c b (m + c)) (win c b (j + c))

theorem rungFace_congr {t : Bool} {s y : ℤ} (h : ∀ z ∈ pts (t, s, y), Φ z.1 z.2 = Ψ z.1 z.2) :
    rungFace N Φ (t, s, y) = rungFace N Ψ (t, s, y) := by
  cases t
  · change N.faceOf (Φ (s - 1) y) (Φ s y) = N.faceOf (Ψ (s - 1) y) (Ψ s y)
    rw [h (s - 1, y) (by simp [pts]), h (s, y) (by simp [pts])]
  · change N.faceOf (Φ s y) (Φ (s + 1) (y + 1)) = N.faceOf (Ψ s y) (Ψ (s + 1) (y + 1))
    rw [h (s, y) (by simp [pts]), h (s + 1, y + 1) (by simp [pts])]

theorem pts_ht (hb : b ≤ c) {t : Bool} {s y : ℤ} {z : ℤ × ℤ} (hz : z ∈ pts (t, s, y)) :
    ht c b s y - c ≤ ht c b z.1 z.2 ∧ ht c b z.1 z.2 ≤ ht c b s y := by
  have hb' : (b : ℤ) ≤ c := by exact_mod_cast hb
  cases t <;> simp only [pts, List.mem_cons, List.not_mem_nil, or_false] at hz <;> rcases hz with rfl | rfl | rfl <;>
    simp only [ht_succ, ht_right, ht_left] <;> omega

theorem deficit_ne_zero {v : Fin n} : N.deficit v ≠ 0 ↔ (linkOf N.faces v).length ≠ 6 := by unfold Net.deficit; omega

theorem Stair.two_le_turn {Y : ℤ → ℤ} (h : Stair c b Y) (s : ℤ) : 2 ≤ turn Y s := by
  have h1 := h.step s
  have h2 := h.step (s - 1)
  rw [sub_add_cancel] at h2
  unfold turn; omega

namespace Down

theorem start (h : Core N c b Φ m A₀) : Down N c b Φ m A₀ Φ m where
  le := le_rfl
  dev := h.dev
  agree _ _ _ := rfl
  flat s y h1 h2 := by omega
  inj := by
    have : between c (win c b (m + c)) (win c b (m + c)) = ∅ := by
      ext ⟨t, s, y⟩; rw [mem_between]; simp
    rw [this]; simp
  sub f hf := by
    obtain ⟨⟨t, s, y⟩, h1, -⟩ := Finset.mem_image.mp hf
    have := mem_between.mp h1; omega

variable (h : Down N c b Ψ m A₀ Φ j) (hC : Core N c b Ψ m A₀) (hc : 0 < c) (hbc : b < c)

include h hC hc hbc

omit hC in
theorem top_path : path Φ (win c b (m + c)) = path Ψ (win c b (m + c)) := funext fun s => by
  have := (ht_win (b := b) hc (m + c) s).1
  exact h.agree _ _ (by omega)

/-- The faces left are on the left of the walk through the window `(j, j + c]`. -/
theorem bounds : Bounds N c (path Φ (win c b (j + c))) (rest N c b m A₀ Φ j) := by
  have h1 := hC.bounds
  rw [← h.top_path hc hbc] at h1
  have := h.le
  exact h1.down (h.dev.mono (by omega) le_rfl) hc hbc.le (by omega) h.inj h.sub

omit hC in
theorem mem_rest_row {t : Bool} {s y : ℤ} (h1 : j + c < ht c b s y) (h2 : ht c b s y ≤ m + c) :
    rungFace N Φ (t, s, y) ∉ rest N c b m A₀ Φ j := fun h' =>
  (Finset.mem_sdiff.mp h').2 ((mem_used_win hc hbc.le h.dev.per).mpr ⟨t, s, y, h1, h2, rfl⟩)

/-- A vertex of degree less than 6 is interior to `A₀` exactly when it is interior to the faces left. -/
theorem cone_iff (h6 : N.SixNet) {v : Fin n} (hv : N.deficit v ≠ 0) :
    v ∈ side N c (path Ψ (win c b (m + c))) A₀ ↔ v ∈ side N c (path Φ (win c b (j + c))) (rest N c b m A₀ Φ j) := by
  have hB := h.bounds hC hc hbc
  have hle := h.le
  rw [hC.bounds.mem_side hc, hB.mem_side hc]
  have hv6 := deficit_ne_zero.mp hv
  constructor
  · rintro ⟨h1, h2⟩
    have hoff : ∀ s y, j < ht c b s y → ht c b s y ≤ m + c → Φ s y ≠ v := by
      intro s y k1 k2 hvs
      by_cases k : ht c b s y ≤ m
      · exact hv6 (hvs ▸ h.flat s y k1 k)
      · refine h2 s ?_
        rw [on_path hc (y := y) (by omega) k2, ← h.agree s y (by omega)]; exact hvs
    refine ⟨fun f hf hvf => Finset.mem_sdiff.mpr ⟨h1 f hf hvf, fun hfu => ?_⟩, fun s hs => ?_⟩
    · obtain ⟨t, s, y, k1, k2, rfl⟩ := (mem_used_win hc hbc.le h.dev.per).mp hfu
      obtain ⟨s', y', k3, k4, k5⟩ := exists_corner hbc.le (h.dev.rung s y (by omega) k2) hvf
      exact hoff s' y' (by omega) (by omega) k3
    · have := ht_win (b := b) hc (j + c) s
      exact hoff s _ (by omega) (by omega) hs
  · rintro ⟨h1, h2⟩
    obtain ⟨-, -, h3⟩ := hC.split h6 hc hbc.le
    rcases h3 v hv with h4 | h4
    · exact (hC.bounds.mem_side hc).mp h4
    · exfalso
      obtain ⟨q1, q2⟩ := ((hC.reverse hc hbc.le).bounds.mem_side hc).mp h4
      obtain ⟨f, hf, hvf⟩ := N.exists_face_of_vertex v
      have hfu : f ∈ used N c Ψ (win c b (m + c)) (win c b m) := by
        by_contra h'
        exact (Finset.mem_sdiff.mp (q1 f hf hvf)).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (h1 f hf hvf)).1, h'⟩)
      obtain ⟨t, s, y, k1, k2, rfl⟩ := (mem_used_win hc hbc.le hC.dev.per).mp hfu
      obtain ⟨s', y', k3, k4, k5⟩ := exists_corner hbc.le (hC.dev.rung s y k1 k2) hvf
      have hm : m < ht c b s' y' := by
        by_contra hm
        refine q2 (-s') ?_
        simp only [path, win_reverse hc, neg_neg]
        rw [win_eq hc (y := y') (by omega) (by omega)]; exact k3
      have k3' : Φ s' y' = v := by rw [h.agree s' y' (by omega)]; exact k3
      by_cases hj : ht c b s' y' ≤ j + c
      · exact h2 s' (by rw [on_path hc (y := y') (by omega) hj]; exact k3')
      · have hr := h.dev.rung s' y' (by omega) (by omega)
        exact h.mem_rest_row hc hbc (t := true) (not_le.mp hj) (by omega)
          (h1 _ (rungFace_mem hr true) (by rw [(rungFace_verts hr).1, k3']; simp))

/-- The faces left have interior deficit 6. -/
theorem deficit (h6 : N.SixNet) :
    ∑ v ∈ side N c (path Φ (win c b (j + c))) (rest N c b m A₀ Φ j), N.deficit v = 6 := by
  rw [← (hC.split h6 hc hbc.le).2.1, ← Finset.sum_filter_ne_zero, ← Finset.sum_filter_ne_zero (s := side _ _ _ A₀)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext v
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(h.cone_iff hC hc hbc h6 h2).mpr h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(h.cone_iff hC hc hbc h6 h2).mp h1, h2⟩

variable (h6 : N.SixNet) (hc6 : c ≤ 6) (hl : N.balLen = c)
include h6 hc6 hl

theorem left (s : ℤ) : N.faceOf (path Φ (win c b (j + c)) s) (path Φ (win c b (j + c)) (s + 1)) ∈ rest N c b m A₀ Φ j :=
  (h.bounds hC hc hbc).unblocked h6 hc hc6 hl (h.deficit hC hc hbc h6) s

omit h6 hc6 hl hC hc hbc in
theorem dev_row : Dev N c b Φ (j + c - c) (j + c) := by
  have := h.le
  rw [add_sub_cancel_right]; exact h.dev.mono le_rfl (by omega)

/-- The walk through a window in the flat part. -/
theorem walk (hflat : ∀ s, (linkOf N.faces (path Φ (win c b (j + c)) s)).length = 6 ∨ turn (win c b (j + c)) s = 2)
    (hone : ∀ s t, (linkOf N.faces (path Φ (win c b (j + c)) s)).length ≠ 6 →
      (linkOf N.faces (path Φ (win c b (j + c)) t)).length ≠ 6 → (c : ℤ) ∣ t - s) :
    Walk N c (path Φ (win c b (j + c))) (rest N c b m A₀ Φ j) (turn (win c b (j + c))) where
  bounds := h.bounds hC hc hbc
  left := h.left hC hc hbc h6 hc6 hl
  turn s := by
    have := h.le
    exact h.dev.leftTurn hc hbc.le (by omega) (by omega) s
  two_le := (win_stair hc hbc.le _).two_le_turn
  le_four := (win_stair hc hbc.le _).turn_le
  flat := hflat
  one := hone

/-- Below the core row the walk is flat. -/
theorem walk_flat (hj : j + c ≤ m) :
    Walk N c (path Φ (win c b (j + c))) (rest N c b m A₀ Φ j) (turn (win c b (j + c))) := by
  have hf : ∀ s, (linkOf N.faces (path Φ (win c b (j + c)) s)).length = 6 := fun s => by
    have := ht_win (b := b) hc (j + c) s
    exact h.flat s _ (by omega) (by omega)
  exact h.walk hC hc hbc h6 hc6 hl (fun s => .inl (hf s)) fun s _ h1 _ => absurd (hf s) h1

/-- The rungs with upper ends at height `j + c` go to new faces. -/
theorem next_inj : Set.InjOn (rungFace N Φ) (between c (win c b (m + c)) (win c b (j + c - 1))) ∧
    used N c Φ (win c b (m + c)) (win c b (j + c - 1)) ⊆ A₀ := by
  have hle := h.le
  by_cases hj : m < j + c
  · -- the core row
    have hcong : ∀ i ∈ between c (win c b (m + c)) (win c b (j + c - 1)), rungFace N Φ i = rungFace N Ψ i ∧
        i ∈ between c (win c b (m + c)) (win c b m) := by
      rintro ⟨t, s, y⟩ hi
      obtain ⟨h0, h1, h2⟩ := (mem_between_win hc).mp hi
      refine ⟨rungFace_congr fun z hz => ?_, (mem_between_win hc).mpr ⟨h0, by omega, h2⟩⟩
      have := pts_ht (c := c) hbc.le hz
      exact h.agree _ _ (by omega)
    refine ⟨fun i hi i' hi' he => ?_, fun f hf => ?_⟩
    · obtain ⟨a1, a2⟩ := hcong i hi
      obtain ⟨b1, b2⟩ := hcong i' hi'
      exact hC.inj a2 b2 (by rw [← a1, ← b1]; exact he)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf
      rw [(hcong i hi).1]
      exact hC.sub (Finset.mem_image_of_mem _ (hcong i hi).2)
  · have hW := h.walk_flat hC hc hbc h6 hc6 hl (by omega)
    have hd := h.dev_row
    have hcase : ∀ {t s y}, (t, s, y) ∈ between c (win c b (m + c)) (win c b (j + c - 1)) →
        (t, s, y) ∈ between c (win c b (m + c)) (win c b (j + c)) ∨ ((0 ≤ s ∧ s < c) ∧ ht c b s y = j + c) := by
      intro t s y hi
      obtain ⟨h0, h1, h2⟩ := (mem_between_win hc).mp hi
      by_cases h3 : j + c < ht c b s y
      · exact .inl ((mem_between_win hc).mpr ⟨h0, h3, h2⟩)
      · exact .inr ⟨h0, by omega⟩
    have hnew : ∀ {t s y}, ht c b s y = j + c → rungFace N Φ (t, s, y) ∈ rest N c b m A₀ Φ j := fun {t s y} h1 =>
      fringe_sub hc hbc hd hc6 hW ((mem_used_win hc hbc.le h.dev.per).mpr ⟨t, s, y, by omega, by omega, rfl⟩)
    refine ⟨?_, fun f hf => ?_⟩
    · rintro ⟨t, s, y⟩ hi ⟨t', s', y'⟩ hi' he
      rcases hcase hi with h1 | ⟨h1, h2⟩ <;> rcases hcase hi' with h1' | ⟨h1', h2'⟩
      · exact h.inj h1 h1' he
      · exact absurd (Finset.mem_image_of_mem (rungFace N Φ) h1) (by rw [he]; exact (Finset.mem_sdiff.mp (hnew h2')).2)
      · exact absurd (Finset.mem_image_of_mem (rungFace N Φ) h1')
          (by rw [← he]; exact (Finset.mem_sdiff.mp (hnew h2)).2)
      · obtain ⟨rfl, k, hk1, hk2⟩ := fringe_top hc hbc hd hc6 hW h2 (by omega) (by omega) he
        have hk : k = 0 := by
          by_contra hk0
          rcases lt_or_gt_of_ne hk0 with h' | h' <;> nlinarith
        subst hk
        simp only [zero_mul, add_zero] at hk1 hk2
        rw [hk1, hk2]
    · obtain ⟨⟨t, s, y⟩, hi, rfl⟩ := Finset.mem_image.mp hf
      rcases hcase hi with h1 | ⟨h1, h2⟩
      · exact h.sub (Finset.mem_image_of_mem _ h1)
      · exact (Finset.mem_sdiff.mp (hnew h2)).1

/-- **One level down.** -/
theorem step (hflat : ∀ s y, ht c b s y = j → (linkOf N.faces (Φ s y)).length = 6) :
    Down N c b Ψ m A₀ (Dev.down N c b Φ j) (j - 1) := by
  have hle := h.le
  obtain ⟨h1, h2⟩ := h.next_inj hC hc hbc h6 hc6 hl
  have hcong : ∀ i ∈ between c (win c b (m + c)) (win c b (j + c - 1)),
      rungFace N (Dev.down N c b Φ j) i = rungFace N Φ i := by
    rintro ⟨t, s, y⟩ hi
    obtain ⟨-, k1, -⟩ := (mem_between_win hc).mp hi
    refine rungFace_congr fun z hz => Dev.down_old ?_
    have := pts_ht (c := c) hbc.le hz
    omega
  refine ⟨by omega, h.dev.extend hbc (by omega) hflat, fun s y k => ?_, fun s y k1 k2 => ?_, ?_, ?_⟩
  · rw [Dev.down_old (by omega), h.agree s y k]
  · rw [Dev.down_old (by omega)]
    rcases (show j ≤ ht c b s y by omega).lt_or_eq with k | k
    · exact h.flat s y k k2
    · exact hflat s y k.symm
  · rw [show j - 1 + (c : ℤ) = j + c - 1 by ring]
    intro i hi i' hi' he
    rw [hcong i hi, hcong i' hi'] at he
    exact h1 hi hi' he
  · rw [show j - 1 + (c : ℤ) = j + c - 1 by ring]
    intro f hf
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf
    rw [hcong i hi]
    exact h2 (Finset.mem_image_of_mem _ hi)

end Down

theorem win_sub_mul (hc : 0 < c) (m s : ℤ) (k : ℕ) : win c b (m - k * c) s = win c b m s + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m - ((k + 1 : ℕ) : ℤ) * c = m - k * c - c by push_cast; ring, win_sub hc, ih]; push_cast; ring

/-- **The descent ends** at a level with a vertex of degree less than 6. -/
theorem exists_down (hC : Core N c b Ψ m A₀) (hc : 0 < c) (hbc : b < c) (h6 : N.SixNet) (hc6 : c ≤ 6)
    (hl : N.balLen = c) :
    ∃ l Φ, Down N c b Ψ m A₀ Φ l ∧ ∃ s y, ht c b s y = l ∧ (linkOf N.faces (Φ s y)).length ≠ 6 := by
  by_contra hcon
  push Not at hcon
  have key : ∀ k : ℕ, ∃ Φ, Down N c b Ψ m A₀ Φ (m - k) := by
    intro k
    induction k with
    | zero => exact ⟨Ψ, by simpa using Down.start hC⟩
    | succ k ih =>
      obtain ⟨Φ, h⟩ := ih
      refine ⟨Dev.down N c b Φ (m - k), ?_⟩
      have := h.step hC hc hbc h6 hc6 hl (hcon _ _ h)
      rwa [show m - ((k + 1 : ℕ) : ℤ) = m - k - 1 by push_cast; ring]
  obtain ⟨Φ, h⟩ := key ((A₀.card + 1) * c)
  have h1 := card_used (N := N) (Φ := Φ) (win_mono (b := b) hc
    (by push_cast; have : (0 : ℤ) ≤ (A₀.card + 1) * c := by positivity
        omega : m - (((A₀.card + 1) * c : ℕ) : ℤ) + c ≤ m + c)) h.inj
  have h2 := Finset.card_le_card h.sub
  rw [Finset.sum_congr rfl fun s _ => show win c b (m - (((A₀.card + 1) * c : ℕ) : ℤ) + c) s - win c b (m + c) s =
      ((A₀.card + 1 : ℕ) : ℤ) by
    rw [show m - (((A₀.card + 1) * c : ℕ) : ℤ) + c = m + c - ((A₀.card + 1 : ℕ) : ℤ) * c by push_cast; ring,
      win_sub_mul hc]; ring] at h1
  simp only [Finset.sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast, nsmul_eq_mul] at h1
  have h3 : (A₀.card : ℤ) + 1 ≤ c * ((A₀.card + 1 : ℕ) : ℤ) := by push_cast; nlinarith
  have h4 : ((used N c Φ (win c b (m + c)) (win c b (m - (((A₀.card + 1) * c : ℕ) : ℤ) + c))).card : ℤ) ≤ A₀.card := by
    exact_mod_cast h2
  linarith

/-! ## The area at the end -/

/-- If a walk of `c` steps leaves out a vertex of positive deficit from the interior of `A`, at most `c² − 4` faces are
on its left. -/
theorem Bounds.light (hB : Bounds N c σ B) (h6 : N.SixNet) (hc : 0 < c) {I : Finset (Fin n)}
    (hI : ∑ v ∈ I, N.deficit v = 6) (hsub : side N c σ B ⊆ I) {v : Fin n} (hv : v ∈ I) (hvp : N.deficit v ≠ 0)
    (hvs : ∃ s, σ s = v) (hne : B.Nonempty) : B.card + 4 ≤ c ^ 2 := by
  have hpos := N.deficit_nonneg h6
  obtain ⟨s, hs⟩ := hvs
  have hnot : v ∉ side N c σ B := fun h' => ((hB.mem_side hc).mp h').2 s hs
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset hv hsub) fun v _ _ => hpos v
  rw [Finset.sum_insert hnot, hI] at h1
  have h2 := hpos v
  refine light_bound hB.isRow hB.moves hB.sub hB.wind h6 hc hne fun g hg => ?_
  have hsub' : interior N (R188.regionFaces N (row c σ) g) (Net.SuppEdge (row c σ)) ⊆ side N c σ B := fun u hu =>
    mem_interior.mpr ⟨fun f hf huf => region_subset hB.wind g hg ((mem_interior.mp hu).1 f hf huf),
      (mem_interior.mp hu).2⟩
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg hsub' fun v _ _ => hpos v
  omega

namespace Down

variable (h : Down N c b Ψ m A₀ Φ l) (hC : Core N c b Ψ m A₀) (hc : 3 ≤ c) (hbc : b < c)
  (h6 : N.SixNet) (hc6 : c ≤ 6) (hl : N.balLen = c) {s y : ℤ} (hz : ht c b s y = l)
  (hcone : (linkOf N.faces (Φ s y)).length ≠ 6)
include h hC hc hbc h6 hc6 hl hz hcone

/-- A vertex of degree less than 6 at the level `l` is interior to the faces left. -/
theorem cone_mem : Φ s y ∈ side N c (path Φ (win c b (l + c))) (rest N c b m A₀ Φ l) := by
  have hc0 : 0 < c := by omega
  have hle := h.le
  have hv := deficit_ne_zero.mpr hcone
  rw [← h.cone_iff hC hc0 hbc h6 hv]
  refine ((hC.split h6 hc0 hbc.le).2.2 _ hv).resolve_right fun h4 => ?_
  obtain ⟨q1, q2⟩ := ((hC.reverse hc0 hbc.le).bounds.mem_side hc0).mp h4
  by_cases hm : m - c < l
  · refine q2 (-s) ?_
    simp only [path, win_reverse hc0, neg_neg]
    rw [win_eq hc0 (y := y) (by omega) (by omega), h.agree s y (by omega)]
  · have hr := h.dev.rung s (y - 1) (by rw [ht_pred]; omega) (by rw [ht_pred]; omega)
    have hW := h.walk_flat hC hc0 hbc h6 hc6 hl (by omega)
    have h5 := fringe_sub hc0 hbc (h.dev_row) hc6 hW ((mem_used_win hc0 hbc.le h.dev.per).mpr
      ⟨true, s, y - 1, by rw [ht_pred]; omega, by rw [ht_pred]; omega, rfl⟩)
    obtain ⟨h7, h8⟩ := Finset.mem_sdiff.mp h5
    refine (Finset.mem_sdiff.mp (q1 _ (rungFace_mem hr true) (by rw [(rungFace_verts hr).1, sub_add_cancel]; simp))).2
      (Finset.mem_sdiff.mpr ⟨h7, fun h9 => h8 ?_⟩)
    obtain ⟨t', s', y', k1, k2, k3⟩ := (mem_used_win hc0 hbc.le hC.dev.per).mp h9
    refine (mem_used_win hc0 hbc.le h.dev.per).mpr ⟨t', s', y', by omega, k2, ?_⟩
    rw [← k3]
    refine rungFace_congr fun z hz => h.agree _ _ ?_
    have := pts_ht (c := c) hbc.le hz
    omega

/-- **The area left at the end.** -/
theorem area : (rest N c b m A₀ Φ l).card ≤ if b = 0 then c ^ 2 + 2 * c - 4 else c ^ 2 - 2 := by
  have hc0 : 0 < c := by omega
  have hle := h.le
  have hmem := h.cone_mem hC hc hbc h6 hc6 hl hz hcone
  have hv := deficit_ne_zero.mpr hcone
  have hB := h.bounds hC hc0 hbc
  have hδ := h.deficit hC hc0 hbc h6
  have hst : Stair c b (win c b (l + c)) := win_stair hc0 hbc.le _
  have hsq : 9 ≤ c ^ 2 := by nlinarith
  set A := rest N c b m A₀ Φ l with hA
  split_ifs with hb
  · -- a whole row
    subst hb
    have hmul : ∀ s y, ht c 0 s y = c * -y := fun s y => by unfold ht; push_cast; ring
    have hwin : win c 0 (l + c - 1) = win c 0 l := funext fun t => by
      obtain ⟨k1, k2⟩ := ht_win (b := 0) hc0 l t
      refine win_eq hc0 ?_ (by omega)
      rw [hmul] at k1 k2 hz ⊢
      have : (c : ℤ) * -y < c * (-win c 0 l t + 1) := by rw [mul_add]; omega
      have := lt_of_mul_lt_mul_left this (by omega)
      have : (c : ℤ) * -y ≤ c * -win c 0 l t := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    obtain ⟨k1, k2⟩ := h.next_inj hC hc0 hbc h6 hc6 hl
    rw [hwin] at k1 k2
    have hsubB : ∀ i ∈ between c (win c 0 (l + c)) (win c 0 l), i ∈ between c (win c 0 (m + c)) (win c 0 l) ∧
        i ∉ between c (win c 0 (m + c)) (win c 0 (l + c)) := by
      rintro ⟨t, s, y⟩ hi
      rw [mem_between_win hc0] at hi
      rw [mem_between_win hc0, mem_between_win hc0]
      exact ⟨⟨hi.1, hi.2.1, by omega⟩, fun h' => by omega⟩
    have hinj := k1.mono fun i hi => (hsubB i hi).1
    have husub : used N c Φ (win c 0 (l + c)) (win c 0 l) ⊆ A := by
      intro f hf
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf
      refine Finset.mem_sdiff.mpr ⟨k2 (Finset.mem_image_of_mem _ (hsubB i hi).1), fun h' => ?_⟩
      obtain ⟨i', hi', he⟩ := Finset.mem_image.mp h'
      have : i' ∈ between c (win c 0 (m + c)) (win c 0 l) := by
        obtain ⟨t, s, y⟩ := i'
        rw [mem_between_win hc0] at hi' ⊢
        exact ⟨hi'.1, by omega, hi'.2.2⟩
      exact (hsubB i hi).2 (k1 this (hsubB i hi).1 he ▸ hi')
    have hB' := hB.down (h.dev.mono le_rfl (by omega)) hc0 hbc.le (by omega) hinj husub
    have hcard := card_used (win_mono (b := 0) hc0 (by omega : l ≤ l + c)) hinj
    rw [sum_win_succ hc0] at hcard
    have hcard' := Finset.card_sdiff_add_card_eq_card husub
    by_cases hne : (A \ used N c Φ (win c 0 (l + c)) (win c 0 l)).Nonempty
    · have := hB'.light h6 hc0 hδ (fun u hu => ?_) hmem hv ⟨s, on_path hc0 (by omega) (by omega)⟩ hne
      · omega
      · obtain ⟨p1, p2⟩ := (hB'.mem_side hc0).mp hu
        refine (hB.mem_side hc0).mpr ⟨fun f hf huf => (Finset.mem_sdiff.mp (p1 f hf huf)).1, fun t ht => ?_⟩
        obtain ⟨r1, r2⟩ := ht_win (b := 0) hc0 (l + c) t
        have hr := h.dev.rung t (win c 0 (l + c) t) (by omega) (by omega)
        refine (Finset.mem_sdiff.mp (p1 _ (rungFace_mem hr true) ?_)).2
          ((mem_used_win hc0 hbc.le h.dev.per).mpr ⟨true, t, _, by omega, r2, rfl⟩)
        rw [(rungFace_verts hr).1, ← ht]; simp [path]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty] at hcard'
      omega
  · -- one fold
    have e0 : win c b (l + c) s = y - 1 := win_eq hc0 (by rw [ht_pred]; omega) (by rw [ht_pred]; omega)
    have e1 : win c b (l + c) (s - 1) = y - 1 :=
      win_eq hc0 (by rw [ht_pred, ht_left]; omega) (by rw [ht_pred, ht_left]; omega)
    have e2 : win c b (l + c) (s + 1) = y := win_eq hc0 (by rw [ht_right]; omega) (by rw [ht_right]; omega)
    have hturn : turn (win c b (l + c)) s = 2 := by
      unfold turn; rw [e0, e1, e2]; simp
    have ht := h.dev.leftTurn hc0 hbc.le (by omega : l ≤ l + c - c) (by omega) s
    rw [hturn] at ht
    have g1 := h.left hC hc0 hbc h6 hc6 hl s
    have g2 := h.left hC hc0 hbc h6 hc6 hl (s - 1)
    rw [sub_add_cancel] at g2
    obtain ⟨hB', hne'⟩ := hB.fold (by omega) ht g1 g2
    set ρ := path Φ (win c b (l + c)) with hρ
    change _ ∈ A at g1 g2
    have hap : apex N ρ s = Φ s y := by
      have hr := h.dev.rung s (y - 1) (by rw [ht_pred]; omega) (by rw [ht_pred]; omega)
      have := hr.1.2
      rw [sub_add_cancel] at this
      unfold apex
      rw [hρ, path, path, e0, e2]; exact this
    have hcard : ((A.erase (N.faceOf (ρ s) (ρ (s + 1)))).erase (N.faceOf (ρ (s - 1)) (ρ s))).card + 2 = A.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne'.symm, g2⟩), Finset.card_erase_of_mem g1]
      have : 1 < A.card := Finset.one_lt_card.mpr ⟨_, g1, _, g2, hne'⟩
      omega
    by_cases hne : ((A.erase (N.faceOf (ρ s) (ρ (s + 1)))).erase (N.faceOf (ρ (s - 1)) (ρ s))).Nonempty
    · have := hB'.light h6 hc0 hδ (fun u hu => ?_) hmem hv ⟨s, by rw [push_self, hap]⟩ hne
      · omega
      · obtain ⟨p1, p2⟩ := (hB'.mem_side hc0).mp hu
        refine (hB.mem_side hc0).mpr ⟨fun f hf huf =>
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (p1 f hf huf)), fun t ht => ?_⟩
        by_cases hts : (c : ℤ) ∣ t - s
        · have hts' : ρ t = ρ s := (push_at hB.per (by omega) (w := apex N ρ s) hts).2.2.2.1
          have := p1 _ (N.faceOf_spec (hB.edge s)).1 (by rw [← ht, hts']; exact fst_mem_faceOf (hB.edge s))
          simp at this
        · exact p2 t (by rw [push_of_not hts]; exact ht)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty] at hcard
      omega

end Down

end Chambers.Grow
