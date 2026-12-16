import Chambers.Grow.Core

/-!
# The deficits on the two sides of the core row (spec notes/g1-specs/2026-12-16-strip-r1.md, C)

`side N c ρ A` is the set of vertices off the walk `ρ` all of whose faces are in `A`. If the row of rungs below the
walk through the window `(u − c, u]` goes to different faces of `A`, the deficit of the side is at least 6, by counting
corners of the faces of the row on the walk. For the core row this holds on both sides, so each has deficit 6. -/

namespace Chambers.Grow

open Classical PC Chambers.Disc

variable {n c b : ℕ} {N : Net n} {Φ : ℤ → ℤ → Fin n} {m u : ℤ} {A : Finset (Tri n)} {ρ : ℤ → Fin n}

/-- The vertices off the walk `ρ` all of whose faces are in `A`. -/
noncomputable def side (N : Net n) (c : ℕ) (ρ : ℤ → Fin n) (A : Finset (Tri n)) : Finset (Fin n) :=
  interior N A (Net.SuppEdge (row c ρ))

theorem Bounds.mem_side (h : Bounds N c ρ A) (hc : 0 < c) {v : Fin n} :
    v ∈ side N c ρ A ↔ (∀ f ∈ N.faces, v ∈ f.verts → f ∈ A) ∧ ∀ s, ρ s ≠ v := h.mem_interior_iff hc

theorem rungFace_verts {s y : ℤ} (h : Rung N Φ s y) :
    (rungFace N Φ (true, s, y)).verts = {Φ s y, Φ (s + 1) (y + 1), Φ s (y + 1)} ∧
      (rungFace N Φ (false, s, y)).verts = {Φ (s - 1) y, Φ s y, Φ s (y + 1)} := ⟨h.1.verts, h.2.verts⟩

theorem rungFace_mem {s y : ℤ} (h : Rung N Φ s y) (t : Bool) : rungFace N Φ (t, s, y) ∈ N.faces := by
  cases t
  · exact h.2.face
  · exact h.1.face

/-- A corner of a triangle of the rung at `(s, y)` is the image of a lattice point of height between the two ends. -/
theorem exists_corner (hb : b ≤ c) {s y : ℤ} (h : Rung N Φ s y) {t : Bool} {v : Fin n}
    (hv : v ∈ (rungFace N Φ (t, s, y)).verts) :
    ∃ s' y', Φ s' y' = v ∧ ht c b s y - c ≤ ht c b s' y' ∧ ht c b s' y' ≤ ht c b s y := by
  have hb' : (b : ℤ) ≤ c := by exact_mod_cast hb
  cases t
  · rw [(rungFace_verts h).2] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨_, _, rfl, by rw [ht_left]; omega, by rw [ht_left]; omega⟩
    · exact ⟨_, _, rfl, by omega, by omega⟩
    · exact ⟨_, _, rfl, by rw [ht_succ], by rw [ht_succ]; omega⟩
  · rw [(rungFace_verts h).1] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨_, _, rfl, by omega, by omega⟩
    · exact ⟨_, _, rfl, by rw [ht_succ, ht_right]; omega, by rw [ht_succ, ht_right]; omega⟩
    · exact ⟨_, _, rfl, by rw [ht_succ], by rw [ht_succ]; omega⟩

theorem on_path (hc : 0 < c) {s y : ℤ} (h1 : u - c < ht c b s y) (h2 : ht c b s y ≤ u) :
    path Φ (win c b u) s = Φ s y := by unfold path; rw [win_eq hc h1 h2]

/-- The faces of a row of rungs have at least `3 c` corners on the walk through their upper ends. -/
theorem corners_row (hc : 0 < c) (hb : b ≤ c) (hd : Dev N c b Φ (u - c) u) (hB : Bounds N c (path Φ (win c b u)) A)
    (hinj : Set.InjOn (rungFace N Φ) (between c (win c b u) (win c b (u - c))))
    (hsub : used N c Φ (win c b u) (win c b (u - c)) ⊆ A) :
    3 * (c : ℤ) ≤ ∑ f ∈ A, ((outer N A (Net.SuppEdge (row c (path Φ (win c b u)))) f).card : ℤ) := by
  set Y := win c b u with hY
  have hst : Stair c b Y := win_stair hc hb u
  set W := Net.SuppEdge (row c (path Φ Y)) with hW
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun f _ _ => by positivity)
  rw [used, Finset.sum_image hinj, sum_between]
  have hone : ∀ s, Finset.Ico (Y s) (win c b (u - c) s) = {Y s} := fun s => by
    rw [win_sub hc, ← hY]; ext z; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  simp only [hone, Finset.sum_singleton]
  have hR : ∀ s, Rung N Φ s (Y s) := fun s => hd.rung _ _ (ht_win hc u s).1 (ht_win hc u s).2
  have hon : ∀ s, path Φ Y s ∉ interior N A W := fun s h => ((hB.mem_interior_iff hc).mp h).2 s rfl
  have two : ∀ {f : Tri n} {x y : Fin n}, x ∈ f.verts → y ∈ f.verts → x ≠ y → x ∉ interior N A W → y ∉ interior N A W →
      2 ≤ (outer N A W f).card := fun {f x y} h1 h2 h3 h4 h5 => by
    have : ({x, y} : Finset (Fin n)) ⊆ outer N A W f := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨h1, h4⟩
      · exact Finset.mem_sdiff.mpr ⟨h2, h5⟩
    have := Finset.card_le_card this
    rwa [Finset.card_pair h3] at this
  have one : ∀ {f : Tri n} {x : Fin n}, x ∈ f.verts → x ∉ interior N A W → 1 ≤ (outer N A W f).card :=
    fun h1 h2 => Finset.card_pos.mpr ⟨_, Finset.mem_sdiff.mpr ⟨h1, h2⟩⟩
  set p : ℤ → ℤ := fun s => ((outer N A W (rungFace N Φ (true, s, Y s))).card : ℤ) with hp
  set q : ℤ → ℤ := fun s => ((outer N A W (rungFace N Φ (false, s, Y s))).card : ℤ) with hq
  have hqp : ∀ s, q (s + c) = q s := fun s => by
    simp only [hq]
    have := rungFace_per (N := N) hd.per 1 false s (Y s)
    rw [one_mul, one_mul] at this
    rw [hst.per, this]
  have key : ∀ s, 3 ≤ p s + q (s + 1) := by
    intro s
    obtain ⟨a1, a2⟩ := rungFace_verts (hR s)
    obtain ⟨b1, b2⟩ := rungFace_verts (hR (s + 1))
    rw [add_sub_cancel_right] at b2
    have e0 : path Φ Y s = Φ s (Y s) := rfl
    have e1 : path Φ Y (s + 1) = Φ (s + 1) (Y (s + 1)) := rfl
    have h0 := hon s
    have h1 := hon (s + 1)
    have hp1 : 1 ≤ (outer N A W (rungFace N Φ (true, s, Y s))).card := one (by rw [a1]; simp) (e0 ▸ h0)
    have hq1 : 1 ≤ (outer N A W (rungFace N Φ (false, s + 1, Y (s + 1)))).card := one (by rw [b2]; simp) (e1 ▸ h1)
    simp only [hp, hq]
    rcases hst.step s with h | h
    · have : 2 ≤ (outer N A W (rungFace N Φ (false, s + 1, Y (s + 1)))).card := by
        refine two (x := Φ s (Y s)) (y := Φ (s + 1) (Y (s + 1))) (by rw [b2, h]; simp) (by rw [b2]; simp) ?_ (e0 ▸ h0)
          (e1 ▸ h1)
        have := (hR (s + 1)).2.ne
        rw [add_sub_cancel_right, h] at this; rwa [h]
      omega
    · have : 2 ≤ (outer N A W (rungFace N Φ (true, s, Y s))).card := by
        refine two (x := Φ s (Y s)) (y := Φ (s + 1) (Y (s + 1))) (by rw [a1]; simp) (by rw [a1, h]; simp) ?_ (e0 ▸ h0)
          (e1 ▸ h1)
        rw [h]; exact (hR s).1.ne
      omega
  have h1 := Finset.sum_le_sum fun s (_ : s ∈ Finset.Ico (0 : ℤ) c) => key s
  rw [Finset.sum_add_distrib, sum_Ico_shift hqp 1, ← Finset.sum_add_distrib] at h1
  simpa [mul_comm] using h1

/-- If the row of rungs below the walk goes to different faces of `A`, the side of `A` has deficit at least 6. -/
theorem six_le (hc : 0 < c) (hb : b ≤ c) (hd : Dev N c b Φ (u - c) u) (hB : Bounds N c (path Φ (win c b u)) A)
    (hinj : Set.InjOn (rungFace N Φ) (between c (win c b u) (win c b (u - c))))
    (hsub : used N c Φ (win c b u) (win c b (u - c)) ⊆ A) :
    6 ≤ ∑ v ∈ side N c (path Φ (win c b u)) A, N.deficit v := by
  have h1 := corners_row hc hb hd hB hinj hsub
  have h2 := corners_count (W := Net.SuppEdge (row c (path Φ (win c b u)))) hB.sub
  have hne : A.Nonempty := by
    refine ⟨rungFace N Φ (true, 0, win c b u 0), hsub ((mem_used_win hc hb hd.per).mpr ⟨true, 0, _, ?_, ?_, rfl⟩)⟩
    · exact (ht_win hc u 0).1
    · exact (ht_win hc u 0).2
  have h3 := rim_count hB.sub hne (fun _ _ h => suppEdge_symm _ _ h) (Sectors.rimConn hB hc)
  have h4 := frontier_le hB.isRow hB.wind
  unfold side
  zify at h3 h4
  linarith

/-! ## The core -/

namespace Core

variable (h : Core N c b Φ m A)
include h

theorem dev' : Dev N c b Φ (m + c - c) (m + c) := by rw [add_sub_cancel_right]; exact h.dev

theorem six_le (hc : 0 < c) (hb : b ≤ c) : 6 ≤ ∑ v ∈ side N c (path Φ (win c b (m + c))) A, N.deficit v :=
  Grow.six_le hc hb h.dev' h.bounds (by rw [add_sub_cancel_right]; exact h.inj) (by rw [add_sub_cancel_right]; exact h.sub)

/-- The side of the core row below it. -/
theorem below (hc : 0 < c) (hb : b ≤ c) : Bounds N c (path Φ (win c b m)) (A \ used N c Φ (win c b (m + c)) (win c b m)) :=
  h.bounds.down h.dev hc hb (by omega) h.inj h.sub

end Core

/-- The path of the reversed window. -/
theorem win_reverse (hc : 0 < c) (m s : ℤ) : win c b (-m - 1 + c) s = -win c b m (-s) := by
  obtain ⟨h1, h2⟩ := ht_win (b := b) hc m (-s)
  have e : ht c b s (-win c b m (-s)) = -ht c b (-s) (win c b m (-s)) := by
    rw [← ht_neg, neg_neg]
  exact win_eq hc (by rw [e]; omega) (by rw [e]; omega)

theorem rungFace_reverse {s y : ℤ} (h : Rung N Φ s y) (t : Bool) :
    rungFace N (fun s y => Φ (-s) (-y)) (!t, -s, -y - 1) = rungFace N Φ (t, s, y) := by
  obtain ⟨h1, h2⟩ := h
  cases t
  · change N.faceOf (Φ (- -s) (-(-y - 1))) (Φ (-(-s + 1)) (-(-y - 1 + 1))) = N.faceOf (Φ (s - 1) y) (Φ s y)
    rw [neg_neg, show -(-y - 1) = y + 1 by ring, show -(-s + 1) = s - 1 by ring, show -(-y - 1 + 1) = y by ring,
      h2.rot.faceOf_rot, h2.faceOf_rot]
  · change N.faceOf (Φ (-(-s - 1)) (-(-y - 1))) (Φ (- -s) (-(-y - 1))) = N.faceOf (Φ s y) (Φ (s + 1) (y + 1))
    rw [neg_neg, show -(-y - 1) = y + 1 by ring, show -(-s - 1) = s + 1 by ring, h1.faceOf_rot]

/-- The faces used by the reversed map between two reversed windows. -/
theorem used_reverse {l u : ℤ} (hc : 0 < c) (hb : b ≤ c) (hd : Dev N c b Φ l u) :
    used N c (fun s y => Φ (-s) (-y)) (win c b (c - l - 1)) (win c b (c - u - 1)) = used N c Φ (win c b u) (win c b l) := by
  ext f
  rw [mem_used_win hc hb hd.reverse.per, mem_used_win hc hb hd.per]
  have e : ∀ s y, ht c b (-s) (-y - 1) = c - ht c b s y := fun s y => by rw [ht_pred, ht_neg]; ring
  constructor
  · rintro ⟨t, s, y, h1, h2, rfl⟩
    have e' := e s y
    have hr := hd.rung (-s) (-y - 1) (by omega) (by omega)
    refine ⟨!t, -s, -y - 1, by omega, by omega, ?_⟩
    rw [← rungFace_reverse hr, Bool.not_not, neg_neg, show -(-y - 1) - 1 = y by ring]
  · rintro ⟨t, s, y, h1, h2, rfl⟩
    have e' := e s y
    exact ⟨!t, -s, -y - 1, by omega, by omega, rungFace_reverse (hd.rung s y h1 h2) t⟩

theorem sum_win_succ (hc : 0 < c) (m : ℤ) : ∑ s ∈ Finset.Ico (0 : ℤ) c, (win c b m s - win c b (m + c) s) = c := by
  rw [Finset.sum_congr rfl fun s _ => show win c b m s - win c b (m + c) s = 1 by
    have := win_sub (b := b) hc (m + c) s; rw [add_sub_cancel_right] at this; omega]
  simp

/-- The core seen from the other side. -/
theorem Core.reverse (h : Core N c b Φ m A) (hc : 0 < c) (hb : b ≤ c) : Core N c b (fun s y => Φ (-s) (-y)) (-m - 1)
    (N.faces.toFinset \ (A \ used N c Φ (win c b (m + c)) (win c b m))) := by
  have hd : Dev N c b (fun s y => Φ (-s) (-y)) (-m - 1) (-m - 1 + c) := by
    have := h.dev.reverse
    rwa [show (c : ℤ) - (m + c) - 1 = -m - 1 by ring, show (c : ℤ) - m - 1 = -m - 1 + c by ring] at this
  have hu : used N c (fun s y => Φ (-s) (-y)) (win c b (-m - 1 + c)) (win c b (-m - 1)) =
      used N c Φ (win c b (m + c)) (win c b m) := by
    rw [← used_reverse hc hb h.dev]; congr 2 <;> ring
  refine ⟨hd, ?_, ?_, ?_⟩
  · rw [← Finset.card_image_iff]
    change (used N c _ _ _).card = _
    rw [hu]
    have e1 := card_used (win_mono (b := b) hc (by omega : m ≤ m + c)) h.inj
    have e2 := card_between (c := c) (win_mono (b := b) hc (by omega : -m - 1 ≤ -m - 1 + c))
    rw [sum_win_succ hc] at e1 e2
    omega
  · rw [hu]
    intro f hf
    exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (h.bounds.sub f (h.sub hf)), fun h' =>
      (Finset.mem_sdiff.mp h').2 hf⟩
  · have := (h.below hc hb).reverse
    have e : (fun t => path Φ (win c b m) (-t)) = path (fun s y => Φ (-s) (-y)) (win c b (-m - 1 + c)) :=
      funext fun t => by simp only [path, win_reverse hc, neg_neg]
    rwa [e] at this

/-- The vertices interior to the two sides of the core row are different, each side has deficit 6, and every vertex of
degree other than 6 is in one of them. -/
theorem Core.split (h : Core N c b Φ m A) (h6 : N.SixNet) (hc : 0 < c) (hb : b ≤ c) :
    Disjoint (side N c (path Φ (win c b (m + c))) A) (side N c (path (fun s y => Φ (-s) (-y)) (win c b (-m - 1 + c)))
        (N.faces.toFinset \ (A \ used N c Φ (win c b (m + c)) (win c b m)))) ∧
      ∑ v ∈ side N c (path Φ (win c b (m + c))) A, N.deficit v = 6 ∧
      ∀ v, N.deficit v ≠ 0 → v ∈ side N c (path Φ (win c b (m + c))) A ∨
        v ∈ side N c (path (fun s y => Φ (-s) (-y)) (win c b (-m - 1 + c)))
          (N.faces.toFinset \ (A \ used N c Φ (win c b (m + c)) (win c b m))) := by
  have hr := h.reverse hc hb
  set I := side N c (path Φ (win c b (m + c))) A with hI
  set J := side N c (path (fun s y => Φ (-s) (-y)) (win c b (-m - 1 + c)))
    (N.faces.toFinset \ (A \ used N c Φ (win c b (m + c)) (win c b m))) with hJ
  have hdis : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨p1, p2⟩ := (h.bounds.mem_side hc).mp h1
    obtain ⟨q1, q2⟩ := (hr.bounds.mem_side hc).mp h2
    obtain ⟨f, hf, hvf⟩ := N.exists_face_of_vertex v
    have hfu : f ∈ used N c Φ (win c b (m + c)) (win c b m) := by
      by_contra h'
      exact (Finset.mem_sdiff.mp (q1 f hf hvf)).2 (Finset.mem_sdiff.mpr ⟨p1 f hf hvf, h'⟩)
    obtain ⟨t, s, y, k1, k2, rfl⟩ := (mem_used_win hc hb h.dev.per).mp hfu
    obtain ⟨s', y', hv, r1, r2⟩ := exists_corner hb (h.dev.rung s y k1 k2) hvf
    by_cases k : m < ht c b s' y'
    · exact p2 s' (by rw [on_path hc (y := y') (by omega) (by omega)]; exact hv)
    · refine q2 (-s') ?_
      simp only [path, win_reverse hc, neg_neg]
      rw [win_eq hc (y := y') (by omega) (by omega)]; exact hv
  have e1 : 6 ≤ ∑ v ∈ I, N.deficit v := h.six_le hc hb
  have e2 : 6 ≤ ∑ v ∈ J, N.deficit v := hr.six_le hc hb
  have e3 : ∑ v ∈ I ∪ J, N.deficit v ≤ ∑ v, N.deficit v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => N.deficit_nonneg h6 v
  rw [Finset.sum_union hdis, N.sum_deficit] at e3
  refine ⟨hdis, by omega, fun v hv => ?_⟩
  by_contra h'
  rw [← Finset.mem_union] at h'
  have e4 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (insert v (I ∪ J)))
    fun v _ _ => N.deficit_nonneg h6 v
  rw [Finset.sum_insert h', Finset.sum_union hdis, N.sum_deficit] at e4
  have := N.deficit_nonneg h6 v
  omega

end Chambers.Grow
