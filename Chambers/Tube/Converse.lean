import Chambers.Tube.Rows

/-!
# The circumference of a phyllohedron (spec notes/g1-specs/2026-12-16-converse-r1.md, §1, §2, §6)

A phyllohedron of type `(a, b)`, `a + b ≤ 7`, with at least `(a + b − 1)² − 1` vertices has a shortest balanced closed
walk of length `a + b` (`phyllohedron_balLen`). If there were a shorter one, the net would have a strip of smaller
circumference. All its rows are on one side of the tube (`rows_one_side`), so the end piece of the tube on the other
side, of deficit 6, lies on one side of a row of the strip with a further cone of the strip, against the deficit 6 on
each side of that row (`no_strip`). -/

namespace Chambers

open Classical Tube Net Grow Chambers.Disc

variable {n : ℕ} {N : Net n} {T c b : ℕ} {Z : NetTube N (Strip.per c b) T 1} {K₀ K₁ : Finset (Fin n)} {g b' : ℕ}
  {ψ : ℤ → ℤ → Fin n} {l u : ℤ} {A B : Finset (Tri n)}

/-- A face that the tube covers, with a corner in the upper end piece, is a triangle of a rung that crosses the upper
end line. -/
theorem NetTube.top_face (hb : b < c) (hE : Z.Ends K₀ K₁) {f : Tri n} (hf : f ∈ N.faces) (hcv : Z.Covers f) {v : Fin n}
    (hv : v ∈ K₁) (hvf : v ∈ f.verts) : ∃ t s, rungFace N Z.col (t, s, win c b (T + c - 1) s) = f := by
  obtain ⟨Δ, hΔ, hm⟩ := hcv
  obtain ⟨d, hd, hΔd⟩ := exists_edge (Δ := Δ) (p := (corners Δ).1) (by simp)
  have hAct := hΔd.active.mp hΔ
  have hcc := Z.ccw hd hAct
  rw [hΔd.match_eq, hcc.indicator hf] at hm
  have e : f = N.faceOf (Z.φ (corners Δ).1) (Z.φ ((corners Δ).1 + d)) := by
    by_contra hne; rw [if_neg hne] at hm; exact hm rfl
  obtain ⟨t, s, y, e1, k1, k2, k3, k4, k5, -⟩ := Z.tri_rung hb hd hAct
  have hni : ¬ Z.Inner v := (hE.cover v).mp (.inr hv)
  have key : ∀ z ∈ [(corners Δ).1, (corners Δ).2.1, (corners Δ).2.2], Z.φ z = v → (T : ℤ) ≤ height (Strip.per c b) z := by
    rintro z hz rfl
    by_contra hlt
    rcases le_or_gt (height (Strip.per c b) z) 0 with k | k
    · exact Finset.disjoint_left.mp hE.disjoint (hE.near0 Δ hΔ z hz k hni) hv
    · exact hni ⟨z, k, not_le.mp hlt, rfl⟩
  have hT : (T : ℤ) ≤ ht c b s y := by
    rw [e, hcc.verts] at hvf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
    rcases hvf with h | h | h
    · exact (key _ (hΔd.mem.mpr (.inl rfl)) h.symm).trans k3
    · exact (key _ (hΔd.mem.mpr (.inr (.inl rfl))) h.symm).trans k4
    · exact (key _ (hΔd.mem.mpr (.inr (.inr rfl))) h.symm).trans k5
  have hy : win c b (T + c - 1) s = y := win_eq (by omega) (by omega) (by omega)
  exact ⟨t, s, by rw [hy, e1, e]⟩

/-- The faces on the left of a closed walk without high edges do not change across high edges. -/
theorem Bounds.high {m : ℕ} {ρ : ℤ → Fin n} (hA : Bounds N m ρ A) {H : Fin n → ℤ} {q : ℤ} (hlow : ∀ s, H (ρ s) + H (ρ (s + 1)) < q)
    {x y : Fin n} (hxy : (x, y) ∈ dirEdges N.faces) (hh : q ≤ H x + H y) : N.faceOf x y ∈ A ↔ N.faceOf y x ∈ A := by
  have k := hA.jump hxy
  rw [Finset.sum_eq_zero fun i _ => ?_] at k
  · by_cases h1 : N.faceOf x y ∈ A <;> by_cases h2 : N.faceOf y x ∈ A <;> simp [h1, h2] at k ⊢
  · have := hlow i
    rw [if_neg, if_neg, sub_zero]
    · rintro ⟨rfl, rfl⟩; linarith
    · rintro ⟨rfl, rfl⟩; linarith

section

variable (hb : b < c) (hc : 3 ≤ c) (hT : c < T) (hE : Z.Ends K₀ K₁)
include hb hc hT hE

/-- A set `P` of faces that does not change across high edges holds all or none of the faces that cross the upper end line. -/
theorem top_const_of {P : Tri n → Prop} (hP : ∀ {x y : Fin n}, (x, y) ∈ dirEdges N.faces →
    2 * (T : ℤ) - c ≤ Z.hgt K₁ x + Z.hgt K₁ y → (P (N.faceOf x y) ↔ P (N.faceOf y x))) (t : Bool) (s : ℤ) :
    P (rungFace N Z.col (t, s, win c b (T + c - 1) s)) ↔ P (rungFace N Z.col (true, 0, win c b (T + c - 1) 0)) := by
  have hc0 : 0 < c := by omega
  have hT' : (c : ℤ) < T := by exact_mod_cast hT
  have hb' : (b : ℤ) < c := by exact_mod_cast hb
  have hd : Dev N c b Z.col 0 (T + c - 1) := Z.dev hb.le
  have hWt := fun s => ht_win (b := b) hc0 ((T : ℤ) + c - 1) s
  set W := win c b ((T : ℤ) + c - 1) with hW
  have vert : ∀ s, P (rungFace N Z.col (false, s, W s)) ↔ P (rungFace N Z.col (true, s, W s)) := by
    intro s
    obtain ⟨a1, a2⟩ := hWt s
    obtain ⟨r1, r2⟩ := hd.rung s (W s) (by omega) (by omega)
    have e : ((s - (W s + 1), W s + 1) : ℤ × ℤ) + (1, -1) = (s - W s, W s) := by ext <;> simp <;> ring
    have hh := NetTube.hgt_high hb hc hT hE (z := (s - (W s + 1), W s + 1)) (d := (1, -1)) (by simp)
      (by rw [← NetTube.ht_eq, ht_succ]; omega) (by rw [← NetTube.ht_eq, ht_succ]; omega) (by rw [e, ← NetTube.ht_eq]; omega)
    rw [e] at hh
    simp only [rungFace]
    rw [← r2.faceOf_rot, ← r1.faceOf_rot, ← r1.rot.faceOf_rot]
    exact hP r2.rot.1 (by simp only [NetTube.col]; linarith)
  have next : ∀ s, P (rungFace N Z.col (true, s + 1, W (s + 1))) ↔ P (rungFace N Z.col (true, s, W s)) := by
    intro s
    rw [← vert (s + 1)]
    obtain ⟨a1, a2⟩ := hWt s
    obtain ⟨b1, b2⟩ := hWt (s + 1)
    obtain ⟨r1, -⟩ := hd.rung s (W s) (by omega) (by omega)
    obtain ⟨-, r2⟩ := hd.rung (s + 1) (W (s + 1)) (by omega) (by omega)
    rw [add_sub_cancel_right] at r2
    simp only [rungFace, add_sub_cancel_right]
    rcases (win_stair hc0 hb.le ((T : ℤ) + c - 1)).step s with h | h <;> rw [← hW] at h <;> rw [h] at b1 b2 r2 ⊢
    · rw [ht_right] at b1 b2
      have e : ((s + 1 - (W s + 1), W s + 1) : ℤ × ℤ) + (0, -1) = (s - W s, W s) := by ext <;> simp
      have hh := NetTube.hgt_high hb hc hT hE (z := (s + 1 - (W s + 1), W s + 1)) (d := (0, -1)) (by simp)
        (by rw [← NetTube.ht_eq, ht_succ, ht_right]; omega) (by rw [← NetTube.ht_eq, ht_succ, ht_right]; omega) (by rw [e, ← NetTube.ht_eq]; omega)
      rw [e] at hh
      rw [← r2.faceOf_rot, ← r2.rot.faceOf_rot]
      exact hP r2.rot.rot.1 (by simp only [NetTube.col]; linarith)
    · rw [ht_succ, ht_right] at b1 b2
      have e : ((s - (W s + 1), W s + 1) : ℤ × ℤ) + (1, 0) = (s + 1 - (W s + 1), W s + 1) := by ext <;> simp; ring
      have hh := NetTube.hgt_high hb hc hT hE (z := (s - (W s + 1), W s + 1)) (d := (1, 0)) (by simp)
        (by rw [← NetTube.ht_eq, ht_succ]; omega) (by rw [← NetTube.ht_eq, ht_succ]; omega) (by rw [e, ← NetTube.ht_eq, ht_succ, ht_right]; omega)
      rw [e] at hh
      rw [← r1.faceOf_rot]
      exact hP r2.1 (by simp only [NetTube.col]; linarith)
  have all : ∀ s, P (rungFace N Z.col (true, s, W s)) ↔ P (rungFace N Z.col (true, 0, W 0)) := by
    intro s
    induction s using Int.induction_on with
    | zero => rfl
    | succ s ih => rw [next, ih]
    | pred s ih => rw [← ih, ← next (-(s : ℤ) - 1), sub_add_cancel]
  cases t
  · rw [vert, all]
  · exact all s

/-- Such a set holds all or none of the faces at the vertices of the upper end piece. -/
theorem top_side_of {P : Tri n → Prop} (hP : ∀ {x y : Fin n}, (x, y) ∈ dirEdges N.faces →
    2 * (T : ℤ) - c ≤ Z.hgt K₁ x + Z.hgt K₁ y → (P (N.faceOf x y) ↔ P (N.faceOf y x))) {v : Fin n} (hv : v ∈ K₁)
    {f : Tri n} (hf : f ∈ N.faces) (hvf : v ∈ f.verts) : P f ↔ P (rungFace N Z.col (true, 0, win c b (T + c - 1) 0)) := by
  set α := P (rungFace N Z.col (true, 0, win c b (T + c - 1) 0)) with hα
  have const : ∀ {v}, v ∈ K₁ → ∀ {f g}, f ∈ N.faces → g ∈ N.faces → v ∈ f.verts → v ∈ g.verts → (P f ↔ P g) := by
    intro v hv f g hf hg h1 h2
    obtain ⟨x, hx, rfl⟩ := exists_dir hf h1
    obtain ⟨y, hy, rfl⟩ := exists_dir hg h2
    obtain ⟨j, -, rfl⟩ := exists_iterate hx hy
    clear hg h2 hy
    induction j with
    | zero => rfl
    | succ j ih =>
      have hd := iterate_dir hx j
      have hd' := iterate_dir hx (j + 1)
      have k1 := abs_le.mp (NetTube.hgt_step hb hc hT hE hd')
      have k2 := NetTube.hgt_top hE hv
      rw [ih, hP hd' (by omega), Function.iterate_succ_apply', faceOf_last hd]
  have cov : ∀ {v}, v ∈ K₁ → ∀ {f}, f ∈ N.faces → v ∈ f.verts → Z.Covers f → (P f ↔ α) := by
    intro v hv f hf hvf hcv
    obtain ⟨t, s, rfl⟩ := NetTube.top_face hb hE hf hcv hv hvf
    exact top_const_of hb hc hT hE hP t s
  -- along a path from a vertex of the open tube
  have all : ∀ v, v ∈ K₁ → ∀ f ∈ N.faces, v ∈ f.verts → (P f ↔ α) := by
    intro v
    have hstart : Z.ring 0 ∉ K₁ := fun h => (hE.cover _).mp (.inr h) (by
      obtain ⟨a1, a2⟩ := NetTube.ring_ht (b := b) hc 0
      rw [NetTube.ht_eq] at a1 a2
      exact ⟨_, a1, by omega, rfl⟩)
    obtain ⟨p⟩ := N.connected.preconnected (Z.ring 0) v
    have step : ∀ x y, N.graph.Adj x y → (x ∈ K₁ → ∀ f ∈ N.faces, x ∈ f.verts → (P f ↔ α)) →
        (y ∈ K₁ → ∀ f ∈ N.faces, y ∈ f.verts → (P f ↔ α)) := by
      intro x y hxy ih hy f hf hyf
      obtain ⟨e, he, hxe, hye⟩ := N.exists_face_of_adj hxy
      rw [const hy hf he hyf hye]
      by_cases hx : x ∈ K₁
      · exact ih hx e he hxe
      · refine cov hy he hye ?_
        by_contra hcv
        rcases hE.beyond e he hcv with k | k
        · exact Finset.disjoint_left.mp hE.disjoint (k hye) hy
        · exact hx (k hxe)
    have walk : ∀ {x y : Fin n}, N.graph.Walk x y → (x ∈ K₁ → ∀ f ∈ N.faces, x ∈ f.verts → (P f ↔ α)) →
        (y ∈ K₁ → ∀ f ∈ N.faces, y ∈ f.verts → (P f ↔ α)) := by
      intro x y q
      induction q with
      | nil => exact id
      | cons hxy _ ih => exact fun h => ih (step _ _ hxy h)
    exact walk p fun h => absurd h hstart
  exact all v hv f hf hvf

/-- The faces at the vertices of the upper end piece are on one side of a closed walk without high edges. -/
theorem top_side {m : ℕ} {ρ : ℤ → Fin n} (hA : Bounds N m ρ A)
    (hlow : ∀ s, Z.hgt K₁ (ρ s) + Z.hgt K₁ (ρ (s + 1)) < 2 * (T : ℤ) - c) {v : Fin n} (hv : v ∈ K₁)
    {f : Tri n} (hf : f ∈ N.faces) (hvf : v ∈ f.verts) :
    f ∈ A ↔ rungFace N Z.col (true, 0, win c b (T + c - 1) 0) ∈ A :=
  top_side_of (P := (· ∈ A)) hb hc hT hE (fun hxy hh => Bounds.high hA hlow hxy hh) hv hf hvf

/-- **No strip of another circumference has all its rows without high edges.** -/
theorem no_strip (h : Strip N g b' ψ l u A B) (hL : Strip.Long N g b')
    (hrow : ∀ m, l + g - 1 ≤ m → m ≤ u → ∀ s, Z.hgt K₁ (path ψ (win g b' m) s) + Z.hgt K₁ (path ψ (win g b' m) (s + 1)) <
      2 * (T : ℤ) - c) : False := by
  have hg := hL.le
  have hg0 : 0 < g := by omega
  have hu := h.long' hL
  have hlt := h.lt
  have off := fun m h1 h2 => row_off_top h.dev hL.lt hL.le hb hc hT hE (m := m) h1 h2 (hrow m h1 h2)
  -- the two cones
  obtain ⟨s₀, y₀, hy₀, cone₀⟩ := h.cone0
  obtain ⟨s₁, y₁, hy₁, cone₁⟩ := h.cone1
  have n₀ : ψ s₀ y₀ ∉ K₁ := by
    have := off (l + g - 1) le_rfl (by omega) s₀
    rwa [path, win_eq hg0 (s := s₀) (y := y₀) (by omega) (by omega)] at this
  have n₁ : ψ s₁ y₁ ∉ K₁ := by
    have := off u (by omega) le_rfl s₁
    rwa [path, win_eq hg0 (s := s₁) (y := y₁) (by omega) (by omega)] at this
  have strict : ∀ {v}, (linkOf N.faces v).length ≠ 6 → ¬ Strip.Inner g b' ψ l u v := by
    rintro _ hv ⟨s, y, k1, k2, rfl⟩; exact hv (h.flat s y k1 k2)
  have p₀ : ψ s₀ y₀ ∈ Strip.piece N g b' ψ l A := by
    have hz : (s₀, y₀) ∈ pts (true, s₀, y₀ - 1) := by simp [pts]
    exact h.near hL (by rw [ht_pred]; omega) (by rw [ht_pred]; omega) hz (by simp only; omega) (strict cone₀)
  have p₁ : ψ s₁ y₁ ∉ Strip.piece N g b' ψ l A := by
    have hz : (s₁, y₁) ∈ pts (true, s₁, y₁) := by simp [pts]
    exact fun k => Finset.disjoint_left.mp (h.disjoint hL) k
      (h.near' hL (by omega) (by omega) hz (by simp only; omega) (strict cone₁))
  set S := Strip.piece N g b' ψ l A with hS
  have hSdef : ∑ v ∈ S, N.deficit v = 6 := h.defA
  have hK : ∑ v ∈ K₁, N.deficit v = 6 := by
    obtain ⟨-, L₀, L₁, hL', -, -, -, -, k⟩ := Z.exists_ends hb hc hT
    obtain ⟨rfl, rfl⟩ := hE.unique hL'
    exact k
  have pos : ∀ v, 0 ≤ N.deficit v := fun v => by have := hL.six v; unfold Net.deficit; omega
  have pos' : ∀ {v}, (linkOf N.faces v).length ≠ 6 → 0 < N.deficit v := fun {v} hv => by
    have := hL.six v; unfold Net.deficit; omega
  have hrow' := hrow (l + g) (by omega) hu
  have hoff' := off (l + g) (by omega) hu
  have side : ∀ v ∈ K₁, ∀ f ∈ N.faces, v ∈ f.verts →
      (f ∈ A ↔ rungFace N Z.col (true, 0, win c b (T + c - 1) 0) ∈ A) := fun v hv f hf hvf =>
    top_side hb hc hT hE h.low hrow' hv hf hvf
  by_cases hα : rungFace N Z.col (true, 0, win c b (T + c - 1) 0) ∈ A
  · -- the upper end piece and the lower cone of the strip are in the lower piece of the strip
    have hsub : insert (ψ s₀ y₀) K₁ ⊆ S := by
      refine Finset.insert_subset p₀ fun v hv => ?_
      rw [hS, Strip.piece, h.low.mem_side hg0]
      exact ⟨fun f hf hvf => (side v hv f hf hvf).mpr hα, fun s e => hoff' s (e ▸ hv)⟩
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => pos v
    rw [Finset.sum_insert n₀, hK, hSdef] at this
    linarith [pos' cone₀]
  · -- the upper end piece and the upper cone of the strip are off the lower piece of the strip
    have hdis : Disjoint S (insert (ψ s₁ y₁) K₁) := by
      rw [Finset.disjoint_right]
      intro v hv hvS
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact p₁ hvS
      · rw [hS, Strip.piece, h.low.mem_side hg0] at hvS
        obtain ⟨f, hf, hvf⟩ := N.exists_face_of_vertex v
        exact hα ((side v hv f hf hvf).mp (hvS.1 f hf hvf))
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (S ∪ insert (ψ s₁ y₁) K₁)) fun v _ _ => pos v
    rw [Finset.sum_union hdis, Finset.sum_insert n₁, hK, hSdef, N.sum_deficit] at this
    linarith [pos' cone₁]

end

/-! ## The theorem -/

/-- **A long tube has the circumference of the net**: a tube of period `(c − b, b)`, `b < c`, `3 ≤ c`, of length more than
`c² / 2`. -/
theorem NetTube.balLen_eq (Z : NetTube N (Strip.per c b) T 1) (hb : b < c) (hc : 3 ≤ c) (hc7 : c ≤ 7) (hT2 : c ^ 2 < 2 * T)
    (h6 : N.SixNet) (hn : (c - 1) ^ 2 - 1 ≤ n) : N.balLen = c := by
  have hT : c < T := by nlinarith
  obtain ⟨A₀, K₀, K₁, hE, -, -, -, d₀, d₁⟩ := Z.exists_ends hb hc hT
  refine le_antisymm (NetTube.balLen_le Z hb hc hT) ?_
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨g, hg⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  rw [← hg] at hlt
  have hgc : g < c := by exact_mod_cast hlt
  -- the number of vertices
  have hcard := hE.card
  have k₀ : 0 < K₀.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun e => by rw [e] at d₀; simp at d₀)
  have k₁ : 0 < K₁.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun e => by rw [e] at d₁; simp at d₁)
  set d := Int.gcd (Strip.per c b).1 (Strip.per c b).2 with hd
  have hdT : d ∣ T := Z.gcd_dvd
  have hdc : d ∣ c := by
    have h1 : (d : ℤ) ∣ (Strip.per c b).1 + (Strip.per c b).2 := dvd_add (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)
    have h2 : (Strip.per c b).1 + (Strip.per c b).2 = c := by simp only [Strip.per]; ring
    rw [h2] at h1; exact_mod_cast h1
  have hdle := Nat.le_of_dvd (by omega) hdc
  have hsize : 5 ≤ n ∧ (4 ≤ c → 9 ≤ n) := by
    obtain ⟨k, rfl⟩ := hdT
    interval_cases c
    · interval_cases d <;> omega
    · interval_cases d <;> omega
    all_goals norm_num at hn; omega
  have h3 : 3 ≤ g := by have := N.three_le_balLen hsize.1; rw [← hg] at this; exact_mod_cast this
  have hgn : (if g = 3 then 9 else g ^ 2 - 1) ≤ n := by
    split_ifs with k
    · exact hsize.2 (by omega)
    · have : g ^ 2 ≤ (c - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
  obtain ⟨b', ψ, l, u, A, B, h, hL, -⟩ := exists_tube_strip N h6 hg.symm h3 (by omega) hgn
  rcases rows_one_side h hL hb hc hT hE hgc hT2 with k | k
  · exact no_strip hb hc hT hE h hL k
  · obtain ⟨w, hw⟩ := Z.exists_top
    refine no_strip (Z := Z.turn w hw) hb hc hT (hE.turn w hw) h hL fun m h1 h2 s => ?_
    rw [NetTube.hgt_turn hE, NetTube.hgt_turn hE]
    linarith [k m h1 h2 s]

/-- A tube of circumference 1 or 2 has length at most 2. -/
theorem NetTube.three_le (Z : NetTube N (Strip.per c b) T 1) (hb : b < c) (hT2 : c ^ 2 < 2 * T) : 3 ≤ c := by
  by_contra hlt
  have hT0 := Z.T_pos
  interval_cases c
  · omega
  · -- an edge along the period
    obtain rfl : b = 0 := by omega
    have k := (Z.ccw (p := (0, -1)) (v := (1, 0)) (by simp) (by simp [Act, rot, height, Strip.per, hT0])).ne
    exact k (by rw [← Z.periodic (0, -1)]; simp [Strip.per])
  · -- two neighbours of an inner point that differ by the period
    have hT3 : 2 < T := by omega
    interval_cases b
    · have := Z.star_inj (z := (0, -1)) (v := (1, 0)) (v' := (-1, 0)) (by simp) (by simp) (by simp [height, Strip.per])
        (by simp [height, Strip.per, hT3]) (by rw [← Z.periodic ((0, -1) + (-1, 0))]; simp [Strip.per])
      simp at this
    · have := Z.star_inj (z := (1, 0)) (v := (1, 0)) (v' := (0, -1)) (by simp) (by simp) (by simp [height, Strip.per])
        (by simp [height, Strip.per]; omega) (by rw [← Z.periodic ((1, 0) + (0, -1))]; simp [Strip.per])
      simp at this

/-- **The circumference of a phyllohedron.** A phyllohedron of type `(a, b)`, `a + b ≤ 7`, with at least
`(a + b − 1)² − 1` vertices: its shortest balanced closed walk has length `a + b`. -/
theorem phyllohedron_balLen {a b : ℕ} (h : N.Phyllohedron a b) (hc : a + b ≤ 7) (hn : (a + b - 1) ^ 2 - 1 ≤ n) :
    N.balLen = (a + b : ℕ) := by
  obtain ⟨h6, τ, T, ε, htype, ⟨Z⟩, hT⟩ := h
  obtain ⟨a', b', hab, -, ⟨Y⟩⟩ := Z.exists_normal htype
  rw [← hab] at hc hn hT ⊢
  obtain ⟨b₁, hb₁, ⟨X⟩⟩ : ∃ b₁ < a' + b', Nonempty (NetTube N (Strip.per (a' + b') b₁) T 1) := by
    rcases Nat.eq_zero_or_pos a' with rfl | ha
    · have hb' : 0 < b' := Nat.pos_of_ne_zero fun e => Y.tau_ne (by rw [e]; rfl)
      have e : (((0 : ℕ) : ℤ), (b' : ℤ)) = rot (Strip.per (0 + b') 0) := by simp [rot, Strip.per]
      rw [e] at Y
      exact ⟨0, by omega, ⟨Y.rotate⟩⟩
    · have e : ((a' : ℤ), (b' : ℤ)) = Strip.per (a' + b') b' := by simp [Strip.per]
      rw [e] at Y
      exact ⟨b', by omega, ⟨Y⟩⟩
  exact X.balLen_eq hb₁ (X.three_le hb₁ hT) hc hT h6 hn

/-- The same for the discrete circumference, the least length of a sweepout by edge loops. -/
theorem phyllohedron_cDisc {a b : ℕ} (h : N.Phyllohedron a b) (hc : a + b ≤ 7) (hn : (a + b - 1) ^ 2 - 1 ≤ n) :
    cDisc N = (a + b : ℕ) := by
  rw [(N.sixNet h.1).2]; exact phyllohedron_balLen h hc hn

end Chambers
