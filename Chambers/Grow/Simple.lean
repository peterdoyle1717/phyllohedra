import Chambers.Grow.Cone

/-!
# The walk along a window meets no vertex twice (spec notes/g1-specs/2026-12-16-strip-r0.md S4, S7, and -r1.md)

Let `c ≤ 6` be the length of a shortest balanced row and `A` the left side of a walk of `c` steps, of deficit 6. Then
every step has its left face in `A` (`Bounds.unblocked`). If moreover every slot is turned through 2, 3 or 4 faces on
the left, and all slots but at most one, with turn 2, have degree 6, the walk meets no vertex twice (`Walk.simple`), and
the faces it turns through are in `A` (`Walk.fan`). -/

namespace Chambers.Grow

open Classical PC Chambers.Disc

variable {n c b : ℕ} {N : Net n} {A : Finset (Tri n)} {ρ : ℤ → Fin n}

/-! ## Steps about a vertex -/

/-- The neighbours of `v`, counted from `x`. -/
theorem exists_iterate {v x y : Fin n} (hx : (v, x) ∈ dirEdges N.faces) (hy : (v, y) ∈ dirEdges N.faces) :
    ∃ j < (linkOf N.faces v).length, (N.succAt v)^[j] x = y := by
  obtain ⟨h1, -, h2⟩ := N.link_orbit v
  obtain ⟨i, hi, rfl⟩ := h2 x (N.mem_linkSupport_iff.mpr hx)
  obtain ⟨k, hk, rfl⟩ := h2 y (N.mem_linkSupport_iff.mpr hy)
  rcases le_or_gt i k with h | h
  · exact ⟨k - i, by omega, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]⟩
  · refine ⟨k + (linkOf N.faces v).length - i, by omega, ?_⟩
    rw [← Function.iterate_add_apply,
      show k + (linkOf N.faces v).length - i + i = k + (linkOf N.faces v).length by omega,
      Function.iterate_add_apply, h1]

theorem iterate_inj {v x : Fin n} (hx : (v, x) ∈ dirEdges N.faces) {i j : ℕ} (hi : i < (linkOf N.faces v).length)
    (hj : j < (linkOf N.faces v).length) (h : (N.succAt v)^[i] x = (N.succAt v)^[j] x) : i = j := by
  have hsurj : Set.SurjOn (fun i => (N.succAt v)^[i] x) (Finset.range (linkOf N.faces v).length)
      ((Finset.range (linkOf N.faces v).length).image fun i => (N.succAt v)^[i] x) := fun y hy => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨i, hi, rfl⟩
  have hcard : (linkOf N.faces v).length ≤
      ((Finset.range (linkOf N.faces v).length).image fun i => (N.succAt v)^[i] x).card := by
    obtain ⟨-, h2, h3⟩ := N.link_orbit v
    have h4 := Finset.card_image_of_injOn (s := Finset.range (linkOf N.faces v).length)
      (f := fun i => (N.succAt v)^[i] (((linkOf N.faces v).head?.map Prod.fst).getD v)) (fun a ha b hb h =>
        h2 (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h)
    rw [Finset.card_range] at h4
    refine h4.symm.le.trans (Finset.card_le_card fun y hy => ?_)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j, hj, h5⟩ := exists_iterate hx (N.mem_linkSupport_iff.mp (N.iterate_mem_linkSupport v i))
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, h5⟩
  have hinj := Finset.card_image_iff.mp (le_antisymm (Finset.card_image_le.trans (by rw [Finset.card_range])) hcard
    |>.trans (Finset.card_range _).symm)
  exact hinj (by simpa using hi) (by simpa using hj) h

theorem three_le_link (v : Fin n) : 3 ≤ (linkOf N.faces v).length := (N.link v).1

/-- Turning `i` and `j` steps from `x` gives the same neighbour exactly when `i ≡ j` modulo the degree. -/
theorem iterate_mod {v x : Fin n} (hx : (v, x) ∈ dirEdges N.faces) (i : ℕ) :
    (N.succAt v)^[i % (linkOf N.faces v).length] x = (N.succAt v)^[i] x := by
  conv_rhs => rw [← Nat.mod_add_div i (linkOf N.faces v).length]
  generalize i / (linkOf N.faces v).length = q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [ih, mul_add, mul_one, ← add_assoc, Function.iterate_add_apply _ (_ + _) _ x, iterate_length hx]

theorem iterate_eq_iff {v x : Fin n} (hx : (v, x) ∈ dirEdges N.faces) {i j : ℕ} :
    (N.succAt v)^[i] x = (N.succAt v)^[j] x ↔ i % (linkOf N.faces v).length = j % (linkOf N.faces v).length := by
  have h3 := three_le_link (N := N) v
  rw [← iterate_mod hx i, ← iterate_mod hx j]
  exact ⟨fun h => iterate_inj hx (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h, fun h => by rw [h]⟩

/-! ## No step is blocked -/

/-- A vertex interior to `A` is interior to the region of any of its faces. -/
theorem Bounds.interior_region (h : Bounds N c ρ A) (hc : 0 < c) {v : Fin n} (hv : v ∈ side N c ρ A) {f : Tri n}
    (hf : f ∈ N.faces) (hvf : v ∈ f.verts) :
    v ∈ interior N (R188.regionFaces N (row c ρ) f) (Net.SuppEdge (row c ρ)) := by
  obtain ⟨-, h2⟩ := (h.mem_side hc).mp hv
  have hno : ∀ y, ¬ Net.SuppEdge (row c ρ) v y := fun y hy => by
    obtain ⟨s, ⟨h3, -⟩ | ⟨-, h3⟩⟩ := (h.supp_iff hc).mp hy <;> exact h2 _ h3
  refine mem_interior.mpr ⟨fun g hg hvg => ?_, fun w _ => hno w⟩
  obtain ⟨x, hx, rfl⟩ : ∃ x, (v, x) ∈ dirEdges N.faces ∧ N.faceOf v x = f := by
    obtain ⟨x, hx⟩ := Tri.exists_mem_dirEdges_of_mem_verts hvf
    exact ⟨x, N.mem_dirEdges_of_mem_face hf hx, N.faceOf_eq_of_mem hf hx⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y, (v, y) ∈ dirEdges N.faces ∧ N.faceOf v y = g := by
    obtain ⟨x, hx⟩ := Tri.exists_mem_dirEdges_of_mem_verts hvg
    exact ⟨x, N.mem_dirEdges_of_mem_face hg hx, N.faceOf_eq_of_mem hg hx⟩
  obtain ⟨j, -, rfl⟩ := exists_iterate hx hy
  exact fan_mem hx (R188.mem_regionFaces_self N _ hf) (k := j + 1) (fun _ _ _ => hno _) j (by omega)

/-- **No step is blocked.** -/
theorem Bounds.unblocked (h : Bounds N c ρ A) (h6 : N.SixNet) (hc : 0 < c) (hc6 : c ≤ 6) (hl : N.balLen = c)
    (hδ : ∑ v ∈ side N c ρ A, N.deficit v = 6) (s : ℤ) : N.faceOf (ρ s) (ρ (s + 1)) ∈ A := by
  by_contra hs
  obtain ⟨i, hi⟩ := exists_slot_eq h.per hc s
  have h2 := frontier_add_two_le h.isRow h.moves h.wind ⟨i, by
    rw [row_next h.per, ← hi 1]
    have := hi 0
    simp only [add_zero] at this
    rw [show row c ρ i = ρ s from this.symm]; exact hs⟩
  have hlight := light_of_short h.isRow h.moves h.sub h.wind h6 hδ.le (by rw [hl]; exact_mod_cast (by omega)) hc
  set W := Net.SuppEdge (row c ρ) with hW
  have hpos : ∀ v, 0 ≤ N.deficit v := N.deficit_nonneg h6
  -- the region of a face at an interior vertex of positive deficit
  obtain ⟨v, hv, hvp⟩ : ∃ v ∈ side N c ρ A, 0 < N.deficit v := by
    by_contra hcon
    push Not at hcon
    have := Finset.sum_nonpos hcon
    omega
  obtain ⟨f, hf, hvf⟩ := N.exists_face_of_vertex v
  have hfA : f ∈ A := ((h.mem_side hc).mp hv).1 f hf hvf
  have hsub : interior N (R188.regionFaces N (row c ρ) f) W ⊆ side N c ρ A := fun u hu =>
    mem_interior.mpr ⟨fun g hg hug => region_subset h.wind f hfA ((mem_interior.mp hu).1 g hg hug),
      (mem_interior.mp hu).2⟩
  obtain ⟨w, hw, hwf, hwp⟩ : ∃ w ∈ side N c ρ A, w ∉ interior N (R188.regionFaces N (row c ρ) f) W ∧
      0 < N.deficit w := by
    by_contra hcon
    push Not at hcon
    have h3 := Finset.sum_subset (f := N.deficit) hsub fun u hu hu' => le_antisymm (hcon u hu hu') (hpos u)
    have := hlight f hfA
    omega
  obtain ⟨g, hg, hwg⟩ := N.exists_face_of_vertex w
  have hgA : g ∈ A := ((h.mem_side hc).mp hw).1 g hg hwg
  have hgi := h.interior_region hc hw hg hwg
  have hne : ∃ i, row c ρ i ≠ row c ρ (next i) := ⟨i, h.moves i⟩
  have a1 : 3 ≤ (frontier N (R188.regionFaces N (row c ρ) f) W).card := three_le_region h6 h.isRow hne hf (hlight f hfA)
  have a2 : 3 ≤ (frontier N (R188.regionFaces N (row c ρ) g) W).card := three_le_region h6 h.isRow hne hg (hlight g hgA)
  have hdis : Disjoint (frontier N (R188.regionFaces N (row c ρ) f) W)
      (frontier N (R188.regionFaces N (row c ρ) g) W) := by
    rw [Finset.disjoint_left]
    intro e h3 h4
    have k3 := ((mem_frontier_union h.isRow fun x hx => (region_eq hx).subset).mp h3).2
    have k4 := ((mem_frontier_union h.isRow fun x hx => (region_eq hx).subset).mp h4).2
    rw [← region_eq k4, region_eq k3] at hgi
    exact hwf hgi
  have hfr : ∀ g ∈ A, frontier N (R188.regionFaces N (row c ρ) g) W ⊆ frontier N A W := fun g hg e he => by
    obtain ⟨h5, h6⟩ := (mem_frontier_union h.isRow fun x hx => (region_eq hx).subset).mp he
    exact (mem_frontier_union h.isRow (region_subset h.wind)).mpr ⟨h5, region_subset h.wind g hg h6⟩
  have a3 := Finset.card_le_card (Finset.union_subset (hfr f hfA) (hfr g hgA))
  rw [Finset.card_union_of_disjoint hdis] at a3
  omega

/-! ## Simplicity -/

/-- A walk with `A` on its left, every left face in `A`, turned at every slot through 2, 3 or 4 faces on the left; all
slots have degree 6 but at most one, which has turn 2. -/
structure Walk (N : Net n) (c : ℕ) (ρ : ℤ → Fin n) (A : Finset (Tri n)) (k : ℤ → ℕ) : Prop where
  bounds : Bounds N c ρ A
  left : ∀ s, N.faceOf (ρ s) (ρ (s + 1)) ∈ A
  turn : ∀ s, LeftTurn N ρ (k s) s
  two_le : ∀ s, 2 ≤ k s
  le_four : ∀ s, k s ≤ 4
  flat : ∀ s, (linkOf N.faces (ρ s)).length = 6 ∨ k s = 2
  one : ∀ s t, (linkOf N.faces (ρ s)).length ≠ 6 → (linkOf N.faces (ρ t)).length ≠ 6 → (c : ℤ) ∣ t - s

/-- The jump of `A` across an edge counts the slots along it. -/
theorem Bounds.jump (h : Bounds N c ρ A) {x y : Fin n} (he : (x, y) ∈ dirEdges N.faces) :
    (if N.faceOf x y ∈ A then (1 : ℤ) else 0) - (if N.faceOf y x ∈ A then 1 else 0) =
      ∑ i ∈ Finset.range c, ((if ρ i = x ∧ ρ (i + 1) = y then (1 : ℤ) else 0) -
        if ρ i = y ∧ ρ (i + 1) = x then 1 else 0) := by
  rw [R180.winding_differences h.wind he, walkChain_row h.per]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [edgeVec, Prod.mk.injEq]
  congr 1 <;> refine if_congr ?_ rfl rfl <;> tauto

/-- The positions of the four neighbours of a vertex met at two slots at distance 3 in a walk of 6 steps. -/
theorem four_spokes {α : ℕ → ℤ} {i k l : ℕ} (hi : i < 6) (hk : 2 ≤ k ∧ k ≤ 4) (hl : 2 ≤ l ∧ l ≤ 4)
    (hik : i ≠ k) (hil : (i + l) % 6 ≠ 0)
    (h01 : ∀ j, α j = 0 ∨ α j = 1)
    (h : ∀ j < 6, α (j + 1) - α j = (if (j + 1) % 6 = 0 then 1 else 0) + (if (j + 1) % 6 = i then 1 else 0) -
      (if (j + 1) % 6 = (i + l) % 6 then 1 else 0) - if (j + 1) % 6 = k then 1 else 0) :
    (i + l) % 6 = 1 ∨ (k = 2 ∧ i = 3 ∧ l = 2) := by
  have a := h 0 (by norm_num)
  have b := h 1 (by norm_num)
  have c := h 2 (by norm_num)
  have d := h 3 (by norm_num)
  have e := h 4 (by norm_num)
  have f := h 5 (by norm_num)
  have a0 := h01 0
  have a1 := h01 1
  have a2 := h01 2
  have a3 := h01 3
  have a4 := h01 4
  have a5 := h01 5
  obtain ⟨hk1, hk2⟩ := hk
  obtain ⟨hl1, hl2⟩ := hl
  clear h h01
  generalize α 0 = x0 at *
  generalize α 1 = x1 at *
  generalize α 2 = x2 at *
  generalize α 3 = x3 at *
  generalize α 4 = x4 at *
  generalize α 5 = x5 at *
  generalize α 6 = x6 at *
  interval_cases i <;> interval_cases k <;> interval_cases l <;>
    first | exact absurd rfl hik | exact absurd rfl hil | (norm_num at a b c d e f ⊢ <;> omega)

namespace Walk

variable {k : ℤ → ℕ} (h : Walk N c ρ A k)
include h

theorem shift (t : ℤ) : Walk N c (fun s => ρ (s + t)) A (fun s => k (s + t)) where
  bounds := by
    refine ⟨fun s => by rw [show s + (c : ℤ) + t = s + t + c by ring, h.bounds.per], fun s => ?_, h.bounds.sub,
      fun e => ?_⟩
    · rw [show s + 1 + t = s + t + 1 by ring]; exact h.bounds.edge _
    · rw [h.bounds.wind e, walkChain_row h.bounds.per, walkChain_row fun s => by
        rw [show s + (c : ℤ) + t = s + t + c by ring, h.bounds.per]]
      have := sum_period (c := c) (g := fun s : ℤ => edgeVec (ρ s) (ρ (s + 1)) e) (fun s => by
        simp only; rw [h.bounds.per, show s + (c : ℤ) + 1 = s + 1 + c by ring, h.bounds.per]) t
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (i : ℤ) + t = t + i by ring, show (i : ℤ) + 1 + t = t + i + 1 by ring]
  left s := by rw [show s + 1 + t = s + t + 1 by ring]; exact h.left _
  turn s := by
    have := h.turn (s + t)
    unfold LeftTurn at this ⊢
    simp only
    rw [show s + 1 + t = s + t + 1 by ring, show s - 1 + t = s + t - 1 by ring]; exact this
  two_le s := h.two_le _
  le_four s := h.le_four _
  flat s := h.flat _
  one s u h1 h2 := by have := h.one _ _ h1 h2; rwa [show u + t - (s + t) = u - s by ring] at this

theorem not_dvd (s : ℤ) : ¬ (linkOf N.faces (ρ s)).length ∣ k s := by
  intro hd
  have h3 := three_le_link (N := N) (ρ s)
  have h4 := Nat.le_of_dvd (by have := h.two_le s; omega) hd
  have := h.le_four s
  rcases h.flat s with h5 | h5 <;> omega

theorem ne_two (s : ℤ) : ρ s ≠ ρ (s + 2) := by
  intro he
  have h1 := h.turn (s + 1)
  unfold LeftTurn at h1
  rw [add_sub_cancel_right, show s + 1 + 1 = s + 2 by ring, he] at h1
  have hd := h.bounds.edge (s + 1)
  rw [show s + 1 + 1 = s + 2 by ring] at hd
  have h2 := (iterate_eq_iff hd (j := 0)).mp h1
  rw [Nat.zero_mod] at h2
  exact h.not_dvd _ (Nat.dvd_of_mod_eq_zero h2)

theorem ne_three (hc : c = 6) : ρ 0 ≠ ρ 3 := by
  intro he
  subst hc
  have hper := h.bounds.per
  have hed := h.bounds.edge
  have e01 := hed 0
  have e12 := hed 1
  have e23 := hed 2
  have e34 := hed 3
  have e45 := hed 4
  have e50 := hed 5
  have p5 : ρ (-1) = ρ 5 := by rw [← hper (-1)]; norm_num
  have p6 : ρ 6 = ρ 0 := by rw [← hper 0]; norm_num
  norm_num at e01 e12 e23 e34 e45 e50
  rw [p6] at e50
  rw [← he] at e23 e34
  set v := ρ 0 with hv
  have hflat : (linkOf N.faces v).length = 6 := by
    by_contra hne
    have := h.one 0 3 hne (by rw [← he]; exact hne)
    norm_num at this
  have t0 := h.turn 0
  have t1 := h.turn 1
  have t3 := h.turn 3
  have t4 := h.turn 4
  unfold LeftTurn at t0 t1 t3 t4
  norm_num at t0 t1 t3 t4
  rw [p5, ← hv] at t0
  rw [← he] at t3 t4
  rw [← hv] at t1
  obtain ⟨i, hi, hr⟩ := exists_iterate e01 e34
  rw [hflat] at hi
  have hq : (N.succAt v)^[i + k 3] (ρ 1) = ρ 2 := by rw [add_comm, Function.iterate_add_apply, hr, t3]
  have hik : i ≠ k 0 := fun h' => ne_of_dir e45 (by rw [← hr, h', t0])
  have hil : (i + k 3) % 6 ≠ 0 := fun h' => ne_of_dir e12 (by
    rw [← hq, ← iterate_mod e01 (i + k 3), hflat, h']; rfl)
  -- the jumps about `v`
  have hjump := four_spokes (α := fun j => if N.faceOf v ((N.succAt v)^[j] (ρ 1)) ∈ A then 1 else 0) hi
    ⟨h.two_le 0, h.le_four 0⟩ ⟨h.two_le 3, h.le_four 3⟩ hik hil (fun j => by simp only; split_ifs <;> simp)
    (fun j hj => by
      have hd := iterate_dir e01 j
      have hd' := iterate_dir e01 (j + 1)
      have hy := h.bounds.jump hd'
      have hl : N.faceOf ((N.succAt v)^[j + 1] (ρ 1)) v = N.faceOf v ((N.succAt v)^[j] (ρ 1)) := by
        rw [Function.iterate_succ_apply']; exact faceOf_last hd
      rw [hl] at hy
      simp only
      rw [hy]
      set y := (N.succAt v)^[j + 1] (ρ 1) with hyd
      have n1 : ρ 1 ≠ v := (ne_of_dir e01).symm
      have n2 : ρ 2 ≠ v := ne_of_dir e23
      have n4 : ρ 4 ≠ v := (ne_of_dir e34).symm
      have n5 : ρ 5 ≠ v := ne_of_dir e50
      have q0 : (ρ 1 = y) ↔ (j + 1) % 6 = 0 := by
        rw [hyd, eq_comm]; have := iterate_eq_iff e01 (i := j + 1) (j := 0); rw [hflat] at this; exact this
      have q1 : (ρ 4 = y) ↔ (j + 1) % 6 = i := by
        rw [hyd, eq_comm, ← hr, iterate_eq_iff e01, hflat, Nat.mod_eq_of_lt hi]
      have q2 : (ρ 2 = y) ↔ (j + 1) % 6 = (i + k 3) % 6 := by
        rw [hyd, eq_comm, ← hq, iterate_eq_iff e01, hflat]
      have q3 : (ρ 5 = y) ↔ (j + 1) % 6 = k 0 := by
        rw [hyd, eq_comm, ← t0, iterate_eq_iff e01, hflat,
          Nat.mod_eq_of_lt (show k 0 < 6 by have := h.le_four 0; omega)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add]
      norm_num
      rw [p6, ← he, ← hv]
      simp only [n1, n2, n4, n5, false_and, and_false, if_false, true_and, and_true, q0, q1, q2, q3]
      ring)
  rcases hjump with hj | ⟨hk, rfl, hk3⟩
  · -- the face `(v, p, q)` is on the left of the step from `p`
    have hs : N.succAt v (ρ 1) = ρ 2 := by
      rw [← hq, ← iterate_mod e01, hflat, hj]; rfl
    have h1 : N.succAt (ρ 1) (ρ 2) = v := by rw [← hs]; exact succAt_next e01
    have h2 := (iterate_eq_iff e12 (i := k 1) (j := 1)).mp (t1.trans h1.symm)
    have h3 := three_le_link (N := N) (ρ 1)
    have h4 := h.two_le 1
    have h5 := h.le_four 1
    rw [Nat.mod_eq_of_lt (by omega : 1 < (linkOf N.faces (ρ 1)).length)] at h2
    rcases h.flat 1 with h6 | h6
    · rw [h6] at h2; omega
    · rw [h6, Nat.mod_eq_of_lt (by omega)] at h2; omega
  · -- the faces `(v, x, r)` and `(v, q, p)`
    have key : ∀ {w x : Fin n} {m : ℕ}, (v, x) ∈ dirEdges N.faces → N.succAt v x = w → (w, x) ∈ dirEdges N.faces →
        (N.succAt w)^[m] x = v → (linkOf N.faces w).length ∣ m + 1 := by
      intro w x m h1 h2 h3 h4
      have h5 : N.succAt w v = x := by rw [← h2]; exact succAt_last h1
      have h6 : (N.succAt w)^[m + 1] x = (N.succAt w)^[0] x := by rw [Function.iterate_succ_apply', h4, h5]; rfl
      have := (iterate_eq_iff h3).mp h6
      rw [Nat.zero_mod] at this
      exact Nat.dvd_of_mod_eq_zero this
    have a1 : (linkOf N.faces (ρ 4)).length ∣ k 4 + 1 := by
      refine key (N.dirEdges_symm _ e50) ?_ e45 t4
      rw [← hr, ← t0, hk]; rfl
    have a2 : (linkOf N.faces (ρ 1)).length ∣ k 1 + 1 := by
      refine key (N.dirEdges_symm _ e23) ?_ e12 t1
      have := iterate_length e01
      rw [hflat, Function.iterate_succ_apply'] at this
      rw [← hq, hk3]; exact this
    have b1 : (linkOf N.faces (ρ 4)).length ≠ 6 := fun h6 => by
      rw [h6] at a1; have := h.le_four 4; have := h.two_le 4; omega
    have b2 : (linkOf N.faces (ρ 1)).length ≠ 6 := fun h6 => by
      rw [h6] at a2; have := h.le_four 1; have := h.two_le 1; omega
    have := h.one 1 4 b2 b1
    norm_num at this

/-- **The walk meets no vertex twice** in a period. -/
theorem simple (hc6 : c ≤ 6) (hc : 0 < c) {s t : ℤ} (he : ρ s = ρ t) : (c : ℤ) ∣ t - s := by
  have hc0 : (c : ℤ) ≠ 0 := by omega
  set d := (t - s) % c with hd
  have d0 := Int.emod_nonneg (t - s) hc0
  have d1 := Int.emod_lt_of_pos (t - s) (by omega : (0 : ℤ) < c)
  have hsd : ρ (s + d) = ρ s := by
    rw [he, ← per_mul h.bounds.per (s + d) ((t - s) / c)]
    congr 1
    have := Int.emod_add_mul_ediv (t - s) c
    linarith
  have hback : ∀ u, ρ (s + d + u) = ρ (s + c) → ρ (s + d + u) = ρ (s + d) := fun u hu => by
    rw [hu, h.bounds.per, hsd]
  by_contra hnd
  have hd0 : d ≠ 0 := fun h0 => hnd (Int.dvd_of_emod_eq_zero h0)
  rcases (show d = 1 ∨ d = 2 ∨ d = c - 1 ∨ d = c - 2 ∨ (d = 3 ∧ c = 6) by omega) with h1 | h1 | h1 | h1 | ⟨h1, h2⟩
  · rw [h1] at hsd; exact h.bounds.ne s hsd.symm
  · rw [h1] at hsd; exact h.ne_two s hsd.symm
  · have := h.bounds.ne (s + d)
    rw [show s + d + 1 = s + c by omega, h.bounds.per] at this; exact this hsd
  · have := h.ne_two (s + d)
    rw [show s + d + 2 = s + c by omega, h.bounds.per] at this; exact this hsd
  · have := (h.shift s).ne_three h2
    simp only [zero_add] at this
    rw [h1, add_comm] at hsd
    exact this hsd.symm

/-- The faces turned through on the left are in `A`. -/
theorem fan (hc6 : c ≤ 6) (hc : 0 < c) (s : ℤ) : ∀ j < k s, N.faceOf (ρ s) ((N.succAt (ρ s))^[j] (ρ (s + 1))) ∈ A := by
  intro j
  induction j with
  | zero => exact fun _ => h.left s
  | succ j ih =>
    intro hj
    have h0 := ih (by omega)
    have hd := iterate_dir (h.bounds.edge s) j
    have hd' := iterate_dir (h.bounds.edge s) (j + 1)
    have hl : N.faceOf ((N.succAt (ρ s))^[j + 1] (ρ (s + 1))) (ρ s) =
        N.faceOf (ρ s) ((N.succAt (ρ s))^[j] (ρ (s + 1))) := by
      rw [Function.iterate_succ_apply']; exact faceOf_last hd
    have hy := h.bounds.jump hd'
    have hlt : k s < (linkOf N.faces (ρ s)).length := by
      have := three_le_link (N := N) (ρ s)
      have := h.le_four s
      rcases h.flat s with h5 | h5 <;> omega
    have n1 : (N.succAt (ρ s))^[j + 1] (ρ (s + 1)) ≠ ρ (s + 1) := fun h' => by
      have := iterate_inj (h.bounds.edge s) (i := j + 1) (j := 0) (by omega) (by omega) h'
      omega
    have n2 : (N.succAt (ρ s))^[j + 1] (ρ (s + 1)) ≠ ρ (s - 1) := fun h' => by
      have := iterate_inj (h.bounds.edge s) (i := j + 1) (j := k s) (by omega) hlt (h'.trans (h.turn s).symm)
      omega
    rw [Finset.sum_eq_zero fun i _ => ?_, hl, if_pos h0] at hy
    · by_contra hcon
      rw [if_neg hcon] at hy; norm_num at hy
    · rw [if_neg, if_neg, sub_zero]
      · rintro ⟨h1, h2⟩
        obtain ⟨m, hm⟩ := h.simple hc6 hc h2
        refine n2 ?_
        rw [← h1, ← per_mul h.bounds.per (i : ℤ) m]; congr 1; linarith
      · rintro ⟨h1, h2⟩
        obtain ⟨m, hm⟩ := h.simple hc6 hc h1
        refine n1 ?_
        rw [← h2, ← per_mul h.bounds.per ((i : ℤ) + 1) m]; congr 1; linarith

end Walk

end Chambers.Grow
