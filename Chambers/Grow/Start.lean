import Chambers.Grow.Walk
import Chambers.SixNet.Upper.Compose233c

/-!
# The starting region (spec notes/g1-specs/2026-12-16-growth-r1.md, L4)

Let `c` be the length of a shortest balanced row of a 6-net with at least `c² − 1` vertices. Some region cut out by a
row has interior deficit 6 and boundary length at most `c`; take one, `A`, with the fewest faces. Its boundary is a
walk `ρ` of length `c` with `A` on the left, which turns at each visit through a sector of `A` (`Sectors`). -/

namespace Chambers.Grow

open Classical PC Chambers.Disc

variable {n c : ℕ} {N : Net n} {ρ : ℤ → Fin n} {A : Finset (Tri n)}

/-- At the slot `s` the `k s` faces on the left of the walk `ρ`, counted counterclockwise from the edge to `ρ (s +
1)`, lead to the edge to `ρ (s − 1)`; they are in `A`, and no support edge lies strictly between. Each directed edge
is run at most once in a period. -/
structure Sectors (N : Net n) (c : ℕ) (ρ : ℤ → Fin n) (A : Finset (Tri n)) (k : ℤ → ℕ) : Prop where
  pos : ∀ s, 0 < k s
  le : ∀ s, k s ≤ (linkOf N.faces (ρ s)).length
  turn : ∀ s, (N.succAt (ρ s))^[k s] (ρ (s + 1)) = ρ (s - 1)
  mem : ∀ s j, j < k s → N.faceOf (ρ s) ((N.succAt (ρ s))^[j] (ρ (s + 1))) ∈ A
  free : ∀ s j, 0 < j → j < k s → ¬ Net.SuppEdge (row c ρ) (ρ s) ((N.succAt (ρ s))^[j] (ρ (s + 1)))
  once : ∀ s t, ρ s = ρ t → ρ (s + 1) = ρ (t + 1) → ∃ m : ℤ, t = s + m * c

/-- `N` has a region of interior deficit 6, boundary length at most `c` and `m` faces, cut out by some row. -/
def HeavyRegion (N : Net n) (c m : ℕ) : Prop :=
  ∃ (d : ℕ) (r : Fin d → Fin n) (f : Tri n), N.IsRow r ∧ (∃ i, r i ≠ r (next i)) ∧ f ∈ N.faces ∧
    ∑ v ∈ interior N (R188.regionFaces N r f) (Net.SuppEdge r), N.deficit v = 6 ∧
    (frontier N (R188.regionFaces N r f) (Net.SuppEdge r)).card ≤ c ∧ (R188.regionFaces N r f).card = m

/-- On every net the contour statement `R203.RouteContour` holds: on a 6-net some shortest balanced row, with no
pause, is the contour of a set of faces. The composition is the one of `R233c.sixNetUpper`. -/
theorem routeContour (N : Net n) : R203.RouteContour N := by
  have hB := R232s.bridgeDescent_of_site (R233o.bridgePushSite N)
  have hL := R231s.lowF_of_noShortestPairRow (R232s.noShortestPairRow_of_bridge_and_ring hB (R233s.ringPushSite N))
  exact R229o.routeContour_of_noCone (R229o.noCone_of
    (R230s.goodPairOfShortest_of_connected_and_realization (R231s.regionDartsConnected N) (R231s.pairRealization N))
    (R230o.noConeOnPair_of (R231s.bridgeNormal_of_descent hB)
      (R230o.removablePieces_of (R231o.twoNonCut n) R231o.itemsConnected R232o.goodPairCostItems hL)
      (R231o.signedRowItems_ofG R232o.signedTourG (R231o.restNoFF_of (R232s.edgeDrop N) R232o.goodPairCostItems)
        R232o.signedStrip R232o.goodPairCostItems hL)))

theorem iterate_dir {v x : Fin n} (h : (v, x) ∈ dirEdges N.faces) (j : ℕ) :
    (v, (N.succAt v)^[j] x) ∈ dirEdges N.faces := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply']; exact N.succAt_mem ih

/-- Turning about a vertex without crossing a support edge stays in a region. -/
theorem fan_mem {d : ℕ} {r : Fin d → Fin n} {f : Tri n} {v x : Fin n} (h : (v, x) ∈ dirEdges N.faces) {k : ℕ}
    (h0 : N.faceOf v x ∈ R188.regionFaces N r f)
    (hk : ∀ j, 0 < j → j < k → ¬ Net.SuppEdge r v ((N.succAt v)^[j] x)) :
    ∀ j, j < k → N.faceOf v ((N.succAt v)^[j] x) ∈ R188.regionFaces N r f := by
  intro j
  induction j with
  | zero => exact fun _ => h0
  | succ j ih =>
    intro hj
    have h1 := Finset.mem_filter.mp (ih (by omega))
    have hd := iterate_dir h j
    have hd' := iterate_dir h (j + 1)
    have hs := hk (j + 1) (by omega) hj
    rw [Function.iterate_succ_apply'] at hd' hs ⊢
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (N.faceOf_spec hd').1, h1.2.tail ?_⟩
    refine ⟨(N.faceOf_spec hd).1, (N.faceOf_spec hd').1, (N.succAt v ((N.succAt v)^[j] x), v), ?_,
      (N.faceOf_spec hd').2, fun h => hs (suppEdge_symm _ _ h)⟩
    rw [← N.faceOf_succAt hd]
    exact (N.faceOf_spec (N.dirEdges_symm _ hd')).2

/-- The boundary of a region, walked in order. -/
theorem region_tour {d : ℕ} {r : Fin d → Fin n} {f : Tri n} (hr : N.IsRow r) (hm : ∃ i, r i ≠ r (next i))
    (hf : f ∈ N.faces) : ∃ s : Fin (frontier N (R188.regionFaces N r f) (Net.SuppEdge r)).card → Fin n,
      R205.ActualContour N r (N.faces.toFinset \ R188.regionFaces N r f) s ∧
      (frontier N (R188.regionFaces N r f) (Net.SuppEdge r)).card ≤ Net.rowLen r := by
  obtain ⟨m, s, -, -, hs⟩ := R230s.actual_region_of_orbit (R231s.regionSuccessorOrbit N) r hr hm f hf
  have hD := hs.1
  have hmem : ∀ e, e ∈ frontier N (R188.regionFaces N r f) (Net.SuppEdge r) ↔
      R205.ContourDart N r (N.faces.toFinset \ R188.regionFaces N r f) e.2 e.1 := by
    intro e
    rw [mem_frontier_union hr fun x hx => (region_eq hx).subset, R205.ContourDart, R185.supp_symm r e.2 e.1]
    exact and_congr_right fun h => (notMem_compl_region (R205.suppEdge_dir hr h)).symm
  have hcard : m = (frontier N (R188.regionFaces N r f) (Net.SuppEdge r)).card := by
    rw [← Fintype.card_fin m, ← Finset.card_univ]
    refine Finset.card_bij (fun i _ => (s (next i), s i)) ?_ ?_ ?_
    · exact fun i _ => (hmem _).mpr (R205.dart_of_count hD i)
    · intro i _ j _ hij
      simp only [Prod.mk.injEq] at hij
      have h1 := hD.2 (s i) (s (next i))
      rw [if_pos (R205.dart_of_count hD i)] at h1
      exact Finset.card_le_one.mp h1.le i (by simp) j (by simp [hij.1, hij.2])
    · intro e he
      obtain ⟨i, h1, h2⟩ := R205.exists_of_dart hD ((hmem e).mp he)
      exact ⟨i, Finset.mem_univ _, Prod.ext h2 h1⟩
  have hlen := R229s.region_dart_length r hr f s hD
  rw [Net.rowLen, Finset.filter_true_of_mem fun i _ => hD.1 i, Finset.card_univ, Fintype.card_fin] at hlen
  subst hcard
  exact ⟨s, hs, hlen⟩

/-- A large net has a region of deficit 6 with a short boundary. -/
theorem exists_heavyRegion (h6 : N.SixNet) (hc : N.balLen = c) (hn : c ^ 2 ≤ n + 1) (h5 : 5 ≤ n) :
    ∃ m, HeavyRegion N c m := by
  obtain ⟨d, r, F, hb, hl, hm, hC⟩ := routeContour N h6
  have hd : Net.rowLen r = d := by
    rw [Net.rowLen, Finset.filter_true_of_mem fun i _ => hm i, Finset.card_univ, Fintype.card_fin]
  obtain rfl : d = c := by rw [hc, hd] at hl; exact_mod_cast hl
  have hmv := R205.exists_move_of_balanced hb
  have hd0 : 0 < d := by obtain ⟨i, -⟩ := hmv; exact i.pos
  by_contra hno
  push Not at hno
  have hlev := ((R180.balanced_iff_given_winding hC.2.2.1).mp hb).2
  have hFsub := region_subset (N := N) hC.2.2.1
  have hOsub : ∀ g ∈ N.faces.toFinset \ F, R188.regionFaces N r g ⊆ N.faces.toFinset \ F := by
    intro g hg x hx
    obtain ⟨hg1, hg2⟩ := mem_off.mp hg
    refine mem_off.mpr ⟨region_sub hx, fun hxF => hg2 (hFsub x hxF ?_)⟩
    rw [region_eq hx]
    exact R188.mem_regionFaces_self N r hg1
  have hlight : ∀ g ∈ N.faces, ∑ v ∈ interior N (R188.regionFaces N r g) (Net.SuppEdge r), N.deficit v ≤ 5 := by
    intro g hg
    have hsub : interior N (R188.regionFaces N r g) (Net.SuppEdge r) ⊆
        N.levelSet r (fun f => if f ∈ F then 1 else 0) (if g ∈ F then 1 else 0) := by
      intro v hv
      obtain ⟨h1, h2⟩ := mem_interior.mp hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_, fun f hf hvf => ?_⟩
      · have hs := suppEdge_slot hm i
        rw [hi] at hs
        exact h2 _ (R205.suppEdge_dir hb.1 hs) hs
      · have h3 := h1 f hf hvf
        by_cases hgF : g ∈ F
        · rw [if_pos hgF]
          exact if_pos (hFsub g hgF h3)
        · rw [if_neg hgF]
          exact if_neg (mem_off.mp (hOsub g (mem_off.mpr ⟨hg, hgF⟩) h3)).2
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => N.deficit_nonneg h6 v).trans (hlev _)
    by_contra hlt
    obtain ⟨s, -, hs⟩ := region_tour (f := g) hb.1 hmv hg
    exact hno _ ⟨d, r, g, hb.1, hmv, hg, by omega, hs.trans hd.le, rfl⟩
  have h1 : F.card + 4 ≤ d ^ 2 := by
    rcases F.eq_empty_or_nonempty with h | h
    · have := Net.three_le_rowLen_of_balanced h5 hb
      rw [hd] at this
      rw [h, Finset.card_empty]
      nlinarith
    · exact light_bound hb.1 hm hC.1 hC.2.2.1 h6 hd0 h fun g hg => hlight g (hC.1 g hg)
  have h2 : (N.faces.toFinset \ F).card + 4 ≤ d ^ 2 := by
    obtain ⟨g, hg, hgF⟩ := hC.2.1
    have h := regions_le h6 hb.1 hmv (A := N.faces.toFinset \ F) (fun g hg => (mem_off.mp hg).1) hOsub
      ⟨g, mem_off.mpr ⟨hg, hgF⟩⟩ fun g hg => hlight g (mem_off.mp hg).1
    exact h.trans (Nat.pow_le_pow_left ((frontier_off_card h5 hb hC).2.trans hd.le) 2)
  have h3 := Finset.card_sdiff_add_card_eq_card (show F ⊆ N.faces.toFinset from fun f hf =>
    List.mem_toFinset.mpr (hC.1 f hf))
  have h4 : N.faces.toFinset.card = N.faces.length := List.toFinset_card_of_nodup N.nodup_faces
  have h5 := N.faces_add_four
  omega

/-- Every finite cyclic sequence extends to a periodic one. -/
theorem exists_periodic {α : Type*} (s : Fin c → α) (hc : 0 < c) :
    ∃ g : ℤ → α, (∀ t, g (t + c) = g t) ∧ ∀ i : Fin c, g i.val = s i := by
  have h0 : (c : ℤ) ≠ 0 := by omega
  have hlt : ∀ t : ℤ, (t % c).toNat < c := fun t => by
    have := Int.emod_nonneg t h0; have := Int.emod_lt_of_pos t (by omega : (0 : ℤ) < c); omega
  refine ⟨fun t => s ⟨(t % c).toNat, hlt t⟩, fun t => ?_, fun i => ?_⟩
  · simp only [Int.add_emod_right]
  · refine congrArg s (Fin.ext ?_)
    simp only
    rw [Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)]
    simp

/-- **The contour of a region** with `c` edges: a walk with the region on its left, turning through sectors of it, with its
edges among those that cut the region out, and with the same interior. -/
theorem exists_sectors {d : ℕ} {r : Fin d → Fin n} {f : Tri n} (hr : N.IsRow r) (hm : ∃ i, r i ≠ r (next i)) (hf : f ∈ N.faces)
    (hc0 : 0 < c) (hpc : (frontier N (R188.regionFaces N r f) (Net.SuppEdge r)).card = c) :
    ∃ (ρ : ℤ → Fin n) (k : ℤ → ℕ), Bounds N c ρ (R188.regionFaces N r f) ∧ Sectors N c ρ (R188.regionFaces N r f) k ∧
      (∀ a b, Net.SuppEdge (row c ρ) a b → Net.SuppEdge r a b) ∧
      interior N (R188.regionFaces N r f) (Net.SuppEdge (row c ρ)) = interior N (R188.regionFaces N r f) (Net.SuppEdge r) := by
  obtain ⟨s, hs, -⟩ := region_tour hr hm hf
  revert s
  rw [hpc]
  intro s hs
  obtain ⟨g, hg, hgs⟩ := exists_periodic s hc0
  have hD := hs.1
  have hself := R188.mem_regionFaces_self N r hf
  set R := R188.regionFaces N r f with hR
  have hgn : ∀ i : Fin c, g (i.val + 1) = s (next i) := fun i => by rw [← apply_next hg, hgs]
  have hgnn : ∀ i : Fin c, g (i.val + 2) = s (next (next i)) := fun i => by
    have h := apply_next (g := fun u => g (u + 1)) (fun u => by
      simp only; rw [show u + (c : ℤ) + 1 = u + 1 + c by ring, hg]) i
    simp only at h
    rw [← hgn (next i), h]
    congr 1
  -- the darts of the region, read backwards
  have hdart : ∀ t : ℤ, ∃ i : Fin c, g (-(t + 1)) = s i ∧ g (-t) = s (next i) ∧
      g (-(t - 1)) = s (next (next i)) ∧ ∃ m : ℤ, -(t + 1) = i.val + m * c := by
    intro t
    obtain ⟨i, m, him⟩ := exists_slot_mod hc0 (-(t + 1))
    have hi : ∀ u : ℤ, g (-(t + 1) + u) = g (i.val + u) := fun u => by
      rw [him, show (i.val : ℤ) + m * c + u = i.val + u + m * c by ring, per_mul hg]
    refine ⟨i, ?_, ?_, ?_, m, him⟩
    · have := hi 0; simpa only [add_zero, hgs] using this
    · have := hi 1; rw [hgn] at this; rw [← this]; congr 1; ring
    · have := hi 2; rw [hgnn] at this; rw [← this]; congr 1; ring
  have hside : ∀ i, Net.SuppEdge r (s i) (s (next i)) ∧ N.faceOf (s (next i)) (s i) ∈ R := fun i => by
    have h := R205.dart_of_count hD i
    exact ⟨h.1, (notMem_compl_region (N.dirEdges_symm _ (R205.suppEdge_dir hr h.1))).mp h.2⟩
  have hper : ∀ t, (fun t => g (-t)) (t + c) = (fun t => g (-t)) t := fun t => by
    simp only
    rw [← hg (-(t + c))]
    congr 1
    ring
  have hedge : ∀ t : ℤ, (g (-t), g (-(t + 1))) ∈ dirEdges N.faces := fun t => by
    obtain ⟨i, h1, h2, -⟩ := hdart t
    rw [h1, h2]
    exact N.dirEdges_symm _ (R205.suppEdge_dir hr (hside i).1)
  have hrow : N.IsRow (row c fun t => g (-t)) := fun i => by rw [row_next hper]; exact .inr (hedge i.val)
  have hchain : ∀ e, Net.walkChain (row c fun t => g (-t)) e = -Net.walkChain s e := by
    intro e
    have h1 : s = row c g := funext fun i => (hgs i).symm
    rw [walkChain_row hper, h1, walkChain_row hg, ← Finset.sum_neg_distrib]
    have h2 := sum_period_neg (c := c) (g := fun t : ℤ => -edgeVec (g t) (g (t + 1)) e) fun t => by
      simp only
      rw [hg, show t + (c : ℤ) + 1 = t + 1 + c by ring, hg]
    have h3 := sum_period (c := c) (g := fun t : ℤ => edgeVec (g (-t)) (g (-t + 1)) e) (fun t => by
      simp only
      rw [show -(t + (c : ℤ)) = -t - c by ring, show -t - (c : ℤ) + 1 = -t + 1 - c by ring, ← hg (-t - c),
        ← hg (-t + 1 - c)]; simp) 1
    rw [← h2, Finset.sum_neg_distrib, ← h3, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SixNetLower.edgeVec_swap]
    congr 2 <;> congr 1 <;> ring
  have hwind : N.IsWinding (row c fun t => g (-t)) (fun x => if x ∈ R then 1 else 0) := by
    refine R180.winding_of_differences hrow fun a b hab => ?_
    have h1 := R180.winding_differences (R229s.region_dart_winding r hr f s hD) hab
    have h2 := notMem_compl_region (N := N) (r := r) (f := f) hab
    have h3 := notMem_compl_region (N := N) (r := r) (f := f) (N.dirEdges_symm _ hab)
    rw [hchain, ← h1]
    simp only [← hR] at h2 h3 ⊢
    by_cases h4 : N.faceOf a b ∈ R <;> by_cases h5 : N.faceOf b a ∈ R <;> simp_all
  have hb : Bounds N c (fun t => g (-t)) R := ⟨hper, hedge, fun x hx => region_sub hx, hwind⟩
  have hsupp : ∀ a b, Net.SuppEdge (row c fun t => g (-t)) a b → Net.SuppEdge r a b := by
    intro a b hab
    obtain ⟨t, ht⟩ := (hb.supp_iff hc0).mp hab
    obtain ⟨i, h1, h2, -⟩ := hdart t
    simp only [h1, h2] at ht
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact suppEdge_symm _ _ (hside i).1
    · exact (hside i).1
  have hint : interior N R (Net.SuppEdge (row c fun t => g (-t))) = interior N R (Net.SuppEdge r) := by
    ext v
    rw [mem_interior, mem_interior]
    refine and_congr_right fun h => forall₂_congr fun w hw => not_congr ⟨hsupp v w, fun hvw => ?_⟩
    have h1 := h _ (N.faceOf_spec hw).1 (fst_mem_faceOf hw)
    obtain ⟨i, h2, h3⟩ := R205.exists_of_dart hD
      (show R205.ContourDart N r (N.faces.toFinset \ R) w v from
        ⟨suppEdge_symm _ _ hvw, (notMem_compl_region hw).mpr h1⟩)
    refine (hb.supp_iff hc0).mpr ⟨-(i.val : ℤ) - 1, .inl ⟨?_, ?_⟩⟩
    · rw [← h3, ← hgn]; congr 1; ring
    · rw [← h2, ← hgs]; congr 1; ring
  -- the sectors
  have hk : ∀ t : ℤ, ∃ k, 0 < k ∧ k ≤ (linkOf N.faces (g (-t))).length ∧
      (N.succAt (g (-t)))^[k] (g (-(t + 1))) = g (-(t - 1)) ∧
      ∀ j, 0 < j → j < k → ¬ Net.SuppEdge r (g (-t)) ((N.succAt (g (-t)))^[j] (g (-(t + 1)))) := by
    intro t
    obtain ⟨i, h1, h2, h3', -⟩ := hdart t
    obtain ⟨k, hk0, hkL, hkc, -, hkf⟩ := R229s.first_support r hr (hside i).1
    rw [h1, h2, h3']
    exact ⟨k, hk0, hkL, by rw [← hkc, hs.2 i], hkf⟩
  choose k hk0 hkL hkt hkf using hk
  refine ⟨fun t => g (-t), k, hb, ⟨hk0, hkL, hkt, fun t j hj => ?_, fun t j h0 hj h => hkf t j h0 hj (hsupp _ _ h),
    fun t u h1 h2 => ?_⟩, hsupp, hint⟩
  · obtain ⟨i, h1, h2, -⟩ := hdart t
    refine fan_mem (hedge t) ?_ (hkf t) j hj
    rw [h1, h2]
    exact (hside i).2
  · simp only at h1 h2
    obtain ⟨i, hi1, hi2, -, m, hm⟩ := hdart t
    obtain ⟨j, hj1, hj2, -, m', hm'⟩ := hdart u
    have hij : i = j := by
      have h := hD.2 (s i) (s (next i))
      rw [if_pos (R205.dart_of_count hD i)] at h
      exact Finset.card_le_one.mp h.le i (by simp) j (by
        rw [Finset.mem_filter, ← hi1, ← hi2, ← hj1, ← hj2]
        exact ⟨Finset.mem_univ _, h2.symm, h1.symm⟩)
    subst hij
    exact ⟨m - m', by linear_combination hm - hm'⟩

/-- **The starting region.** On a 6-net with at least `c² − 1` vertices, `c ≥ 3` the length of a shortest balanced
row, there is a walk `ρ` of length `c` with a set `A` of faces on its left, of interior deficit 6, which turns at each
visit through a sector of `A`, such that no region of deficit 6 with boundary length at most `c` has fewer faces than
`A`. -/
theorem exists_start (h6 : N.SixNet) (hc : N.balLen = c) (h3 : 3 ≤ c) (hn : c ^ 2 ≤ n + 1) :
    ∃ (ρ : ℤ → Fin n) (A : Finset (Tri n)) (k : ℤ → ℕ), Bounds N c ρ A ∧ Sectors N c ρ A k ∧
      ∑ v ∈ interior N A (Net.SuppEdge (row c ρ)), N.deficit v = 6 ∧ A.Nonempty ∧
        ∀ m, HeavyRegion N c m → A.card ≤ m := by
  have hex := exists_heavyRegion h6 hc hn (by nlinarith)
  obtain ⟨d, r, f, hr, hm, hf, hδ, hp, hcard⟩ := Nat.find_spec hex
  have hmin : ∀ m, HeavyRegion N c m → (R188.regionFaces N r f).card ≤ m := fun m hm => hcard ▸ Nat.find_min' hex hm
  have hge := balLen_le_region h6 hr hm hf hδ
  rw [hc] at hge
  have hpc : (frontier N (R188.regionFaces N r f) (Net.SuppEdge r)).card = c := le_antisymm hp (by exact_mod_cast hge)
  obtain ⟨ρ, k, hb, hs, -, hint⟩ := exists_sectors hr hm hf (by omega) hpc
  exact ⟨ρ, _, k, hb, hs, by rw [hint]; exact hδ, ⟨f, R188.mem_regionFaces_self N r hf⟩, hmin⟩

end Chambers.Grow
