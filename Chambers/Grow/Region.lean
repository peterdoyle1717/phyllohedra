import Chambers.Disc.Contour
import Chambers.SixNet.Upper.Region231s
import Chambers.SixNet.Upper.Audit180

/-!
# Regions cut out by a closed walk, and their size

The support edges of a row `r` cut the faces of a net into regions (`R188.regionFaces`). Each region is bounded by a
closed walk (`region_walk`), so the peeling bound applies to it (`region_le`). For a set `A` of faces that is a
union of regions, each of interior deficit at most 5, the bounds add up (`regions_le`): `|A| + 4 ≤ p²`, `p` the number
of directed support edges with `A` on the left. If a region has interior deficit exactly 6 its boundary walk is balanced
(`balLen_le_region`).
-/

namespace Chambers.Grow

open Classical PC Chambers.Disc

variable {n c : ℕ} {N : Net n} {r : Fin c → Fin n} {f : Tri n} {A : Finset (Tri n)}

theorem region_sub {g : Tri n} (h : g ∈ R188.regionFaces N r f) : g ∈ N.faces :=
  List.mem_toFinset.mp (Finset.mem_filter.mp h).1

theorem compl_compl_region : N.faces.toFinset \ (N.faces.toFinset \ R188.regionFaces N r f) = R188.regionFaces N r f :=
  Finset.sdiff_sdiff_eq_self fun _ h => List.mem_toFinset.mpr (region_sub h)

theorem notMem_compl_region {a b : Fin n} (h : (a, b) ∈ dirEdges N.faces) :
    N.faceOf a b ∉ N.faces.toFinset \ R188.regionFaces N r f ↔ N.faceOf a b ∈ R188.regionFaces N r f := by
  have := List.mem_toFinset.mpr (N.faceOf_spec h).1
  simp [Finset.mem_sdiff, this]

/-- The boundary walk of a region, with the region on its right. -/
theorem region_walk (hr : N.IsRow r) (hm : ∃ i, r i ≠ r (next i)) (hf : f ∈ N.faces) :
    ∃ (d : ℕ) (s : Fin d → Fin n), 0 < d ∧ N.IsRow s ∧ (∀ i, s i ≠ s (next i)) ∧
      R203.ContourData N s (N.faces.toFinset \ R188.regionFaces N r f) ∧ Net.rowLen s = d ∧
      (frontier N (R188.regionFaces N r f) (Net.SuppEdge r)).card = d ∧
      frontier N (R188.regionFaces N r f) (Net.SuppEdge s) = frontier N (R188.regionFaces N r f) (Net.SuppEdge r) ∧
      interior N (R188.regionFaces N r f) (Net.SuppEdge s) = interior N (R188.regionFaces N r f) (Net.SuppEdge r) := by
  obtain ⟨d, s, hd, hs, hmov, hD, hC, -, -⟩ :=
    R229s.regionWalk_of_connected (R231s.regionDartsConnected N) r hr hm f hf
  set R := R188.regionFaces N r f with hR
  have hsupp : ∀ a b, Net.SuppEdge s a b ↔ Net.SuppEdge r a b ∧ (N.faceOf a b ∈ R ∨ N.faceOf b a ∈ R) := by
    intro a b
    have hd' : ∀ a b, R205.ContourDart N r (N.faces.toFinset \ R) a b ↔ Net.SuppEdge r a b ∧ N.faceOf b a ∈ R := by
      intro a b
      refine and_congr_right fun h => notMem_compl_region (N.dirEdges_symm _ (R205.suppEdge_dir hr h))
    constructor
    · rintro ⟨i, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have := (hd' _ _).mp (R205.dart_of_count hD i)
        rw [h1, h2] at this
        exact ⟨this.1, .inr this.2⟩
      · have := (hd' _ _).mp (R205.dart_of_count hD i)
        rw [h1, h2] at this
        exact ⟨suppEdge_symm _ _ this.1, .inl this.2⟩
    · rintro ⟨h, h' | h'⟩
      · obtain ⟨i, h1, h2⟩ := R205.exists_of_dart hD ((hd' b a).mpr ⟨suppEdge_symm _ _ h, h'⟩)
        exact ⟨i, hmov i, .inr ⟨h1, h2⟩⟩
      · obtain ⟨i, h1, h2⟩ := R205.exists_of_dart hD ((hd' a b).mpr ⟨h, h'⟩)
        exact ⟨i, hmov i, .inl ⟨h1, h2⟩⟩
  have hfr : frontier N R (Net.SuppEdge s) = frontier N R (Net.SuppEdge r) := by
    ext e
    simp only [mem_frontier, hsupp]
    tauto
  have hin : interior N R (Net.SuppEdge s) = interior N R (Net.SuppEdge r) := by
    ext v
    simp only [mem_interior, hsupp]
    refine and_congr_right fun h => forall₂_congr fun w hw => ?_
    have := h _ (N.faceOf_spec hw).1 (fst_mem_faceOf hw)
    tauto
  have hlen : Net.rowLen s = d := by
    rw [Net.rowLen, Finset.filter_true_of_mem fun i _ => hmov i, Finset.card_univ, Fintype.card_fin]
  have hmem : ∀ e, e ∈ frontier N R (Net.SuppEdge r) ↔ R205.ContourDart N r (N.faces.toFinset \ R) e.2 e.1 := by
    intro e
    have hcc : N.faces.toFinset \ (N.faces.toFinset \ R) = R := compl_compl_region
    rw [← hfr]
    nth_rewrite 1 [← hcc]
    rw [mem_frontier_off hs hC]
    simp only [R205.ContourDart, hsupp]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, .inr ((notMem_compl_region (N.dirEdges_symm _ (R205.suppEdge_dir hr h1))).mp h2)⟩, h2⟩
  have hcard : (frontier N R (Net.SuppEdge r)).card = d := by
    have h : (Finset.univ : Finset (Fin d)).card = (frontier N R (Net.SuppEdge r)).card := by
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
    rw [← h, Finset.card_univ, Fintype.card_fin]
  exact ⟨d, s, hd, hs, hmov, hC, hlen, hcard, hfr, hin⟩

/-- Vertices interior to a region are off the boundary walk, and those off the walk with every face in the region are
interior. -/
theorem levelSet_zero {d : ℕ} {s : Fin d → Fin n} (hs : N.IsRow s) (hmov : ∀ i, s i ≠ s (next i)) {R : Finset (Tri n)} :
    N.levelSet s (fun g => if g ∈ N.faces.toFinset \ R then 1 else 0) 0 = interior N R (Net.SuppEdge s) := by
  ext v
  simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and, mem_interior]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun g hg hv => ?_, ?_⟩
    · by_contra hn
      have := h2 g hg hv
      rw [if_pos (mem_off.mpr ⟨hg, hn⟩)] at this
      exact one_ne_zero this
    · rintro w - ⟨i, -, ⟨h, -⟩ | ⟨-, h⟩⟩
      · exact h1 _ h
      · exact h1 _ h
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun g hg hv => if_neg fun h => (mem_off.mp h).2 (h1 g hg hv)⟩
    have h := suppEdge_slot hmov i
    rw [hi] at h
    exact h2 _ (R205.suppEdge_dir hs h) h

/-- A region of interior deficit at most 5 has boundary length at least 3. -/
theorem three_le_region (h6 : N.SixNet) (hr : N.IsRow r) (hm : ∃ i, r i ≠ r (next i)) (hf : f ∈ N.faces)
    (hδ : ∑ v ∈ interior N (R188.regionFaces N r f) (Net.SuppEdge r), N.deficit v ≤ 5) :
    3 ≤ (frontier N (R188.regionFaces N r f) (Net.SuppEdge r)).card := by
  obtain ⟨d, s, hd, hs, hmov, hC, hlen, hcard, hfr, hin⟩ := region_walk hr hm hf
  rw [hcard]
  by_contra hlt
  obtain rfl | rfl : d = 1 ∨ d = 2 := by omega
  · exact hmov 0 (congrArg s (Subsingleton.elim _ _))
  · -- the walk goes out and back: its chain is zero, so the region is everything
    have hz : ∀ e, Net.walkChain s e = 0 := by
      intro e
      rw [Net.walkChain, Fin.sum_univ_two, show next (0 : Fin 2) = 1 from rfl, show next (1 : Fin 2) = 0 from rfl,
        SixNetLower.edgeVec_swap (s 1) (s 0)]
      ring
    obtain ⟨z, hz'⟩ := R180.winding_unique hC.2.2.1 (R180.zero_winding s hz)
    obtain ⟨g, hg, hgF⟩ := hC.2.1
    have h0 : z = 0 := by have := hz' g hg; rw [if_neg hgF] at this; omega
    have hall : ∀ g ∈ N.faces, g ∈ R188.regionFaces N r f := by
      intro g hg
      by_contra hn
      have := hz' g hg
      rw [if_pos (mem_off.mpr ⟨hg, hn⟩), h0] at this
      omega
    have hsub : (Finset.univ : Finset (Fin n)) \ {s 0, s 1} ⊆
        interior N (R188.regionFaces N r f) (Net.SuppEdge r) := by
      intro v hv
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rw [← hin]
      refine mem_interior.mpr ⟨fun g hg _ => hall g hg, ?_⟩
      rintro w - ⟨i, -, h⟩
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, show next (0 : Fin 2) = 1 from rfl,
        show next (1 : Fin 2) = 0 from rfl] at h <;> rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> tauto
    have h1 := Finset.sum_sdiff (Finset.subset_univ ({s 0, s 1} : Finset (Fin n))) (f := N.deficit)
    have h2 := N.sum_deficit
    have h3 : ∑ v ∈ ({s 0, s 1} : Finset (Fin n)), N.deficit v ≤ 6 := by
      rw [Finset.sum_pair (show s 0 ≠ s 1 from hmov 0)]
      have := N.deficit_le_three (s 0); have := N.deficit_le_three (s 1)
      omega
    have h4 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => N.deficit_nonneg h6 v
    omega

/-- **A region of interior deficit at most 5** has at most `p² − 4` faces, `p` its boundary length. -/
theorem region_le (h6 : N.SixNet) (hr : N.IsRow r) (hm : ∃ i, r i ≠ r (next i)) (hf : f ∈ N.faces)
    (hδ : ∑ v ∈ interior N (R188.regionFaces N r f) (Net.SuppEdge r), N.deficit v ≤ 5) :
    (R188.regionFaces N r f).card + 4 ≤ (frontier N (R188.regionFaces N r f) (Net.SuppEdge r)).card ^ 2 := by
  have h3 := three_le_region h6 hr hm hf hδ
  obtain ⟨d, s, hd, hs, hmov, hC, -, -, hfr, hin⟩ := region_walk hr hm hf
  have h1 := conn_off hC
  have h2 := rimConn_off hs hmov ⟨0, hd⟩ hC
  rw [compl_compl_region] at h1 h2
  rw [← hfr] at h3 ⊢
  exact peel_bound_walls h6 (fun g hg => region_sub hg) ⟨f, R188.mem_regionFaces_self N r hf⟩ suppEdge_symm h1 h2 h3
    (by rw [hin]; exact hδ)

/-- **A region of interior deficit 6** has boundary length at least the length of a shortest balanced row. -/
theorem balLen_le_region (h6 : N.SixNet) (hr : N.IsRow r) (hm : ∃ i, r i ≠ r (next i)) (hf : f ∈ N.faces)
    (hδ : ∑ v ∈ interior N (R188.regionFaces N r f) (Net.SuppEdge r), N.deficit v = 6) :
    N.balLen ≤ ((frontier N (R188.regionFaces N r f) (Net.SuppEdge r)).card : ℕ∞) := by
  obtain ⟨d, s, hd, hs, hmov, hC, hlen, hcard, hfr, hin⟩ := region_walk hr hm hf
  rw [hcard, ← hlen]
  refine R180.balLen_le_rowLen ⟨hs, _, hC.2.2.1, fun ℓ => ?_⟩
  have h0 := levelSet_zero (R := R188.regionFaces N r f) hs hmov
  by_cases hℓ : ℓ = 0
  · rw [hℓ, h0, hin, hδ]
  · have hdis : Disjoint (N.levelSet s (fun g => if g ∈ N.faces.toFinset \ R188.regionFaces N r f then 1 else 0) ℓ)
        (interior N (R188.regionFaces N r f) (Net.SuppEdge r)) := by
      rw [← hin, ← h0, Finset.disjoint_left]
      intro v h1 h2
      obtain ⟨g, hg, hvg⟩ := N.exists_face_of_vertex v
      exact hℓ (((Finset.mem_filter.mp h1).2.2 g hg hvg).symm.trans ((Finset.mem_filter.mp h2).2.2 g hg hvg))
    have h1 := Finset.sum_union hdis (f := N.deficit)
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => N.deficit_nonneg h6 v)
      (s := N.levelSet s (fun g => if g ∈ N.faces.toFinset \ R188.regionFaces N r f then 1 else 0) ℓ ∪
        interior N (R188.regionFaces N r f) (Net.SuppEdge r))
    have h3 := N.sum_deficit
    omega

/-! ## Unions of regions -/

/-- For a union of regions the frontier is the set of directed support edges with the union on the left. -/
theorem mem_frontier_union (hr : N.IsRow r) (hA : ∀ g ∈ A, R188.regionFaces N r g ⊆ A) {e : Fin n × Fin n} :
    e ∈ frontier N A (Net.SuppEdge r) ↔ Net.SuppEdge r e.1 e.2 ∧ N.faceOf e.1 e.2 ∈ A := by
  rw [mem_frontier]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h2⟩
    by_contra h
    refine h3.elim (fun h3 => h3 (hA _ h2 ?_)) h
    have h1' := N.dirEdges_symm _ h1
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (N.faceOf_spec h1').1, Relation.ReflTransGen.single
      ⟨(N.faceOf_spec h1).1, (N.faceOf_spec h1').1, e, (N.faceOf_spec h1).2, (N.faceOf_spec h1').2, h⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨R205.suppEdge_dir hr h1, h2, .inr h1⟩

theorem region_eq {g : Tri n} (hg : g ∈ R188.regionFaces N r f) :
    R188.regionFaces N r g = R188.regionFaces N r f := by
  have h := (Finset.mem_filter.mp hg).2
  have hsymm : Symmetric (N.RegionAdj r) := by
    rintro a b ⟨ha, hb, e, he, he', hs⟩
    exact ⟨hb, ha, (e.2, e.1), he', he, fun h => hs (suppEdge_symm _ _ h)⟩
  ext x
  simp only [R188.regionFaces, Finset.mem_filter]
  exact and_congr_right fun _ => ⟨h.trans, (Relation.ReflTransGen.symmetric hsymm h).trans⟩

/-- **A union of regions, each of interior deficit at most 5**, has at most `p² − 4` faces, `p` its boundary length. -/
theorem regions_le (h6 : N.SixNet) (hr : N.IsRow r) (hm : ∃ i, r i ≠ r (next i)) : ∀ {A : Finset (Tri n)},
    (∀ g ∈ A, g ∈ N.faces) → (∀ g ∈ A, R188.regionFaces N r g ⊆ A) → A.Nonempty →
    (∀ g ∈ A, ∑ v ∈ interior N (R188.regionFaces N r g) (Net.SuppEdge r), N.deficit v ≤ 5) →
    A.card + 4 ≤ (frontier N A (Net.SuppEdge r)).card ^ 2 := by
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
    intro hf hA ⟨f, hfA⟩ hδ
    have h1 := region_le h6 hr hm (hf f hfA) (hδ f hfA)
    have hself := R188.mem_regionFaces_self N r (hf f hfA)
    have hsub := hA f hfA
    by_cases hne : (A \ R188.regionFaces N r f).Nonempty
    · have hA' : ∀ g ∈ A \ R188.regionFaces N r f, R188.regionFaces N r g ⊆ A \ R188.regionFaces N r f := by
        intro g hg x hx
        obtain ⟨hgA, hgR⟩ := Finset.mem_sdiff.mp hg
        refine Finset.mem_sdiff.mpr ⟨hA g hgA hx, fun hxR => hgR ?_⟩
        rw [← region_eq hxR, region_eq hx]
        exact R188.mem_regionFaces_self N r (hf g hgA)
      have h2 := ih _ (Finset.sdiff_ssubset hsub ⟨f, hself⟩) (fun g hg => hf g (Finset.mem_sdiff.mp hg).1) hA' hne
        fun g hg => hδ g (Finset.mem_sdiff.mp hg).1
      have hc := Finset.card_sdiff_add_card_eq_card hsub
      have hR' : ∀ g ∈ R188.regionFaces N r f, R188.regionFaces N r g ⊆ R188.regionFaces N r f :=
        fun g hg => (region_eq hg).subset
      have hp : (frontier N A (Net.SuppEdge r)).card = (frontier N (R188.regionFaces N r f) (Net.SuppEdge r)).card +
          (frontier N (A \ R188.regionFaces N r f) (Net.SuppEdge r)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext e
          rw [Finset.mem_union, mem_frontier_union hr hA, mem_frontier_union hr hR', mem_frontier_union hr hA',
            Finset.mem_sdiff]
          have := @hsub (N.faceOf e.1 e.2)
          tauto
        · rw [Finset.disjoint_left]
          intro e h1 h2
          exact (Finset.mem_sdiff.mp ((mem_frontier_union hr hA').mp h2).2).2 ((mem_frontier_union hr hR').mp h1).2
      rw [hp]
      nlinarith
    · have : A = R188.regionFaces N r f :=
        Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hne)) hsub
      rw [this]
      exact h1

end Chambers.Grow
