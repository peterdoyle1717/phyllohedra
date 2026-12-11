import Chambers.SixNet.Upper.PieceTurn230o

/-! Round 231, Opus seat. (1) `SignedTour` mended: 386(b)(5) needs `δ ≥ 0` (a 6-net) for `T(piece) ≥ D(Cl) - 6`
and the inclusion-exclusion at a splice vertex, and `PieceState` needs open deficit at most 6 for every piece, which
`PairRow` does not give; `SignedTourG` adds `N.SixNet` and takes a `GoodPair`. It is implied by `SignedTour`, and
the composition `signedRowItems_ofG` is the round-230 proof with the one call changed. (2) `RestNoFF` by 386(b)(3),
from `GoodPairCostItems` and the topological `EdgeDrop` (PROVED later). -/

namespace Chambers.R231o
open Classical Chambers.R229o Chambers.R230o
variable {n c : ℕ} {N : Net n}

/-- 11a, mended: `SignedTour` on a 6-net for a good pair. -/
def SignedTourG (N : Net n) : Prop :=
  N.SixNet → ∀ {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)), GoodPair N r F → NoFBridge N r F → ∀ g ∈ F,
    R229s.ConnectedItems r (restItems N r F g) →
    (∀ a b, Net.SuppEdge r a b → N.faceOf a b ∈ F \ R188.regionFaces N r g →
      N.faceOf b a ∉ F \ R188.regionFaces N r g) →
      ∃ (d : ℕ) (w : Fin d → Fin n), N.IsRow w ∧ (∀ i, w i ≠ w (next i)) ∧ Net.rowLen w = Net.rowLen r ∧
        N.IsWinding w (signedQ F (R188.regionFaces N r g)) ∧ (∀ v, (∃ i, w i = v) ↔ ∃ i, r i = v) ∧
        (∀ i t, t < rsec N w i → w (next i) ∉ R229s.closedItems (restItems N r F g) →
          N.faceOf (w (next i)) (fanVert N w i t) ∈ R188.regionFaces N r g) ∧
        ∑ v ∈ R229s.closedItems (restItems N r F g), N.deficit v - openMass N r (R188.regionFaces N r g) ≤
          turning N w

/-- PROVED (composition): 11 from the mended 11a, as `signedRowItems_of`. -/
theorem signedRowItems_ofG (hT : SignedTourG N) (hN : RestNoFF N) (hS : SignedStrip N) (hC : GoodPairCostItems N)
    (hL : LowF N) : SignedRowItems N := by
  intro h6 hns c r F hgood hnf g hg hconn
  obtain ⟨hcost, hlight⟩ := hC h6 hns r F hgood
  obtain ⟨d, w, hwr, hwm, hwlen, hwQ, hwv, hwsec, hTw⟩ :=
    hT h6 r F hgood hnf g hg hconn (hN h6 hns r F hgood hnf g hg hconn)
  have hgF : g ∈ N.faces := hgood.1.2.2.1 g hg
  have hLF : R188.regionFaces N r g ⊆ F := region_subset hgood.1.2.2.2.1 hg
  have hrest : ∑ v ∈ R229s.closedItems (restItems N r F g), N.deficit v ≤ 5 :=
    hlight _ (Finset.erase_ssubset (piece_mem_items hg)) hconn
  have hF7 : 7 ≤ openMass N r F := hL h6 hns r F hgood
  have hwl : (Net.rowLen w : ℕ∞) = N.balLen := by rw [hwlen]; exact hcost
  have hoff : ∀ v, (∀ i, w i ≠ v) → ∀ i, r i ≠ v := fun v h i hi => (hwv v).mpr ⟨i, hi⟩ |>.elim fun j hj => h j hj
  have hnn := Net.deficit_nonneg (N := N) h6
  have hbal : N.Balanced w := by
    refine ⟨hwr, signedQ F (R188.regionFaces N r g), hwQ, fun ℓ => ?_⟩
    have mem : ∀ v ∈ N.levelSet w (signedQ F (R188.regionFaces N r g)) ℓ,
        (∀ i, r i ≠ v) ∧ ∀ f ∈ N.faces, v ∈ f.verts → signedQ F (R188.regionFaces N r g) f = ℓ := by
      intro v hv
      simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨hoff v hv.1, hv.2⟩
    by_cases h1 : ℓ = 1
    · subst h1
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => hnn v) (hrest.trans (by norm_num))
      intro v hv
      obtain ⟨-, hv2⟩ := mem v hv
      obtain ⟨f, hf, hvf⟩ := N.exists_face_of_vertex v
      have h := hv2 f hf hvf
      have hfF : f ∈ F \ R188.regionFaces N r g := by
        by_contra hc; unfold signedQ at h; split_ifs at h <;> omega
      have hfL : f ∉ R188.regionFaces N r g := (Finset.mem_sdiff.mp hfF).2
      refine mem_closedItems (it := Sum.inl (R188.regionFaces N r f)) ?_ (piece_verts (mem_regionFaces_self hf) hvf)
      refine Finset.mem_erase.mpr ⟨fun he => hfL ?_, piece_mem_items (Finset.mem_sdiff.mp hfF).1⟩
      have := Sum.inl.inj he
      rw [← this]; exact mem_regionFaces_self hf
    by_cases hm1 : ℓ = -1
    · subst hm1
      have hsub : N.levelSet w (signedQ F (R188.regionFaces N r g)) (-1) ⊆ N.regionVerts r g := by
        intro v hv
        obtain ⟨-, hv2⟩ := mem v hv
        obtain ⟨f, hf, hvf⟩ := N.exists_face_of_vertex v
        have h := hv2 f hf hvf
        have hfL : f ∈ R188.regionFaces N r g := by
          by_contra hc; unfold signedQ at h; split_ifs at h <;> omega
        exact R229s.mem_regionVerts_of_face r g f hfL hvf
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hnn v).trans
        ((hgood.2.1 g hg).trans (by norm_num))
    by_cases h0 : ℓ = 0
    · subst h0
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => hnn v) hgood.2.2.1
      intro v hv
      obtain ⟨hv1, hv2⟩ := mem v hv
      simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hv1, fun f hf hvf => ?_⟩
      have h := hv2 f hf hvf
      by_cases hfF : f ∈ F
      · exfalso; unfold signedQ at h
        by_cases hfL : f ∈ R188.regionFaces N r g
        · simp [hfL] at h
        · simp [hfF, hfL] at h
      · simp [hfF]
    · have : N.levelSet w (signedQ F (R188.regionFaces N r g)) ℓ = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro v hv
        obtain ⟨-, hv2⟩ := mem v hv
        obtain ⟨f, hf, hvf⟩ := N.exists_face_of_vertex v
        have h := hv2 f hf hvf
        unfold signedQ at h; split_ifs at h <;> omega
      rw [this, Finset.sum_empty]; norm_num
  obtain ⟨h2, hsb⟩ := hS h6 r F hgood hnf g hg hconn hrest hF7 w hbal hwl hwm hwQ hwv hwsec
  exact ⟨d, w, hbal, hwl, hwm, hwQ, hwv, h2, hsb, hTw⟩

/-! ## RestNoFF by 386(b)(3) -/

/-- Given a support edge separating two `F`-regions, there is a pair row two steps shorter, with the same visited
vertices and the stated inclusions between the closures of regions. (386(b)(2) and (3): the edge is no bridge.) -/
def EdgeDrop (N : Net n) : Prop :=
  ∀ {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)), PairRow N r F → ∀ a b, Net.SuppEdge r a b →
    N.faceOf a b ∈ F → N.faceOf b a ∈ F →
    R188.regionFaces N r (N.faceOf a b) ≠ R188.regionFaces N r (N.faceOf b a) →
    ∃ (d : ℕ) (r' : Fin d → Fin n), PairRow N r' F ∧ Net.rowLen r' + 2 = Net.rowLen r ∧
      (∀ v, (∃ i, r' i = v) ↔ ∃ i, r i = v) ∧
      ∀ f ∈ F, N.regionVerts r' f ⊆ N.regionVerts r f ∨
        N.regionVerts r' f ⊆ N.regionVerts r (N.faceOf a b) ∪ N.regionVerts r (N.faceOf b a)

theorem regionVerts_sub_piece {r : Fin c → Fin n} {f : Tri n} (hf : f ∈ N.faces) :
    N.regionVerts r f ⊆ R229s.itemVerts (Sum.inl (R188.regionFaces N r f) : R229s.Item n) := by
  intro v hv
  simp only [Net.regionVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  obtain ⟨g, hfg, hvg⟩ := hv
  have hg : g ∈ N.faces := by
    rcases Relation.ReflTransGen.cases_tail hfg with h | ⟨_, _, h⟩
    · rw [h]; exact hf
    · exact h.2.1
  refine piece_verts ?_ hvg
  simp only [R188.regionFaces, Finset.mem_filter, List.mem_toFinset]
  exact ⟨hg, hfg⟩

theorem on_row_of_supp {r : Fin c → Fin n} {a b : Fin n} (h : Net.SuppEdge r a b) : a ∈ Finset.univ.image r := by
  obtain ⟨i, _, ⟨h1, _⟩ | ⟨_, h1⟩⟩ := h
  · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h1⟩
  · exact Finset.mem_image.mpr ⟨next i, Finset.mem_univ _, h1⟩

/-- PROVED (composition, 386(b)(3)): `RestNoFF` from `EdgeDrop` and `GoodPairCostItems`. The joined row is a good
pair (the joined piece's closure is `Cl{A, B}`, at most 5 by `GoodPairCostItems`, `{A, B}` being connected through
`a` and proper since `L` is a third piece), two shorter than `r`, while both cost `balLen`. -/
theorem restNoFF_of (hE : EdgeDrop N) (hC : GoodPairCostItems N) : RestNoFF N := by
  intro h6 hns c r F hgood hnf g hg _ a b hs hab hba
  have hnn := Net.deficit_nonneg (N := N) h6
  obtain ⟨habF, habL⟩ := Finset.mem_sdiff.mp hab
  obtain ⟨hbaF, hbaL⟩ := Finset.mem_sdiff.mp hba
  have hne := hnf a b hs habF hbaF
  obtain ⟨d, r', hP', hlen, hv, hreg⟩ := hE r F hgood.1 a b hs habF hbaF hne
  have hd := R205.suppEdge_dir hgood.1.1 hs
  have hfA := (N.faceOf_spec hd).1
  have hfB := (N.faceOf_spec (N.dirEdges_symm _ hd)).1
  let A : R229s.Item n := Sum.inl (R188.regionFaces N r (N.faceOf a b))
  let B : R229s.Item n := Sum.inl (R188.regionFaces N r (N.faceOf b a))
  let L : R229s.Item n := Sum.inl (R188.regionFaces N r g)
  have hAI : A ∈ R229s.items N r F := piece_mem_items habF
  have hBI : B ∈ R229s.items N r F := piece_mem_items hbaF
  have hLI : L ∈ R229s.items N r F := piece_mem_items hg
  have haA : a ∈ R229s.itemBoundary r A := Finset.mem_inter.mpr
    ⟨piece_verts (mem_regionFaces_self hfA) (Tri.mem_verts_of_mem_dirEdges (N.faceOf_spec hd).2).1,
      on_row_of_supp hs⟩
  have haB : a ∈ R229s.itemBoundary r B := Finset.mem_inter.mpr
    ⟨piece_verts (mem_regionFaces_self hfB) (Tri.mem_verts_of_mem_dirEdges (N.faceOf_spec (N.dirEdges_symm _ hd)).2).2,
      on_row_of_supp hs⟩
  have hLA : L ≠ A := by
    intro e
    have := Sum.inl.inj e
    exact habL (this ▸ mem_regionFaces_self hfA)
  have hLB : L ≠ B := by
    intro e
    have := Sum.inl.inj e
    exact hbaL (this ▸ mem_regionFaces_self hfB)
  have hsub : ({A, B} : Finset (R229s.Item n)) ⊂ R229s.items N r F := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact hAI; exact hBI
    · intro e
      have : L ∈ ({A, B} : Finset (R229s.Item n)) := e ▸ hLI
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h; exact hLA h; exact hLB h
  have hconnAB : R229s.ConnectedItems r {A, B} := by
    refine ⟨⟨A, by simp⟩, fun x hx y hy => ?_⟩
    have hAB : ∀ x ∈ ({A, B} : Finset (R229s.Item n)), a ∈ R229s.itemBoundary r x := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact haA; exact haB
    exact .single ⟨hx, hy, a, Finset.mem_inter.mpr ⟨hAB x hx, hAB y hy⟩⟩
  have hAB5 := (hC h6 hns r F hgood).2 _ hsub hconnAB
  have hcl : N.regionVerts r (N.faceOf a b) ∪ N.regionVerts r (N.faceOf b a) ⊆ R229s.closedItems {A, B} := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact mem_closedItems (by simp [A]) (regionVerts_sub_piece hfA h)
    · exact mem_closedItems (by simp [B]) (regionVerts_sub_piece hfB h)
  have hgood' : GoodPair N r' F := by
    refine ⟨hP', fun f hf => ?_, ?_, ?_⟩
    · rcases hreg f hf with h | h
      · exact (Finset.sum_le_sum_of_subset_of_nonneg h fun v _ _ => hnn v).trans (hgood.2.1 f hf)
      · exact (Finset.sum_le_sum_of_subset_of_nonneg (h.trans hcl) fun v _ _ => hnn v).trans hAB5
    · have e : N.levelSet r' (fun f => if f ∈ F then 1 else 0) 0 = N.levelSet r (fun f => if f ∈ F then 1 else 0) 0 := by
        ext v
        simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨fun i hi => (hv v).mpr ⟨i, hi⟩ |>.elim fun j hj => h1 j hj, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨fun i hi => (hv v).mp ⟨i, hi⟩ |>.elim fun j hj => h1 j hj, h2⟩
      rw [e]; exact hgood.2.2.1
    · refine le_trans ?_ hgood.2.2.2
      exact_mod_cast (show Net.rowLen r' ≤ Net.rowLen r by omega)
  have h1 := (hC h6 hns r' F hgood').1
  have h2 := (hC h6 hns r F hgood).1
  rw [← h2] at h1
  have := ENat.coe_inj.mp h1
  omega

end Chambers.R231o
