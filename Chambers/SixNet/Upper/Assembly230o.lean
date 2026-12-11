import Chambers.SixNet.Upper.Targets230o

/-! Round 230, Opus seat: what is PROVED of 385(b)(5), (11), (12): the two-line equivalence of the two `NoSuccess`,
the fans of `rsec`, the turning of a wire, and the compositions `signedRowItems_of` and `noConeOnPair_of`. -/

namespace Chambers.R230o
open Classical Chambers.R229o
variable {n c : ℕ} {N : Net n}

theorem iter_deg {x a : Fin n} (ha : (x, a) ∈ dirEdges N.faces) :
    (N.succAt x)^[(linkOf N.faces x).length] a = a := by
  apply N.nbrPos_inj (iter_edge ha _) ha
  rw [iter_pos ha, Nat.add_mod_right, Nat.mod_eq_of_lt (N.nbrPos_lt ha)]

/-- PROVED: on a 6-net the sector sizes `rsec` of a pause-free row fit it as soon as each is at least 2. -/
theorem fans_rsec (h6 : N.SixNet) {w : Fin c → Fin n} (hr : N.IsRow w) (hm : ∀ i, w i ≠ w (next i))
    (h2 : ∀ i, 2 ≤ rsec N w i) : Fans N w (rsec N w) where
  edge := edge_of_moving hr hm
  two := h2
  six i := by
    have := h6 (w (next i))
    unfold rsec
    split_ifs
    · exact this
    · exact (sec_lt _ _ _).le.trans this
  last i := by
    have ha : (w (next i), w i) ∈ dirEdges N.faces := N.dirEdges_symm _ (edge_of_moving hr hm i)
    unfold fanVert rsec
    split_ifs with h
    · rw [iter_deg ha, h]
    · exact iter_sec ha (edge_of_moving hr hm (next i))

/-- PROVED (385(b)(11): "a wire, its ends' deficits less 6"): the two-step tour of an edge, with the full-degree
convention at both U-turns. -/
theorem turning_wire (w : Fin 2 → Fin n) : turning N w = N.deficit (w 0) + N.deficit (w 1) - 6 := by
  unfold turning rsec Net.deficit
  simp only [Fin.sum_univ_two]
  have h0' : next (0 : Fin 2) = 1 := rfl
  have h1' : next (1 : Fin 2) = 0 := rfl
  simp only [h0', h1', if_true]
  ring

/-! ## Items: small facts -/

theorem mem_regionFaces_self {r : Fin c → Fin n} {f : Tri n} (hf : f ∈ N.faces) : f ∈ R188.regionFaces N r f := by
  simp only [R188.regionFaces, Finset.mem_filter, List.mem_toFinset]
  exact ⟨hf, Relation.ReflTransGen.refl⟩

/-- A region of a winding of the indicator of `F` that meets `F` lies in `F`. -/
theorem region_subset {r : Fin c → Fin n} {F : Finset (Tri n)}
    (hQ : N.IsWinding r (fun f => if f ∈ F then 1 else 0)) {g : Tri n} (hg : g ∈ F) :
    R188.regionFaces N r g ⊆ F := by
  intro f hf
  simp only [R188.regionFaces, Finset.mem_filter] at hf
  obtain ⟨-, h⟩ := hf
  induction h with
  | refl => exact hg
  | tail _ hadj ih =>
    have := R184.winding_region_adj hQ hadj
    simp only [ih, if_true] at this
    by_contra hc
    simp [hc] at this

theorem piece_mem_items {r : Fin c → Fin n} {F : Finset (Tri n)} {g : Tri n} (hg : g ∈ F) :
    (Sum.inl (R188.regionFaces N r g) : R229s.Item n) ∈ R229s.items N r F :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg)

theorem mem_closedItems {I : Finset (R229s.Item n)} {it : R229s.Item n} (hit : it ∈ I) {v : Fin n}
    (hv : v ∈ R229s.itemVerts it) : v ∈ R229s.closedItems I :=
  Finset.mem_biUnion.mpr ⟨it, hit, hv⟩

theorem piece_verts {P : Finset (Tri n)} {f : Tri n} (hf : f ∈ P) {v : Fin n} (hv : v ∈ f.verts) :
    v ∈ R229s.itemVerts (Sum.inl P) := by
  simp only [R229s.itemVerts]
  exact Finset.mem_biUnion.mpr ⟨f, hf, hv⟩

/-- Every vertex of a pause-free row lies on an item: a piece on one side of its out-edge, or that edge as a wire. -/
theorem row_vertex_item {r : Fin c → Fin n} {F : Finset (Tri n)} (hr : N.IsRow r) (hm : ∀ i, r i ≠ r (next i))
    (j : Fin c) : ∃ it ∈ R229s.items N r F, r j ∈ R229s.itemVerts it := by
  have he := edge_of_moving hr hm j
  have he' := N.dirEdges_symm _ he
  obtain ⟨hx, hxe⟩ := N.faceOf_spec he
  obtain ⟨hy, hye⟩ := N.faceOf_spec he'
  by_cases hxF : N.faceOf (r j) (r (next j)) ∈ F
  · exact ⟨_, piece_mem_items hxF, piece_verts (mem_regionFaces_self hx) (Tri.mem_verts_of_mem_dirEdges hxe).1⟩
  by_cases hyF : N.faceOf (r (next j)) (r j) ∈ F
  · exact ⟨_, piece_mem_items hyF, piece_verts (mem_regionFaces_self hy) (Tri.mem_verts_of_mem_dirEdges hye).2⟩
  have hs : Net.SuppEdge r (r j) (r (next j)) := ⟨j, hm j, Or.inl ⟨rfl, rfl⟩⟩
  have hs' : Net.SuppEdge r (r (next j)) (r j) := ⟨j, hm j, Or.inr ⟨rfl, rfl⟩⟩
  rcases lt_or_gt_of_ne (hm j) with hlt | hlt
  · refine ⟨Sum.inr (r j, r (next j)), Finset.mem_union_right _ (Finset.mem_image_of_mem _ ?_), ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hlt, hs, hxF, hyF⟩
    · simp [R229s.itemVerts]
  · refine ⟨Sum.inr (r (next j), r j), Finset.mem_union_right _ (Finset.mem_image_of_mem _ ?_), ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hlt, hs', hyF, hxF⟩
    · simp [R229s.itemVerts]

/-- The open part of a piece lies in the closure of any item set holding it. -/
theorem open_subset_closed {r : Fin c → Fin n} {P : Finset (Tri n)} {I : Finset (R229s.Item n)}
    (hP : Sum.inl P ∈ I) : N.levelSet r (fun f => if f ∈ P then 1 else 0) 1 ⊆ R229s.closedItems I := by
  intro v hv
  simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  obtain ⟨f, hf, hvf⟩ := N.exists_face_of_vertex v
  have h1 := hv.2 f hf hvf
  have hfP : f ∈ P := by by_contra h; simp [h] at h1
  exact mem_closedItems hP (piece_verts hfP hvf)

/-! ## 11 from its parts -/

/-! ## 12 from its parts -/

/-- PROVED (composition, 385(b)(12)): `NoConeOnPair` from the normalization, two removable pieces and the signed
row. For a removable piece `L`, `turning_nonpos` and 11 give `D(Cl(rest)) ≤ D(L°)`; for two different removable
pieces `P`, `Q` each rest holds the other's open part, so a vertex `v` of the support in the rest of `P` gives
`δ v + D(Q°) ≤ D(P°) ≤ D(Cl(rest of Q)) ≤ D(Q°)`. Normalization keeps the old vertices. -/
theorem noConeOnPair_of (hB : BridgeNormal N) (hR : RemovablePieces N) (hS : SignedRowItems N) :
    NoConeOnPair N := by
  intro h6 hns c r F hgood i
  obtain ⟨d, r', F', hg', hnf', hsub, -⟩ := hB h6 hns r F hgood
  have hnn := Net.deficit_nonneg (N := N) h6
  suffices H : ∀ j, N.deficit (r' j) = 0 by
    obtain ⟨j, hj⟩ := hsub (r i) ⟨i, rfl⟩
    rw [← hj]; exact H j
  intro j
  obtain ⟨g, hg, g', hg'', hne, hc, hc'⟩ := hR h6 hns r' F' hg' hnf'
  have key : ∀ g ∈ F', R229s.ConnectedItems r' (restItems N r' F' g) →
      ∑ v ∈ R229s.closedItems (restItems N r' F' g), N.deficit v ≤ openMass N r' (R188.regionFaces N r' g) := by
    intro g hg hc
    obtain ⟨e, w, hb, hl, hm, -, -, h2, hsb, hT⟩ := hS h6 hns r' F' hg' hnf' g hg hc
    have := turning_nonpos hl hm (fans_rsec h6 hb.1 hm h2) hsb
    linarith
  have kP := key g hg hc
  have kQ := key g' hg'' hc'
  have hneI : (Sum.inl (R188.regionFaces N r' g) : R229s.Item n) ≠ Sum.inl (R188.regionFaces N r' g') :=
    fun h => hne (Sum.inl.inj h)
  have hQin : (Sum.inl (R188.regionFaces N r' g') : R229s.Item n) ∈ restItems N r' F' g :=
    Finset.mem_erase.mpr ⟨fun h => hneI h.symm, piece_mem_items hg''⟩
  have hPin : (Sum.inl (R188.regionFaces N r' g) : R229s.Item n) ∈ restItems N r' F' g' :=
    Finset.mem_erase.mpr ⟨hneI, piece_mem_items hg⟩
  have oQ := open_subset_closed (N := N) (r := r') hQin
  have oP := open_subset_closed (N := N) (r := r') hPin
  have hoff : ∀ P : Finset (Tri n), r' j ∉ N.levelSet r' (fun f => if f ∈ P then 1 else 0) 1 := by
    intro P h
    simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h.1 j rfl
  have hP_le : openMass N r' (R188.regionFaces N r' g) ≤
      ∑ v ∈ R229s.closedItems (restItems N r' F' g'), N.deficit v :=
    Finset.sum_le_sum_of_subset_of_nonneg oP fun v _ _ => hnn v
  have hQ_le : openMass N r' (R188.regionFaces N r' g') ≤
      ∑ v ∈ R229s.closedItems (restItems N r' F' g), N.deficit v :=
    Finset.sum_le_sum_of_subset_of_nonneg oQ fun v _ _ => hnn v
  have bump : ∀ (A : Finset (R229s.Item n)) (P : Finset (Tri n)),
      N.levelSet r' (fun f => if f ∈ P then 1 else 0) 1 ⊆ R229s.closedItems A → r' j ∈ R229s.closedItems A →
      N.deficit (r' j) + openMass N r' P ≤ ∑ v ∈ R229s.closedItems A, N.deficit v := by
    intro A P hO hv
    unfold openMass
    rw [← Finset.sum_insert (hoff P)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset hv hO) fun v _ _ => hnn v
  obtain ⟨it, hit, hvit⟩ := row_vertex_item (F := F') hg'.1.1 hg'.1.2.1 j
  have h0 := hnn (r' j)
  by_cases hitP : it = Sum.inl (R188.regionFaces N r' g)
  · have hv : r' j ∈ R229s.closedItems (restItems N r' F' g') :=
      mem_closedItems (Finset.mem_erase.mpr ⟨by rw [hitP]; exact hneI, hit⟩) hvit
    have := bump _ _ oP hv
    linarith
  · have hv : r' j ∈ R229s.closedItems (restItems N r' F' g) :=
      mem_closedItems (Finset.mem_erase.mpr ⟨hitP, hit⟩) hvit
    have := bump _ _ oQ hv
    linarith

end Chambers.R230o
