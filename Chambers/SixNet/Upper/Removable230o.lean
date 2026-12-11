import Chambers.SixNet.Upper.Assembly230o

/-! Round 230, Opus seat: 385(b)(12)'s first step, two removable pieces, from the graph lemma `TwoNonCut`, the
connectedness of all items, the cost (5) and `LowF` (7). PROVED as a composition. -/

namespace Chambers.R230o
open Classical Chambers.R229o
variable {n c : ℕ} {N : Net n}

/-- All the items of a good pair form one connected set (the support is connected and every piece
has a vertex on it). -/
def ItemsConnected (N : Net n) : Prop :=
  N.SixNet → NoSuccess N → ∀ {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)), GoodPair N r F →
    R229s.ConnectedItems r (R229s.items N r F)

theorem mem_items_cases {r : Fin c → Fin n} {F : Finset (Tri n)} {a : R229s.Item n}
    (ha : a ∈ R229s.items N r F) : (∃ f ∈ F, a = Sum.inl (R188.regionFaces N r f)) ∨ ∃ e, a = Sum.inr e := by
  rcases Finset.mem_union.mp ha with h | h
  · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp h; exact Or.inl ⟨f, hf, rfl⟩
  · obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp h; exact Or.inr ⟨e, rfl⟩

/-- Open `F` lies in the closure of any item set holding every piece. -/
theorem openF_subset {r : Fin c → Fin n} {F : Finset (Tri n)} {I : Finset (R229s.Item n)}
    (hI : ∀ f ∈ F, (Sum.inl (R188.regionFaces N r f) : R229s.Item n) ∈ I) :
    N.levelSet r (fun f => if f ∈ F then 1 else 0) 1 ⊆ R229s.closedItems I := by
  intro v hv
  simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  obtain ⟨f, hf, hvf⟩ := N.exists_face_of_vertex v
  have h1 := hv.2 f hf hvf
  have hfF : f ∈ F := by by_contra h; simp [h] at h1
  exact mem_closedItems (hI f hfF) (piece_verts (mem_regionFaces_self hf) hvf)

/-- PROVED (composition): two removable pieces. There are at least two items (one piece alone would hold every
vertex with a face in `F` or on the row, at most 5, and `X°` at most 6, against the total 12); `TwoNonCut` gives two
removable items; neither is a wire, since its rest would hold all of open `F`, at least 7, against (5). -/
theorem removablePieces_of (hT2 : TwoNonCut n) (hIC : ItemsConnected N) (hC : GoodPairCostItems N)
    (hL : LowF N) : RemovablePieces N := by
  intro h6 hns c r F hgood hnf
  have hnn := Net.deficit_nonneg (N := N) h6
  have hI := hIC h6 hns r F hgood
  have hF7 := hL h6 hns r F hgood
  have hQ := hgood.1.2.2.2.1
  -- open `F` is nonempty
  obtain ⟨v0, hv0⟩ : (N.levelSet r (fun f => if f ∈ F then 1 else 0) 1).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hF7; omega
  have hv0' := hv0
  simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv0'
  obtain ⟨f0, hf0, hvf0⟩ := N.exists_face_of_vertex v0
  have hf0F : f0 ∈ F := by have := hv0'.2 f0 hf0 hvf0; by_contra h; simp [h] at this
  have hcard : 2 ≤ (R229s.items N r F).card := by
    by_contra hlt
    have hone : ∀ a ∈ R229s.items N r F, a = Sum.inl (R188.regionFaces N r f0) := by
      intro a ha
      have := Finset.card_le_one.mp (by omega) a ha _ (piece_mem_items hf0F)
      exact this
    have hcover : (Finset.univ : Finset (Fin n)) ⊆
        N.regionVerts r f0 ∪ N.levelSet r (fun f => if f ∈ F then 1 else 0) 0 := by
      intro v _
      by_cases hon : ∃ i, r i = v
      · obtain ⟨i, rfl⟩ := hon
        obtain ⟨it, hit, hv⟩ := row_vertex_item (F := F) hgood.1.1 hgood.1.2.1 i
        rw [hone it hit] at hv
        simp only [R229s.itemVerts] at hv
        obtain ⟨f, hf, hvf⟩ := Finset.mem_biUnion.mp hv
        exact Finset.mem_union_left _ (R229s.mem_regionVerts_of_face r f0 f hf hvf)
      · push Not at hon
        obtain ⟨f, hf, hvf⟩ := N.exists_face_of_vertex v
        by_cases hfF : f ∈ F
        · have hit := hone _ (piece_mem_items (r := r) hfF)
          have hf' : f ∈ R188.regionFaces N r f0 := by
            rw [← Sum.inl.inj hit]; exact mem_regionFaces_self hf
          exact Finset.mem_union_left _ (R229s.mem_regionVerts_of_face r f0 f hf' hvf)
        · refine Finset.mem_union_right _ ?_
          simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hon, fun g hg hvg => ?_⟩
          have := R180.winding_star_constant N r (fun f => if f ∈ F then 1 else 0) (fun a b hab => R180.winding_differences hQ hab) v hon hg hf
            hvg hvf
          simp only [hfF, if_false] at this
          exact this
    have h12 := N.sum_deficit
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcover fun v _ _ => hnn v
    have h2 := Finset.sum_union_inter (s₁ := N.regionVerts r f0)
      (s₂ := N.levelSet r (fun f => if f ∈ F then 1 else 0) 0) (f := N.deficit)
    have h3 : 0 ≤ ∑ v ∈ N.regionVerts r f0 ∩ N.levelSet r (fun f => if f ∈ F then 1 else 0) 0, N.deficit v :=
      Finset.sum_nonneg fun v _ => hnn v
    have h4 := hgood.2.1 f0 hf0F
    have h5 := hgood.2.2.1
    linarith
  obtain ⟨a, ha, b, hb, hab, hca, hcb⟩ := hT2 r _ hI hcard
  have piece : ∀ x ∈ R229s.items N r F, R229s.ConnectedItems r ((R229s.items N r F).erase x) →
      ∃ g ∈ F, x = Sum.inl (R188.regionFaces N r g) := by
    intro x hx hcx
    rcases mem_items_cases hx with h | ⟨e, rfl⟩
    · exact h
    · exfalso
      have hsub := openF_subset (N := N) (r := r) (F := F) (I := (R229s.items N r F).erase (Sum.inr e))
        fun f hf => Finset.mem_erase.mpr ⟨Sum.inl_ne_inr, piece_mem_items hf⟩
      have h5 := (hC h6 hns r F hgood).2 _ (Finset.erase_ssubset hx) hcx
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hnn v
      have : (7 : ℤ) ≤ 5 := hF7.trans (this.trans h5)
      omega
  obtain ⟨g, hg, rfl⟩ := piece a ha hca
  obtain ⟨g', hg', rfl⟩ := piece b hb hcb
  exact ⟨g, hg, g', hg', fun h => hab (by rw [h]), hca, hcb⟩

end Chambers.R230o
