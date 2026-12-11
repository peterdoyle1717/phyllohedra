import Chambers.SixNet.Upper.Region230s

namespace Chambers.R230s
open Classical R229s
variable {n c d : ℕ} {N : Net n}

/-- Equality of support preserves the closed face regions, including their labels. -/
theorem regionVerts_of_support_eq (r : Fin c → Fin n) (s : Fin d → Fin n)
    (he : ∀ a b, Net.SuppEdge s a b ↔ Net.SuppEdge r a b) (f : Tri n) :
    N.regionVerts s f = N.regionVerts r f := by
  ext v
  simp only [Net.regionVerts, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨g,hg,hv⟩
    exact ⟨g,region_reach_subsupport s r (fun a b h => (he a b).mpr h) hg,hv⟩
  · rintro ⟨g,hg,hv⟩
    exact ⟨g,region_reach_subsupport r s (fun a b h => (he a b).mp h) hg,hv⟩

/-- Moving representatives with equal support have exactly the same visited labels. -/
theorem visited_of_support_eq (r : Fin c → Fin n) (s : Fin d → Fin n)
    (hm : ∃ i, r i ≠ r (next i)) (hs : ∀ i, s i ≠ s (next i))
    (he : ∀ a b, Net.SuppEdge s a b ↔ Net.SuppEdge r a b) (v : Fin n) :
    (∃ i, s i = v) ↔ ∃ i, r i = v := by
  constructor
  · rintro ⟨i,hi⟩
    have h := (he (s i) (s (next i))).mp ⟨i,hs i,Or.inl ⟨rfl,rfl⟩⟩
    obtain ⟨j,-,h | h⟩ := h
    · exact ⟨j,h.1.trans hi⟩
    · exact ⟨next j,h.2.trans hi⟩
  · intro hv
    obtain ⟨j,hj,hjn⟩ := R200.visited_departure r hm v hv
    have h := (he v (r (next j))).mpr ⟨j,(fun h => hjn (h.symm.trans hj)),Or.inl ⟨hj,rfl⟩⟩
    obtain ⟨i,-,h | h⟩ := h
    · exact ⟨i,h.1⟩
    · exact ⟨next i,h.2⟩

/-- Light regions need only regional incidence connectivity, not the stronger tour order. -/
theorem regionLight_of_connected (hC : RegionDartsConnected N) : R229o.RegionLight N := by
  intro h6 hns c r hb hl hm f hf
  exact light_regions_of_regionWalk (regionWalk_of_connected hC) h6 ((noSuccess_iff h6).mpr hns) r hb hl f hf

/-- Once the unsigned item darts are reconstructed, the existing parity ledger
supplies precisely the good pair of the audited list. -/
theorem goodPairOfShortest_of_connected_and_realization
    (hC : RegionDartsConnected N) (hR : PairRealization N) : R229o.GoodPairOfShortest N := by
  intro h6 hns c w hb hl hm
  obtain ⟨F,hG,Q,hQ,hpar⟩ := parityPair_of_connected hC h6 ((noSuccess_iff h6).mpr hns) w hb hl
  obtain ⟨hr,hmove,hfaces,hcolour,hlight,hbudget,hcost⟩ := hG
  obtain ⟨d,s,hpair,hsupp,hlen⟩ := hR w F hr hmove hfaces hcolour
  have hv := visited_of_support_eq w s hmove hpair.2.1 hsupp
  refine ⟨d,s,F,⟨hpair,?_,?_,?_⟩,hv⟩
  · intro f hf
    rw [regionVerts_of_support_eq w s hsupp f]
    exact hlight f hf
  · have hsub : N.levelSet s (fun f => if f ∈ F then 1 else 0) 0 ⊆
        R223.sideInterior w (N.faces.toFinset \ F) := by
      intro v hv0
      obtain ⟨hoff,hlev⟩ := (Finset.mem_filter.mp hv0).2
      obtain ⟨f,hf,hvf⟩ := N.exists_face_of_vertex v
      have hfnot : f ∉ F := by
        intro hfF
        have h := hlev f hf hvf
        simp only [if_pos hfF] at h
        omega
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_,f,Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hf,hfnot⟩,hvf⟩
      intro i hi
      obtain ⟨j,hj⟩ := (hv v).mpr ⟨i,hi⟩
      exact hoff j hj
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => N.deficit_nonneg h6 v)
    exact hh.trans hbudget
  · rw [hlen]
    exact hcost

end Chambers.R230s
