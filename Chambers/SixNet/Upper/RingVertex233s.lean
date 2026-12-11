import Chambers.SixNet.Upper.RingBasics233s

namespace Chambers.R233s
open Classical R205 R206 R229s R230s R231s R232s
variable {n c : ℕ} {N : Net n}

theorem region_X (r : Fin c → Fin n) (F : Finset (Tri n))
    (hw : N.IsWinding r (fun f => if f ∈ F then 1 else 0))
    {f g : Tri n} (hf : f ∉ F) (hg : g ∈ R188.regionFaces N r f) : g ∉ F := by
  have hh := R184.winding_region hw (Finset.mem_filter.mp hg).2
  intro hgF
  simp only [if_neg hf,if_pos hgF] at hh
  omega

theorem region_boundary_X (r : Fin c → Fin n) (F : Finset (Tri n))
    (hr : R229o.PairRow N r F) (hm : ∃ i, r i ≠ r (next i))
    (f : Tri n) (hf : f ∈ N.faces) (hfX : f ∉ F) :
    ∃ i, ∃ h ∈ N.faces, r i ∈ h.verts ∧ h ∉ F ∧
      R188.regionFaces N r h = R188.regionFaces N r f := by
  obtain ⟨seed⟩ := region_darts_nonempty r hr.1 hm f hf
  have he := suppEdge_dir hr.1 seed.property.1
  have hh := N.faceOf_spec (N.dirEdges_symm _ he)
  have hR : N.faceOf seed.val.2 seed.val.1 ∈ R188.regionFaces N r f := by
    simpa only [Finset.mem_sdiff,List.mem_toFinset,hh.1,true_and,not_not] using seed.property.2
  obtain ⟨i,hi⟩ := (support_endpoints r seed.property.1).1
  refine ⟨i,_,hh.1,?_,region_X r F hr.2.2.2.1 hfX hR,
    R194o.regionFaces_eq_of_mem r hR⟩
  rw [hi]
  exact (Tri.mem_verts_of_mem_dirEdges hh.2).2

theorem edge_has_X (r : Fin c → Fin n) (hr : N.IsRow r) (F : Finset (Tri n))
    (hnoFF : ∀ a b, Net.SuppEdge r a b → N.faceOf a b ∉ F ∨ N.faceOf b a ∉ F)
    {a b : Fin n} (hab : Net.SuppEdge r a b) :
    ∃ f ∈ N.faces, a ∈ f.verts ∧ b ∈ f.verts ∧ f ∉ F := by
  have he := suppEdge_dir hr hab
  rcases hnoFF a b hab with h | h
  · have hs := N.faceOf_spec he
    exact ⟨_,hs.1,(Tri.mem_verts_of_mem_dirEdges hs.2).1,
      (Tri.mem_verts_of_mem_dirEdges hs.2).2,h⟩
  · have hs := N.faceOf_spec (N.dirEdges_symm _ he)
    exact ⟨_,hs.1,(Tri.mem_verts_of_mem_dirEdges hs.2).2,
      (Tri.mem_verts_of_mem_dirEdges hs.2).1,h⟩

theorem ring_mixed_vertex (r : Fin c → Fin n) (F : Finset (Tri n))
    (hr : R229o.PairRow N r F) (hm : ∃ i, r i ≠ r (next i))
    (hnoFF : ∀ a b, Net.SuppEdge r a b → N.faceOf a b ∉ F ∨ N.faceOf b a ∉ F)
    (hX : ∃ f ∈ N.faces, ∃ g ∈ N.faces, f ∉ F ∧ g ∉ F ∧
      ¬ Relation.ReflTransGen (N.RegionAdj r) f g) :
    ∃ i, ∃ f ∈ N.faces, ∃ g ∈ N.faces,
      r i ∈ f.verts ∧ r i ∈ g.verts ∧ f ∉ F ∧ g ∉ F ∧
      R188.regionFaces N r f ≠ R188.regionFaces N r g := by
  by_contra hn
  have local_same : ∀ i, ∀ f ∈ N.faces, ∀ g ∈ N.faces,
      r i ∈ f.verts → r i ∈ g.verts → f ∉ F → g ∉ F →
      R188.regionFaces N r f = R188.regionFaces N r g := by
    intro i f hf g hg hvf hvg hfX hgX
    by_contra hne
    exact hn ⟨i,f,hf,g,hg,hvf,hvg,hfX,hgX,hne⟩
  obtain ⟨f,hf,g,hg,hfX,hgX,hfg⟩ := hX
  obtain ⟨i,h,hH,hih,hhX,hhR⟩ := region_boundary_X r F hr hm f hf hfX
  obtain ⟨j,k,hK,hjk,hkX,hkR⟩ := region_boundary_X r F hr hm g hg hgX
  let Q : Fin n → Prop := fun v => ∀ t ∈ N.faces, v ∈ t.verts → t ∉ F →
    R188.regionFaces N r t = R188.regionFaces N r f
  have hQi : Q (r i) := by
    intro t ht hit htX
    exact (local_same i t ht h hH hit hih htX hhX).trans hhR
  have hstep : ∀ l, Q (r l) ↔ Q (r (next l)) := by
    intro l
    have hs : Net.SuppEdge r (r l) (r (next l)) := ⟨l,hr.2.1 l,Or.inl ⟨rfl,rfl⟩⟩
    obtain ⟨t,ht,hlt,hnlt,htX⟩ := edge_has_X r hr.1 F hnoFF hs
    constructor
    · intro hQ u hu hlu huX
      exact (local_same (next l) u hu t ht hlu hnlt huX htX).trans (hQ t ht hlt htX)
    · intro hQ u hu hlu huX
      exact (local_same l u hu t ht hlu hlt huX htX).trans (hQ t ht hnlt htX)
  have heq : Q (r i) ↔ Q (r j) :=
    row_reach_of_steps r (fun u v => Q u ↔ Q v)
      ⟨fun _ => Iff.rfl,fun h => h.symm,fun h k => h.trans k⟩ hstep i j
  have hgf : R188.regionFaces N r g = R188.regionFaces N r f :=
    hkR.symm.trans (heq.mp hQi k hK hjk hkX)
  have hgR := R188.mem_regionFaces_self N r hg
  rw [hgf] at hgR
  exact hfg (Finset.mem_filter.mp hgR).2

end Chambers.R233s
