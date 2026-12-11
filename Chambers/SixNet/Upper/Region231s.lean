import Chambers.SixNet.Upper.Orbit231s
import Chambers.SixNet.Upper.Pair230s

namespace Chambers.R231s
open Classical R205 R206 R229s R230s
variable {n c d : ℕ} {N : Net n}

/-- An omitted vertex has one winding value on its whole star; a single
incident face with value different from p therefore excludes p throughout. -/
theorem off_star_ne (s : Fin d → Fin n) (P : Tri n → ℤ) (hP : N.IsWinding s P)
    (p : ℤ) (v : Fin n) (hoff : ∀ i, s i ≠ v)
    (g : Tri n) (hg : g ∈ N.faces) (hvg : v ∈ g.verts) (hne : P g ≠ p) :
    ∀ h ∈ N.faces, v ∈ h.verts → P h ≠ p := by
  obtain ⟨l,hl,-⟩ := R180.winding_vertex_level hP v hoff
  have hall := (Finset.mem_filter.mp hl).2.2
  have hgl := hall g hg hvg
  intro h hh hvh hhp
  exact hne (hgl.trans ((hall h hh hvh).symm.trans hhp))

/-- Item 386(b)(1), without an Euler or face count. The scan's winding
invariant propagates around the original row, including vertices outside the orbit. -/
theorem regionSuccessorOrbit (N : Net n) : RegionSuccessorOrbit N := by
  intro c r hr hm f hf seed target
  obtain ⟨d,s,hdpos,hs,hd,hi,hnext,himage⟩ := regional_orbit_row r hr f seed
  obtain ⟨P,hP⟩ := R209.integer_winding N s hs
  have hconst := regional_constant r s (R221o.sub_support hd) P hP f
  have hpred : ∀ v, (∃ i, s i = v) → ∃ a, ∃ i, s i = a ∧ s (next i) = v := by
    rintro v ⟨i,hi⟩
    obtain ⟨j,hj⟩ := (Finite.surjective_of_injective SixNetLower.next_injective) i
    exact ⟨s j,j,rfl,by rw [hj]; exact hi⟩
  have hseed : ∃ i, s i = seed.val.1 ∧ s (next i) = seed.val.2 := by
    exact (himage _ _).mpr ⟨0,rfl⟩
  obtain ⟨j0,hj0⟩ : ∃ j, r j = seed.val.1 := by
    obtain ⟨j,-,h | h⟩ := seed.property.1
    · exact ⟨j,h.1⟩
    · exact ⟨next j,h.2⟩
  have go : ∀ m, (∃ i, s i = r (next^[m] j0)) ∨
      (∀ g ∈ N.faces, r (next^[m] j0) ∈ g.verts → P g ≠ P f) := by
    intro m
    induction m with
    | zero =>
      obtain ⟨i,hi,-⟩ := hseed
      exact Or.inl ⟨i,hi.trans hj0.symm⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      let v := r (next^[m] j0)
      let w := r (next (next^[m] j0))
      change (∃ i, s i = w) ∨ (∀ g ∈ N.faces, w ∈ g.verts → P g ≠ P f)
      by_cases hvw : v = w
      · simpa only [← hvw] using ih
      by_cases hw : ∃ i, s i = w
      · exact Or.inl hw
      have hoff : ∀ i, s i ≠ w := fun i hi => hw ⟨i,hi⟩
      have he : Net.SuppEdge r v w := ⟨next^[m] j0,hvw,Or.inl ⟨rfl,rfl⟩⟩
      have hE := suppEdge_dir hr he
      have hg := N.faceOf_spec hE
      have hvg := (Tri.mem_verts_of_mem_dirEdges hg.2).1
      have hwg := (Tri.mem_verts_of_mem_dirEdges hg.2).2
      have hne : P (N.faceOf v w) ≠ P f := by
        rcases ih with hv | hv
        · obtain ⟨a,i,hia,hiv⟩ := hpred v hv
          have hstar := regional_star_at r hr f s hd hnext P hP a v ⟨i,hia,hiv⟩ w he
          intro hp
          have hL := (hstar.2.2 _ hg.1 hvg).mp hp
          obtain ⟨j,hjw,-⟩ := hstar.2.1 hL
          exact hw ⟨j,hjw⟩
        · exact hv _ hg.1 hvg
      exact Or.inr (off_star_ne s P hP (P f) w hoff _ hg.1 hwg hne)
  have hold : ∀ j, (∃ i, s i = r j) ∨
      (∀ g ∈ N.faces, r j ∈ g.verts → P g ≠ P f) := by
    intro j
    obtain ⟨m,hm⟩ := R194.next_reaches j0 j
    simpa only [hm] using go m
  have htargetL : N.faceOf target.val.2 target.val.1 ∈ R188.regionFaces N r f := by
    have he := suppEdge_dir hr target.property.1
    simpa only [Finset.mem_sdiff,List.mem_toFinset,
      (N.faceOf_spec (N.dirEdges_symm _ he)).1,true_and,not_not] using target.property.2
  have htargetVisited : ∃ i, s i = target.val.1 := by
    obtain ⟨j,hj⟩ : ∃ j, r j = target.val.1 := by
      obtain ⟨j,-,h | h⟩ := target.property.1
      · exact ⟨j,h.1⟩
      · exact ⟨next j,h.2⟩
    rcases hold j with hv | hoff
    · exact ⟨hv.choose,hv.choose_spec.trans hj⟩
    · have he := N.dirEdges_symm _ (suppEdge_dir hr target.property.1)
      have hg := N.faceOf_spec he
      have hv := (Tri.mem_verts_of_mem_dirEdges hg.2).2
      exact (hoff _ hg.1 (hj ▸ hv) (hconst _ htargetL)).elim
  obtain ⟨a,i,hia,hit⟩ := hpred _ htargetVisited
  have hstar := regional_star_at r hr f s hd hnext P hP a target.val.1 ⟨i,hia,hit⟩
    target.val.2 target.property.1
  obtain ⟨j,hj,hjn⟩ := hstar.1 htargetL
  obtain ⟨k,hk⟩ := (himage _ _).mp ⟨j,hj,hjn⟩
  exact ⟨k,hk⟩

/-- The weaker incidence target now has no open premise. -/
theorem regionDartsConnected (N : Net n) : RegionDartsConnected N :=
  regionDartsConnected_of_orbit (regionSuccessorOrbit N)

/-- The actual regional contour, including its installed corner order. -/
theorem regionContour (N : Net n) : R230s.RegionContour N :=
  regionContour_of_orbit (regionSuccessorOrbit N)

/-- Light closed regions of a shortest row, with no topological premise. -/
theorem regionLight (N : Net n) : R229o.RegionLight N :=
  regionLight_of_connected (regionDartsConnected N)

end Chambers.R231s
