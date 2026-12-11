import Chambers.SixNet.Upper.Fan233o

/-! Round 233, Opus seat: 388(b)(1), `BridgePushSite`, PROVED. If no end of an edge with `F` on both sides has
three spokes, every vertex of the row is inside the region `R` of the given same-region `F` bridge; then `R` is all
the faces, and its closed deficit is 12, against the 5 of a good pair. -/

namespace Chambers.R233o
open Classical R205 R206 R229s R230s R231s R232s
variable {n c : ℕ} {N : Net n}

theorem mem_region_trans {r : Fin c → Fin n} {f0 g h : Tri n} (hg : g ∈ R188.regionFaces N r f0)
    (hgh : Relation.ReflTransGen (N.RegionAdj r) g h) : h ∈ R188.regionFaces N r f0 := by
  unfold R188.regionFaces at hg ⊢
  rw [Finset.mem_filter] at hg ⊢
  refine ⟨?_, hg.2.trans hgh⟩
  rcases hgh.cases_tail with rfl | ⟨_, -, hadj⟩
  · exact hg.1
  · exact List.mem_toFinset.mpr hadj.2.1

/-- A vertex with at most two spokes, one of them an edge with both faces in the region of `f0`, has all its
faces in that region. -/
theorem inside_of_two {r : Fin c → Fin n} (hr : N.IsRow r) {f0 : Tri n} {v w : Fin n}
    (hvw : Net.SuppEdge r v w) (h1 : N.faceOf v w ∈ R188.regionFaces N r f0)
    (h2 : N.faceOf w v ∈ R188.regionFaces N r f0)
    (htwo : ∀ z1 z2, Net.SuppEdge r v z1 → Net.SuppEdge r v z2 → z1 ≠ w → z2 ≠ w → z1 = z2) :
    ∀ g ∈ N.faces, v ∈ g.verts → g ∈ R188.regionFaces N r f0 := by
  intro g hg hvg
  have hdir := suppEdge_dir hr hvw
  set D := (linkOf N.faces v).length with hDdef
  have hD3 : 3 ≤ D := R224o.deg_ge_three (N := N) v
  have horb := R224o.link_orbit_spec hdir
  obtain ⟨z, hz, rfl⟩ := R232o.face_spoke hg hvg
  obtain ⟨i, hi, rfl⟩ := horb.2.2 z hz
  have hcase : (∀ t, 0 < t → t ≤ i → ¬ Net.SuppEdge r v ((N.succAt v)^[t] w)) ∨
      (∀ t, i < t → t ≤ D - 1 → ¬ Net.SuppEdge r v ((N.succAt v)^[t] w)) := by
    by_contra hc
    simp only [not_or, not_forall, not_not] at hc
    obtain ⟨⟨t1, a1, b1, s1⟩, ⟨t2, a2, b2, s2⟩⟩ := hc
    have e := htwo _ _ s1 s2 (R224o.iter_ne_self hdir a1 (by omega))
      (R224o.iter_ne_self hdir (by omega) (by omega))
    have := R224o.iter_inj_lt hdir (by omega) (by omega) e
    omega
  rcases hcase with hc | hc
  · have hch := fan_chain (r := r) hdir 0 i (fun t a b => hc t a (by omega))
    rw [Nat.zero_add] at hch
    exact mem_region_trans h1 hch
  · have hch := fan_chain (r := r) hdir i (D - 1 - i) (fun t a b => hc t a (by omega))
    rw [show i + (D - 1 - i) = D - 1 by omega, faceOf_last hdir] at hch
    exact mem_region_trans h2 (reach_symm hch)

/-- 388(b)(1): BridgePushSite. -/
theorem bridgePushSite (N : Net n) : BridgePushSite N := by
  intro h6 _ c r F hg hnb
  have hr := hg.1
  have hw := hr.2.2.2.1
  unfold R229o.NoFBridge at hnb
  push Not at hnb
  obtain ⟨a, b, hab, haF, hbF, heq⟩ := hnb
  by_contra hno
  have htwo : ∀ x y, Net.SuppEdge r x y → N.faceOf x y ∈ F → N.faceOf y x ∈ F →
      ∀ z1 z2, Net.SuppEdge r x z1 → Net.SuppEdge r x z2 → z1 ≠ y → z2 ≠ y → z1 = z2 := by
    intro x y hxy hx1 hx2 z1 z2 s1 s2 n1 n2
    by_contra h12
    exact hno (site_of_three h6 hr hxy hx1 hx2 s1 s2 n1 n2 h12)
  have hdir := suppEdge_dir hr.1 hab
  set R := R188.regionFaces N r (N.faceOf a b) with hR
  have hRF : ∀ g ∈ R, g ∈ F := by
    intro g hgR
    unfold R188.regionFaces at hgR
    exact (colour_reach hw (Finset.mem_filter.mp hgR).2).mp haF
  have hab1 : N.faceOf a b ∈ R := R230o.mem_regionFaces_self (N.faceOf_spec hdir).1
  have hab2 : N.faceOf b a ∈ R := by
    rw [heq]; exact R230o.mem_regionFaces_self (N.faceOf_spec (N.dirEdges_symm _ hdir)).1
  let Inside : Fin n → Prop := fun v => ∀ g ∈ N.faces, v ∈ g.verts → g ∈ R
  have hstep : ∀ u v, Net.SuppEdge r u v → Inside u → Inside v := by
    intro u v huv hu
    have hd := suppEdge_dir hr.1 huv
    have hd' := N.dirEdges_symm _ hd
    have m1 : N.faceOf u v ∈ R := hu _ (N.faceOf_spec hd).1
      (Tri.mem_verts_of_mem_dirEdges (N.faceOf_spec hd).2).1
    have m2 : N.faceOf v u ∈ R := hu _ (N.faceOf_spec hd').1
      (Tri.mem_verts_of_mem_dirEdges (N.faceOf_spec hd').2).2
    exact inside_of_two hr.1 ((R185.supp_symm r _ _).mp huv) m2 m1
      (htwo v u ((R185.supp_symm r _ _).mp huv) (hRF _ m2) (hRF _ m1))
  have hE : Equivalence (fun u v => Inside u ↔ Inside v) :=
    ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  have hrow := row_reach_of_steps r _ hE (fun i =>
    ⟨hstep _ _ ⟨i, hr.2.1 i, Or.inl ⟨rfl, rfl⟩⟩,
     hstep _ _ ((R185.supp_symm r _ _).mp ⟨i, hr.2.1 i, Or.inl ⟨rfl, rfl⟩⟩)⟩)
  have ha : Inside a := inside_of_two hr.1 hab hab1 hab2 (htwo a b hab haF hbF)
  obtain ⟨⟨i0, hi0⟩, -⟩ := support_endpoints r hab
  have hall : ∀ i, Inside (r i) := fun i => (hrow i0 i).mp (hi0 ▸ ha)
  -- every face is in `R`
  have hreach : ∀ g, Relation.ReflTransGen N.DualAdj (N.faceOf a b) g → g ∈ R := by
    intro g hd
    induction hd with
    | refl => exact hab1
    | tail _ hst ih =>
      obtain ⟨e, he, he'⟩ := hst.2.2
      by_cases hs : Net.SuppEdge r e.1 e.2
      · obtain ⟨⟨i, hi⟩, -⟩ := support_endpoints r hs
        exact hall i _ hst.2.1 (by rw [hi]; exact (Tri.mem_verts_of_mem_dirEdges he').2)
      · exact mem_region_trans ih (.single ⟨hst.1, hst.2.1, e, he, he', hs⟩)
  have hfaces : ∀ g ∈ N.faces, g ∈ R := fun g hgf =>
    hreach g (N.dual_connected (N.faceOf_spec hdir).1 hgf)
  have huniv : N.regionVerts r (N.faceOf a b) = Finset.univ := by
    ext v
    simp only [Net.regionVerts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    obtain ⟨g, hgf, hv⟩ := R231o.vertex_on_face N v
    have := hfaces g hgf
    unfold R R188.regionFaces at this
    exact ⟨g, (Finset.mem_filter.mp this).2, hv⟩
  have h5 := hg.2.1 _ haF
  rw [huniv, N.sum_deficit] at h5
  norm_num at h5

end Chambers.R233o
