import Chambers.SixNet.Upper.Region229

namespace Chambers.R229s
open Classical R205 R206
variable {n c d : ℕ} {N : Net n}

/-- Euler reconstruction on the stack's existing contour-dart type. -/
theorem dart_row_of_balanced_connected (r : Fin c → Fin n) (F : Finset (Tri n))
    (hr : N.IsRow r) (seed : Dart N r F)
    (hbal : ∀ v, (Finset.univ.filter fun e : Dart N r F => e.val.1 = v).card =
      (Finset.univ.filter fun e : Dart N r F => e.val.2 = v).card)
    (hconn : ∀ i j : Dart N r F, Relation.EqvGen (fun a b : Dart N r F => a.val.2 = b.val.1) i j) :
    ∃ (d : ℕ) (s : Fin d → Fin n), 0 < d ∧ N.IsRow s ∧ DartCounts N r F s ∧
      Net.rowLen s = Fintype.card (Dart N r F) := by
  obtain ⟨d, s, e, hd, hs, hm, hp, hl, -⟩ := euler_row N
    (fun e : Dart N r F => e.val.1) (fun e => e.val.2) seed
    (fun e => suppEdge_dir hr e.property.1) hbal hconn
  have hpair : ∀ i, (s i, s (next i)) = (e i).val := fun i => Prod.ext (hp i).1 (hp i).2
  have hi : Function.Injective (fun i => (s i, s (next i))) := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    exact (hpair i).symm.trans (hij.trans (hpair j))
  have hc : ∀ a b, ContourDart N r F a b ↔ ∃ i, (s i, s (next i)) = (a,b) := by
    intro a b
    constructor
    · intro h
      let x : Dart N r F := ⟨(a,b),h⟩
      exact ⟨e.symm x, (hpair _).trans (congrArg Subtype.val (e.apply_symm_apply x))⟩
    · rintro ⟨i, hi⟩
      have h := (e i).property
      have heq := (hpair i).symm.trans hi
      rw [heq] at h
      exact h
  exact ⟨d, s, hd, hs, dartCounts_of_enumeration r F s hm hi hc, hl⟩

/-- Region darts give the required indicator current even though the old row
need not have that indicator current. -/
theorem region_dart_winding (r : Fin c → Fin n) (hr : N.IsRow r)
    (f : Tri n) (s : Fin d → Fin n)
    (hD : DartCounts N r (N.faces.toFinset \ R188.regionFaces N r f) s) :
    N.IsWinding s (fun g => if g ∈ N.faces.toFinset \ R188.regionFaces N r f then 1 else 0) := by
  let F := N.faces.toFinset \ R188.regionFaces N r f
  have hs : N.IsRow s := fun i => Or.inr (suppEdge_dir hr (dart_of_count hD i).1)
  apply R180.winding_of_differences hs
  intro a b he
  rw [R194.chain_counts]
  have hab : (a,b) ∈ dirEdges N.faces := he
  have hba : (b,a) ∈ dirEdges N.faces := N.dirEdges_symm _ he
  rw [hD.2 a b, hD.2 b a]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  change (if N.faceOf a b ∈ F then (1 : ℤ) else 0) - (if N.faceOf b a ∈ F then 1 else 0) =
    (if ContourDart N r F a b then 1 else 0) - (if ContourDart N r F b a then 1 else 0)
  have ha : N.faceOf a b ∈ N.faces.toFinset := List.mem_toFinset.mpr (N.faceOf_spec hab).1
  have hb : N.faceOf b a ∈ N.faces.toFinset := List.mem_toFinset.mpr (N.faceOf_spec hba).1
  by_cases hsup : Net.SuppEdge r a b
  · have hsup' := (R185.supp_symm r a b).mp hsup
    by_cases h1 : N.faceOf a b ∈ F <;> by_cases h2 : N.faceOf b a ∈ F <;>
      simp [ContourDart, hsup, hsup', h1, h2]
  · have hn : ¬ Net.SuppEdge r b a := fun h => hsup ((R185.supp_symm r b a).mp h)
    have heq : (N.faceOf a b ∈ R188.regionFaces N r f ↔
        N.faceOf b a ∈ R188.regionFaces N r f) := by
      by_contra h
      exact hsup (R191.region_boundary_support r f he h)
    have hF : (N.faceOf a b ∈ F ↔ N.faceOf b a ∈ F) := by
      simp only [F, Finset.mem_sdiff, ha, hb, true_and]
      exact not_congr heq
    by_cases h1 : N.faceOf a b ∈ F
    · have h2 := hF.mp h1
      simp [h1, h2, ContourDart, hsup, hn]
    · have h2 : N.faceOf b a ∉ F := fun h => h1 (hF.mpr h)
      simp [h1, h2, ContourDart, hsup, hn]

/-- A complete Euler enumeration of region darts satisfies ContourData. -/
theorem region_dart_contourData (r : Fin c → Fin n) (hr : N.IsRow r)
    (f : Tri n) (hf : f ∈ N.faces) (s : Fin d → Fin n)
    (hD : DartCounts N r (N.faces.toFinset \ R188.regionFaces N r f) s) :
    R203.ContourData N s (N.faces.toFinset \ R188.regionFaces N r f) := by
  have hsub := R221o.sub_support (fun i => dart_of_count hD i)
  apply region_contourData r f hf s hsub (region_dart_winding r hr f s hD)
  intro a b hs
  obtain ⟨i, _, h | h⟩ := hs
  · have hd := dart_of_count hD i
    have he := suppEdge_dir hr hd.1
    right
    have hn := hd.2
    rw [h.1, h.2] at he hn
    simpa only [Finset.mem_sdiff, List.mem_toFinset, (N.faceOf_spec (N.dirEdges_symm _ he)).1,
      true_and, not_not] using hn
  · have hd := dart_of_count hD i
    have he := suppEdge_dir hr hd.1
    left
    have hn := hd.2
    rw [h.1, h.2] at he hn
    simpa only [Finset.mem_sdiff, List.mem_toFinset, (N.faceOf_spec (N.dirEdges_symm _ he)).1,
      true_and, not_not] using hn
/-- Exact boundary labels follow from the indicator winding: an omitted old
region label would have its whole star in that region, hence an omitted dart. -/
theorem region_dart_image (r : Fin c → Fin n) (hr : N.IsRow r)
    (hm : ∃ i, r i ≠ r (next i)) (f : Tri n) (hf : f ∈ N.faces)
    (s : Fin d → Fin n)
    (hD : DartCounts N r (N.faces.toFinset \ R188.regionFaces N r f) s) :
    Finset.univ.image s = N.regionVerts r f ∩ Finset.univ.image r := by
  let F := N.faces.toFinset \ R188.regionFaces N r f
  let P : Tri n → ℤ := fun g => if g ∈ F then 1 else 0
  have hw := region_dart_winding r hr f s hD
  ext v
  constructor
  · intro hv
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hv
    have hd := dart_of_count hD i
    have he := suppEdge_dir hr hd.1
    have hg := N.faceOf_spec (N.dirEdges_symm _ he)
    have hgR : N.faceOf (s (next i)) (s i) ∈ R188.regionFaces N r f := by
      simpa only [Finset.mem_sdiff, List.mem_toFinset, hg.1, true_and, not_not] using hd.2
    have hvR := mem_regionVerts_of_face r f _ hgR (Tri.mem_verts_of_mem_dirEdges hg.2).2
    rw [hi] at hvR
    refine Finset.mem_inter.mpr ⟨hvR, ?_⟩
    obtain ⟨j, -, h | h⟩ := hd.1
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.1.trans hi⟩
    · exact Finset.mem_image.mpr ⟨next j, Finset.mem_univ _, h.2.trans hi⟩
  · intro hv
    obtain ⟨hvR, hvold⟩ := Finset.mem_inter.mp hv
    by_contra hn
    have hoff : ∀ i, s i ≠ v := by
      intro i hi
      exact hn (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    obtain ⟨g, hfg, hvg⟩ := (Finset.mem_filter.mp hvR).2
    have hg : g ∈ N.faces := by
      cases hfg with
      | refl => exact hf
      | tail _ h => exact h.2.1
    have hgR : g ∈ R188.regionFaces N r f := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hg, hfg⟩
    have hgF : g ∉ F := fun h => (Finset.mem_sdiff.mp h).2 hgR
    obtain ⟨l, hl, -⟩ := R180.winding_vertex_level hw v hoff
    have hl0 : l = 0 := by
      have hz := (Finset.mem_filter.mp hl).2.2 g hg hvg
      simpa only [show g ∉ N.faces.toFinset \ R188.regionFaces N r f from hgF, if_neg] using hz.symm
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hvold
    obtain ⟨j, hj, hjn⟩ := R200.visited_departure r hm v ⟨i, hi⟩
    have hsupp : Net.SuppEdge r v (r (next j)) :=
      ⟨j, fun h => hjn (h.symm.trans hj), Or.inl ⟨hj, rfl⟩⟩
    have he := suppEdge_dir hr hsupp
    have hx := N.faceOf_spec (N.dirEdges_symm _ he)
    have hz := (Finset.mem_filter.mp hl).2.2 _ hx.1 (Tri.mem_verts_of_mem_dirEdges hx.2).2
    have hnot : N.faceOf (r (next j)) v ∉ F := by
      intro ht
      change (if N.faceOf (r (next j)) v ∈ F then (1 : ℤ) else 0) = l at hz
      rw [if_pos ht, hl0] at hz
      omega
    obtain ⟨k, hk, -⟩ := exists_of_dart hD ⟨hsupp, hnot⟩
    exact hoff k hk

end Chambers.R229s
