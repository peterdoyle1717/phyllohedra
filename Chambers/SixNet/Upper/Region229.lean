import Chambers.SixNet.Upper.Balance186
import Chambers.SixNet.Upper.Euler229
import Chambers.SixNet.Upper.First223

namespace Chambers.R229s
open Classical
variable {n c d : ℕ} {N : Net n}

/-- The named contradiction hypothesis; pauses are allowed. -/
def NoSuccess (N : Net n) : Prop :=
  ∀ (c : ℕ) (r : Fin c → Fin n) (F : Finset (Tri n)), N.Balanced r →
    (Net.rowLen r : ℕ∞) = N.balLen → ¬ R203.ContourData N r F

/-- The named hypothesis is exactly failure of RouteContour on a six-net. -/
theorem noSuccess_iff (h6 : N.SixNet) : NoSuccess N ↔ ¬ R203.RouteContour N := by
  constructor
  · intro hns hR
    obtain ⟨c, r, F, hb, hl, -, hC⟩ := hR h6
    exact hns c r F hb hl hC
  · intro hnot c r F hb hl hC
    obtain ⟨d, s, hA⟩ := R221o.contourOrbit_general r F hb.1 (R205.exists_move_of_balanced hb) hC
    obtain ⟨-, -, -, -, hCs, hlen, hbs⟩ :=
      R205.dartCounts_facts hb.1 (R205.exists_move_of_balanced hb) hC hA.1
    have hbal := hbs hb
    have hls : (Net.rowLen s : ℕ∞) = N.balLen := by
      apply le_antisymm _ (R180.balLen_le_rowLen hbal)
      calc
        (Net.rowLen s : ℕ∞) ≤ (Net.rowLen r : ℕ∞) := by exact_mod_cast hlen
        _ = N.balLen := hl
    exact hnot (fun _ => ⟨d, s, F, hbal, hls, hA.1.1, hCs⟩)

/-- An old support region stays connected after support edges are removed. -/
theorem region_reach_subsupport (r : Fin c → Fin n) (s : Fin d → Fin n)
    (hsub : ∀ a b, Net.SuppEdge s a b → Net.SuppEdge r a b)
    {f g : Tri n} (hfg : Relation.ReflTransGen (N.RegionAdj r) f g) :
    Relation.ReflTransGen (N.RegionAdj s) f g := by
  apply Relation.ReflTransGen.mono ?_ hfg
  rintro x y ⟨hx, hy, e, he, he', hn⟩
  exact ⟨hx, hy, e, he, he', fun h => hn (hsub _ _ h)⟩

/-- Once the boundary current is constructed, its region clauses are automatic. -/
theorem region_contourData (r : Fin c → Fin n) (f : Tri n) (hf : f ∈ N.faces)
    (s : Fin d → Fin n)
    (hsub : ∀ a b, Net.SuppEdge s a b → Net.SuppEdge r a b)
    (hw : N.IsWinding s (fun g => if g ∈ N.faces.toFinset \ R188.regionFaces N r f then 1 else 0))
    (hedge : ∀ a b, Net.SuppEdge s a b →
      N.faceOf a b ∈ R188.regionFaces N r f ∨ N.faceOf b a ∈ R188.regionFaces N r f) :
    R203.ContourData N s (N.faces.toFinset \ R188.regionFaces N r f) := by
  let U := R188.regionFaces N r f
  have hself : f ∈ U := R188.mem_regionFaces_self N r hf
  refine ⟨fun g hg => List.mem_toFinset.mp (Finset.mem_sdiff.mp hg).1,
    ⟨f, hf, fun h => (Finset.mem_sdiff.mp h).2 hself⟩, hw, ?_, ?_⟩
  · intro a ha b hb hna hnb
    have hUa : a ∈ U := by simpa [ha] using hna
    have hUb : b ∈ U := by simpa [hb] using hnb
    have hfa := (Finset.mem_filter.mp hUa).2
    have hfb := (Finset.mem_filter.mp hUb).2
    exact region_reach_subsupport r s hsub ((R194.region_symm r hfa).trans hfb)
  · intro a b hab
    rcases hedge a b hab with h | h
    · exact Or.inl (fun ht => (Finset.mem_sdiff.mp ht).2 h)
    · exact Or.inr (fun ht => (Finset.mem_sdiff.mp ht).2 h)

/-- A region face incident with a label places it in the closed region. -/
theorem mem_regionVerts_of_face (r : Fin c → Fin n) (f g : Tri n)
    (hg : g ∈ R188.regionFaces N r f) {v : Fin n} (hv : v ∈ g.verts) :
    v ∈ N.regionVerts r f := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, (Finset.mem_filter.mp hg).2, hv⟩

/-- The heavy-region balance lemma. Boundary construction is kept separate:
its exact obligation is to retain old visited labels incident with the region. -/
theorem region_boundary_balanced (h6 : N.SixNet) (r : Fin c → Fin n)
    (hb : N.Balanced r) (f : Tri n) (hf : f ∈ N.faces)
    (s : Fin d → Fin n) (hs : N.IsRow s)
    (hw : N.IsWinding s (fun g => if g ∈ N.faces.toFinset \ R188.regionFaces N r f then 1 else 0))
    (hkeep : ∀ v ∈ N.regionVerts r f, (∃ i, r i = v) → ∃ j, s j = v)
    (hmass : 6 ≤ ∑ v ∈ N.regionVerts r f, N.deficit v) : N.Balanced s := by
  let F := N.faces.toFinset \ R188.regionFaces N r f
  let P : Tri n → ℤ := fun g => if g ∈ F then 1 else 0
  obtain ⟨Q, hQ, hbudget⟩ := hb.2
  have hzero : N.levelSet s P 0 ⊆ N.levelSet r Q (Q f) := by
    intro v hv
    obtain ⟨hoff, hall⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨g, hg, hvg⟩ := N.exists_face_of_vertex v
    have hgR : g ∈ R188.regionFaces N r f := by
      have hz := hall g hg hvg
      by_contra hn
      have hF : g ∈ F := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hg, hn⟩
      simp [P, hF] at hz
    have hvR := mem_regionVerts_of_face r f g hgR hvg
    have hro : ∀ i, r i ≠ v := by
      intro i hi
      obtain ⟨j, hj⟩ := hkeep v hvR ⟨i, hi⟩
      exact hoff j hj
    obtain ⟨l, hl, -⟩ := R180.winding_vertex_level hQ v hro
    have hfg := R184.winding_region hQ (Finset.mem_filter.mp hgR).2
    have hlQ : l = Q f := ((Finset.mem_filter.mp hl).2.2 g hg hvg).symm.trans hfg.symm
    simpa only [hlQ] using hl
  have hone : N.levelSet s P 1 ⊆ Finset.univ \ N.regionVerts r f := by
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hvR
    obtain ⟨g, hfg, hvg⟩ := (Finset.mem_filter.mp hvR).2
    have hg : g ∈ N.faces := by
      cases hfg with
      | refl => exact hf
      | tail _ h => exact h.2.1
    have hgR : g ∈ R188.regionFaces N r f := by
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hg, hfg⟩
    have hnot : g ∉ F := fun h => (Finset.mem_sdiff.mp h).2 hgR
    have hz := (Finset.mem_filter.mp hv).2.2 g hg hvg
    simp [P, hnot] at hz
  have h0 : (∑ v ∈ N.levelSet s P 0, N.deficit v) ≤ 6 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hzero (fun v _ _ => N.deficit_nonneg h6 v)).trans (hbudget _)
  have hcomp : (∑ v ∈ Finset.univ \ N.regionVerts r f, N.deficit v) ≤ 6 := by
    have ht := Finset.sum_sdiff (f := N.deficit) (Finset.subset_univ (N.regionVerts r f))
    rw [N.sum_deficit] at ht
    omega
  have h1 : (∑ v ∈ N.levelSet s P 1, N.deficit v) ≤ 6 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hone (fun v _ _ => N.deficit_nonneg h6 v)).trans hcomp
  refine ⟨hs, P, hw, fun l => ?_⟩
  by_cases hl0 : l = 0
  · subst l; exact h0
  by_cases hl1 : l = 1
  · subst l; exact h1
  have hem : N.levelSet s P l = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨g, hg, hvg⟩ := N.exists_face_of_vertex v
    have hz := (Finset.mem_filter.mp hv).2.2 g hg hvg
    by_cases hgF : g ∈ F
    · exact hl1 (hz.symm.trans (by simp [P, hgF]))
    · exact hl0 (hz.symm.trans (by simp [P, hgF]))
  simp [hem]

/-- Under no success, any constructed region boundary forces its old closed
region to have deficit at most five. -/
theorem region_closed_light (h6 : N.SixNet) (hns : NoSuccess N)
    (r : Fin c → Fin n) (hb : N.Balanced r)
    (hl : (Net.rowLen r : ℕ∞) = N.balLen) (f : Tri n) (hf : f ∈ N.faces)
    (s : Fin d → Fin n) (hs : N.IsRow s)
    (hC : R203.ContourData N s (N.faces.toFinset \ R188.regionFaces N r f))
    (hkeep : ∀ v ∈ N.regionVerts r f, (∃ i, r i = v) → ∃ j, s j = v)
    (hlen : Net.rowLen s ≤ Net.rowLen r) :
    (∑ v ∈ N.regionVerts r f, N.deficit v) ≤ 5 := by
  by_contra hn
  have hm : 6 ≤ ∑ v ∈ N.regionVerts r f, N.deficit v := by omega
  have hbs := region_boundary_balanced h6 r hb f hf s hs hC.2.2.1 hkeep hm
  have hls : (Net.rowLen s : ℕ∞) = N.balLen := by
    apply le_antisymm _ (R180.balLen_le_rowLen hbs)
    calc
      (Net.rowLen s : ℕ∞) ≤ (Net.rowLen r : ℕ∞) := by exact_mod_cast hlen
      _ = N.balLen := hl
  exact hns d s _ hbs hls hC
end Chambers.R229s
