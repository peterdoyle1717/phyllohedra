import Chambers.SixNet.Upper.Pair231s
import Chambers.SixNet.Upper.Targets230o

namespace Chambers.R231s
open Classical R205 R206 R229s R230s
variable {n c d : ℕ} {N : Net n}

/-- Shrinking F while keeping the old support vertices cannot enlarge open F. -/
theorem push_openF_subset (r : Fin c → Fin n) (s : Fin d → Fin n)
    (F F' : Finset (Tri n)) (hsub : F' ⊆ F)
    (hkeep : ∀ v, (∃ i, r i = v) → ∃ i, s i = v) :
    N.levelSet s (fun f => if f ∈ F' then 1 else 0) 1 ⊆
      N.levelSet r (fun f => if f ∈ F then 1 else 0) 1 := by
  intro v hv
  obtain ⟨hoff,hall⟩ := (Finset.mem_filter.mp hv).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj⟩ := hkeep v ⟨i,hi⟩
    exact hoff j hj
  · intro f hf hvf
    have hh := hall f hf hvf
    have hm : f ∈ F' := by by_contra hn; simp [hn] at hh
    simp [hsub hm]

/-- If every vertex of each removed face is on the new row, no removed face
can occur at a newly open X vertex. Together with vertex retention this bounds X. -/
theorem push_openX_subset (r : Fin c → Fin n) (s : Fin d → Fin n)
    (F F' : Finset (Tri n))
    (hkeep : ∀ v, (∃ i, r i = v) → ∃ i, s i = v)
    (hremoved : ∀ f ∈ F \ F', ∀ v ∈ f.verts, ∃ i, s i = v) :
    N.levelSet s (fun f => if f ∈ F' then 1 else 0) 0 ⊆
      N.levelSet r (fun f => if f ∈ F then 1 else 0) 0 := by
  intro v hv
  obtain ⟨hoff,hall⟩ := (Finset.mem_filter.mp hv).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj⟩ := hkeep v ⟨i,hi⟩
    exact hoff j hj
  · intro f hf hvf
    have hh := hall f hf hvf
    have hn : f ∉ F' := by intro hm; simp [hm] at hh
    have hnF : f ∉ F := by
      intro hfF
      obtain ⟨j,hj⟩ := hremoved f (Finset.mem_sdiff.mpr ⟨hfF,hn⟩) v hvf
      exact hoff j hj
    simp [hnF]

/-- An indicator winding is constant in colour across a non-support adjacency. -/
theorem pair_colour_adj (s : Fin d → Fin n) (F : Finset (Tri n))
    (hw : N.IsWinding s (fun f => if f ∈ F then 1 else 0)) :
    ∀ f g, N.RegionAdj s f g → (f ∈ F ↔ g ∈ F) := by
  intro f g hfg
  have hh := R184.winding_region_adj hw hfg
  by_cases hf : f ∈ F <;> by_cases hg : g ∈ F <;> simp_all

/-- Retain every old edge incident with a new F face. Then new F regions
cannot join old regions. This is the exact edge condition needed by the ledger. -/
theorem push_regionVerts_subset (r : Fin c → Fin n) (s : Fin d → Fin n)
    (F' : Finset (Tri n)) (hw : N.IsWinding s (fun f => if f ∈ F' then 1 else 0))
    (hretain : ∀ a b, Net.SuppEdge r a b → N.faceOf a b ∈ F' → Net.SuppEdge s a b)
    (f : Tri n) (hf : f ∈ F') : N.regionVerts s f ⊆ N.regionVerts r f := by
  have hcol := pair_colour_adj s F' hw
  have hpath : ∀ g, Relation.ReflTransGen (N.RegionAdj s) f g →
      Relation.ReflTransGen (N.RegionAdj r) f g := by
    intro g hg
    induction hg with
    | refl => exact .refl
    | @tail g h hfg hgh ih =>
      obtain ⟨hg,hh,⟨a,b⟩,he,he',hn⟩ := hgh
      have hgF : g ∈ F' := (colour_of_region s F' hcol
        (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hg,hfg⟩)).mp hf
      have heq := N.faceOf_eq_of_mem hg he
      exact ih.tail ⟨hg,hh,(a,b),he,he',fun hs => hn (hretain a b hs (heq ▸ hgF))⟩
  intro v hv
  obtain ⟨g,hfg,hvg⟩ := (Finset.mem_filter.mp hv).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,g,hpath g hfg,hvg⟩

/-- The deficit part of a fan push, separated from its finite graph construction.
The hypotheses are vertex and edge inclusions, not a claimed normalization theorem. -/
theorem goodPair_after_push (h6 : N.SixNet) (r : Fin c → Fin n) (s : Fin d → Fin n)
    (F F' : Finset (Tri n)) (hg : R229o.GoodPair N r F) (hs : R229o.PairRow N s F')
    (hsub : F' ⊆ F) (hlen : Net.rowLen s ≤ Net.rowLen r)
    (hkeep : ∀ v, (∃ i, r i = v) → ∃ i, s i = v)
    (hremoved : ∀ f ∈ F \ F', ∀ v ∈ f.verts, ∃ i, s i = v)
    (hretain : ∀ a b, Net.SuppEdge r a b → N.faceOf a b ∈ F' → Net.SuppEdge s a b) :
    R229o.GoodPair N s F' ∧
      R230o.openMass N s F' ≤ R230o.openMass N r F := by
  have hmass {A B : Finset (Fin n)} (hAB : A ⊆ B) :
      ∑ v ∈ A, N.deficit v ≤ ∑ v ∈ B, N.deficit v :=
    Finset.sum_le_sum_of_subset_of_nonneg hAB (fun v _ _ => N.deficit_nonneg h6 v)
  refine ⟨⟨hs,?_,?_,?_⟩,?_⟩
  · intro f hf
    exact le_trans (hmass (push_regionVerts_subset r s F' hs.2.2.2.1 hretain f hf))
      (hg.2.1 f (hsub hf))
  · exact le_trans (hmass (push_openX_subset r s F F' hkeep hremoved)) hg.2.2.1
  · exact le_trans (by exact_mod_cast hlen) hg.2.2.2
  · exact hmass (push_openF_subset r s F F' hsub hkeep)

end Chambers.R231s
