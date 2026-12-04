import Chambers.Hex.Sweepout
import Chambers.Examples.Nets

/-!
# Checks of the hex metric (V1–V8)

The validation lemmas of the hex metric, the curves and the sphere. V3 catches a missing `½`, V4 a Euclidean norm, V5
ties `hexLen` to the discrete length, and the negative V1 a surface with a point off the faces.
-/

open scoped ENNReal
open Real

/-- The unit interval (the scoped notation of `unitInterval` would also make `σ` a token). -/
local notation "I" => unitInterval

namespace Chambers

variable {n : ℕ}

/-! ## Midpoints and segments -/

/-- The midpoint of two vertices of a face lies in the face. -/
theorem inFace_mid {f : Tri n} {u w : Fin n} (hu : u ∈ f.verts) (hw : w ∈ f.verts) :
    InFace f (Pi.single u (1 / 2) + Pi.single w (1 / 2)) := by
  intro v hv
  by_cases hvu : v = u
  · exact hvu ▸ hu
  by_cases hvw : v = w
  · exact hvw ▸ hw
  simp [hvu, hvw] at hv

/-- The midpoint of two vertices of a face is a point of the surface. -/
theorem Net.mid_mem_surface (N : Net n) {f : Tri n} (hf : f ∈ N.faces) {u w : Fin n} (hu : u ∈ f.verts)
    (hw : w ∈ f.verts) : (Pi.single u (1 / 2) + Pi.single w (1 / 2) : Fin n → ℝ) ∈ N.Surface := by
  refine ⟨fun v => ?_, ?_, f, hf, inFace_mid hu hw⟩
  · simp only [Pi.add_apply]
    apply add_nonneg <;> (rw [Pi.single_apply]; split_ifs <;> norm_num)
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
    simp
    norm_num

/-- The straight segment between two points of a common face is a continuous curve on the surface. -/
theorem Net.exists_segment (N : Net n) {x y : Fin n → ℝ} (hx : x ∈ N.Surface) (hy : y ∈ N.Surface) {f : Tri n}
    (hf : f ∈ N.faces) (hxf : InFace f x) (hyf : InFace f y) : ∃ γ : C(I, N.Pt), IsSegment γ x y :=
  ⟨(N.segment ⟨x, hx⟩ ⟨y, hy⟩ ⟨f, hf, hxf, hyf⟩).toContinuousMap, N.segment_isSegment _ _ _⟩

/-- A sum over `Fin n` of a function vanishing off three distinct points. -/
theorem sum_eq_three {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (g : Fin n → ℝ)
    (hg : ∀ v, v ≠ a → v ≠ b → v ≠ c → g v = 0) : ∑ v, g v = g a + g b + g c := by
  have hsub : ∑ v ∈ ({a, b, c} : Finset (Fin n)), g v = ∑ v, g v :=
    Finset.sum_subset (Finset.subset_univ _) fun v _ hv =>
      hg v (fun h => hv (by simp [h])) (fun h => hv (by simp [h])) (fun h => hv (by simp [h]))
  rw [← hsub, Finset.sum_insert (by simp [hab, hca.symm]), Finset.sum_pair hbc, add_assoc]

/-! ## V1: the surface -/

/-- V1. Every vertex is a point of the surface. -/
theorem V1 (N : Net n) (v : Fin n) : (Pi.single v 1 : Fin n → ℝ) ∈ N.Surface :=
  N.single_mem_surface v

/-- V1, negative: the midpoint of the octahedron's non-edge `{0, 2}` (opposite corners of the equator `0, 1, 2, 3`)
is not on the surface. -/
theorem V1_octa_nonEdge : (Pi.single 0 (1 / 2) + Pi.single 2 (1 / 2) : Fin 6 → ℝ) ∉ Examples.octa.Surface := by
  rintro ⟨-, -, f, hf, hx⟩
  have hno : ∀ f ∈ Examples.octaFaces, ¬ ((0 : Fin 6) ∈ f.verts ∧ (2 : Fin 6) ∈ f.verts) := by decide +kernel
  exact hno f hf ⟨hx 0 (by simp), hx 2 (by simp)⟩

/-- V1, positive companion: the midpoint of the octahedron's edge `{0, 1}` is on the surface. -/
theorem V1_octa_edge : (Pi.single 0 (1 / 2) + Pi.single 1 (1 / 2) : Fin 6 → ℝ) ∈ Examples.octa.Surface :=
  Examples.octa.mid_mem_surface (f := (4, 0, 1)) (by decide) (by decide) (by decide)

/-! ## V2–V6: hex lengths -/

/-- V2. A constant curve has hex length `0`. -/
theorem V2 {N : Net n} (p : N.Pt) : hexLen (fun _ : I => p) = 0 :=
  hexLen_const p

/-- V3. The straight path from a vertex to an adjacent vertex lies on the surface, and has hex length `1`. -/
theorem V3 (N : Net n) {u w : Fin n} (h : N.graph.Adj u w) :
    (∃ γ : C(I, N.Pt), IsSegment γ (Pi.single u 1) (Pi.single w 1)) ∧
      ∀ γ : I → N.Pt, IsSegment γ (Pi.single u 1) (Pi.single w 1) → hexLen γ = 1 := by
  obtain ⟨f, hf, hu, hw⟩ := N.exists_face_of_adj h
  refine ⟨N.exists_segment (N.single_mem_surface u) (N.single_mem_surface w) hf (inFace_single hu)
    (inFace_single hw), fun γ hγ => ?_⟩
  rw [hexLen_of_isSegment hγ, sum_abs_single_sub_single, if_neg h.ne]
  norm_num

/-- V4. In a face with distinct vertices `a, b, c`, in any order: the straight path from `a` to the midpoint of `bc`
has hex length `1` (Euclidean length `√3/2` on a unit triangle), and the straight path from the midpoint of `ab` to
the midpoint of `ac` has hex length `1/2`. Both paths lie on the surface. -/
theorem V4 (N : Net n) {f : Tri n} (hf : f ∈ N.faces) {a b c : Fin n} (ha : a ∈ f.verts) (hb : b ∈ f.verts)
    (hc : c ∈ f.verts) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (∃ γ : C(I, N.Pt), IsSegment γ (Pi.single a 1) (Pi.single b (1 / 2) + Pi.single c (1 / 2))) ∧
    (∀ γ : I → N.Pt, IsSegment γ (Pi.single a 1) (Pi.single b (1 / 2) + Pi.single c (1 / 2)) → hexLen γ = 1) ∧
    (∃ γ : C(I, N.Pt),
      IsSegment γ (Pi.single a (1 / 2) + Pi.single b (1 / 2)) (Pi.single a (1 / 2) + Pi.single c (1 / 2))) ∧
    (∀ γ : I → N.Pt,
      IsSegment γ (Pi.single a (1 / 2) + Pi.single b (1 / 2)) (Pi.single a (1 / 2) + Pi.single c (1 / 2)) →
        hexLen γ = 1 / 2) := by
  refine ⟨N.exists_segment (N.single_mem_surface a) (N.mid_mem_surface hf hb hc) hf (inFace_single ha)
    (inFace_mid hb hc), fun γ hγ => ?_, N.exists_segment (N.mid_mem_surface hf ha hb) (N.mid_mem_surface hf ha hc) hf
    (inFace_mid ha hb) (inFace_mid ha hc), fun γ hγ => ?_⟩
  · rw [hexLen_of_isSegment hγ, sum_eq_three hab hbc hca _ fun v hva hvb hvc => by simp [hva, hvb, hvc]]
    simp [hab, hbc, hca, hab.symm, hbc.symm, hca.symm]
    norm_num
  · rw [hexLen_of_isSegment hγ, sum_eq_three hab hbc hca _ fun v hva hvb hvc => by simp [hva, hvb, hvc]]
    simp [hab, hbc, hca, hab.symm, hbc.symm, hca.symm]

/-- V4 for a face as listed, `(a, b, c) ∈ N.faces`; its vertices are distinct by the definition of a net. -/
theorem V4_face (N : Net n) {a b c : Fin n} (hf : (a, b, c) ∈ N.faces) :
    (∀ γ : I → N.Pt, IsSegment γ (Pi.single a 1) (Pi.single b (1 / 2) + Pi.single c (1 / 2)) → hexLen γ = 1) ∧
    (∀ γ : I → N.Pt,
      IsSegment γ (Pi.single a (1 / 2) + Pi.single b (1 / 2)) (Pi.single a (1 / 2) + Pi.single c (1 / 2)) →
        hexLen γ = 1 / 2) := by
  obtain ⟨hab, hbc, hca⟩ := N.distinct _ hf
  obtain ⟨-, h1, -, h2⟩ := V4 N hf (a := a) (b := b) (c := c) (by simp [Tri.verts]) (by simp [Tri.verts])
    (by simp [Tri.verts]) hab hbc hca
  exact ⟨h1, h2⟩

/-- V5. The row curve of a row of `c > 0` slots, the closed curve through `r 0, …, r (c - 1), r 0` affine on each of
`c` equal steps, has hex length the number of slots `i` with `r i ≠ r (i + 1 mod c)`. -/
theorem V5 (N : Net n) {c : ℕ} (hc : 0 < c) {r : Fin c → Fin n} (hr : N.IsRow r) :
    hexLen (N.rowCurve hc hr) = ((Finset.univ.filter fun i => r i ≠ r (next i)).card : ℝ≥0∞) :=
  N.hexLen_rowCurve hc hr

/-- V5 on the tetrahedron: the boundary `0, 2, 3` of a face has hex length `3`. -/
theorem V5_tetra_face :
    hexLen (Examples.tetra.rowCurve (c := 3) (by norm_num) (r := ![0, 2, 3]) (by decide)) = 3 := by
  rw [Net.hexLen_rowCurve]
  have : (Finset.univ.filter fun i : Fin 3 => (![0, 2, 3] : Fin 3 → Fin 4) i ≠ ![0, 2, 3] (next i)).card = 3 := by
    decide
  rw [this]
  norm_num

/-- V5 on the tetrahedron, a stationary slot: the row `0, 0, 2` has hex length `2`. -/
theorem V5_tetra_stay :
    hexLen (Examples.tetra.rowCurve (c := 3) (by norm_num) (r := ![0, 0, 2]) (by decide)) = 2 := by
  rw [Net.hexLen_rowCurve]
  have : (Finset.univ.filter fun i : Fin 3 => (![0, 0, 2] : Fin 3 → Fin 4) i ≠ ![0, 0, 2] (next i)).card = 2 := by
    decide
  rw [this]
  norm_num

/-- V5 on the tetrahedron, a retraced edge: the row `0, 2` (out along the edge and back) has hex length `2`. -/
theorem V5_tetra_retrace :
    hexLen (Examples.tetra.rowCurve (c := 2) (by norm_num) (r := ![0, 2]) (by decide)) = 2 := by
  rw [Net.hexLen_rowCurve]
  have : (Finset.univ.filter fun i : Fin 2 => (![0, 2] : Fin 2 → Fin 4) i ≠ ![0, 2] (next i)).card = 2 := by
    decide
  rw [this]
  norm_num

/-- V6, the hat-function bound: the hex length of a curve bounds the change of every coordinate. -/
theorem V6 {N : Net n} (γ : I → N.Pt) (v : Fin n) (a b : I) :
    ENNReal.ofReal |(γ b : Fin n → ℝ) v - (γ a : Fin n → ℝ) v| ≤ hexLen γ :=
  abs_sub_le_hexLen γ v a b

/-! ## V7: polar coordinates -/

/-- V7. `polar` is continuous and onto the sphere, sends `t = 0` to the north pole and `t = 1` to the south pole, and
its fibres are exactly the identifications of `S¹ × [0, 1]` with its two ends collapsed; being a continuous
surjection from a compact space onto a Hausdorff one, it is a quotient map. -/
theorem V7 :
    Continuous polar ∧ Function.Surjective polar ∧
    (∀ s : I, (polar (0, s) : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, 1]) ∧
    (∀ s : I, (polar (1, s) : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, -1]) ∧
    (∀ t s t' s' : I, polar (t, s) = polar (t', s') ↔
      t = t' ∧ (t = 0 ∨ t = 1 ∨ s = s' ∨ (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 0))) ∧
    Topology.IsQuotientMap polar :=
  ⟨continuous_polar, polar_surjective, fun s => by simp [coe_polar], fun s => by simp [coe_polar],
    fun _ _ _ _ => polar_eq_polar_iff, isQuotientMap_polar⟩

/-! ## V8: the hex distance on a face -/

/-- V8. For two points of a common face, the hex distance (the least hex length of a path) is half the `ℓ¹`
distance. -/
theorem V8 {N : Net n} {x y : N.Pt} (h : ∃ f ∈ N.faces, InFace f x ∧ InFace f y) :
    hexDist x y = ENNReal.ofReal ((∑ v, |(x : Fin n → ℝ) v - (y : Fin n → ℝ) v|) / 2) :=
  hexDist_eq_of_inFace h

end Chambers
