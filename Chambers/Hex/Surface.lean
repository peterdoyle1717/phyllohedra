import Chambers.EdgeSweep
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The surface of a net

The geometric realization of a net `N` on the vertices `Fin n`: the union of its closed faces in `ℝ^n`. The
coordinates are the hat functions, barycentric on each face and `0` off it; the topology is the subspace topology of
`ℝ^n`. There is no embedding in `ℝ³`, no Euclidean structure and no orientation here.
-/

namespace Chambers

variable {n : ℕ}

/-- The vertices of a face. -/
def Tri.verts (f : Tri n) : Finset (Fin n) := {f.1, f.2.1, f.2.2}

/-- The point `x` lies in the face `f`: its coordinates vanish off the vertices of `f`. -/
def InFace (f : Tri n) (x : Fin n → ℝ) : Prop := ∀ v, x v ≠ 0 → v ∈ f.verts

namespace Net

variable (N : Net n)

/-- The surface of `N`: the points of `ℝ^n` with nonnegative coordinates summing to `1` that lie in a face. -/
def Surface : Set (Fin n → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ ∃ f ∈ N.faces, ∀ v, x v ≠ 0 → v ∈ f.verts}

/-- The points of the surface, with the subspace topology of `ℝ^n`. -/
abbrev Pt := ↥N.Surface

/-- The point `x` is a vertex. -/
def IsVertexPt (x : N.Pt) : Prop := ∃ v, (x : Fin n → ℝ) = Pi.single v 1

theorem mem_surface_iff {x : Fin n → ℝ} :
    x ∈ N.Surface ↔ (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ ∃ f ∈ N.faces, InFace f x :=
  Iff.rfl

/-- Every vertex lies in a face: its link has at least three pairs. -/
theorem exists_face_of_vertex (v : Fin n) : ∃ f ∈ N.faces, v ∈ f.verts := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_length_pos (lt_of_lt_of_le (by norm_num) (N.link v).1)
  obtain ⟨f, hf, hfp⟩ := List.mem_filterMap.mp hp
  refine ⟨f, hf, ?_⟩
  obtain ⟨a, b, c⟩ := f
  simp only [Tri.linkAt] at hfp
  simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton]
  split_ifs at hfp with h1 h2 h3
  · exact Or.inl h1.symm
  · exact Or.inr (Or.inl h2.symm)
  · exact Or.inr (Or.inr h3.symm)

/-- The two ends of a directed edge lie in a common face. -/
theorem exists_face_of_dirEdge {u w : Fin n} (h : (u, w) ∈ dirEdges N.faces) :
    ∃ f ∈ N.faces, u ∈ f.verts ∧ w ∈ f.verts := by
  obtain ⟨f, hf, he⟩ := List.mem_flatMap.mp h
  refine ⟨f, hf, ?_⟩
  obtain ⟨a, b, c⟩ := f
  simp only [Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
  simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton]
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Equal or adjacent vertices lie in a common face. -/
theorem exists_face_of_near {u w : Fin n} (h : N.Near u w) : ∃ f ∈ N.faces, u ∈ f.verts ∧ w ∈ f.verts := by
  rcases h with rfl | h
  · obtain ⟨f, hf, hv⟩ := N.exists_face_of_vertex u
    exact ⟨f, hf, hv, hv⟩
  · exact N.exists_face_of_dirEdge h

/-- Adjacent vertices lie in a common face. -/
theorem exists_face_of_adj {u w : Fin n} (h : N.graph.Adj u w) : ∃ f ∈ N.faces, u ∈ f.verts ∧ w ∈ f.verts := by
  rcases (SimpleGraph.fromRel_adj _ u w).mp h with ⟨-, h | h⟩
  · exact N.exists_face_of_dirEdge h
  · obtain ⟨f, hf, hw, hu⟩ := N.exists_face_of_dirEdge h
    exact ⟨f, hf, hu, hw⟩

/-- Every vertex is a point of the surface. -/
theorem single_mem_surface (v : Fin n) : (Pi.single v 1 : Fin n → ℝ) ∈ N.Surface := by
  obtain ⟨f, hf, hv⟩ := N.exists_face_of_vertex v
  refine ⟨fun w => ?_, by simp, f, hf, fun w hw => ?_⟩
  · by_cases h : w = v
    · subst h; simp
    · simp [h]
  · by_cases h : w = v
    · exact h ▸ hv
    · simp [h] at hw

/-- The vertex `v` as a point of the surface. -/
def vertex (v : Fin n) : N.Pt := ⟨Pi.single v 1, N.single_mem_surface v⟩

theorem isVertexPt_vertex (v : Fin n) : N.IsVertexPt (N.vertex v) := ⟨v, rfl⟩

/-- The straight segment between two points of a common face stays on the surface. -/
theorem lineMap_mem_surface {x y : Fin n → ℝ} (hx : x ∈ N.Surface) (hy : y ∈ N.Surface)
    {f : Tri n} (hf : f ∈ N.faces) (hxf : InFace f x) (hyf : InFace f y) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • y ∈ N.Surface := by
  refine ⟨fun v => ?_, ?_, f, hf, fun v hv => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hx.1 v
    have := hy.1 v
    have : 0 ≤ 1 - t := by linarith
    positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.1,
      hy.2.1]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv
    by_cases h : x v = 0
    · exact hyf v fun h' => hv (by rw [h, h']; ring)
    · exact hxf v h

end Net

theorem inFace_single {f : Tri n} {v : Fin n} (h : v ∈ f.verts) : InFace f (Pi.single v 1) := by
  intro w hw
  by_cases hwv : w = v
  · exact hwv ▸ h
  · simp [hwv] at hw

end Chambers
