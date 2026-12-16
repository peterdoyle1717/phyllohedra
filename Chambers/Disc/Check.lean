import Chambers.Disc.Contour
import Chambers.Examples.Nets

/-!
# Checks of the peeling bound on the tetrahedron and the octahedron

Take away one face. On the tetrahedron three faces are left: boundary length 3, interior deficit 3, and the bound
`3 + 4 ≤ 3²` holds by `peel_bound_of_conn`. On the octahedron seven are left: boundary length 3, interior deficit 6,
and `7 + 4 ≤ 3²` fails, so the condition on the deficit cannot be raised from 5 to 6.
-/

namespace Chambers.Disc

/-- The frontier with no walls, for a decision procedure. -/
theorem frontier_noWall {n : ℕ} (N : Net n) (A : Finset (Tri n)) : frontier N A NoWall =
    Finset.univ.filter fun e => e ∈ dirEdges N.faces ∧ N.faceOf e.1 e.2 ∈ A ∧ N.faceOf e.2 e.1 ∉ A := by
  ext e; simp [mem_frontier, NoWall]

/-- The interior with no walls, for a decision procedure. -/
theorem interior_noWall {n : ℕ} (N : Net n) (A : Finset (Tri n)) : interior N A NoWall =
    Finset.univ.filter fun v => ∀ f ∈ N.faces, v ∈ f.verts → f ∈ A := by
  ext v; simp [mem_interior, NoWall]

/-- The tetrahedron less the face `023`. -/
def tetraCap : Finset (Tri 4) := {(0, 3, 1), (2, 0, 1), (2, 1, 3)}

theorem tetraCap_frontier : (frontier Examples.tetra tetraCap NoWall).card = 3 := by
  rw [frontier_noWall]; decide +kernel

theorem tetraCap_deficit : ∑ v ∈ interior Examples.tetra tetraCap NoWall, Examples.tetra.deficit v = 3 := by
  rw [interior_noWall]; decide +kernel

/-- The peeling bound applies to the tetrahedron less a face. -/
theorem tetraCap_bound : tetraCap.card + 4 ≤ (frontier Examples.tetra tetraCap NoWall).card ^ 2 := by
  refine peel_bound_of_conn (by unfold Net.SixNet; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by rw [tetraCap_deficit]; norm_num)
  have h : ∀ f ∈ Examples.tetra.faces.toFinset \ tetraCap, f = (0, 2, 3) := by decide +kernel
  intro f hf g hg
  have hfg : f = g := (h f (by convert hf)).trans (h g (by convert hg)).symm
  rw [hfg]

/-- The octahedron less a face: boundary length 3, interior deficit 6, seven faces. -/
theorem octa_less_face : (frontier Examples.octa (Examples.octa.faces.tail.toFinset) NoWall).card = 3 ∧
    ∑ v ∈ interior Examples.octa (Examples.octa.faces.tail.toFinset) NoWall, Examples.octa.deficit v = 6 ∧
    Examples.octa.faces.tail.toFinset.card = 7 := by
  rw [frontier_noWall, interior_noWall]; decide +kernel

end Chambers.Disc
