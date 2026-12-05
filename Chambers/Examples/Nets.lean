import Chambers.Net

/-!
# Example nets and counterfeits

The tetrahedron, the octahedron, the 5-vertex net (`K₅` less the edge `01`), the 8-vertex net of the check8
sweepout and the octagonal bipyramid are nets; so are the tetrahedron with its faces listed in another order and its
mirror. Each counterfeit fails the named condition; the two isolating ones fail only it.
-/

namespace Chambers.Examples

/-- The faces with their orientations reversed. -/
def mirrorFaces {n : ℕ} (faces : List (Tri n)) : List (Tri n) := faces.map fun (a, b, c) => (a, c, b)

/-! ## Nets -/

/-- The tetrahedron's faces `023, 031, 201, 213`. -/
def tetraFaces : List (Tri 4) := [(0, 2, 3), (0, 3, 1), (2, 0, 1), (2, 1, 3)]

/-- The octahedron's faces: poles `4` and `5`, faces `(4, i, i + 1)` and `(5, i + 1, i)`, `i` mod 4. -/
def octaFaces : List (Tri 6) :=
  [(4, 0, 1), (4, 1, 2), (4, 2, 3), (4, 3, 0), (5, 1, 0), (5, 2, 1), (5, 3, 2), (5, 0, 3)]

/-- The faces of `K₅` less the edge `01`. -/
def fiveFaces : List (Tri 5) := [(0, 2, 3), (3, 2, 1), (0, 3, 4), (3, 1, 4), (2, 0, 4), (2, 4, 1)]

/-- The faces of the 8-vertex net of the check8 sweepout. -/
def eightFaces : List (Tri 8) :=
  [(3, 2, 1), (3, 4, 0), (3, 1, 4), (6, 0, 5), (1, 6, 5), (7, 0, 6), (1, 7, 6), (1, 2, 7), (7, 3, 0), (2, 3, 7),
    (4, 1, 0), (0, 1, 5)]

/-- The octagonal bipyramid's faces: apexes `0` and `9`, equator `1, …, 8`, faces `(0, i, i + 1)` and
`(9, i + 1, i)`, `i` from 1 to 8, `8 + 1` read as `1`. -/
def bipyr8Faces : List (Tri 10) :=
  [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 6), (0, 6, 7), (0, 7, 8), (0, 8, 1),
    (9, 2, 1), (9, 3, 2), (9, 4, 3), (9, 5, 4), (9, 6, 5), (9, 7, 6), (9, 8, 7), (9, 1, 8)]

/-- The tetrahedron's faces in another order. -/
def tetraPermFaces : List (Tri 4) := [(2, 1, 3), (2, 0, 1), (0, 3, 1), (0, 2, 3)]

def tetra : Net 4 := Net.ofCheck tetraFaces 0 (by decide +kernel)

def octa : Net 6 := Net.ofCheck octaFaces 0 (by decide +kernel)

def five : Net 5 := Net.ofCheck fiveFaces 0 (by decide +kernel)

def eight : Net 8 := Net.ofCheck eightFaces 0 (by decide +kernel)

def bipyr8 : Net 10 := Net.ofCheck bipyr8Faces 0 (by decide +kernel)

def tetraPerm : Net 4 := Net.ofCheck tetraPermFaces 0 (by decide +kernel)

def tetraMirror : Net 4 := Net.ofCheck (mirrorFaces tetraFaces) 0 (by decide +kernel)

theorem tetra_isNet : ∃ N : Net 4, N.faces = tetraFaces := ⟨tetra, rfl⟩

theorem octa_isNet : ∃ N : Net 6, N.faces = octaFaces := ⟨octa, rfl⟩

theorem five_isNet : ∃ N : Net 5, N.faces = fiveFaces := ⟨five, rfl⟩

theorem eight_isNet : ∃ N : Net 8, N.faces = eightFaces := ⟨eight, rfl⟩

theorem bipyr8_isNet : ∃ N : Net 10, N.faces = bipyr8Faces := ⟨bipyr8, rfl⟩

theorem tetraPermFaces_perm : tetraPermFaces.Perm tetraFaces := by decide +kernel

theorem tetraPerm_isNet : ∃ N : Net 4, N.faces = tetraPermFaces := ⟨tetraPerm, rfl⟩

theorem mirrorFaces_tetra : mirrorFaces tetraFaces = [(0, 3, 2), (0, 1, 3), (2, 1, 0), (2, 3, 1)] := rfl

theorem tetraMirror_isNet : ∃ N : Net 4, N.faces = mirrorFaces tetraFaces := ⟨tetraMirror, rfl⟩

/-! ## Counterfeits -/

/-- The doubled triangle. -/
def doubledFaces : List (Tri 3) := [(0, 1, 2), (0, 2, 1)]

/-- The link at `0` has length 2. -/
theorem doubled_link : (linkOf doubledFaces 0).length = 2 := by decide +kernel

theorem doubled_not_net (N : Net 3) : N.faces ≠ doubledFaces := by
  intro h
  have := (N.link 0).1
  rw [h, doubled_link] at this
  omega

/-- Two disjoint tetrahedra, on `0, …, 3` and on `4, …, 7`. -/
def twoTetraFaces : List (Tri 8) :=
  [(0, 2, 3), (0, 3, 1), (2, 0, 1), (2, 1, 3), (4, 6, 7), (4, 7, 5), (6, 4, 5), (6, 5, 7)]

theorem twoTetra_not_connected : ¬ (edgeGraph twoTetraFaces).Connected :=
  not_connected_of_closed (fun v => v.val < 4) (by decide +kernel) (x := 0) (y := 4) (by decide) (by decide)

/-- Euler fails too: `V - E + F = 4`. -/
theorem twoTetra_euler :
    ((8 : ℕ) : ℤ) - (((dirEdges twoTetraFaces).length / 2 : ℕ) : ℤ) + (twoTetraFaces.length : ℤ) = 4 := by
  decide +kernel

theorem twoTetra_not_net (N : Net 8) : N.faces ≠ twoTetraFaces :=
  fun h => twoTetra_not_connected (h ▸ N.connected)

/-- Two tetrahedra sharing the vertex `3`, on `0, …, 3` and on `3, …, 6`. -/
def sharedVertexFaces : List (Tri 7) :=
  [(0, 2, 3), (0, 3, 1), (2, 0, 1), (2, 1, 3), (3, 5, 6), (3, 6, 4), (5, 3, 4), (5, 4, 6)]

/-- The link at `3` is two triangles, `0 1 2` and `4 5 6`: `4` is not reached from `0`. -/
theorem sharedVertex_link :
    ¬ ∀ x ∈ linkSupport sharedVertexFaces 3, ∀ y ∈ linkSupport sharedVertexFaces 3,
      Relation.ReflTransGen (LinkRel sharedVertexFaces 3) x y := by
  intro h
  have hs : ∀ p ∈ linkOf sharedVertexFaces 3, p.1.val < 3 → p.2.val < 3 := by decide +kernel
  exact not_reflTransGen_of_closed (fun v => v.val < 3) (fun a b hab => hs (a, b) hab) (by decide) (by decide)
    (h 0 (by decide +kernel) 4 (by decide +kernel))

/-- Euler fails too: `V - E + F = 3`. -/
theorem sharedVertex_euler :
    ((7 : ℕ) : ℤ) - (((dirEdges sharedVertexFaces).length / 2 : ℕ) : ℤ) + (sharedVertexFaces.length : ℤ) = 3 := by
  decide +kernel

theorem sharedVertex_not_net (N : Net 7) : N.faces ≠ sharedVertexFaces :=
  fun h => sharedVertex_link (h ▸ (N.link 3).2)

/-- The 7-vertex torus: faces `(i, i + 1, i + 3)` and `(i, i + 3, i + 2)`, `i` mod 7. -/
def torusFaces : List (Tri 7) :=
  [(0, 1, 3), (0, 3, 2), (1, 2, 4), (1, 4, 3), (2, 3, 5), (2, 5, 4), (3, 4, 6), (3, 6, 5), (4, 5, 0), (4, 0, 6),
    (5, 6, 1), (5, 1, 0), (6, 0, 2), (6, 2, 1)]

/-- `V - E + F = 7 - 21 + 14 = 0`. -/
theorem torus_euler :
    ((7 : ℕ) : ℤ) - (((dirEdges torusFaces).length / 2 : ℕ) : ℤ) + (torusFaces.length : ℤ) = 0 := by
  decide +kernel

theorem torus_not_net (N : Net 7) : N.faces ≠ torusFaces := by
  intro h
  have := N.euler
  rw [h, torus_euler] at this
  omega

/-- The tetrahedron with the face `213` reversed to `312`. -/
def reversedFaceFaces : List (Tri 4) := [(0, 2, 3), (0, 3, 1), (2, 0, 1), (3, 1, 2)]

theorem reversedFace_not_nodup : ¬ (dirEdges reversedFaceFaces).Nodup := by decide +kernel

theorem reversedFace_not_symm : ¬ ∀ e ∈ dirEdges reversedFaceFaces, (e.2, e.1) ∈ dirEdges reversedFaceFaces := by
  decide +kernel

theorem reversedFace_not_net (N : Net 4) : N.faces ≠ reversedFaceFaces :=
  fun h => reversedFace_not_nodup (h ▸ N.dirEdges_nodup)

/-! ### Isolating counterfeits -/

/-- A tetrahedron on `0, …, 3` beside the 7-vertex torus on `4, …, 10`. -/
def tetraTorusFaces : List (Tri 11) :=
  [(0, 2, 3), (0, 3, 1), (2, 0, 1), (2, 1, 3), (4, 5, 7), (4, 7, 6), (5, 6, 8), (5, 8, 7), (6, 7, 9), (6, 9, 8),
    (7, 8, 10), (7, 10, 9), (8, 9, 4), (8, 4, 10), (9, 10, 5), (9, 5, 4), (10, 4, 6), (10, 6, 5)]

/-- The tetrahedron beside the torus has every property of a net but connectedness. -/
theorem tetraTorus_fields :
    (∀ f ∈ tetraTorusFaces, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) ∧ (dirEdges tetraTorusFaces).Nodup ∧
      (∀ e ∈ dirEdges tetraTorusFaces, (e.2, e.1) ∈ dirEdges tetraTorusFaces) ∧
      (∀ v, 3 ≤ (linkOf tetraTorusFaces v).length ∧ ∀ x ∈ linkSupport tetraTorusFaces v,
        ∀ y ∈ linkSupport tetraTorusFaces v, Relation.ReflTransGen (LinkRel tetraTorusFaces v) x y) ∧
      ((11 : ℕ) : ℤ) - (((dirEdges tetraTorusFaces).length / 2 : ℕ) : ℤ) + (tetraTorusFaces.length : ℤ) = 2 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, link_of_linkCheck (by decide +kernel),
    by decide +kernel⟩

theorem tetraTorus_not_connected : ¬ (edgeGraph tetraTorusFaces).Connected :=
  not_connected_of_closed (fun v => v.val < 4) (by decide +kernel) (x := 0) (y := 4) (by decide) (by decide)

theorem tetraTorus_not_net (N : Net 11) : N.faces ≠ tetraTorusFaces :=
  fun h => tetraTorus_not_connected (h ▸ N.connected)

/-- Two octahedra sharing only their poles `0` and `1`, with equators `2 3 4 5` and `6 7 8 9`. -/
def twoOctaFaces : List (Tri 10) :=
  [(0, 2, 3), (1, 3, 2), (0, 3, 4), (1, 4, 3), (0, 4, 5), (1, 5, 4), (0, 5, 2), (1, 2, 5),
    (0, 6, 7), (1, 7, 6), (0, 7, 8), (1, 8, 7), (0, 8, 9), (1, 9, 8), (0, 9, 6), (1, 6, 9)]

/-- The two octahedra have every property of a net but the link condition. -/
theorem twoOcta_fields :
    (∀ f ∈ twoOctaFaces, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) ∧ (dirEdges twoOctaFaces).Nodup ∧
      (∀ e ∈ dirEdges twoOctaFaces, (e.2, e.1) ∈ dirEdges twoOctaFaces) ∧ (edgeGraph twoOctaFaces).Connected ∧
      ((10 : ℕ) : ℤ) - (((dirEdges twoOctaFaces).length / 2 : ℕ) : ℤ) + (twoOctaFaces.length : ℤ) = 2 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, connected_of_connectedCheck (r := 0) (by decide +kernel),
    by decide +kernel⟩

/-- The link at the pole `0` is two 4-cycles, `2 3 4 5` and `6 7 8 9`: `6` is not reached from `2`. -/
theorem twoOcta_link :
    ¬ ∀ x ∈ linkSupport twoOctaFaces 0, ∀ y ∈ linkSupport twoOctaFaces 0,
      Relation.ReflTransGen (LinkRel twoOctaFaces 0) x y := by
  intro h
  have hs : ∀ p ∈ linkOf twoOctaFaces 0, p.1.val < 6 → p.2.val < 6 := by decide +kernel
  exact not_reflTransGen_of_closed (fun v => v.val < 6) (fun a b hab => hs (a, b) hab) (by decide) (by decide)
    (h 2 (by decide +kernel) 6 (by decide +kernel))

theorem twoOcta_not_net (N : Net 10) : N.faces ≠ twoOctaFaces :=
  fun h => twoOcta_link (h ▸ (N.link 0).2)

end Chambers.Examples
