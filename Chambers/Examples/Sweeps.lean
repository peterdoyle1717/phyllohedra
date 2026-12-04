import Chambers.EdgeSweep
import Chambers.Examples.Nets
import Mathlib.Data.Fin.VecNotation

/-!
# Example sweepouts by edge loops

The rubber band on the tetrahedron and the check8 sweepout of the 8-vertex net are fold-free; the rubber band, its
time reversal and the rubber band again is a sweepout with folds; a constant family is valid but has degree 0. The
orientation and diagonal conventions are pinned down by the wrong-orientation triangle list and by two squares of the
octahedron, one spanning only with `A–C`, the other only with `B–D'`.
-/

namespace Chambers.Examples

/-! ## The rubber band -/

/-- The rubber band on a net on `Fin 4`: rows `00, 02, 13, 11`, every diagonal `A–C`. -/
def rubberBand (N : Net 4) : EdgeSweep N 2 where
  T := 3
  row := ![![0, 0], ![0, 2], ![1, 3], ![1, 1]]
  diag _ _ := false

theorem rubberBand_foldFree : (rubberBand tetra).FoldFree := by decide +kernel

theorem rubberBand_signedCount : ∀ f ∈ tetra.faces, (rubberBand tetra).signedCount f = 1 := by decide +kernel

/-- The middle step's four triangles are the four faces. -/
theorem rubberBand_middle :
    ((List.finRange 2).flatMap fun i => (rubberBand tetra).square (1 : Fin 3) i) =
      [(0, 2, 3), (0, 3, 1), (2, 0, 1), (2, 1, 3)] := by
  decide +kernel

/-- On the mirror tetrahedron the same family is fold-free with signed count `-1` on every face. -/
theorem rubberBand_mirror_foldFree : (rubberBand tetraMirror).FoldFree := by decide +kernel

theorem rubberBand_mirror_signedCount : ∀ f ∈ tetraMirror.faces, (rubberBand tetraMirror).signedCount f = -1 := by
  decide +kernel

/-- Listing the faces in another order changes nothing. -/
theorem rubberBand_perm_foldFree : (rubberBand tetraPerm).FoldFree := by decide +kernel

theorem cFF_tetra : cFF tetra = 2 := by
  refine le_antisymm ?_ ((two_le_cDisc tetra).trans (cDisc_le_cFF tetra))
  have : cFF tetra ≤ ((2 : ℕ) : ℕ∞) := iInf₂_le 2 ⟨rubberBand tetra, rubberBand_foldFree⟩
  exact_mod_cast this

theorem cDisc_tetra : cDisc tetra = 2 :=
  le_antisymm ((cDisc_le_cFF tetra).trans cFF_tetra.le) (two_le_cDisc tetra)

/-! ## The orientation of the triangles -/

/-- The triangles of `S` with `(A, D', C)` in place of `(A, C, D')` in the `A–C` squares: a clockwise triangle. -/
def trianglesADC {n c : ℕ} {N : Net n} (S : EdgeSweep N c) : List (Tri n) :=
  (List.finRange S.T).flatMap fun t => (List.finRange c).flatMap fun i =>
    if S.diag t i then S.square t i
    else [(S.row t.castSucc i, S.row t.castSucc (next i), S.row t.succ (next i)),
      (S.row t.castSucc i, S.row t.succ i, S.row t.succ (next i))]

/-- With `(A, D', C)` the rubber band's signed counts on `023, 031, 201, 213` are `1, -1, 1, -1`. -/
theorem rubberBand_ADC_signedCounts :
    tetraFaces.map (fun f => ((trianglesADC (rubberBand tetra)).map (faceMatch · f)).sum) = [1, -1, 1, -1] := by
  decide +kernel

theorem rubberBand_ADC_not_degreeOne :
    ¬ ((∀ f ∈ tetra.faces, ((trianglesADC (rubberBand tetra)).map (faceMatch · f)).sum = 1) ∨
      ∀ f ∈ tetra.faces, ((trianglesADC (rubberBand tetra)).map (faceMatch · f)).sum = -1) := by
  decide +kernel

/-! ## The diagonals -/

theorem square_4012_triangles :
    squareTriangles (4 : Fin 6) 0 1 2 false = [(4, 0, 1), (4, 1, 2)] ∧
      squareTriangles (4 : Fin 6) 0 1 2 true = [(4, 0, 2), (0, 1, 2)] :=
  ⟨rfl, rfl⟩

/-- The octahedron's square `(A, B, C, D') = (4, 0, 1, 2)` spans with `A–C` and not with `B–D'`. -/
theorem square_4012_spans :
    (∀ x ∈ squareTriangles (4 : Fin 6) 0 1 2 false, octa.Spans x.1 x.2.1 x.2.2) ∧
      ¬ ∀ x ∈ squareTriangles (4 : Fin 6) 0 1 2 true, octa.Spans x.1 x.2.1 x.2.2 := by
  decide +kernel

theorem square_0124_triangles :
    squareTriangles (0 : Fin 6) 1 2 4 true = [(0, 1, 4), (1, 2, 4)] ∧
      squareTriangles (0 : Fin 6) 1 2 4 false = [(0, 1, 2), (0, 2, 4)] :=
  ⟨rfl, rfl⟩

/-- The octahedron's square `(A, B, C, D') = (0, 1, 2, 4)` spans with `B–D'` and not with `A–C`. -/
theorem square_0124_spans :
    (∀ x ∈ squareTriangles (0 : Fin 6) 1 2 4 true, octa.Spans x.1 x.2.1 x.2.2) ∧
      ¬ ∀ x ∈ squareTriangles (0 : Fin 6) 1 2 4 false, octa.Spans x.1 x.2.1 x.2.2 := by
  decide +kernel

/-! ## The check8 sweepout -/

/-- The sweepout of the 8-vertex net by loops of length 4: rows `4444, 0133, 0123, 0173, 0170, 0176, 5116, 5555`,
every diagonal `B–D'` (both diagonals span in every square). -/
def check8Sweep : EdgeSweep eight 4 where
  T := 7
  row := ![![4, 4, 4, 4], ![0, 1, 3, 3], ![0, 1, 2, 3], ![0, 1, 7, 3], ![0, 1, 7, 0], ![0, 1, 7, 6], ![5, 1, 1, 6],
    ![5, 5, 5, 5]]
  diag _ _ := true

theorem check8Sweep_foldFree : check8Sweep.FoldFree := by decide +kernel

theorem cFF_eight_le : cFF eight ≤ 4 := by
  have : cFF eight ≤ ((4 : ℕ) : ℕ∞) := iInf₂_le 4 ⟨check8Sweep, check8Sweep_foldFree⟩
  exact_mod_cast this

/-! ## A sweepout with folds -/

/-- The rubber band, its time reversal, and the rubber band again. Reversing time turns an `A–C` square into a
`B–D'` square. -/
def foldedBand (N : Net 4) : EdgeSweep N 2 where
  T := 9
  row := ![![0, 0], ![0, 2], ![1, 3], ![1, 1], ![1, 3], ![0, 2], ![0, 0], ![0, 2], ![1, 3], ![1, 1]]
  diag t _ := decide (3 ≤ t.val ∧ t.val < 6)

theorem foldedBand_isSweep : (foldedBand tetra).IsSweep := by decide +kernel

theorem foldedBand_signedCount : ∀ f ∈ tetra.faces, (foldedBand tetra).signedCount f = 1 := by decide +kernel

theorem foldedBand_coverCount : ∀ f ∈ tetra.faces, (foldedBand tetra).coverCount f = 3 := by decide +kernel

theorem foldedBand_not_foldFree : ¬ (foldedBand tetra).FoldFree := by decide +kernel

/-! ## A constant family -/

/-- Two constant rows of two slots. -/
def constantFamily (N : Net 4) : EdgeSweep N 2 where
  T := 1
  row _ _ := 0
  diag _ _ := false

theorem constantFamily_validFamily : (constantFamily tetra).ValidFamily := by decide +kernel

theorem constantFamily_not_isSweep : ¬ (constantFamily tetra).IsSweep := by decide +kernel

/-! ## `Spans` -/

/-- `2, 3, 4` is a 3-cycle of the 5-vertex net (it separates `0` from `1`) but not a face. -/
theorem five_cycle_234 : five.graph.Adj 2 3 ∧ five.graph.Adj 3 4 ∧ five.graph.Adj 4 2 := by decide +kernel

theorem five_not_spans_234 : ¬ five.Spans 2 3 4 := by decide +kernel

/-- Two distinct nonadjacent values: `0` and `2` are opposite on the octahedron. -/
theorem octa_not_spans_002 : ¬ octa.Spans 0 0 2 := by decide +kernel

end Chambers.Examples
