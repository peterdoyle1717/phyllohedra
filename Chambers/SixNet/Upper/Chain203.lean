import Chambers.SixNet.Upper.Facts200
import Chambers.SixNet.Upper.Step188

/-! Round 203 (Opus seat): the finite chain to SixNetUpper as named targets, with the implications proved.
`ContourData N r F`: the row `r` runs along the boundary of the face set `F` of a proper contractible subcomplex `K`
(faces `F`, plus the wires of `r`): its winding is the indicator of `F`, the faces off `F` form one support region
(so the complement of `K` is connected), and no support edge of `r` has both its faces in `F`. Targets:
`RouteContour` (route (i), lemma T, Steps 1 to 4 in the class, Theorem 6's contour) and `ContourTwoPeel`
(fact (f): the two contractions of the contour). Add-only; no target is assumed. -/

namespace Chambers.R203
open PC
variable {n : ℕ}

/-- `r` is a contour row of the face set `F`: `F` consists of net faces and misses some face; the winding of `r` is
the indicator of `F`; the faces off `F` form one region of the complement of the support of `r`; every support edge
of `r` has a face off `F`. For `F = ∅` this is a walk whose support leaves one region (a tree), traversed with zero
chain. The row condition `N.IsRow r` is supplied separately. -/
def ContourData (N : Net n) {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)) : Prop :=
  (∀ f ∈ F, f ∈ N.faces) ∧ (∃ g ∈ N.faces, g ∉ F) ∧
  N.IsWinding r (fun f => if f ∈ F then 1 else 0) ∧
  (∀ f ∈ N.faces, ∀ g ∈ N.faces, f ∉ F → g ∉ F → Relation.ReflTransGen (N.RegionAdj r) f g) ∧
  (∀ a b, Net.SuppEdge r a b → N.faceOf a b ∉ F ∨ N.faceOf b a ∉ F)

/-- On a 6-net some balanced row of length `balLen`, with no pause, is a contour row of a face set. Proved, by the
walk proof, in Final233o.lean and Compose233c.lean. -/
def RouteContour (N : Net n) : Prop :=
  N.SixNet → ∃ (c : ℕ) (r : Fin c → Fin n) (F : Finset (Tri n)),
    N.Balanced r ∧ (Net.rowLen r : ℕ∞) = N.balLen ∧ (∀ i, r i ≠ r (next i)) ∧ ContourData N r F

/-- Fact (f) in the form the chain uses: a balanced contour row with no pause bounds a fold-free sweepout of its
length. -/
def ContourPeel (N : Net n) : Prop :=
  N.SixNet → ∀ {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)),
    N.Balanced r → (∀ i, r i ≠ r (next i)) → ContourData N r F → cFF N ≤ (Net.rowLen r : ℕ∞)

/-- The same, only for rows of length `balLen`. -/
def ContourPeelShortest (N : Net n) : Prop :=
  N.SixNet → ∀ {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)),
    N.Balanced r → (Net.rowLen r : ℕ∞) = N.balLen → (∀ i, r i ≠ r (next i)) → ContourData N r F →
    cFF N ≤ N.balLen

theorem contourPeelShortest_of_contourPeel {N : Net n} (h : ContourPeel N) : ContourPeelShortest N := by
  intro h6 c r F hb hl hm hC
  rw [← hl]
  exact h h6 r F hb hm hC

/-- The chain: route (i) to a contour, then the peeling of that contour, give the upper bound of the 6-net
theorem. -/
theorem sixNetUpper_of_route {N : Net n} (hR : RouteContour N) (hP : ContourPeelShortest N) : SixNetUpper N := by
  intro h6
  obtain ⟨c, r, F, hb, hl, hm, hC⟩ := hR h6
  exact hP h6 r F hb hl hm hC

end Chambers.R203
