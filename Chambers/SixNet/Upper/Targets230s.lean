import Chambers.SixNet.Upper.ParityFrontier229
import Chambers.SixNet.Upper.Targets229o

namespace Chambers.R230s
open Classical R205 R206
variable {n : ℕ}

/-- The actual region tour, including corner successor order.
The empty support has the empty tour; each bridge side is a separate dart. -/
def RegionContour (N : Net n) : Prop :=
  ∀ {c : ℕ} (r : Fin c → Fin n), N.IsRow r → (∀ i, r i ≠ r (next i)) →
  ∀ f ∈ N.faces, ∃ (d : ℕ) (s : Fin d → Fin n),
    N.IsRow s ∧ ActualContour N r (N.faces.toFinset \ R188.regionFaces N r f) s ∧
    R203.ContourData N s (N.faces.toFinset \ R188.regionFaces N r f) ∧
    Net.rowLen s ≤ Net.rowLen r ∧
    (∀ a b, Net.SuppEdge s a b → Net.SuppEdge r a b) ∧
    (∀ v, (∃ i, s i = v) ↔ ((∃ i, r i = v) ∧ v ∈ N.regionVerts r f))

/-- A regional successor permutation has one orbit.
This retains the prescribed corner order; arbitrary Euler splicing does not. -/
def RegionSuccessorOrbit (N : Net n) : Prop :=
  ∀ {c : ℕ} (r : Fin c → Fin n), N.IsRow r → (∃ i, r i ≠ r (next i)) →
  ∀ f ∈ N.faces,
  ∀ a b : Dart N r (N.faces.toFinset \ R188.regionFaces N r f),
    ∃ k : ℕ, (fun e : Fin n × Fin n => (e.2, contourSucc N r e.1 e.2))^[k] a.val = b.val

/-- Reconstruct the unsigned pair from its concrete item darts.
No deficit or shortestness assumption occurs in this finite assembly target. -/
def PairRealization (N : Net n) : Prop :=
  ∀ {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)),
    N.IsRow r → (∃ i, r i ≠ r (next i)) → F ⊆ N.faces.toFinset →
    (∀ f g, N.RegionAdj r f g → (f ∈ F ↔ g ∈ F)) →
    ∃ (d : ℕ) (s : Fin d → Fin n), R229o.PairRow N s F ∧
      (∀ a b, Net.SuppEdge s a b ↔ Net.SuppEdge r a b) ∧
      Net.rowLen s = R229s.pairCost N r F

-- Unchanged targets are imported, never redefined.
end Chambers.R230s
