import Chambers.SixNet.Upper.Data229

namespace Chambers.R229s
open Classical
variable {n : ℕ} (N : Net n)

/-- 2. The boundary of each old support region has its exact dart counts and visited labels. -/
def RegionWalk : Prop := ∀ {c : ℕ} (r : Fin c → Fin n), N.IsRow r →
  (∃ i, r i ≠ r (next i)) → ∀ f ∈ N.faces,
  ∃ (d : ℕ) (s : Fin d → Fin n), 0 < d ∧ N.IsRow s ∧ (∀ i, s i ≠ s (next i)) ∧
    R205.DartCounts N r (N.faces.toFinset \ R188.regionFaces N r f) s ∧
    R203.ContourData N s (N.faces.toFinset \ R188.regionFaces N r f) ∧
    Finset.univ.image s = N.regionVerts r f ∩ Finset.univ.image r ∧ Net.rowLen s ≤ Net.rowLen r

/-- 3. A shortest balanced row gives a good parity pair under no success. -/
def ParityPair : Prop := N.SixNet → NoSuccess N → ∀ {c : ℕ} (r : Fin c → Fin n),
  N.Balanced r → (Net.rowLen r : ℕ∞) = N.balLen →
  ∃ F, GoodPair N r F ∧ ∃ Q, N.IsWinding r Q ∧
    ((∀ f ∈ N.faces, f ∈ F ↔ Q f % 2 = 0) ∨ (∀ f ∈ N.faces, f ∈ F ↔ Q f % 2 = 1))

end Chambers.R229s
