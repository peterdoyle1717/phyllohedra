import Chambers.SixNet.Upper.InsideState224

namespace Chambers.R224
open PC Classical
variable {n : ℕ}

/-- The actual support-and-face complex, using one ordered representative of each edge. -/
noncomputable def contourVertices {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)) : Finset (Fin n) :=
  (Finset.univ.image r) ∪ F.biUnion Tri.verts

noncomputable def contourEdges {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => e.1 < e.2 ∧
    (Net.SuppEdge r e.1 e.2 ∨ ∃ f ∈ F, e.1 ∈ f.verts ∧ e.2 ∈ f.verts)

/-- The Euler-one lemma for the actual support-and-face complex. -/
def ContourEulerTarget (N : Net n) : Prop :=
  ∀ {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)), N.IsRow r →
    (∃ i, r i ≠ r (next i)) → R203.ContourData N r F →
    ((contourVertices r F).card : ℤ) - (contourEdges r F).card + F.card = 1

/-- Each undirected complex edge is counted by its incident faces and contour darts. -/
def ContourIncidenceTarget (N : Net n) : Prop :=
  ∀ {c d : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)) (s : Fin d → Fin n), N.IsRow r →
    R203.ContourData N r F → R205.ActualContour N r F s →
    2*((contourEdges r F).card : ℤ) = 3*(F.card : ℤ) + d

/-- The initial inside count form of GB, before rewriting corner sums. -/
def FirstInsideCountTarget (N : Net n) : Prop :=
  ∀ {c d : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)) (s : Fin d → Fin n), N.Balanced r →
    R203.ContourData N r F → R205.ActualContour N r F s →
    2*((R223.sideInterior s F).card : ℤ) + 2*((Finset.univ.image s).card : ℤ) - F.card - d = 2

/-- The initial inside endpoint permutation has one cycle per visited label. -/
def FirstInsideCyclesTarget (N : Net n) : Prop :=
  ∀ {c d : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)) (s : Fin d → Fin n), N.IsRow r →
    R203.ContourData N r F → R205.ActualContour N r F s →
    ∀ (k : Fin d → ℕ) (σ : Equiv.Perm (Fin d)),
    (∀ i, k i < (linkOf N.faces (s i)).length) →
    (∀ i t, t < k i → N.faceOf (s i) ((N.succAt (s i))^[t] (s (next i))) ∈ F) →
    (∀ i, N.faceOf (s i) ((N.succAt (s i))^[k i] (s (next i))) ∉ F) →
    (∀ i, s (σ i) = s i) →
    (∀ i, (N.succAt (s i))^[k i] (s (next i)) = s (R223.prev (σ i))) →
    R223o.numCycles σ = (Finset.univ.image s).card

/-- The initial inside state, including its GB equality. -/
def FirstInsideTarget (N : Net n) : Prop :=
  ∀ {c d : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)) (s : Fin d → Fin n),
    N.Balanced r → R203.ContourData N r F → R205.ActualContour N r F s →
    ∃ σ : Equiv.Perm (Fin d), ∃ k : Fin d → ℕ, R223o.SectorState N s F σ k

/-- The exterior initial GB equality for the positive identity sectors. -/
def FirstOutsideTarget (N : Net n) : Prop :=
  ∀ {c d : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)) (s : Fin d → Fin n),
    N.Balanced r → R203.ContourData N r F → R205.ActualContour N r F s →
    ∃ k : Fin d → ℕ, R223o.SectorState N (s ∘ Fin.rev) (N.faces.toFinset \ F) 1 k

end Chambers.R224
