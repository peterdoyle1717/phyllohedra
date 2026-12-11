import Chambers.SixNet.Upper.Region229

namespace Chambers.R229s
open Classical
variable {n c : ℕ}

/-- Pieces are face regions; wires retain their two endpoints. -/
abbrev Item (n : ℕ) := Sum (Finset (Tri n)) (Fin n × Fin n)

noncomputable def itemVerts : Item n → Finset (Fin n)
  | .inl P => P.biUnion Tri.verts
  | .inr e => {e.1, e.2}

noncomputable def itemDarts (r : Fin c → Fin n) (N : Net n) : Item n → Finset (Fin n × Fin n)
  | .inl P => Finset.univ.filter fun e => Net.SuppEdge r e.1 e.2 ∧ N.faceOf e.1 e.2 ∈ P
  | .inr e => {e, (e.2, e.1)}

noncomputable def items (N : Net n) (r : Fin c → Fin n) (F : Finset (Tri n)) : Finset (Item n) :=
  (F.image (fun f => Sum.inl (R188.regionFaces N r f))) ∪
    ((Finset.univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ Net.SuppEdge r e.1 e.2 ∧
      N.faceOf e.1 e.2 ∉ F ∧ N.faceOf e.2 e.1 ∉ F).image Sum.inr)

noncomputable def closedItems (I : Finset (Item n)) : Finset (Fin n) := I.biUnion itemVerts

noncomputable def itemBoundary (r : Fin c → Fin n) (i : Item n) : Finset (Fin n) :=
  itemVerts i ∩ Finset.univ.image r

def ConnectedItems (r : Fin c → Fin n) (I : Finset (Item n)) : Prop :=
  I.Nonempty ∧ ∀ i ∈ I, ∀ j ∈ I,
    Relation.ReflTransGen (fun a b => a ∈ I ∧ b ∈ I ∧
      (itemBoundary r a ∩ itemBoundary r b).Nonempty) i j

noncomputable def pairCost (N : Net n) (r : Fin c → Fin n) (F : Finset (Tri n)) : ℕ :=
  ∑ i ∈ items N r F, (itemDarts r N i).card

/-- All entries are finite graph, colour, or deficit conditions. -/
def GoodPair (N : Net n) (r : Fin c → Fin n) (F : Finset (Tri n)) : Prop :=
  N.IsRow r ∧ (∃ i, r i ≠ r (next i)) ∧ F ⊆ N.faces.toFinset ∧
  (∀ f g, N.RegionAdj r f g → (f ∈ F ↔ g ∈ F)) ∧
  (∀ f ∈ F, (∑ v ∈ N.regionVerts r f, N.deficit v) ≤ 5) ∧
  R223.sideMass N r (N.faces.toFinset \ F) ≤ 6 ∧
  (pairCost N r F : ℕ∞) ≤ N.balLen

end Chambers.R229s
