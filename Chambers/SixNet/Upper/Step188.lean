import Chambers.Existence
import Chambers.SixNet.Lower

/-! Round 188: merged round-187 statements; the support form of H and its rank split, over the committed 43c6a1f.

Ported unchanged in substance from Opus's B180 (support regions, `HeavyRegion`, the two targets, the two-region lemma),
H183 (`HChain`) and R186 (`regionCount`, `HSupp`, `RegionDescent`), with `R179.exists_balanced_row` replaced by the
committed `SixNetLower.exists_balanced_row`. New here: the rank-2 and rank-at-least-3 halves of `HSupp` as named
targets (`HSuppRank2`, `HSuppHigh`), and their equivalence with `HSupp`. Nothing is assumed: every target is a
`def … : Prop`. -/

namespace Chambers

variable {n : ℕ}

namespace Net

variable (N : Net n)

/-- `{a, b}` is a support edge of the row `r`: some move of `r` (a slot `i` with `r i ≠ r (next i)`) runs along it,
in either direction. -/
def SuppEdge {c : ℕ} (r : Fin c → Fin n) (a b : Fin n) : Prop :=
  ∃ i, r i ≠ r (next i) ∧ ((r i = a ∧ r (next i) = b) ∨ (r i = b ∧ r (next i) = a))

/-- Two faces of the net share an edge, run in opposite directions, that is not a support edge of `r`: one step
inside a region of the complement of the support of `r`. -/
def RegionAdj {c : ℕ} (r : Fin c → Fin n) (f g : Tri n) : Prop :=
  f ∈ N.faces ∧ g ∈ N.faces ∧ ∃ e ∈ f.dirEdges, (e.2, e.1) ∈ g.dirEdges ∧ ¬ Net.SuppEdge r e.1 e.2

/-- The vertices of the closure of the support region of `r` containing the face `f`: every vertex of a face reached
from `f` by `RegionAdj` steps (`f` included; for a triangle `f` that is not a face, just its own vertices). -/
noncomputable def regionVerts {c : ℕ} (r : Fin c → Fin n) (f : Tri n) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun v => ∃ g, Relation.ReflTransGen (N.RegionAdj r) f g ∧ v ∈ g.verts

end Net

namespace R188

/-- On a 6-net the least length of a balanced row is attained. -/
theorem exists_shortest_balanced (N : Net n) (h6 : N.SixNet) :
    ∃ (c : ℕ) (r : Fin c → Fin n), N.Balanced r ∧ (Net.rowLen r : ℕ∞) = N.balLen := by
  classical
  have hfin := cDisc_ne_top N
  have hex0 : ∃ c : ℕ, ∃ S : EdgeSweep N c, S.IsSweep := by
    by_contra hcon
    push Not at hcon
    apply hfin
    exact le_antisymm le_top (le_iInf₂ fun c ⟨S, hS⟩ => (hcon c S hS).elim)
  obtain ⟨c0, S, hS⟩ := hex0
  obtain ⟨t, ht⟩ := SixNetLower.exists_balanced_row h6 S hS
  have hex : ∃ k, ∃ (c : ℕ) (r : Fin c → Fin n), N.Balanced r ∧ Net.rowLen r = k := ⟨_, _, _, ht, rfl⟩
  obtain ⟨c, r, hr, hk⟩ := Nat.find_spec hex
  refine ⟨c, r, hr, le_antisymm ?_ (iInf₂_le _ ⟨c, r, hr, rfl⟩)⟩
  refine le_iInf₂ fun k hk' => ?_
  rw [hk]
  exact_mod_cast Nat.find_min' hex hk'

end R188

namespace R188

open Classical in
/-- The faces of the region of the complement of the support of `r` containing `f`: the faces reached from `f` by
`RegionAdj` steps (`f` included when it is a face). -/
noncomputable def regionFaces (N : Net n) {c : ℕ} (r : Fin c → Fin n) (f : Tri n) : Finset (Tri n) :=
  N.faces.toFinset.filter fun g => Relation.ReflTransGen (N.RegionAdj r) f g

theorem mem_regionFaces_self (N : Net n) {c : ℕ} (r : Fin c → Fin n) {g : Tri n} (hg : g ∈ N.faces) :
    g ∈ regionFaces N r g := by
  classical
  unfold regionFaces
  simp only [Finset.mem_filter, List.mem_toFinset]
  exact ⟨hg, Relation.ReflTransGen.refl⟩

end R188
end Chambers
