import Chambers.SixNet.Upper.Data229
import Chambers.SixNet.Upper.First223
import Chambers.SixNet.Upper.Region229
import Chambers.SixNet.Upper.Sweep230o

/-! Round 230, Opus seat: the corrected statements of item 385(b) that (d) gives the Opus seat (5, 11, 12 with its
assembly), with the smaller statements they split into. Those the theorem uses are proved, here or in later files. Items,
`closedItems` (Cl) and `ConnectedItems` are Sol's (Data229); `GoodPair`, `NoFBridge`, `NoSuccess`, `rsec`,
`turning`, `strip` are the record's (Targets229o, Strip229o, Finish229o). -/

namespace Chambers.R230o
open Classical Chambers.R229o
variable {n c : ℕ} {N : Net n}

/-- The items other than the piece of `g`. -/
noncomputable def restItems (N : Net n) (r : Fin c → Fin n) (F : Finset (Tri n)) (g : Tri n) :
    Finset (R229s.Item n) :=
  (R229s.items N r F).erase (Sum.inl (R188.regionFaces N r g))

/-- The open deficit of a face set `L` for the row `r`: vertices off `r` with every face in `L`. -/
noncomputable def openMass (N : Net n) (r : Fin c → Fin n) (L : Finset (Tri n)) : ℤ :=
  ∑ v ∈ N.levelSet r (fun f => if f ∈ L then 1 else 0) 1, N.deficit v

/-- The signed winding: `+1` on `F` off `L`, `-1` on `L`. -/
noncomputable def signedQ (F L : Finset (Tri n)) (f : Tri n) : ℤ :=
  (if f ∈ F \ L then 1 else 0) - (if f ∈ L then 1 else 0)

/-- 5, corrected (385(b)(5)): with no success a good pair costs `balLen`, and every nonempty connected proper set
of its items has closed deficit at most 5. -/
def GoodPairCostItems (N : Net n) : Prop :=
  N.SixNet → NoSuccess N → ∀ {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)), GoodPair N r F →
    (Net.rowLen r : ℕ∞) = N.balLen ∧
    ∀ I ⊂ R229s.items N r F, R229s.ConnectedItems r I → ∑ v ∈ R229s.closedItems I, N.deficit v ≤ 5

/-- 11, corrected (385(b)(11)): for a piece `L` whose removal leaves the other items (wires included) nonempty and
connected, a row `w` with the signed winding is a
balanced pause-free row of length `balLen` on the pair's vertices, every right sector of at least two faces, its
strip balanced, and `D(Cl(items other than L)) - D(L°) ≤ T(w)`. -/
def SignedRowItems (N : Net n) : Prop :=
  N.SixNet → NoSuccess N → ∀ {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)), GoodPair N r F →
    NoFBridge N r F → ∀ g ∈ F, R229s.ConnectedItems r (restItems N r F g) →
      ∃ (d : ℕ) (w : Fin d → Fin n), N.Balanced w ∧ (Net.rowLen w : ℕ∞) = N.balLen ∧ (∀ i, w i ≠ w (next i)) ∧
        N.IsWinding w (signedQ F (R188.regionFaces N r g)) ∧ (∀ v, (∃ i, w i = v) ↔ ∃ i, r i = v) ∧
        (∀ i, 2 ≤ rsec N w i) ∧ N.Balanced (strip N w (rsec N w)) ∧
        ∑ v ∈ R229s.closedItems (restItems N r F g), N.deficit v - openMass N r (R188.regionFaces N r g) ≤
          turning N w

/-! ## The statements 11 splits into -/

/-- 11a'. With no success, no support edge of a good pair has pieces other than `L` on both sides: its two
opposite traversals in the signed row would cancel, an edge between two regions is no bridge, and Euler
reconstruction would give a shorter balanced row. -/
def RestNoFF (N : Net n) : Prop :=
  N.SixNet → NoSuccess N → ∀ {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)), GoodPair N r F →
    NoFBridge N r F → ∀ g ∈ F, R229s.ConnectedItems r (restItems N r F g) →
    ∀ a b, Net.SuppEdge r a b → N.faceOf a b ∈ F \ R188.regionFaces N r g →
      N.faceOf b a ∉ F \ R188.regionFaces N r g

/-- 11b. The strip of the signed row (its released-vertex ledger rests on `sweepAtRelease`): with the
other items' closure light and open `F` at least 7, a shortest balanced signed row as in 11a has every right sector
of at least two faces (a one-face ear would give a shorter balanced row) and a balanced strip. -/
def SignedStrip (N : Net n) : Prop :=
  N.SixNet → ∀ {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)), GoodPair N r F →
    NoFBridge N r F → ∀ g ∈ F, R229s.ConnectedItems r (restItems N r F g) →
    ∑ v ∈ R229s.closedItems (restItems N r F g), N.deficit v ≤ 5 → 7 ≤ openMass N r F →
    ∀ {d : ℕ} (w : Fin d → Fin n), N.Balanced w → (Net.rowLen w : ℕ∞) = N.balLen → (∀ i, w i ≠ w (next i)) →
      N.IsWinding w (signedQ F (R188.regionFaces N r g)) → (∀ v, (∃ i, w i = v) ↔ ∃ i, r i = v) →
      (∀ i t, t < rsec N w i → w (next i) ∉ R229s.closedItems (restItems N r F g) →
          N.faceOf (w (next i)) (fanVert N w i t) ∈ R188.regionFaces N r g) →
      (∀ i, 2 ≤ rsec N w i) ∧ N.Balanced (strip N w (rsec N w))

/-- 11c. One region's boundary tour carries the one-region count (topological): for a region `P` of a
pause-free row with no support edge having `P` on both sides and open deficit at most 6, a row runs each dart of `P`
once (`P` on its left) with the sector state of First223 for identity pairing (each corner one visit), every sector
nonempty and none full. -/
def PieceState (N : Net n) : Prop :=
  ∀ {c : ℕ} (r : Fin c → Fin n), N.IsRow r → (∀ i, r i ≠ r (next i)) → ∀ g ∈ N.faces,
    (∀ a b, Net.SuppEdge r a b → N.faceOf a b ∈ R188.regionFaces N r g → N.faceOf b a ∉ R188.regionFaces N r g) →
    openMass N r (R188.regionFaces N r g) ≤ 6 →
    ∃ (d : ℕ) (s : Fin d → Fin n) (S : R223.SectorState N s (R188.regionFaces N r g)),
      S.sigma = 1 ∧ (∀ i, 0 < S.k i ∧ S.k i < (linkOf N.faces (s i)).length) ∧
      ∀ a b, (Finset.univ.filter fun i => s i = a ∧ s (next i) = b).card =
        if Net.SuppEdge r a b ∧ N.faceOf a b ∈ R188.regionFaces N r g then 1 else 0

/-! ## 12's assembly -/

/-- 12a. Two removable pieces (from `TwoNonCut`, `GoodPairCostItems` and `LowF`): two different pieces, each
leaving the other items nonempty and connected. -/
def RemovablePieces (N : Net n) : Prop :=
  N.SixNet → NoSuccess N → ∀ {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)), GoodPair N r F →
    NoFBridge N r F → ∃ g ∈ F, ∃ g' ∈ F, R188.regionFaces N r g ≠ R188.regionFaces N r g' ∧
      R229s.ConnectedItems r (restItems N r F g) ∧ R229s.ConnectedItems r (restItems N r F g')

/-- 12b. A connected set of at least two items has two items each of whose removal leaves it connected (leaves of
a spanning tree). -/
def TwoNonCut (n : ℕ) : Prop :=
  ∀ {c : ℕ} (r : Fin c → Fin n) (I : Finset (R229s.Item n)), R229s.ConnectedItems r I → 2 ≤ I.card →
    ∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ R229s.ConnectedItems r (I.erase a) ∧ R229s.ConnectedItems r (I.erase b)

/-! ## The turning of tours of items (385(b)(11), second paragraph) -/

/-- The splice of `t` into `s` at slots `i`, `j` with `s i = t j`: `s` from `next i` round to `i`, then `t` from
`next j` round to `j`. -/
def splice {a b : ℕ} (s : Fin a → Fin n) (t : Fin b → Fin n) (i : Fin a) (j : Fin b) (m : Fin (a + b)) : Fin n :=
  if h : m.val < a then s ⟨(i.val + 1 + m.val) % a, Nat.mod_lt _ (by omega)⟩
  else t ⟨(j.val + 1 + (m.val - a)) % b, Nat.mod_lt _ (by have := m.isLt; omega)⟩

/-- The right-sector size at `x` from in-neighbour `p` to out-neighbour `q` (the full degree at a U-turn), as `rsec`. -/
noncomputable def rcorner (N : Net n) (x p q : Fin n) : ℕ :=
  if p = q then (linkOf N.faces x).length else sec N x p q

/-- 11d. The splice of two pause-free rows at a common vertex `x = s i = t j` is a pause-free row with the summed
chain, and only the two corners at `x` change: `T(u) + R₁ + R₂ = T(s) + T(t) + R_s + R_t`. -/
def SpliceTurn (N : Net n) : Prop :=
  ∀ {a b : ℕ} (s : Fin a → Fin n) (t : Fin b → Fin n) (i : Fin a) (j : Fin b), N.IsRow s → N.IsRow t →
    (∀ k, s k ≠ s (next k)) → (∀ k, t k ≠ t (next k)) → s i = t j →
    N.IsRow (splice s t i j) ∧ (∀ m, splice s t i j m ≠ splice s t i j (next m)) ∧
    Net.walkChain (splice s t i j) = Net.walkChain s + Net.walkChain t ∧
    turning N (splice s t i j) + (rcorner N (s i) (s (R223.prev i)) (t (next j)) : ℤ) +
        (rcorner N (s i) (t (R223.prev j)) (s (next i)) : ℤ) =
      turning N s + turning N t + (rsec N s (R223.prev i) : ℤ) + (rsec N t (R223.prev j) : ℤ)

end Chambers.R230o
