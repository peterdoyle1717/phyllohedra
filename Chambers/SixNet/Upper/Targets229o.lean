import Chambers.SixNet.Upper.Compose226
import Chambers.SixNet.Upper.Finish229o

/-! Round 229, Opus seat, item 384(e)(b): the statements of the walk proof of RouteContour, in order, as `Prop`s on
the stack's definitions (those the theorem uses are proved, here or in later files), with their composition. -/

namespace Chambers.R229o
open Classical
variable {n c : ℕ} {N : Net n}

/-- A pair row: pause-free, winding the indicator of `F`, each directed edge run at most once. Its support is `G`,
the faces off `F` are `X`, the regions of the support inside `F` are the pieces, its length is the cost. -/
def PairRow (N : Net n) {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)) : Prop :=
  N.IsRow r ∧ (∀ i, r i ≠ r (next i)) ∧ (∀ f ∈ F, f ∈ N.faces) ∧
    N.IsWinding r (fun f => if f ∈ F then 1 else 0) ∧ ∀ i j, r i = r j → r (next i) = r (next j) → i = j

/-- A good pair (383(b)): pieces of closed deficit at most 5, open `X` at most 6, cost at most `balLen`. -/
def GoodPair (N : Net n) {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)) : Prop :=
  PairRow N r F ∧ (∀ g ∈ F, ∑ v ∈ N.regionVerts r g, N.deficit v ≤ 5) ∧
    ∑ v ∈ N.levelSet r (fun f => if f ∈ F then 1 else 0) 0, N.deficit v ≤ 6 ∧ (Net.rowLen r : ℕ∞) ≤ N.balLen

/-- No edge of the support has the same piece on both sides. -/
def NoFBridge (N : Net n) {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)) : Prop :=
  ∀ a b, Net.SuppEdge r a b → N.faceOf a b ∈ F → N.faceOf b a ∈ F →
    R188.regionFaces N r (N.faceOf a b) ≠ R188.regionFaces N r (N.faceOf b a)

/-- The right sector size at slot `next i` (the full degree at a U-turn), and the turning `T = Σ (3 - k)`. -/
noncomputable def rsec (N : Net n) (w : Fin c → Fin n) (i : Fin c) : ℕ :=
  if w i = w (next (next i)) then (linkOf N.faces (w (next i))).length
  else sec N (w (next i)) (w i) (w (next (next i)))

noncomputable def turning (N : Net n) (w : Fin c → Fin n) : ℤ := ∑ i, (3 - (rsec N w i : ℤ))

/-- 3. (1) With no success, every region of a shortest balanced row has closed deficit at most 5. -/
def RegionLight (N : Net n) : Prop :=
  N.SixNet → NoSuccess N → ∀ {c : ℕ} (r : Fin c → Fin n), N.Balanced r → (Net.rowLen r : ℕ∞) = N.balLen →
    (∀ i, r i ≠ r (next i)) → ∀ g ∈ N.faces, ∑ v ∈ N.regionVerts r g, N.deficit v ≤ 5

/-- 4. (1) With no success, a shortest balanced row gives a good pair with exactly the same visited
vertices. -/
def GoodPairOfShortest (N : Net n) : Prop :=
  N.SixNet → NoSuccess N → ∀ {c : ℕ} (w : Fin c → Fin n), N.Balanced w → (Net.rowLen w : ℕ∞) = N.balLen →
    (∀ i, w i ≠ w (next i)) → ∃ (d : ℕ) (r : Fin d → Fin n) (F : Finset (Tri n)), GoodPair N r F ∧
      ∀ v, (∃ i, r i = v) ↔ ∃ i, w i = v

/-- 6. (2) Sol's normalization: a good pair gives one with no F-bridge, keeping every old vertex, with open `F`
no larger. -/
def BridgeNormal (N : Net n) : Prop :=
  N.SixNet → NoSuccess N → ∀ {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)), GoodPair N r F →
    ∃ (d : ℕ) (r' : Fin d → Fin n) (F' : Finset (Tri n)), GoodPair N r' F' ∧ NoFBridge N r' F' ∧
      (∀ v, (∃ i, r i = v) → ∃ i, r' i = v) ∧
      ∑ v ∈ N.levelSet r' (fun f => if f ∈ F' then 1 else 0) 1, N.deficit v ≤
        ∑ v ∈ N.levelSet r (fun f => if f ∈ F then 1 else 0) 1, N.deficit v

/-- 7. (3) With no success, open `F` of a good pair is at least 7. -/
def LowF (N : Net n) : Prop :=
  N.SixNet → NoSuccess N → ∀ {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)), GoodPair N r F →
    7 ≤ ∑ v ∈ N.levelSet r (fun f => if f ∈ F then 1 else 0) 1, N.deficit v

/-- 9. (4) At a vertex the strip releases, the sweep of a face is the number of visits whose right sector holds it
(the actual slot fans). -/
def SweepAtRelease (N : Net n) : Prop :=
  ∀ {c : ℕ} (w : Fin c → Fin n) (k : Fin c → ℕ), Fans N w k → ∀ v, (∃ i, w i = v) →
    (∀ t, strip N w k t ≠ v) → ∀ f ∈ N.faces, v ∈ f.verts →
      sweep N w k f = ∑ i, ∑ m ∈ Finset.range (k i),
        if w (next i) = v ∧ f = N.faceOf v (fanVert N w i m) then 1 else 0

/-- 12. (4) With no success, nothing on a good pair's support has positive deficit. -/
def NoConeOnPair (N : Net n) : Prop :=
  N.SixNet → NoSuccess N → ∀ {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)), GoodPair N r F →
    ∀ i, N.deficit (r i) = 0

/-! ## PROVED -/

/-- 10. PROVED: a shortest balanced pause-free row whose strip (all right sectors of at least two faces) is balanced
turns `T ≤ 0`, the strip having length `Σ (k - 2) = len - T`. -/
theorem turning_nonpos {w : Fin c → Fin n} (hl : (Net.rowLen w : ℕ∞) = N.balLen)
    (hm : ∀ i, w i ≠ w (next i)) (hF : Fans N w (rsec N w)) (hs : N.Balanced (strip N w (rsec N w))) :
    turning N w ≤ 0 := by
  have h1 := R180.balLen_le_rowLen hs
  rw [← hl, strip_rowLen hF] at h1
  have h2 := ENat.coe_le_coe.mp h1
  have hw : Net.rowLen w = c := by
    unfold Net.rowLen
    rw [Finset.filter_true_of_mem (fun t _ => hm t), Finset.card_univ, Fintype.card_fin]
  rw [hw] at h2
  unfold turning
  have h3 : ((∑ i, (rsec N w i - 2) : ℕ) : ℤ) = ∑ i, ((rsec N w i : ℤ) - 2) := by
    push_cast [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by have := hF.two i; omega
  have h4 : (c : ℤ) ≤ ∑ i, ((rsec N w i : ℤ) - 2) := by rw [← h3]; exact_mod_cast h2
  have h5 : ∑ i : Fin c, (3 - (rsec N w i : ℤ)) = 3 * c - ∑ i, (rsec N w i : ℤ) := by
    rw [Finset.sum_sub_distrib]; simp; ring
  have h6 : ∑ i : Fin c, ((rsec N w i : ℤ) - 2) = ∑ i, (rsec N w i : ℤ) - 2 * c := by
    rw [Finset.sum_sub_distrib]; simp; ring
  linarith

/-- 13. PROVED (composition): `NoCone` from `GoodPairOfShortest` and `NoConeOnPair`. -/
theorem noCone_of (hG : GoodPairOfShortest N) (hP : NoConeOnPair N) (h6 : N.SixNet) (hn : NoSuccess N) :
    NoCone N := by
  intro c w hb hl i
  obtain ⟨d, S, -, hS, -, hSl, hSi, hSm⟩ := R196.moving_representative w hb
  obtain ⟨d', r, F, hgood, hv⟩ := hG h6 hn S hS (by rw [hSl]; exact hl) hSm
  have hmem : w i ∈ Finset.univ.image S := by rw [hSi]; exact Finset.mem_image_of_mem w (Finset.mem_univ i)
  obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hmem
  obtain ⟨j, hj⟩ := (hv (w i)).mpr ⟨s, hs⟩
  rw [← hj]
  exact hP h6 hn r F hgood j

/-- 15. PROVED (composition): the upper bound of the 6-net theorem from the two open (1)-(4) statements. -/
theorem sixNetUpper_of (hG : GoodPairOfShortest N) (hP : NoConeOnPair N) : SixNetUpper N :=
  C226.sixNetUpper_of_routeContour (routeContour_of_noCone (noCone_of hG hP))

end Chambers.R229o
