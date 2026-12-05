import Chambers.OrderSweep
import Chambers.Cap

namespace Chambers

variable {n : ℕ}

namespace Net

variable (N : Net n)

/-- The tag of slot `i` of frame `t`; `none` past the ends. -/
def orderTag (σ : Order n) (c t i : ℕ) : Option (Tri n) := (N.frameAt σ c t).tag.getD i none

/-- The prefix annotating frame `t`; `∅` past the last frame. -/
def orderX (σ : Order n) (c t : ℕ) : Finset (Fin n) := (N.frameAt σ c t).X

/-- `τ_F f`: the index of the first frame whose state has majority 1 on `f`, or the number of frames if there is
none. -/
def orderTauF (σ : Order n) (c : ℕ) (f : Tri n) : ℕ := (N.frameList σ c).findIdx fun F => majority (faceBits σ F.Z f)

/-- A count of rows, read as the lane of a passage `p` of band `a < b`. If `p` is tagged `faceOf a b`: the number
of rows of the band's passages with that tag later than `p`'s row if it is before `τ_F (faceOf a b)`, earlier
otherwise. Else: the number of rows tagged `faceOf a b`, plus the number of rows tagged `faceOf b a` earlier than
`p`'s row if it is before `τ_F (faceOf b a)`, later otherwise. Through `orderTag_spec`, `orderTag_row_inj` and
`orderTag_block`, this is the position of `p` in the lane word `L ++ R`, `L` the passages tagged `faceOf a b`
(before `τ_F`: decreasing row; after: increasing), `R` those tagged `faceOf b a` (before: increasing; after:
decreasing). -/
def orderLane (σ : Order n) (c : ℕ) (p : (N.orderSweep σ c).Pass) : ℕ :=
  let a := p.edge.1
  let b := p.edge.2
  let t : ℕ := p.1.1
  let fL := N.faceOf a b
  let fR := N.faceOf b a
  let rows (f : Tri n) : Finset ℕ := (Finset.univ.filter fun q : (N.orderSweep σ c).Pass =>
    q.edge = p.edge ∧ N.orderTag σ c q.1.1 q.1.2 = some f).image fun q => (q.1.1 : ℕ)
  if N.orderTag σ c t p.1.2 = some fL then
    (if t < N.orderTauF σ c fL then ((rows fL).filter (t < ·)).card else ((rows fL).filter (· < t)).card)
  else
    (rows fL).card +
      (if t < N.orderTauF σ c fR then ((rows fR).filter (· < t)).card else ((rows fR).filter (t < ·)).card)

/-- The gap times: gap 0 at `τ_F (faceOf a b)`; gap `k + 1`, for `k + 1 ≤ passCount a b`, the supremum over the
passages of band `(a, b)` with `orderLane = k` of their row if they run from `b` to `a` and their row plus one if
from `a` to `b` (`0` if there is none); above `passCount a b`, `τ_F (faceOf b a)`. With one passage in each lane
(`orderLane_inj`), gap `k + 1` is at the row of lane `k`, or one later. -/
def orderTauG (σ : Order n) (c : ℕ) (a b : Fin n) (k : ℕ) : ℕ :=
  if k = 0 then N.orderTauF σ c (N.faceOf a b)
  else if k ≤ (N.orderSweep σ c).passCount a b then
    (Finset.univ.filter fun q : (N.orderSweep σ c).Pass => q.edge = (a, b) ∧ N.orderLane σ c q = k - 1).sup
      fun q => if q.dst < q.src then (q.1.1 : ℕ) else q.1.1 + 1
  else N.orderTauF σ c (N.faceOf b a)

variable {N}

/-- A square cut `B–D'` into degenerate triangles gives degenerate triangles when read backward in time and cut
`A–C`. -/
private theorem owE_sq_rev {A B C D : Fin n} (h : ∀ y ∈ squareTriangles A B C D true, Degen y) :
    ∀ y ∈ squareTriangles D C B A false, Degen y := by
  simp only [squareTriangles, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Degen] at h ⊢
  grind

/-- If a column of a square keeps its vertex, or its top and its bottom are both constant, and the cut `A–C` gives
degenerate triangles, so does the cut `B–D'`. -/
private theorem owE_sq_true_of_false {A B C D : Fin n} (hc : D = A ∨ C = B ∨ (B = A ∧ D = C))
    (h : ∀ y ∈ squareTriangles A B C D false, Degen y) : ∀ y ∈ squareTriangles A B C D true, Degen y := by
  simp only [squareTriangles, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Degen] at h ⊢
  rcases hc with rfl | rfl | ⟨rfl, rfl⟩ <;> grind

/-- Read backward in time and cut `A–C`, a step whose cut `B–D'` gives degenerate triangles gives degenerate
triangles. -/
private theorem owE_stepTris_rev {r r' : List (Fin n)} (hl : r.length = r'.length)
    (h : ∀ y ∈ N.stepTris r r' true, Degen y) : ∀ y ∈ N.stepTris r' r false, Degen y := by
  intro y hy
  simp only [stepTris, List.mem_flatMap, List.mem_range] at hy h
  obtain ⟨i, hi, hy⟩ := hy
  rw [← hl] at hi hy
  exact owE_sq_rev (fun y' hy' => h y' ⟨i, hi, hy'⟩) y hy

/-- A step that changes one slot: if its cut `A–C` gives degenerate triangles, so does its cut `B–D'`. -/
private theorem owE_stepTris_set {r : List (Fin n)} {p : ℕ} {v : Fin n}
    (h : ∀ y ∈ N.stepTris r (r.set p v) false, Degen y) : ∀ y ∈ N.stepTris r (r.set p v) true, Degen y := by
  intro y hy
  simp only [stepTris, List.mem_flatMap, List.mem_range] at hy h
  obtain ⟨i, hi, hy⟩ := hy
  refine owE_sq_true_of_false ?_ (fun y' hy' => h y' ⟨i, hi, hy'⟩) y hy
  by_cases hpi : p = i
  · subst hpi
    by_cases hpj : p = (p + 1) % r.length
    · exact Or.inr (Or.inr ⟨by rw [← hpj], by rw [← hpj]⟩)
    · exact Or.inr (Or.inl (by simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hpj]))
  · exact Or.inl (by simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hpi])

/-- A step from the frame of `a` to the frame of `b` with only degenerate triangles: the states `Z` of the two frames
are equal, the row of `b` has length `c`, and every triangle of `N.stepTris a.1.row b.1.row b.2` (one square for each
slot of the row of `a`, vertices read with default `N.v0`, cut by the diagonal `b.2` of `b`) is `Degen` (has a
repeated vertex); for an empty row of `a` there is no triangle. The diagonal `a.2`, the prefixes `X` and the tags
are not read. Nothing is asserted of the length of the row of `a`, nor that the vertices in each slot of the two rows
are equal or adjacent, nor that the triangles span. -/
private def owE_Trans (N : Net n) (c : ℕ) (a b : Frame n × Bool) : Prop :=
  a.1.Z = b.1.Z ∧ b.1.row.length = c ∧ ∀ y ∈ N.stepTris a.1.row b.1.row b.2, Degen y

/-- `1` if `majority (faceBits σ Z f) = false` and `majority (faceBits σ Z' f) = true`, else `0`, where `majority` is
`true` when at least two of its three bits are. So `0` when the two majorities are equal, and also `0` when the
majority goes from `true` to `false`; `Z ⊆ Z'` is not assumed. -/
private def owE_turn (σ : Order n) (f : Tri n) (Z Z' : Finset (Fin n × Fin n)) : ℕ :=
  if majority (faceBits σ Z f) = false ∧ majority (faceBits σ Z' f) = true then 1 else 0

/-- A step for the face `f` from the frame of `a` to the frame of `b`: the state of `a` is contained in the state of
`b`; the row of `b` has length `c`; and over the triangles `y` of `N.stepTris a.1.row b.1.row b.2` (one square for
each slot of the row of `a`, vertices read with default `N.v0`, cut by the diagonal `b.2` of `b`), the sum of
`faceMatch y f`, in `ℤ`, is minus `owE_turn σ f a.1.Z b.1.Z`, and the number of `y`, with repetitions, with
`faceMatch y f ≠ 0` is `owE_turn σ f a.1.Z b.1.Z`: sum `0` and count `0`, or sum `-1` and count `1`. For an empty
row of `a` there is no triangle, and the condition asks `owE_turn σ f a.1.Z b.1.Z = 0`. The diagonal `a.2`, the
prefixes `X` and the tags are not read. Nothing is asserted of the length of the row of `a`, of faces other than `f`,
nor that the vertices in each slot of the two rows are equal or adjacent, nor that the triangles span. -/
private def owE_Step (N : Net n) (σ : Order n) (c : ℕ) (f : Tri n) (a b : Frame n × Bool) : Prop :=
  a.1.Z ⊆ b.1.Z ∧ b.1.row.length = c ∧
    ((N.stepTris a.1.row b.1.row b.2).map (faceMatch · f)).sum = -(owE_turn σ f a.1.Z b.1.Z : ℤ) ∧
    ((N.stepTris a.1.row b.1.row b.2).filter fun y => faceMatch y f ≠ 0).length = owE_turn σ f a.1.Z b.1.Z

/-- A transport step is a step of the movie for every face. -/
private theorem owE_step_of_trans {σ : Order n} {c : ℕ} {f : Tri n} (hf : f ∈ N.faces) {a b : Frame n × Bool}
    (h : owE_Trans N c a b) : owE_Step N σ c f a b := by
  obtain ⟨hZ, hl, hd⟩ := h
  have h0 : ∀ y ∈ N.stepTris a.1.row b.1.row b.2, faceMatch y f = 0 := fun y hy => by
    obtain ⟨y1, y2, y3⟩ := y
    exact faceMatch_eq_zero_of_degenerate (N.distinct f hf) (hd _ hy)
  have ht : owE_turn σ f a.1.Z b.1.Z = 0 := by
    unfold owE_turn
    rw [hZ]
    split_ifs with hc
    · exact absurd (hc.1.symm.trans hc.2) Bool.false_ne_true
    · rfl
  refine ⟨hZ ▸ subset_rfl, hl, ?_, ?_⟩
  · rw [ht, List.sum_eq_zero]
    · simp
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      exact h0 y hy
  · rw [ht, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro y hy
    simp [h0 y hy]

/-- The majority on a face does not turn back from `1` to `0` as the state grows. -/
private theorem owE_majority_mono {σ : Order n} {f : Tri n} {Z Z' : Finset (Fin n × Fin n)} (h : Z ⊆ Z')
    (hm : majority (faceBits σ Z f) = true) : majority (faceBits σ Z' f) = true := by
  unfold faceBits at hm ⊢
  split at hm
  · simp only [majority, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm ⊢
    rcases hm with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact Or.inl (Or.inl ⟨h h1, h h2⟩)
    · exact Or.inl (Or.inr ⟨h h1, h h2⟩)
    · exact Or.inr ⟨h h1, h h2⟩
  · simp [majority] at hm

/-- The majority on a face is `0` on the empty state. -/
private theorem owE_majority_empty (σ : Order n) (f : Tri n) : majority (faceBits σ ∅ f) = false := by
  unfold faceBits
  split <;> simp [majority]

/-- The majority on a face is `1` when every edge is in the state. -/
private theorem owE_majority_all {σ : Order n} {f : Tri n} (hf : f ∈ N.faces) :
    majority (faceBits σ N.uedges.toFinset f) = true := by
  obtain ⟨p, q, r, hs, hpq, hqr, hv⟩ := N.rankSort_spec σ hf
  have hp : p ∈ f.verts := by rw [hv]; simp
  have hq : q ∈ f.verts := by rw [hv]; simp
  have hr : r ∈ f.verts := by rw [hv]; simp
  have hpq' : p ≠ q := fun h => by subst h; omega
  have hqr' : q ≠ r := fun h => by subst h; omega
  have hpr' : p ≠ r := fun h => by subst h; omega
  simp [faceBits, hs, majority, N.upair_mem_uedges_of_verts hf hp hq hpq',
    N.upair_mem_uedges_of_verts hf hq hr hqr', N.upair_mem_uedges_of_verts hf hp hr hpr']

/-- The transport of a row, with the row in front: the rotations by `0, …, q₀ - 1`, then the pause moves from the
rotation by `q₀`; diagonal `true` on the rotations and `false` on the pause moves. -/
private theorem owE_toNF_eq (r : TRow n) : ((N.toNF r).1 = [] ∧ (N.toNF r).2 = []) ∨
    ∃ q₀ : ℕ, r :: (N.toNF r).1 = (List.range q₀).map (fun k => (r.1.rotate k, r.2.rotate k)) ++
      (packMoves (r.2.rotate q₀)).scanl N.pauseMove (r.1.rotate q₀, r.2.rotate q₀) ∧
      (N.toNF r).2 = List.replicate q₀ true ++ List.replicate (packMoves (r.2.rotate q₀)).length false := by
  unfold toNF
  dsimp only
  split
  · exact Or.inl ⟨rfl, rfl⟩
  · rename_i q₀ _
    refine Or.inr ⟨q₀, ?_, rfl⟩
    have hB : (packMoves (r.2.rotate q₀)).scanl N.pauseMove (r.1.rotate q₀, r.2.rotate q₀) =
        (r.1.rotate q₀, r.2.rotate q₀) ::
          ((packMoves (r.2.rotate q₀)).scanl N.pauseMove (r.1.rotate q₀, r.2.rotate q₀)).tail := by
      cases packMoves (r.2.rotate q₀) <;> simp
    have h1 : (List.range (q₀ + 1)).map (fun k => (r.1.rotate k, r.2.rotate k)) =
        (List.range q₀).map (fun k => (r.1.rotate k, r.2.rotate k)) ++ [(r.1.rotate q₀, r.2.rotate q₀)] := by
      simp [List.range_succ]
    have h2 : (List.range (q₀ + 1)).map (fun k => (r.1.rotate k, r.2.rotate k)) =
        r :: (List.range q₀).map (fun k => (r.1.rotate (k + 1), r.2.rotate (k + 1))) := by
      simp [List.range_succ_eq_map]
    have key : ∀ B : List (TRow n), B = (r.1.rotate q₀, r.2.rotate q₀) :: B.tail →
        r :: ((List.range q₀).map (fun k => (r.1.rotate (k + 1), r.2.rotate (k + 1))) ++ B.tail) =
          (List.range q₀).map (fun k => (r.1.rotate k, r.2.rotate k)) ++ B := by
      intro B hB'
      conv_rhs => rw [hB']
      rw [← List.cons_append, ← h2, h1, List.append_assoc, List.singleton_append]
    exact key _ hB

/-- The rows of the transport of `r` have the length of `r`. -/
private theorem owE_toNF_length (r : TRow n) : ∀ F ∈ (N.toNF r).1, F.1.length = r.1.length := by
  have key : ∀ (pm : List ℕ) (r₀ : TRow n), ∀ F ∈ pm.scanl N.pauseMove r₀, F.1.length = r₀.1.length := by
    intro pm
    induction pm with
    | nil =>
      intro r₀ F hF
      rw [List.scanl_nil, List.mem_singleton] at hF
      rw [hF]
    | cons p pm ih =>
      intro r₀ F hF
      rw [List.scanl_cons, List.mem_cons] at hF
      rcases hF with rfl | hF
      · rfl
      · rw [ih _ F hF]
        simp [pauseMove]
  rcases owE_toNF_eq (N := N) r with ⟨h, -⟩ | ⟨q₀, hL, -⟩
  · simp [h]
  · intro F hF
    have hF' : F ∈ r :: (N.toNF r).1 := List.mem_cons_of_mem _ hF
    rw [hL] at hF'
    rcases List.mem_append.mp hF' with hF' | hF'
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hF'
      simp
    · rw [key _ _ F hF']
      simp

/-- The transport of `r` has one diagonal per frame. -/
private theorem owE_toNF_diag_length (r : TRow n) : (N.toNF r).2.length = (N.toNF r).1.length := by
  rcases owE_toNF_eq (N := N) r with ⟨h1, h2⟩ | ⟨q₀, hL, hD⟩
  · simp [h1, h2]
  · have := congrArg List.length hL
    simp only [List.length_cons, List.length_append, List.length_map, List.length_range, List.length_scanl] at this
    rw [hD]
    simp only [List.length_append, List.length_replicate]
    omega

/-- Each step of the transport of `r` is cut `B–D'`, or changes one slot. -/
private theorem owE_toNF_step (r : TRow n) (i : ℕ) (hi : i + 1 < (r :: (N.toNF r).1).length) :
    (N.toNF r).2.getD i false = true ∨
      ∃ p v, ((r :: (N.toNF r).1).getD (i + 1) ([], [])).1 = ((r :: (N.toNF r).1).getD i ([], [])).1.set p v := by
  rcases owE_toNF_eq (N := N) r with ⟨h1, -⟩ | ⟨q₀, hL, hD⟩
  · simp [h1] at hi
  · rw [hD, hL]
    rw [hL] at hi
    by_cases hiq : i < q₀
    · left
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hiq)]
      simp [hiq]
    · right
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hiq)
      have hlen : ((List.range q₀).map (fun k => (r.1.rotate k, r.2.rotate k))).length = q₀ := by simp
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega), hlen,
        show q₀ + j + 1 - q₀ = j + 1 by omega, show q₀ + j - q₀ = j by omega]
      simp only [List.length_append, List.length_map, List.length_range, List.length_scanl] at hi
      set pm := packMoves (r.2.rotate q₀)
      have hj : j < pm.length := by omega
      have hj' : j < (pm.scanl N.pauseMove (r.1.rotate q₀, r.2.rotate q₀)).length := by simp; omega
      have hs : (pm.scanl N.pauseMove (r.1.rotate q₀, r.2.rotate q₀))[j + 1]? =
          some (N.pauseMove (pm.scanl N.pauseMove (r.1.rotate q₀, r.2.rotate q₀))[j] pm[j]) := by
        rw [List.getElem?_succ_scanl, List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj]
        rfl
      rw [hs, List.getElem?_eq_getElem hj']
      exact ⟨pm[j], _, rfl⟩

/-- On a state of chain `k`, the normal form has `c` slots. -/
private theorem owE_nfRow_length {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {k : ℕ} (hk : k + 2 ≤ n)
    {y : Finset (Fin n × Fin n)}
    (hy : y ∈ N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k) (N.boxMin σ (k + 1))) :
    (N.nfRow (N.ringWord (σ.X (k + 1)) y) (N.ringFaces (σ.X (k + 1))) c).1.length = c := by
  have hcs := N.chain_spec h hk
  simp only at hcs
  obtain ⟨hB, hE⟩ := hcs.2.2.1 y hy
  have hm := N.moves_eq_energy (h.1 (k + 1) (by omega) (by omega)) hB
  unfold nfRow
  dsimp only
  split
  · simp
  · simp only [List.length_append, List.length_map, List.length_rotate, List.length_replicate]
    omega

/-- A transport run forward: frames with the rows `rs`, the state `Z`, and the diagonals `ds` of the steps. -/
private theorem owE_fwd_chain {c : ℕ} (X : Finset (Fin n)) (Z : Finset (Fin n × Fin n)) (rs : List (TRow n))
    (ds : List Bool) (hds : ds.length + 1 = rs.length) (hlen : ∀ r ∈ rs, r.1.length = c)
    (hdeg : ∀ (i : ℕ) (hi : i + 1 < rs.length), ∀ y ∈ N.stepTris rs[i].1 rs[i + 1].1 (ds.getD i false), Degen y) :
    List.IsChain (owE_Trans N c) ((rs.zip (false :: ds)).map fun rd => ((⟨rd.1.1, rd.1.2, X, Z⟩ : Frame n), rd.2)) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [List.length_map, List.length_zip, List.length_cons] at hi
  have hi' : i + 1 < rs.length := by omega
  have hd : (false :: ds)[i + 1]'(by simp; omega) = ds.getD i false := by
    rw [List.getElem_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  simp only [List.getElem_map, List.getElem_zip]
  refine ⟨rfl, hlen _ (List.getElem_mem _), ?_⟩
  rw [hd]
  exact hdeg i hi'

/-- A transport run backward: frames with the rows `rs` in reverse order, the state `Z`, all cut `A–C`. -/
private theorem owE_back_chain {c : ℕ} (X : Finset (Fin n)) (Z : Finset (Fin n × Fin n)) (rs : List (TRow n))
    (hlen : ∀ r ∈ rs, r.1.length = c)
    (hdeg : ∀ (i : ℕ) (hi : i + 1 < rs.length), ∀ y ∈ N.stepTris rs[i + 1].1 rs[i].1 false, Degen y) :
    List.IsChain (owE_Trans N c) (rs.reverse.map fun r => ((⟨r.1, r.2, X, Z⟩ : Frame n), false)) := by
  rw [List.isChain_map, List.isChain_reverse, List.isChain_iff_getElem]
  intro i hi
  exact ⟨rfl, hlen _ (List.getElem_mem _), hdeg i hi⟩

/-- Read backward and cut `A–C`, every step of the transport of `r` gives degenerate triangles, when every step read
forward with its own diagonal does. -/
private theorem owE_toNF_back (r : TRow n)
    (hdeg : ∀ (i : ℕ) (hi : i + 1 < (r :: (N.toNF r).1).length),
      ∀ y ∈ N.stepTris (r :: (N.toNF r).1)[i].1 (r :: (N.toNF r).1)[i + 1].1 ((N.toNF r).2.getD i false), Degen y) :
    ∀ (i : ℕ) (hi : i + 1 < (r :: (N.toNF r).1).length),
      ∀ y ∈ N.stepTris (r :: (N.toNF r).1)[i + 1].1 (r :: (N.toNF r).1)[i].1 false, Degen y := by
  intro i hi
  have hlen : ∀ F ∈ r :: (N.toNF r).1, F.1.length = r.1.length := by
    intro F hF
    rcases List.mem_cons.mp hF with rfl | hF
    · rfl
    · exact owE_toNF_length r F hF
  have hl : (r :: (N.toNF r).1)[i].1.length = (r :: (N.toNF r).1)[i + 1].1.length := by
    rw [hlen _ (List.getElem_mem _), hlen _ (List.getElem_mem _)]
  apply owE_stepTris_rev hl
  have hd := hdeg i hi
  have hgi : (r :: (N.toNF r).1).getD i ([], []) = (r :: (N.toNF r).1)[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hgi1 : (r :: (N.toNF r).1).getD (i + 1) ([], []) = (r :: (N.toNF r).1)[i + 1] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  cases hb : (N.toNF r).2.getD i false
  · rcases owE_toNF_step r i hi with hd' | ⟨p, v, hpv⟩
    · rw [hb] at hd'
      exact absurd hd' Bool.false_ne_true
    · rw [hgi, hgi1] at hpv
      rw [hb, hpv] at hd
      rw [hpv]
      exact owE_stepTris_set hd
  · rw [hb] at hd
    exact hd

/-- The rows of the transport of `r`, with `r` in front, have the length of its end. -/
private theorem owE_toNF_all_length {c : ℕ} (r E : TRow n) (hE : (N.toNF r).1.getLast?.getD r = E)
    (hc : E.1.length = c) : ∀ F ∈ r :: (N.toNF r).1, F.1.length = c := by
  have hr : r.1.length = c := by
    cases hl : (N.toNF r).1.getLast? with
    | none =>
      rw [hl, Option.getD_none] at hE
      rw [hE, hc]
    | some F =>
      rw [hl, Option.getD_some] at hE
      rw [← owE_toNF_length r F (List.mem_of_getLast? hl), hE, hc]
  intro F hF
  rcases List.mem_cons.mp hF with rfl | hF
  · exact hr
  · rw [owE_toNF_length r F hF, hr]

/-- A chain step only adds edges. -/
private theorem owE_subset_applyStep (X : Finset (Fin n)) (x : Finset (Fin n × Fin n)) (st : ChainStep) :
    x ⊆ N.applyStep X x st := by
  cases st with
  | flip i => exact Finset.subset_insert _ _
  | tube => exact Finset.subset_union_left

/-- From a state to a larger one, the majority on `f` changes exactly when it turns from `0` to `1`. -/
private theorem owE_turn_eq {σ : Order n} {f : Tri n} {x x' : Finset (Fin n × Fin n)} (hsub : x ⊆ x') :
    owE_turn σ f x x' = if (majority (faceBits σ x f) != majority (faceBits σ x' f)) then 1 else 0 := by
  have hmono := owE_majority_mono (σ := σ) (f := f) hsub
  unfold owE_turn
  revert hmono
  cases majority (faceBits σ x f) <;> cases majority (faceBits σ x' f) <;> simp

/-- The block of one chain step, given the ends `A` and `B` of the transports of its two strip rows, the degenerate
transport steps, and the cover of the strip: after a frame showing `A` with the state `x`, its steps are steps of the
movie for the face `f`, and its last frame shows `B` with the state `x'`. -/
private theorem owE_block_gen {σ : Order n} {c : ℕ} {f : Tri n} (hf : f ∈ N.faces) (X : Finset (Fin n))
    {x x' : Finset (Fin n × Fin n)} (hsub : x ⊆ x') (rr : TRow n × TRow n) (A B : TRow n)
    (hA : (N.toNF rr.1).1.getLast?.getD rr.1 = A) (hB : (N.toNF rr.2).1.getLast?.getD rr.2 = B)
    (hdeg : ∀ r ∈ [rr.1, rr.2], ∀ (i : ℕ) (hi : i + 1 < (r :: (N.toNF r).1).length),
      ∀ y ∈ N.stepTris (r :: (N.toNF r).1)[i].1 (r :: (N.toNF r).1)[i + 1].1 ((N.toNF r).2.getD i false), Degen y)
    (hAl : A.1.length = c) (hBl : B.1.length = c)
    (hsum : ((N.stepTris rr.1.1 rr.2.1 false).map (faceMatch · f)).sum =
      if (majority (faceBits σ x f) != majority (faceBits σ x' f)) then -1 else 0)
    (hcnt : ((N.stepTris rr.1.1 rr.2.1 false).filter fun y => faceMatch y f ≠ 0).length =
      if (majority (faceBits σ x f) != majority (faceBits σ x' f)) then 1 else 0)
    (prev : Frame n × Bool) (hrow : prev.1.row = A.1) (hZ : prev.1.Z = x) :
    List.IsChain (owE_Step N σ c f) (prev :: ((((if (N.toNF rr.1).1.isEmpty then []
        else (N.toNF rr.1).1.dropLast.reverse ++ [rr.1]).map fun r => ((⟨r.1, r.2, X, x⟩ : Frame n), false)) ++
        [((⟨rr.2.1, rr.2.2, X, x'⟩ : Frame n), false)]) ++
        ((N.toNF rr.2).1.zip (N.toNF rr.2).2).map fun rd => ((⟨rd.1.1, rd.1.2, X, x'⟩ : Frame n), rd.2))) ∧
      ∀ e ∈ (prev :: ((((if (N.toNF rr.1).1.isEmpty then []
        else (N.toNF rr.1).1.dropLast.reverse ++ [rr.1]).map fun r => ((⟨r.1, r.2, X, x⟩ : Frame n), false)) ++
        [((⟨rr.2.1, rr.2.2, X, x'⟩ : Frame n), false)]) ++
        ((N.toNF rr.2).1.zip (N.toNF rr.2).2).map fun rd => ((⟨rd.1.1, rd.1.2, X, x'⟩ : Frame n), rd.2))).getLast?,
        e.1.row = B.1 ∧ e.1.Z = x' := by
  have hlen1 := owE_toNF_all_length rr.1 A hA hAl
  have hlen2 := owE_toNF_all_length rr.2 B hB hBl
  have hd1 := hdeg rr.1 (by simp)
  have hd2 := hdeg rr.2 (by simp)
  -- the transport of the first strip row, run backward
  obtain ⟨e₀, hback, he₀, he₀r, he₀Z⟩ : ∃ e₀ : Frame n × Bool,
      List.IsChain (owE_Trans N c) (prev :: ((if (N.toNF rr.1).1.isEmpty then []
        else (N.toNF rr.1).1.dropLast.reverse ++ [rr.1]).map fun r => ((⟨r.1, r.2, X, x⟩ : Frame n), false))) ∧
      (prev :: ((if (N.toNF rr.1).1.isEmpty then []
        else (N.toNF rr.1).1.dropLast.reverse ++ [rr.1]).map fun r => ((⟨r.1, r.2, X, x⟩ : Frame n), false))).getLast? =
        some e₀ ∧ e₀.1.row = rr.1.1 ∧ e₀.1.Z = x := by
    by_cases hfr : (N.toNF rr.1).1 = []
    · have hrA : rr.1 = A := by simpa [hfr] using hA
      refine ⟨prev, ?_, ?_, ?_, hZ⟩
      · simp only [hfr, List.isEmpty_nil, if_true, List.map_nil]
        exact List.isChain_singleton _
      · simp only [hfr, List.isEmpty_nil, if_true, List.map_nil, List.getLast?_singleton]
      · rw [hrow, hrA]
    · have hne : (N.toNF rr.1).1.isEmpty = false := by simpa using hfr
      have hlast : (N.toNF rr.1).1.getLast hfr = A := by
        rw [← hA, List.getLast?_eq_some_getLast hfr, Option.getD_some]
      have hrev : (rr.1 :: (N.toNF rr.1).1).reverse =
          (N.toNF rr.1).1.getLast hfr :: ((N.toNF rr.1).1.dropLast.reverse ++ [rr.1]) := by
        conv_lhs => rw [← List.dropLast_concat_getLast hfr]
        simp
      have hc := owE_back_chain X x (rr.1 :: (N.toNF rr.1).1) hlen1 (owE_toNF_back rr.1 hd1)
      rw [hrev, List.map_cons] at hc
      simp only [hne, Bool.false_eq_true, if_false]
      refine ⟨((⟨rr.1.1, rr.1.2, X, x⟩ : Frame n), false), ?_, ?_, rfl, rfl⟩
      · rw [List.isChain_cons] at hc ⊢
        refine ⟨fun y hy => ?_, hc.2⟩
        have h3 := hc.1 y hy
        unfold owE_Trans at h3 ⊢
        obtain ⟨h3a, h3b, h3c⟩ := h3
        refine ⟨hZ.trans h3a, h3b, ?_⟩
        rw [hrow, ← hlast]
        exact h3c
      · rw [List.map_append, List.map_cons, List.map_nil, ← List.cons_append, List.getLast?_concat]
  -- the strip
  have hstrip : owE_Step N σ c f e₀ ((⟨rr.2.1, rr.2.2, X, x'⟩ : Frame n), false) := by
    unfold owE_Step
    dsimp only
    rw [he₀r, he₀Z, owE_turn_eq hsub]
    refine ⟨hsub, hlen2 _ (List.mem_cons_self ..), ?_, hcnt⟩
    rw [hsum]
    split_ifs <;> simp
  -- the transport of the second strip row, run forward
  have hfwd := owE_fwd_chain X x' (rr.2 :: (N.toNF rr.2).1) (N.toNF rr.2).2
    (by simp [owE_toNF_diag_length]) hlen2 hd2
  have hfwd_eq : ((⟨rr.2.1, rr.2.2, X, x'⟩ : Frame n), false) :: ((N.toNF rr.2).1.zip (N.toNF rr.2).2).map
      (fun rd => ((⟨rd.1.1, rd.1.2, X, x'⟩ : Frame n), rd.2)) =
      ((rr.2 :: (N.toNF rr.2).1).zip (false :: (N.toNF rr.2).2)).map
        fun rd => ((⟨rd.1.1, rd.1.2, X, x'⟩ : Frame n), rd.2) := by
    simp
  have hsplit : ∀ (L₁ : List (Frame n × Bool)) (s : Frame n × Bool) (L₂ : List (Frame n × Bool)),
      prev :: ((L₁ ++ [s]) ++ L₂) = (prev :: L₁) ++ (s :: L₂) := by
    intros
    simp
  rw [hsplit, hfwd_eq]
  refine ⟨List.IsChain.append (hback.imp fun a b hab => owE_step_of_trans hf hab)
    (hfwd.imp fun a b hab => owE_step_of_trans hf hab) ?_, ?_⟩
  · intro a ha b hb
    rw [he₀, Option.mem_def, Option.some.injEq] at ha
    subst ha
    simp only [List.zip_cons_cons, List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst hb
    exact hstrip
  · intro e he
    have hL : (((rr.2 :: (N.toNF rr.2).1).zip (false :: (N.toNF rr.2).2)).map
        fun rd => ((⟨rd.1.1, rd.1.2, X, x'⟩ : Frame n), rd.2)) ≠ [] := by simp
    rw [List.getLast?_append, List.getLast?_eq_some_getLast hL, Option.some_or,
      ← List.getLast?_eq_some_getLast hL] at he
    have he' := Option.mem_def.mp he
    refine ⟨?_, ?_⟩
    · have hmap : ((((rr.2 :: (N.toNF rr.2).1).zip (false :: (N.toNF rr.2).2)).map
          fun rd => ((⟨rd.1.1, rd.1.2, X, x'⟩ : Frame n), rd.2)).map fun e => e.1.row) =
          (rr.2 :: (N.toNF rr.2).1).map fun r => r.1 := by
        rw [List.map_map]
        have hcomp : ((fun e : Frame n × Bool => e.1.row) ∘
            fun rd : TRow n × Bool => ((⟨rd.1.1, rd.1.2, X, x'⟩ : Frame n), rd.2)) =
            (fun r : TRow n => r.1) ∘ Prod.fst := rfl
        rw [hcomp, ← List.map_map, List.map_fst_zip (by simp [owE_toNF_diag_length])]
      have hm := congrArg List.getLast? hmap
      rw [List.getLast?_map, he', List.getLast?_map, List.getLast?_cons, hB] at hm
      simpa using hm
    · obtain ⟨rd, -, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? he')
      rfl

/-- In chain `k`, each state but the last is followed by the state after its step. -/
private theorem owE_next {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {k : ℕ} (hk : k + 2 ≤ n) :
    List.IsChain (fun a b => b = N.applyStep (σ.X (k + 1)) a (N.chainStep σ (σ.X (k + 1)) c a (N.boxMin σ (k + 1))))
      (N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k) (N.boxMin σ (k + 1))) := by
  have hcs := N.chain_spec h hk
  dsimp only at hcs
  rw [List.isChain_iff_getElem]
  intro i hi
  rcases hcs.2.2.2 i hi with ⟨j, hst, -, hnext⟩ | ⟨hst, -, hnext, -⟩
  · rw [hst, hnext]
    rfl
  · rw [hst, hnext]
    rfl

/-- The block of one step of chain `k`, after a frame showing the normal form of the state `x` with the state `x`:
its steps are steps of the movie for the face `f`, and its last frame shows the normal form of the next state, with
the next state. -/
private theorem owE_block {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {k : ℕ} (hk : k + 2 ≤ n)
    {x : Finset (Fin n × Fin n)}
    (hx : x ∈ (N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k)
      (N.boxMin σ (k + 1))).dropLast)
    {f : Tri n} (hf : f ∈ N.faces) (prev : Frame n × Bool)
    (hrow : prev.1.row = (N.nfRow (N.ringWord (σ.X (k + 1)) x) (N.ringFaces (σ.X (k + 1))) c).1)
    (hZ : prev.1.Z = x) :
    List.IsChain (owE_Step N σ c f) (prev :: N.stepFrames (σ.X (k + 1)) c x
        (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1)))) ∧
      ∀ e ∈ (prev :: N.stepFrames (σ.X (k + 1)) c x
        (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1)))).getLast?,
        e.1.row = (N.nfRow (N.ringWord (σ.X (k + 1)) (N.applyStep (σ.X (k + 1)) x
          (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1))))) (N.ringFaces (σ.X (k + 1))) c).1 ∧
        e.1.Z = N.applyStep (σ.X (k + 1)) x (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1))) := by
  have hspec := N.toNF_spec h hk hx
  have hcov := N.strip_cover h hk hx hf
  dsimp only at hspec hcov
  obtain ⟨hA, hB, hdeg⟩ := hspec
  obtain ⟨hsum, hcnt⟩ := hcov
  obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hx
  rw [List.getElem_dropLast] at hxi
  have hi' : i + 1 < (N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k)
      (N.boxMin σ (k + 1))).length := by
    rw [List.length_dropLast] at hi
    omega
  have hxs : x ∈ N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k)
      (N.boxMin σ (k + 1)) := List.mem_of_mem_dropLast hx
  have hx' : N.applyStep (σ.X (k + 1)) x (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1))) ∈
      N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k) (N.boxMin σ (k + 1)) := by
    have := (owE_next h hk).getElem i hi'
    rw [← hxi, ← this]
    exact List.getElem_mem _
  exact owE_block_gen hf (σ.X (k + 1)) (owE_subset_applyStep _ _ _) _ _ _ hA hB hdeg
    (owE_nfRow_length h hk hxs) (owE_nfRow_length h hk hx') hsum hcnt prev hrow hZ

/-- A run ending at a frame satisfying `E₁`, followed by a run from any frame satisfying `E₁` and ending at frames
satisfying `E₂`. -/
private theorem owE_good_append {α : Type*} {R : α → α → Prop} {E₁ E₂ : α → Prop} {prev : α} {L₁ L₂ : List α}
    (h₁ : List.IsChain R (prev :: L₁) ∧ ∀ e ∈ (prev :: L₁).getLast?, E₁ e)
    (h₂ : ∀ e, E₁ e → List.IsChain R (e :: L₂) ∧ ∀ e' ∈ (e :: L₂).getLast?, E₂ e') :
    List.IsChain R (prev :: (L₁ ++ L₂)) ∧ ∀ e ∈ (prev :: (L₁ ++ L₂)).getLast?, E₂ e := by
  obtain ⟨hc₁, hE₁⟩ := h₁
  have hl₁ : (prev :: L₁).getLast? = some (L₁.getLast?.getD prev) := List.getLast?_cons
  obtain ⟨hc₂, hE₂⟩ := h₂ _ (hE₁ _ hl₁)
  refine ⟨?_, ?_⟩
  · rw [← List.cons_append]
    refine List.IsChain.append hc₁ (List.isChain_cons.mp hc₂).2 ?_
    intro a ha b hb
    rw [hl₁, Option.mem_def, Option.some.injEq] at ha
    subst ha
    exact (List.isChain_cons.mp hc₂).1 b hb
  · intro e he
    apply hE₂ e
    rw [List.getLast?_cons] at he ⊢
    rw [List.getLast?_append] at he
    cases hL₂ : L₂.getLast? <;> simp_all

/-- Blocks along a list of states, each state followed by the next: from a frame satisfying `E` at the first state,
a run ending at a frame satisfying `E` at the last state. -/
private theorem owE_good_states {α β : Type*} {R : α → α → Prop} (E : β → α → Prop) (nx : β → β)
    (B : β → List α) : ∀ (xs : List β) (x₀ : β), List.IsChain (fun a b => b = nx a) (x₀ :: xs) →
      (∀ x ∈ (x₀ :: xs).dropLast, ∀ prev, E x prev →
        List.IsChain R (prev :: B x) ∧ ∀ e ∈ (prev :: B x).getLast?, E (nx x) e) →
      ∀ prev, E x₀ prev → List.IsChain R (prev :: (x₀ :: xs).dropLast.flatMap B) ∧
        ∀ e ∈ (prev :: (x₀ :: xs).dropLast.flatMap B).getLast?, E ((x₀ :: xs).getLast (List.cons_ne_nil _ _)) e := by
  intro xs
  induction xs with
  | nil =>
    intro x₀ _ _ prev hp
    refine ⟨by simp, fun e he => ?_⟩
    simp only [List.dropLast_singleton, List.flatMap_nil, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq] at he
    subst he
    exact hp
  | cons x₁ xs ih =>
    intro x₀ hc hB prev hp
    have hx₁ : x₁ = nx x₀ := (List.isChain_cons_cons.mp hc).1
    rw [List.dropLast_cons₂, List.flatMap_cons, List.getLast_cons (List.cons_ne_nil _ _)]
    refine owE_good_append (hB x₀ (by simp) prev hp) (fun e he => ?_)
    rw [← hx₁] at he
    exact ih x₁ (List.isChain_cons_cons.mp hc).2
      (fun x hx => hB x (by rw [List.dropLast_cons₂]; exact List.mem_cons_of_mem _ hx)) e he

/-- Chain `k`, after a frame showing the normal form of `A_k` with the state `A_k`: its steps are steps of the movie
for the face `f`, and its last frame shows the normal form of `A_{k+1}` with the state `A_{k+1}`. -/
private theorem owE_chain {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {k : ℕ} (hk : k + 2 ≤ n) {f : Tri n}
    (hf : f ∈ N.faces) (prev : Frame n × Bool)
    (hrow : prev.1.row = (N.nfRow (N.ringWord (σ.X (k + 1)) (N.boxMin σ k)) (N.ringFaces (σ.X (k + 1))) c).1)
    (hZ : prev.1.Z = N.boxMin σ k) :
    List.IsChain (owE_Step N σ c f) (prev :: (N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length
        (N.boxMin σ k) (N.boxMin σ (k + 1))).dropLast.flatMap fun x =>
          N.stepFrames (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1)))) ∧
      ∀ e ∈ (prev :: (N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length
        (N.boxMin σ k) (N.boxMin σ (k + 1))).dropLast.flatMap fun x =>
          N.stepFrames (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1)))).getLast?,
        e.1.row = (N.nfRow (N.ringWord (σ.X (k + 1)) (N.boxMin σ (k + 1))) (N.ringFaces (σ.X (k + 1))) c).1 ∧
        e.1.Z = N.boxMin σ (k + 1) := by
  have hcs := N.chain_spec h hk
  dsimp only at hcs
  obtain ⟨hhead, hlast, -, -⟩ := hcs
  have hnext := owE_next h hk
  have hblock : ∀ x ∈ (N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k)
      (N.boxMin σ (k + 1))).dropLast, ∀ prev' : Frame n × Bool,
      (prev'.1.row = (N.nfRow (N.ringWord (σ.X (k + 1)) x) (N.ringFaces (σ.X (k + 1))) c).1 ∧ prev'.1.Z = x) →
      List.IsChain (owE_Step N σ c f) (prev' :: N.stepFrames (σ.X (k + 1)) c x
        (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1)))) ∧
      ∀ e ∈ (prev' :: N.stepFrames (σ.X (k + 1)) c x
        (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1)))).getLast?,
        (e.1.row = (N.nfRow (N.ringWord (σ.X (k + 1)) (N.applyStep (σ.X (k + 1)) x
          (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1))))) (N.ringFaces (σ.X (k + 1))) c).1 ∧
        e.1.Z = N.applyStep (σ.X (k + 1)) x (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1)))) :=
    fun x hx prev' hp => owE_block h hk hx hf prev' hp.1 hp.2
  generalize N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k)
    (N.boxMin σ (k + 1)) = xs at hhead hlast hnext hblock ⊢
  obtain ⟨x₀, rest, rfl⟩ : ∃ x₀ rest, xs = x₀ :: rest := by
    cases xs with
    | nil => simp at hhead
    | cons a l => exact ⟨a, l, rfl⟩
  have hx₀ : x₀ = N.boxMin σ k := by simpa using hhead
  have hlast' : (x₀ :: rest).getLast (List.cons_ne_nil _ _) = N.boxMin σ (k + 1) := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hlast
    simpa using hlast
  have key := owE_good_states (R := owE_Step N σ c f)
    (fun x (e : Frame n × Bool) =>
      e.1.row = (N.nfRow (N.ringWord (σ.X (k + 1)) x) (N.ringFaces (σ.X (k + 1))) c).1 ∧ e.1.Z = x)
    (fun x => N.applyStep (σ.X (k + 1)) x (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1))))
    (fun x => N.stepFrames (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1))))
    rest x₀ hnext hblock prev ⟨by rw [hrow, hx₀], by rw [hZ, hx₀]⟩
  refine ⟨key.1, fun e he => ?_⟩
  have := key.2 e he
  rw [hlast'] at this
  exact this

/-- The movie through chain `K - 1`: its steps are steps of the movie for the face `f`, and its last frame has the
state `A_K` and, if chain `K` exists, shows the normal form of `A_K` on the ring of chain `K`. -/
private theorem owE_movie_upto {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {f : Tri n} (hf : f ∈ N.faces) :
    ∀ K, K ≤ n - 1 →
      List.IsChain (owE_Step N σ c f) (((N.movieFrames σ c).1, false) :: (List.range K).flatMap fun k =>
        (N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k)
          (N.boxMin σ (k + 1))).dropLast.flatMap
          fun x => N.stepFrames (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1)))) ∧
      ∀ e ∈ (((N.movieFrames σ c).1, false) :: (List.range K).flatMap fun k =>
        (N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k)
          (N.boxMin σ (k + 1))).dropLast.flatMap
          fun x => N.stepFrames (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1)))).getLast?,
        e.1.Z = N.boxMin σ K ∧ (K + 2 ≤ n →
          e.1.row = (N.nfRow (N.ringWord (σ.X (K + 1)) (N.boxMin σ K)) (N.ringFaces (σ.X (K + 1))) c).1) := by
  intro K
  induction K with
  | zero =>
    intro _
    refine ⟨List.isChain_singleton _, fun e he => ?_⟩
    simp only [List.range_zero, List.flatMap_nil, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq] at he
    subst he
    refine ⟨?_, fun _ => ?_⟩
    · rw [N.boxMin_zero]
      rfl
    · rw [N.boxMin_zero]
      rfl
  | succ K ih =>
    intro hK
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine owE_good_append (ih (by omega)) (fun e he => ?_)
    obtain ⟨hcK, hlK⟩ := owE_chain h (k := K) (by omega) hf e (he.2 (by omega)) he.1
    refine ⟨hcK, fun e' he' => ?_⟩
    obtain ⟨hr', hZ'⟩ := hlK e' he'
    refine ⟨hZ', fun hK2 => ?_⟩
    rw [hr', N.passage_common h (k := K + 1) (by omega) (by omega)]

/-- The movie: its steps are steps of the movie for the face `f`, and its last frame has every edge in its state. -/
private theorem owE_movie {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {f : Tri n} (hf : f ∈ N.faces) :
    List.IsChain (owE_Step N σ c f) (((N.movieFrames σ c).1, false) :: (N.movieFrames σ c).2) ∧
      ∀ e ∈ (((N.movieFrames σ c).1, false) :: (N.movieFrames σ c).2).getLast?, e.1.Z = N.uedges.toFinset := by
  obtain ⟨hc, hl⟩ := owE_movie_upto h hf (n - 1) le_rfl
  refine ⟨hc, fun e he => ?_⟩
  rw [(hl e he).1, N.boxMin_last]

/-- The frames of the movie in order, each with the diagonal of the step reaching it: first
`((N.movieFrames σ c).1, false)`, the first frame with `false` in place of a diagonal (no step reaches it), then the
entries of `(N.movieFrames σ c).2` in their order. The frames alone form `N.frameList σ c`. Never empty: its length
is `(N.movieFrames σ c).2.length + 1`. Defined for every `σ` and `c`; `GoodAt` is not assumed. -/
private def owE_P (N : Net n) (σ : Order n) (c : ℕ) : List (Frame n × Bool) :=
  ((N.movieFrames σ c).1, false) :: (N.movieFrames σ c).2

/-- Entry `t` of `owE_P N σ c`: frame `t` of the movie with the diagonal of the step reaching it (`false` for
`t = 0`); for `t ≥ (N.movieFrames σ c).2.length + 1`, past the last entry, the default `(⟨[], [], ∅, ∅⟩, false)`:
the frame with empty row, tags, prefix and state (the default of `frameAt`) and diagonal `false`. Its frame is
`N.frameAt σ c t` for every `t` (`owE_frameAt_eq`). -/
private def owE_Q (N : Net n) (σ : Order n) (c t : ℕ) : Frame n × Bool :=
  (owE_P N σ c).getD t (⟨[], [], ∅, ∅⟩, false)

/-- There is one more frame than steps. -/
private theorem owE_P_length (σ : Order n) (c : ℕ) : (owE_P N σ c).length = (N.orderSweep σ c).T + 1 := rfl

/-- Below the length, frame `t` is the entry `t` of the list of frames. -/
private theorem owE_Q_eq (σ : Order n) (c t : ℕ) (ht : t < (owE_P N σ c).length) :
    owE_Q N σ c t = (owE_P N σ c)[t] := by
  unfold owE_Q
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]

/-- `frameAt t` is the frame of `owE_Q t`. -/
private theorem owE_frameAt_eq (σ : Order n) (c t : ℕ) : N.frameAt σ c t = (owE_Q N σ c t).1 := by
  unfold frameAt owE_Q
  show ((owE_P N σ c).map Prod.fst).getD t _ = _
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (owE_P N σ c)[t]? with
  | none => rfl
  | some a => rfl

/-- Entry `j` of `frameList` is the frame of `owE_Q j`. -/
private theorem owE_frameList_getElem (σ : Order n) (c j : ℕ) (hj : j < (N.frameList σ c).length) :
    (N.frameList σ c)[j] = (owE_Q N σ c j).1 := by
  rw [← owE_frameAt_eq]
  unfold frameAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

/-- Slot `i` of row `t` of the sweep is entry `i` of the row of frame `t`. -/
private theorem owE_row_eq (σ : Order n) (c : ℕ) (t : Fin ((N.orderSweep σ c).T + 1)) (i : Fin c) :
    (N.orderSweep σ c).row t i = (owE_Q N σ c t).1.row.getD i N.v0 := by
  show (N.frameAt σ c t).row.getD i N.v0 = _
  rw [owE_frameAt_eq]

/-- The diagonal of step `t` of the sweep is the one carried by frame `t + 1`. -/
private theorem owE_diag_eq (σ : Order n) (c : ℕ) (t : Fin (N.orderSweep σ c).T) (i : Fin c) :
    (N.orderSweep σ c).diag t i = (owE_Q N σ c ((t : ℕ) + 1)).2 := by
  unfold owE_Q owE_P
  rw [List.getD_cons_succ]
  rfl

/-- The triangles of step `t` of the sweep are those of the step between its two frames. -/
private theorem owE_square_eq (σ : Order n) (c : ℕ) (t : Fin (N.orderSweep σ c).T)
    (hc : (owE_Q N σ c t).1.row.length = c) :
    (List.finRange c).flatMap ((N.orderSweep σ c).square t) =
      N.stepTris (owE_Q N σ c t).1.row (owE_Q N σ c ((t : ℕ) + 1)).1.row (owE_Q N σ c ((t : ℕ) + 1)).2 := by
  unfold stepTris
  rw [hc, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  have h1 : (N.orderSweep σ c).row t.castSucc i = (owE_Q N σ c t).1.row.getD i N.v0 := owE_row_eq σ c _ i
  have h2 : (N.orderSweep σ c).row t.castSucc (next i) =
      (owE_Q N σ c t).1.row.getD (((i : ℕ) + 1) % c) N.v0 := owE_row_eq σ c _ _
  have h3 : (N.orderSweep σ c).row t.succ (next i) =
      (owE_Q N σ c ((t : ℕ) + 1)).1.row.getD (((i : ℕ) + 1) % c) N.v0 := owE_row_eq σ c _ _
  have h4 : (N.orderSweep σ c).row t.succ i = (owE_Q N σ c ((t : ℕ) + 1)).1.row.getD i N.v0 :=
    owE_row_eq σ c _ _
  rw [EdgeSweep.square, h1, h2, h3, h4, owE_diag_eq]

/-- The triangles of the sweep, step by step, when every row before the last has `c` slots. -/
private theorem owE_triangles_eq (σ : Order n) (c : ℕ)
    (hc : ∀ t, t < (N.orderSweep σ c).T → (owE_Q N σ c t).1.row.length = c) :
    (N.orderSweep σ c).triangles = (List.range (N.orderSweep σ c).T).flatMap fun t =>
      N.stepTris (owE_Q N σ c t).1.row (owE_Q N σ c (t + 1)).1.row (owE_Q N σ c (t + 1)).2 := by
  unfold EdgeSweep.triangles
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  apply List.flatMap_congr
  intro t _
  exact owE_square_eq σ c t (hc t t.isLt)

/-- A sum over a concatenation of lists is the sum of the sums over the pieces. -/
private theorem owE_sum_flatMap {α β : Type*} (l : List α) (g : α → List β) (w : β → ℤ) :
    ((l.flatMap g).map w).sum = (l.map fun a => ((g a).map w).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- A count over a concatenation of lists is the sum of the counts over the pieces. -/
private theorem owE_count_flatMap {α β : Type*} (l : List α) (g : α → List β) (p : β → Bool) :
    ((l.flatMap g).filter p).length = (l.map fun a => ((g a).filter p).length).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, ih, List.map_cons, List.sum_cons]

/-- A sum over `0, …, k` is the sum over `0, …, k - 1` plus the term at `k`. -/
private theorem owE_sum_range_succ (g : ℕ → ℕ) (k : ℕ) :
    ((List.range (k + 1)).map g).sum = ((List.range k).map g).sum + g k := by
  rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero]

/-- A sum of negated natural numbers is the negated sum. -/
private theorem owE_sum_neg (l : List ℕ) (g : ℕ → ℕ) :
    (l.map fun t => -((g t : ℕ) : ℤ)).sum = -(((l.map g).sum : ℕ) : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
    push_cast
    ring

/-- Step `t` of the movie is a step for the face `f`. -/
private theorem owE_step_at {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {f : Tri n} (hf : f ∈ N.faces) {t : ℕ}
    (ht : t < (N.orderSweep σ c).T) : owE_Step N σ c f (owE_Q N σ c t) (owE_Q N σ c (t + 1)) := by
  have hl := owE_P_length (N := N) σ c
  have hc : List.IsChain (owE_Step N σ c f) (owE_P N σ c) := (owE_movie h hf).1
  rw [owE_Q_eq (N := N) σ c t (by omega), owE_Q_eq (N := N) σ c (t + 1) (by omega)]
  exact List.isChain_iff_getElem.mp hc t (by omega)

/-- If the movie has a step, its first row has `c` slots. -/
private theorem owE_row0_length {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) (hT : 0 < (N.orderSweep σ c).T) :
    (owE_Q N σ c 0).1.row.length = c := by
  have hn : 2 ≤ n := by
    by_contra hn
    have h0 : n - 1 = 0 := by omega
    have hT0 : (N.orderSweep σ c).T = 0 := by
      show (N.movieFrames σ c).2.length = 0
      simp [movieFrames, h0]
    omega
  have hcs := N.chain_spec h (k := 0) (by omega)
  dsimp only at hcs
  have hl := owE_nfRow_length h (k := 0) (by omega) (List.mem_of_mem_head? hcs.1)
  rw [N.boxMin_zero] at hl
  exact hl

/-- The last frame has every edge in its state. -/
private theorem owE_last_Z {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {f : Tri n} (hf : f ∈ N.faces) :
    (owE_Q N σ c (N.orderSweep σ c).T).1.Z = N.uedges.toFinset := by
  have hl := owE_P_length (N := N) σ c
  have hlast : (owE_P N σ c).getLast? = some (owE_Q N σ c (N.orderSweep σ c).T) := by
    rw [List.getLast?_eq_getElem?, hl, Nat.add_sub_cancel,
      owE_Q_eq (N := N) σ c (N.orderSweep σ c).T (by omega),
      List.getElem?_eq_getElem (l := owE_P N σ c) (i := (N.orderSweep σ c).T) (by omega)]
  exact (owE_movie h hf).2 (owE_Q N σ c (N.orderSweep σ c).T) hlast

/-- The turns of the majority on `f` over the first `K` steps add up to its change over them. -/
private theorem owE_telescope {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {f : Tri n} (hf : f ∈ N.faces) :
    ∀ K, K ≤ (N.orderSweep σ c).T →
      ((List.range K).map fun t => owE_turn σ f (owE_Q N σ c t).1.Z (owE_Q N σ c (t + 1)).1.Z).sum +
        (majority (faceBits σ (owE_Q N σ c 0).1.Z f)).toNat =
        (majority (faceBits σ (owE_Q N σ c K).1.Z f)).toNat := by
  intro K
  induction K with
  | zero => intro _; simp
  | succ K ih =>
    intro hK
    have hmono := owE_majority_mono (σ := σ) (f := f) (owE_step_at h hf (t := K) (by omega)).1
    rw [owE_sum_range_succ, Nat.add_right_comm, ih (by omega)]
    unfold owE_turn
    revert hmono
    cases majority (faceBits σ (owE_Q N σ c K).1.Z f) <;>
      cases majority (faceBits σ (owE_Q N σ c (K + 1)).1.Z f) <;> simp

/-- The signed count of the movie on a face is `-1`, and its cover count `1`. -/
private theorem owE_counts {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {f : Tri n} (hf : f ∈ N.faces) :
    (N.orderSweep σ c).signedCount f = -1 ∧ (N.orderSweep σ c).coverCount f = 1 := by
  have hc : ∀ t, t < (N.orderSweep σ c).T → (owE_Q N σ c t).1.row.length = c := by
    intro t ht
    cases t with
    | zero => exact owE_row0_length h ht
    | succ t => exact (owE_step_at h hf (t := t) (by omega)).2.1
  have htel := owE_telescope h hf (N.orderSweep σ c).T le_rfl
  have h0 : majority (faceBits σ (owE_Q N σ c 0).1.Z f) = false := owE_majority_empty σ f
  rw [owE_last_Z h hf, owE_majority_all hf, h0, Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at htel
  refine ⟨?_, ?_⟩
  · unfold EdgeSweep.signedCount
    rw [owE_triangles_eq σ c hc, owE_sum_flatMap,
      List.map_congr_left fun t ht => (owE_step_at h hf (List.mem_range.mp ht)).2.2.1, owE_sum_neg, htel,
      Nat.cast_one]
  · unfold EdgeSweep.coverCount
    rw [owE_triangles_eq σ c hc, owE_count_flatMap,
      List.map_congr_left fun t ht => (owE_step_at h hf (List.mem_range.mp ht)).2.2.2, htel]

/-- A majority 1 on `f` stays 1 at every later frame. -/
private theorem owE_b_mono {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {f : Tri n} (hf : f ∈ N.faces) {s : ℕ}
    (hs : majority (faceBits σ (owE_Q N σ c s).1.Z f) = true) :
    ∀ t, s ≤ t → t ≤ (N.orderSweep σ c).T → majority (faceBits σ (owE_Q N σ c t).1.Z f) = true := by
  intro t
  induction t with
  | zero =>
    intro hst _
    obtain rfl : s = 0 := by omega
    exact hs
  | succ t ih =>
    intro hst ht
    rcases Nat.lt_or_eq_of_le hst with hlt | heq
    · exact owE_majority_mono (owE_step_at h hf (t := t) (by omega)).1 (ih (by omega) (by omega))
    · rw [← heq]
      exact hs

/-- Step `s` of the sweep covers the face `f` exactly when the majority on `f` turns from 0 to 1 there. -/
private theorem owE_cov_iff {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {f : Tri n} (hf : f ∈ N.faces)
    (s : Fin (N.orderSweep σ c).T) :
    (∃ i, ∃ x ∈ (N.orderSweep σ c).square s i, faceMatch x f ≠ 0) ↔
      majority (faceBits σ (owE_Q N σ c s).1.Z f) = false ∧
        majority (faceBits σ (owE_Q N σ c ((s : ℕ) + 1)).1.Z f) = true := by
  have hst := owE_step_at h hf s.isLt
  have hc : (owE_Q N σ c s).1.row.length = c := by
    rcases Nat.eq_zero_or_pos (s : ℕ) with h0 | hpos
    · rw [h0]
      exact owE_row0_length h (by have := s.isLt; omega)
    · have h1 := (owE_step_at h hf (t := (s : ℕ) - 1) (by have := s.isLt; omega)).2.1
      rwa [Nat.sub_add_cancel hpos] at h1
  have e1 : (∃ i, ∃ x ∈ (N.orderSweep σ c).square s i, faceMatch x f ≠ 0) ↔
      ∃ x ∈ (List.finRange c).flatMap ((N.orderSweep σ c).square s), faceMatch x f ≠ 0 := by
    constructor
    · rintro ⟨i, x, hx, hfx⟩
      exact ⟨x, List.mem_flatMap.mpr ⟨i, List.mem_finRange _, hx⟩, hfx⟩
    · rintro ⟨x, hx, hfx⟩
      obtain ⟨i, -, hx⟩ := List.mem_flatMap.mp hx
      exact ⟨i, x, hx, hfx⟩
  have e2 : ∀ L : List (Tri n),
      (∃ x ∈ L, faceMatch x f ≠ 0) ↔ (L.filter fun y => faceMatch y f ≠ 0).length ≠ 0 := by
    intro L
    rw [Ne, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    simp
  rw [e1, owE_square_eq σ c s hc, e2, hst.2.2.2]
  unfold owE_turn
  split_ifs with hh
  · exact iff_of_true one_ne_zero hh
  · exact iff_of_false (fun h0 => h0 rfl) hh

/-- Some step before frame `t` turns the majority on `f` from 0 to 1 exactly when it is 1 at frame `t`. -/
private theorem owE_b_iff {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {f : Tri n} (hf : f ∈ N.faces) :
    ∀ t, t ≤ (N.orderSweep σ c).T →
      ((∃ s, s < t ∧ majority (faceBits σ (owE_Q N σ c s).1.Z f) = false ∧
        majority (faceBits σ (owE_Q N σ c (s + 1)).1.Z f) = true) ↔
        majority (faceBits σ (owE_Q N σ c t).1.Z f) = true) := by
  intro t
  induction t with
  | zero =>
    intro _
    have h0 : majority (faceBits σ (owE_Q N σ c 0).1.Z f) = false := owE_majority_empty σ f
    rw [h0]
    simp
  | succ t ih =>
    intro ht
    constructor
    · rintro ⟨s, hs, -, hs1⟩
      exact owE_b_mono h hf hs1 (t + 1) (by omega) ht
    · intro hb
      cases hbt : majority (faceBits σ (owE_Q N σ c t).1.Z f)
      · exact ⟨t, by omega, hbt, hb⟩
      · obtain ⟨s, hs, hs'⟩ := (ih (by omega)).mpr hbt
        exact ⟨s, by omega, hs'⟩

/-- W1: fold-free of sign `-1`. -/
theorem orderSweep_foldFreeSign {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) : (N.orderSweep σ c).FoldFreeSign (-1) := by
  exact ⟨⟨⟨orderSweep_validFamily h, Or.inr fun f hf => (owE_counts h hf).1⟩, fun f hf => (owE_counts h hf).2⟩,
    fun f hf => (owE_counts h hf).1⟩

/-- W1: `τ_F` is the face time (`tau_face`). -/
theorem orderTauF_spec {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) : ∀ f ∈ N.faces, ∀ t : Fin ((N.orderSweep σ c).T + 1),
    ((N.orderSweep σ c).coveredBefore t f ↔ N.orderTauF σ c f ≤ (t : ℕ)) := by
  intro f hf t
  have ht := t.isLt
  have hlen : (N.frameList σ c).length = (N.orderSweep σ c).T + 1 := by simp [frameList, orderSweep]
  have e1 : (N.orderSweep σ c).coveredBefore t f ↔
      ∃ s, s < (t : ℕ) ∧ majority (faceBits σ (owE_Q N σ c s).1.Z f) = false ∧
        majority (faceBits σ (owE_Q N σ c (s + 1)).1.Z f) = true := by
    unfold EdgeSweep.coveredBefore
    constructor
    · rintro ⟨s, hs, hcov⟩
      exact ⟨(s : ℕ), hs, (owE_cov_iff h hf s).mp hcov⟩
    · rintro ⟨s, hs, hturn⟩
      exact ⟨⟨s, by omega⟩, hs, (owE_cov_iff h hf ⟨s, by omega⟩).mpr hturn⟩
  rw [e1, owE_b_iff h hf (t : ℕ) (by omega)]
  unfold orderTauF
  constructor
  · intro hb
    by_contra hlt
    have hlt' : (t : ℕ) < (N.frameList σ c).findIdx fun F => majority (faceBits σ F.Z f) := by omega
    have h1 := List.not_of_lt_findIdx hlt'
    have h2 : majority (faceBits σ (owE_Q N σ c t).1.Z f) = false := by
      rw [← owE_frameList_getElem (N := N) σ c t (by omega)]
      exact h1
    exact Bool.false_ne_true (h2.symm.trans hb)
  · intro hle
    have hlt : (N.frameList σ c).findIdx (fun F => majority (faceBits σ F.Z f)) < (N.frameList σ c).length := by
      omega
    have h1 := List.findIdx_getElem (w := hlt)
    rw [owE_frameList_getElem (N := N) σ c _ hlt] at h1
    exact owE_b_mono h hf h1 t hle (by omega)

theorem owF_mod_two {x m : ℕ} (h : x < 2 * m) : x % m = if x < m then x else x - m := by
  split_ifs with hx
  · exact Nat.mod_eq_of_lt hx
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem owF_dist_lt_iff {m a b i : ℕ} (ha : a < m) (hb : b < m) (hi : i < m) :
    (i + m - a) % m < (b + m - a) % m ↔ (if a ≤ b then a ≤ i ∧ i < b else a ≤ i ∨ i < b) := by
  rw [owF_mod_two (x := i + m - a) (by omega), owF_mod_two (x := b + m - a) (by omega)]
  split_ifs <;> omega

theorem owF_mem_cyc {m a len i : ℕ} (ha : a < m) (hlen : len ≤ m) :
    i ∈ (List.range len).map (fun d => (a + d) % m) ↔ i < m ∧ (i + m - a) % m < len := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    rw [owF_mod_two (x := a + d) (by omega)]
    split_ifs with h
    · rw [show a + d + m - a = d + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact hd
    · rw [show a + d - m + m - a = d by omega, Nat.mod_eq_of_lt (by omega)]
      exact hd
  · rintro ⟨hi, hd⟩
    refine ⟨(i + m - a) % m, hd, ?_⟩
    rw [owF_mod_two (x := i + m - a) (by omega)]
    split_ifs with h
    · rw [show a + (i + m - a) = i + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · rw [show a + (i + m - a - m) = i by omega, Nat.mod_eq_of_lt hi]

theorem owF_mem_moveCols {W : List (Fin n)} {i : ℕ} :
    i ∈ moveCols W ↔ i < W.length ∧ W[i]? ≠ W[(i + 1) % W.length]? := by
  simp [moveCols]

theorem owF_walk {W : List (Fin n)} {m a d₁ : ℕ} (hm : W.length = m) :
    ∀ k, (∀ d, d₁ ≤ d → d < d₁ + k → (a + d) % m ∉ moveCols W) →
      W[(a + (d₁ + k)) % m]? = W[(a + d₁) % m]? := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    rw [← ih (fun d h1 h2 => h d h1 (by omega))]
    rcases Nat.eq_zero_or_pos m with h0 | hm0
    · subst h0
      rw [List.length_eq_zero_iff] at hm
      subst hm
      simp
    have h1 := h (d₁ + k) (by omega) (by omega)
    rw [owF_mem_moveCols, hm] at h1
    have h2 : W[(a + (d₁ + k)) % m]? = W[((a + (d₁ + k)) % m + 1) % m]? := by
      by_contra hne
      exact h1 ⟨Nat.mod_lt _ hm0, hne⟩
    rw [Nat.mod_add_mod] at h2
    rw [show a + (d₁ + (k + 1)) = a + (d₁ + k) + 1 by omega, ← h2]

theorem owF_succ_add_mod (q k c : ℕ) : ((q + 1) % c + k) % c = ((q + k) % c + 1) % c := by
  rw [Nat.add_comm ((q + 1) % c) k, Nat.add_mod_mod, Nat.mod_add_mod]
  congr 1
  omega

theorem owF_mod_add_cancel {q q' k c : ℕ} (hq : q < c) (hq' : q' < c) (h : (q + k) % c = (q' + k) % c) :
    q = q' := by
  have h1 : q ≡ q' [MOD c] := Nat.ModEq.add_right_cancel' k h
  rw [Nat.ModEq, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq'] at h1
  exact h1

theorem owF_exists_mod_add {q' k c : ℕ} (hq' : q' < c) : ∃ q < c, (q + k) % c = q' := by
  have hc : 0 < c := by omega
  let φ : Fin c → Fin c := fun q => ⟨(q.1 + k) % c, Nat.mod_lt _ hc⟩
  have hφ : Function.Injective φ := fun a b hab => Fin.ext (owF_mod_add_cancel a.2 b.2 (congrArg Fin.val hab))
  obtain ⟨q, hq⟩ := (Finite.injective_iff_surjective.mp hφ) ⟨q', hq'⟩
  exact ⟨q, q.2, congrArg Fin.val hq⟩

theorem owF_getD_rotate {α : Type*} {l : List α} {k q : ℕ} {d : α} (hq : q < l.length) :
    (l.rotate k).getD q d = l.getD ((q + k) % l.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_rotate hq, ← List.getD_eq_getElem?_getD]

/-- `r` represents the cyclic word `W` with tags `G` in `c` slots, `r.1` the vertices of the slots and `r.2` their
tags: (1) `r.1` and `r.2` have length `c`; (2) for each `q < c`, the tag `r.2.getD q none` is not `none` iff
`r.1[q]? ≠ r.1[(q + 1) % c]?`; (3) if slot `q < c` has tag `some g`, some move column `i` of `W` has `G[i]? = some g`,
`r.1[q]? = W[i]?` and `r.1[(q + 1) % c]? = W[(i + 1) % W.length]?`; (4) for each move column `i` of `W`, some slot
`q < c` has tag `G[i]?` (`none` when `i` is past the end of `G`); (5) no tag `some g` is on two different slots below
`c`. For `c = 0` it says `r = ([], [])` and that `W` has no move column; when `W` has no move column (as for
`W = []`), no slot is tagged. Not asserted: that `W` and `G` have equal lengths, or that `G` has distinct entries. -/
def owF_RowRep (r : TRow n) (W : List (Fin n)) (G : List (Tri n)) (c : ℕ) : Prop :=
  r.1.length = c ∧ r.2.length = c ∧
    (∀ q < c, (r.2.getD q none).isSome = true ↔ r.1[q]? ≠ r.1[(q + 1) % c]?) ∧
    (∀ q < c, ∀ g, r.2.getD q none = some g → ∃ i ∈ moveCols W, G[i]? = some g ∧
      r.1[q]? = W[i]? ∧ r.1[(q + 1) % c]? = W[(i + 1) % W.length]?) ∧
    (∀ i ∈ moveCols W, ∃ q < c, r.2.getD q none = G[i]?) ∧
    (∀ q < c, ∀ q' < c, ∀ g, r.2.getD q none = some g → r.2.getD q' none = some g → q = q')

theorem owF_rowRep_rotate {r : TRow n} {W : List (Fin n)} {G : List (Tri n)} {c : ℕ}
    (h : owF_RowRep r W G c) (k : ℕ) : owF_RowRep (r.1.rotate k, r.2.rotate k) W G c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hv : ∀ q < c, (r.1.rotate k)[q]? = r.1[(q + k) % c]? := by
    intro q hq
    rw [List.getElem?_rotate (by omega), h1]
  have hv' : ∀ q < c, (r.1.rotate k)[(q + 1) % c]? = r.1[((q + k) % c + 1) % c]? := by
    intro q hq
    rw [hv _ (Nat.mod_lt _ (by omega)), owF_succ_add_mod]
  have ht : ∀ q < c, (r.2.rotate k).getD q none = r.2.getD ((q + k) % c) none := by
    intro q hq
    rw [owF_getD_rotate (by omega), h2]
  refine ⟨by simp [h1], by simp [h2], ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [ht q hq, hv q hq, hv' q hq]
    exact h3 _ (Nat.mod_lt _ (by omega))
  · intro q hq g hg
    rw [ht q hq] at hg
    rw [hv q hq, hv' q hq]
    exact h4 _ (Nat.mod_lt _ (by omega)) g hg
  · intro i hi
    obtain ⟨q', hq', hq'g⟩ := h5 i hi
    obtain ⟨q, hq, hqq⟩ := owF_exists_mod_add (k := k) hq'
    exact ⟨q, hq, by rw [ht q hq, hqq, hq'g]⟩
  · intro q hq q' hq' g hg hg'
    rw [ht q hq] at hg
    rw [ht q' hq'] at hg'
    exact owF_mod_add_cancel hq hq' (h6 _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) g hg hg')

theorem owF_selRow_fst {W : List (Fin n)} {G : List (Tri n)} {s : List ℕ} {q : ℕ} (hq : q < s.length)
    (hsq : s.getD q 0 < W.length) : (N.selRow W G s).1[q]? = W[s.getD q 0]? := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some] at hsq ⊢
  simp [selRow, List.getElem?_eq_getElem hq, List.getElem?_eq_getElem hsq, List.getD_eq_getElem?_getD]

theorem owF_selRow_snd {W : List (Fin n)} {G : List (Tri n)} {s : List ℕ} {q : ℕ} (hq : q < s.length) :
    (N.selRow W G s).2.getD q none =
      (((List.range ((s.getD ((q + 1) % s.length) 0 + W.length - s.getD q 0) % W.length)).map
        fun d => (s.getD q 0 + d) % W.length).find? fun i => decide (i ∈ moveCols W)).bind fun i => G[i]? := by
  simp only [selRow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq, Option.map_some,
    Option.getD_some]

theorem owF_add_dist {m a b : ℕ} (ha : a < m) (hb : b < m) : (a + (b + m - a) % m) % m = b := by
  rw [owF_mod_two (x := b + m - a) (by omega)]
  split_ifs with h
  · rw [show a + (b + m - a) = b + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · rw [show a + (b + m - a - m) = b by omega, Nat.mod_eq_of_lt hb]

/-- With `a = s.getD q 0` and `b = s.getD ((q + 1) % c) 0` (`0` past the end of `s`): `(i + m - a) % m <
(b + m - a) % m`, in natural numbers; false when `a = b`, as for `s = []`. When `i`, `a` and `b` are below `m`,
this says that `i` is one of `a, a + 1, …, b - 1` taken modulo `m`. Not asserted: that `i`, `a` or `b` is below `m`. -/
def owF_inI (s : List ℕ) (m c q i : ℕ) : Prop :=
  (i + m - s.getD q 0) % m < (s.getD ((q + 1) % c) 0 + m - s.getD q 0) % m

/-- One slot of `selRow`: either its interval holds a move column `i`, which gives its tag and its two vertices, or
it holds none, and the slot is an untagged pause. -/
theorem owF_selRow_slot {W : List (Fin n)} {G : List (Tri n)} {s : List ℕ} {m c q : ℕ}
    (hW : W.length = m) (hs : s.length = c) (hq : q < c) (hsm : ∀ q < c, s.getD q 0 < m)
    (hI1 : ∀ i ∈ moveCols W, ∀ i' ∈ moveCols W, owF_inI s m c q i → owF_inI s m c q i' → i = i') :
    (∃ i ∈ moveCols W, owF_inI s m c q i ∧ (N.selRow W G s).2.getD q none = G[i]? ∧
        (N.selRow W G s).1[q]? = W[i]? ∧ (N.selRow W G s).1[(q + 1) % c]? = W[(i + 1) % m]?) ∨
      ((∀ i ∈ moveCols W, ¬ owF_inI s m c q i) ∧ (N.selRow W G s).2.getD q none = none ∧
        (N.selRow W G s).1[q]? = (N.selRow W G s).1[(q + 1) % c]?) := by
  have ha := hsm q hq
  have hc : 0 < c := by omega
  have hb := hsm ((q + 1) % c) (Nat.mod_lt _ hc)
  have hm0 : 0 < m := by omega
  set a := s.getD q 0 with ha_def
  set b := s.getD ((q + 1) % c) 0 with hb_def
  have hlen : (b + m - a) % m ≤ m := (Nat.mod_lt _ hm0).le
  have hmem : ∀ i, i ∈ (List.range ((b + m - a) % m)).map (fun d => (a + d) % m) ↔ i < m ∧ owF_inI s m c q i :=
    fun i => owF_mem_cyc ha hlen
  have hr0 : (N.selRow W G s).1[q]? = W[a]? := owF_selRow_fst (by omega) (by omega)
  have hr1 : (N.selRow W G s).1[(q + 1) % c]? = W[b]? :=
    owF_selRow_fst (by rw [hs]; exact Nat.mod_lt _ hc) (by rw [hW]; exact hb)
  have htag := owF_selRow_snd (N := N) (W := W) (G := G) (s := s) (q := q) (by omega)
  rw [hW, hs] at htag
  rw [← ha_def, ← hb_def] at htag
  have hend : (a + (b + m - a) % m) % m = b := owF_add_dist ha hb
  have hinj : ∀ d d', d < m → d' < m → (a + d) % m = (a + d') % m → d = d' := by
    intro d d' hd hd' h
    rw [Nat.add_comm a d, Nat.add_comm a d'] at h
    exact owF_mod_add_cancel hd hd' h
  cases hf : ((List.range ((b + m - a) % m)).map fun d => (a + d) % m).find?
      (fun i => decide (i ∈ moveCols W)) with
  | none =>
    right
    have htag' : (N.selRow W G s).2.getD q none = none := by rw [htag, hf]; rfl
    rw [List.find?_eq_none] at hf
    refine ⟨fun i hi hI => ?_, htag', ?_⟩
    · have hi' : i < m := by rw [← hW]; exact (owF_mem_moveCols.mp hi).1
      exact hf i ((hmem i).mpr ⟨hi', hI⟩) (decide_eq_true hi)
    · have hw := owF_walk (a := a) (d₁ := 0) hW ((b + m - a) % m) (fun d _ hd => by
        intro hmv
        exact hf _ (List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), rfl⟩) (decide_eq_true hmv))
      rw [Nat.zero_add, hend, Nat.add_zero, Nat.mod_eq_of_lt ha] at hw
      rw [hr0, hr1, hw]
  | some i =>
    left
    have hiL := List.mem_of_find?_eq_some hf
    have himv : i ∈ moveCols W := by
      have h := List.find?_some hf
      simpa using h
    obtain ⟨hi, hI⟩ := (hmem i).mp hiL
    refine ⟨i, himv, hI, by rw [htag, hf]; rfl, ?_, ?_⟩
    · -- walk from `a` to `i`
      set di := (i + m - a) % m with hdi
      have hdi_lt : di < (b + m - a) % m := hI
      have hadi : (a + di) % m = i := by
        rw [hdi, owF_mod_two (x := i + m - a) (by omega)]
        split_ifs with h
        · rw [show a + (i + m - a) = i + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · rw [show a + (i + m - a - m) = i by omega, Nat.mod_eq_of_lt hi]
      have hw := owF_walk (a := a) (d₁ := 0) hW di (fun d _ hd => by
        intro hmv
        have hdL : (a + d) % m ∈ (List.range ((b + m - a) % m)).map (fun d => (a + d) % m) :=
          List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), rfl⟩
        have h1 := hI1 _ hmv i himv ((hmem _).mp hdL).2 hI
        rw [← hadi] at h1
        have := hinj d di (by omega) (by omega) h1
        omega)
      rw [Nat.zero_add, hadi, Nat.add_zero, Nat.mod_eq_of_lt ha] at hw
      rw [hr0, hw]
    · set di := (i + m - a) % m with hdi
      have hdi_lt : di < (b + m - a) % m := hI
      have hadi : (a + di) % m = i := by
        rw [hdi, owF_mod_two (x := i + m - a) (by omega)]
        split_ifs with h
        · rw [show a + (i + m - a) = i + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · rw [show a + (i + m - a - m) = i by omega, Nat.mod_eq_of_lt hi]
      have hw := owF_walk (a := a) (d₁ := di + 1) hW ((b + m - a) % m - (di + 1)) (fun d h1 hd => by
        intro hmv
        have hdL : (a + d) % m ∈ (List.range ((b + m - a) % m)).map (fun d => (a + d) % m) :=
          List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), rfl⟩
        have h2 := hI1 _ hmv i himv ((hmem _).mp hdL).2 hI
        rw [← hadi] at h2
        have := hinj d di (by omega) (by omega) h2
        omega)
      rw [show di + 1 + ((b + m - a) % m - (di + 1)) = (b + m - a) % m by omega, hend,
        show a + (di + 1) = a + di + 1 by omega, ← Nat.mod_add_mod, hadi] at hw
      rw [hr1, hw]

/-- The selection `s` suits the list `mv` (in use, the move columns of a word of length `m`) in `c` slots: (1) for
each `q < c`, `s.getD q 0 < m` (`0` past the end of `s`); (2) for each `q < c`, any two entries `i`, `i'` of `mv` with
`owF_inI s m c q i` and `owF_inI s m c q i'` are equal; (3) each entry `i` of `mv` has `owF_inI s m c q i` for some
`q < c`; (4) for each entry `i` of `mv`, any `q, q' < c` with `owF_inI s m c q i` and `owF_inI s m c q' i` are equal.
For `mv = []` only (1) remains; for `c = 0` it says `mv = []`. Not asserted: the length of `s`, or that the entries
of `mv` are distinct or below `m`. -/
def owF_SelOK (s mv : List ℕ) (m c : ℕ) : Prop :=
  (∀ q < c, s.getD q 0 < m) ∧
    (∀ q < c, ∀ i ∈ mv, ∀ i' ∈ mv, owF_inI s m c q i → owF_inI s m c q i' → i = i') ∧
    (∀ i ∈ mv, ∃ q < c, owF_inI s m c q i) ∧
    (∀ i ∈ mv, ∀ q < c, ∀ q' < c, owF_inI s m c q i → owF_inI s m c q' i → q = q')

/-- `selRow` matches the word when the selection suits its move columns. -/
theorem owF_selRow_rep {W : List (Fin n)} {G : List (Tri n)} {s : List ℕ} {m c : ℕ}
    (hW : W.length = m) (hG : G.length = m) (hGnd : G.Nodup) (hs : s.length = c)
    (hsel : owF_SelOK s (moveCols W) m c) :
    owF_RowRep (N.selRow W G s) W G c := by
  obtain ⟨hsm, hI1, hI2, hI3⟩ := hsel
  have hslot := fun q (hq : q < c) => owF_selRow_slot (N := N) (G := G) hW hs hq hsm (hI1 q hq)
  have hlt : ∀ i ∈ moveCols W, i < m := fun i hi => hW ▸ (owF_mem_moveCols.mp hi).1
  have hGi : ∀ i ∈ moveCols W, ∃ g, G[i]? = some g := fun i hi =>
    ⟨G[i]'(by rw [hG]; exact hlt i hi), List.getElem?_eq_getElem _⟩
  refine ⟨by simp [selRow, hs], by simp [selRow, hs], ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases hslot q hq with ⟨i, hi, -, ht, h0, h1⟩ | ⟨-, ht, h01⟩
    · obtain ⟨g, hg⟩ := hGi i hi
      rw [ht, hg, h0, h1, ← hW]
      simp only [Option.isSome_some, true_iff]
      exact (owF_mem_moveCols.mp hi).2
    · rw [ht, h01]
      simp
  · intro q hq g hg
    rcases hslot q hq with ⟨i, hi, -, ht, h0, h1⟩ | ⟨-, ht, -⟩
    · exact ⟨i, hi, ht ▸ hg, h0, by rw [h1, hW]⟩
    · rw [ht] at hg
      exact absurd hg (by simp)
  · intro i hi
    obtain ⟨q, hq, hI⟩ := hI2 i hi
    refine ⟨q, hq, ?_⟩
    rcases hslot q hq with ⟨i', hi', hI', ht, -, -⟩ | ⟨hno, -, -⟩
    · rw [ht, hI1 q hq i' hi' i hi hI' hI]
    · exact absurd hI (hno i hi)
  · intro q hq q' hq' g hg hg'
    rcases hslot q hq with ⟨i, hi, hI, ht, -, -⟩ | ⟨-, ht, -⟩
    · rcases hslot q' hq' with ⟨i', hi', hI', ht', -, -⟩ | ⟨-, ht', -⟩
      · rw [ht] at hg
        rw [ht'] at hg'
        have hii : i = i' := by
          have h1 : G[i]? = G[i']? := hg.trans hg'.symm
          rw [List.getElem?_eq_getElem (by rw [hG]; exact hlt i hi),
            List.getElem?_eq_getElem (by rw [hG]; exact hlt i' hi')] at h1
          exact (List.Nodup.getElem_inj_iff hGnd).mp (Option.some.inj h1)
        subst hii
        exact hI3 i hi q hq q' hq' hI hI'
      · rw [ht'] at hg'
        exact absurd hg' (by simp)
    · rw [ht] at hg
      exact absurd hg (by simp)

theorem owF_getD_of_lt {α : Type*} {l : List α} {i : ℕ} (d : α) (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem owF_sorted_le {L : List ℕ} (hL : L.Pairwise (· < ·)) {a b : ℕ} (hab : a ≤ b) (hb : b < L.length) :
    L.getD a 0 ≤ L.getD b 0 := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · rw [owF_getD_of_lt _ (by omega), owF_getD_of_lt _ hb]
    exact (List.pairwise_iff_getElem.mp hL a b (by omega) hb hlt).le

theorem owF_sorted_lt {L : List ℕ} (hL : L.Pairwise (· < ·)) {a b : ℕ} (hab : a < b) (hb : b < L.length) :
    L.getD a 0 < L.getD b 0 := by
  rw [owF_getD_of_lt _ (by omega), owF_getD_of_lt _ hb]
  exact List.pairwise_iff_getElem.mp hL a b (by omega) hb hab

/-- The cyclic intervals of an increasing list: `[L q, L (q + 1))`, and for the last slot the wrap. -/
theorem owF_sorted_inI {L : List ℕ} {m : ℕ} (hL : L.Pairwise (· < ·)) (hℓ : 2 ≤ L.length)
    (hLm : ∀ q < L.length, L.getD q 0 < m) {q i : ℕ} (hq : q < L.length) (hi : i < m) :
    owF_inI L m L.length q i ↔
      (if q + 1 < L.length then L.getD q 0 ≤ i ∧ i < L.getD (q + 1) 0 else L.getD q 0 ≤ i ∨ i < L.getD 0 0) := by
  unfold owF_inI
  rw [owF_dist_lt_iff (hLm q hq) (hLm _ (Nat.mod_lt _ (by omega))) hi]
  by_cases h : q + 1 < L.length
  · rw [Nat.mod_eq_of_lt h, if_pos h, if_pos (owF_sorted_lt hL (Nat.lt_succ_self q) h).le]
  · have hq1 : q + 1 = L.length := by omega
    rw [if_neg h, show (q + 1) % L.length = 0 by rw [hq1, Nat.mod_self],
      if_neg (not_le.mpr (owF_sorted_lt hL (by omega) hq))]

theorem owF_sorted_mem {L : List ℕ} {m : ℕ} (hL : L.Pairwise (· < ·)) (hℓ : 2 ≤ L.length)
    (hLm : ∀ q < L.length, L.getD q 0 < m) {q j : ℕ} (hq : q < L.length) (hj : j < L.length) :
    owF_inI L m L.length q (L.getD j 0) ↔ j = q := by
  rw [owF_sorted_inI hL hℓ hLm hq (hLm j hj)]
  split_ifs with h
  · constructor
    · rintro ⟨h1, h2⟩
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact absurd h1 (not_le.mpr (owF_sorted_lt hL hlt hq))
      · exact absurd h2 (not_lt.mpr (owF_sorted_le hL (by omega : q + 1 ≤ j) hj))
    · rintro rfl
      exact ⟨le_rfl, owF_sorted_lt hL (Nat.lt_succ_self _) h⟩
  · constructor
    · rintro (h1 | h1)
      · by_contra hne
        exact absurd h1 (not_le.mpr (owF_sorted_lt hL (by omega : j < q) hq))
      · exact absurd h1 (not_lt.mpr (owF_sorted_le hL (Nat.zero_le j) hj))
    · rintro rfl
      exact Or.inl le_rfl

theorem owF_sorted_cover {L : List ℕ} {m : ℕ} (hL : L.Pairwise (· < ·)) (hℓ : 2 ≤ L.length)
    (hLm : ∀ q < L.length, L.getD q 0 < m) {i : ℕ} (hi : i < m) : ∃ q < L.length, owF_inI L m L.length q i := by
  by_cases hw : i < L.getD 0 0 ∨ L.getD (L.length - 1) 0 ≤ i
  · refine ⟨L.length - 1, by omega, ?_⟩
    rw [owF_sorted_inI hL hℓ hLm (by omega) hi, if_neg (by omega)]
    tauto
  · push Not at hw
    set q := Nat.findGreatest (fun q => L.getD q 0 ≤ i) (L.length - 1) with hq_def
    have hP : L.getD q 0 ≤ i := Nat.findGreatest_spec (P := fun q => L.getD q 0 ≤ i) (Nat.zero_le _) hw.1
    have hqle : q ≤ L.length - 1 := Nat.findGreatest_le _
    have hqne : q ≠ L.length - 1 := by
      intro h
      rw [h] at hP
      omega
    have hnext : ¬ L.getD (q + 1) 0 ≤ i :=
      Nat.findGreatest_is_greatest (P := fun q => L.getD q 0 ≤ i) (Nat.lt_succ_self q) (by omega)
    refine ⟨q, by omega, ?_⟩
    rw [owF_sorted_inI hL hℓ hLm (by omega) hi, if_pos (by omega)]
    exact ⟨hP, by omega⟩

theorem owF_sorted_unique {L : List ℕ} {m : ℕ} (hL : L.Pairwise (· < ·)) (hℓ : 2 ≤ L.length)
    (hLm : ∀ q < L.length, L.getD q 0 < m) {i q q' : ℕ} (hi : i < m) (hq : q < L.length)
    (hq' : q' < L.length) (h : owF_inI L m L.length q i) (h' : owF_inI L m L.length q' i) : q = q' := by
  rw [owF_sorted_inI hL hℓ hLm hq hi] at h
  rw [owF_sorted_inI hL hℓ hLm hq' hi] at h'
  have key : ∀ a b, a < b → b < L.length →
      (if a + 1 < L.length then L.getD a 0 ≤ i ∧ i < L.getD (a + 1) 0 else L.getD a 0 ≤ i ∨ i < L.getD 0 0) →
      (if b + 1 < L.length then L.getD b 0 ≤ i ∧ i < L.getD (b + 1) 0 else L.getD b 0 ≤ i ∨ i < L.getD 0 0) →
      False := by
    intro a b hab hb ha hb'
    have h1 := owF_sorted_le hL (show a + 1 ≤ b by omega) hb
    have h2 := owF_sorted_le hL (Nat.zero_le a) (by omega)
    rw [if_pos (by omega)] at ha
    split_ifs at hb' with hb1
    · omega
    · rcases hb' with hb' | hb'
      · omega
      · omega
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact key q q' hlt hq' h h'
  · exact key q' q hlt hq h' h

/-- An increasing list of at least two columns suits any move set it contains. -/
theorem owF_selOK_sorted {L mv : List ℕ} {m : ℕ} (hL : L.Pairwise (· < ·)) (hℓ : 2 ≤ L.length)
    (hLm : ∀ q < L.length, L.getD q 0 < m) (hsub : ∀ i ∈ mv, ∃ j < L.length, L.getD j 0 = i) :
    owF_SelOK L mv m L.length := by
  have hmvm : ∀ i ∈ mv, i < m := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := hsub i hi
    exact hLm j hj
  refine ⟨hLm, ?_, fun i hi => owF_sorted_cover hL hℓ hLm (hmvm i hi),
    fun i hi q hq q' hq' h h' => owF_sorted_unique hL hℓ hLm (hmvm i hi) hq hq' h h'⟩
  intro q hq i hi i' hi' h h'
  obtain ⟨j, hj, rfl⟩ := hsub i hi
  obtain ⟨j', hj', rfl⟩ := hsub i' hi'
  rw [owF_sorted_mem hL hℓ hLm hq hj] at h
  rw [owF_sorted_mem hL hℓ hLm hq hj'] at h'
  rw [h, h']

/-- Rotating a selection keeps it suitable. -/
theorem owF_selOK_rotate {L mv : List ℕ} {m : ℕ} (h : owF_SelOK L mv m L.length) (k : ℕ) :
    owF_SelOK (L.rotate k) mv m L.length := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hI : ∀ q < L.length, ∀ i, owF_inI (L.rotate k) m L.length q i ↔ owF_inI L m L.length ((q + k) % L.length) i := by
    intro q hq i
    unfold owF_inI
    rw [owF_getD_rotate hq, owF_getD_rotate (Nat.mod_lt _ (by omega)), owF_succ_add_mod]
  refine ⟨fun q hq => by rw [owF_getD_rotate hq]; exact h0 _ (Nat.mod_lt _ (by omega)), ?_, ?_, ?_⟩
  · intro q hq i hi i' hi' hq1 hq2
    rw [hI q hq] at hq1 hq2
    exact h1 _ (Nat.mod_lt _ (by omega)) i hi i' hi' hq1 hq2
  · intro i hi
    obtain ⟨q', hq', hq'I⟩ := h2 i hi
    obtain ⟨q, hq, hqq⟩ := owF_exists_mod_add (k := k) hq'
    exact ⟨q, hq, by rw [hI q hq, hqq]; exact hq'I⟩
  · intro i hi q hq q' hq' hq1 hq2
    rw [hI q hq] at hq1
    rw [hI q' hq'] at hq2
    exact owF_mod_add_cancel hq hq' (h3 i hi _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) hq1 hq2)

/-- Padding a selection in front with copies of its first entry keeps it suitable. -/
theorem owF_selOK_pad {L mv : List ℕ} {m : ℕ} (hℓ : 1 ≤ L.length) (h : owF_SelOK L mv m L.length) (p : ℕ) :
    owF_SelOK (List.replicate p (L.getD 0 0) ++ L) mv m (p + L.length) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hg : ∀ q, (List.replicate p (L.getD 0 0) ++ L).getD q 0 =
      if q < p then L.getD 0 0 else L.getD (q - p) 0 := by
    intro q
    rw [List.getD_eq_getElem?_getD]
    split_ifs with hq
    · rw [List.getElem?_append_left (by simp [hq]), List.getElem?_replicate, if_pos hq, Option.getD_some]
    · rw [List.getElem?_append_right (by simp; omega), List.length_replicate, List.getD_eq_getElem?_getD]
  have hI : ∀ q < p + L.length, ∀ i, (owF_inI (List.replicate p (L.getD 0 0) ++ L) m (p + L.length) q i ↔
      p ≤ q ∧ owF_inI L m L.length (q - p) i) := by
    intro q hq i
    unfold owF_inI
    rw [hg, hg]
    by_cases hqp : q < p
    · rw [if_pos hqp]
      have hnext : (if (q + 1) % (p + L.length) < p then L.getD 0 0 else L.getD ((q + 1) % (p + L.length) - p) 0) =
          L.getD 0 0 := by
        have h1 : q + 1 < p + L.length := by omega
        rw [Nat.mod_eq_of_lt h1]
        split_ifs with h2
        · rfl
        · rw [show q + 1 - p = 0 by omega]
      rw [hnext, show L.getD 0 0 + m - L.getD 0 0 = m by omega, Nat.mod_self]
      simp [hqp]
    · rw [if_neg hqp]
      have hnext : (if (q + 1) % (p + L.length) < p then L.getD 0 0 else L.getD ((q + 1) % (p + L.length) - p) 0) =
          L.getD ((q - p + 1) % L.length) 0 := by
        by_cases h1 : q + 1 < p + L.length
        · rw [Nat.mod_eq_of_lt h1, if_neg (by omega), Nat.mod_eq_of_lt (by omega), show q + 1 - p = q - p + 1 by omega]
        · rw [show q + 1 = p + L.length by omega, Nat.mod_self, show q - p + 1 = L.length by omega, Nat.mod_self]
          split_ifs with h2
          · rfl
          · rw [Nat.zero_sub]
      rw [hnext]
      simp only [not_lt.mp hqp, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [hg]
    split_ifs with hqp
    · exact h0 0 (by omega)
    · exact h0 _ (by omega)
  · intro q hq i hi i' hi' hq1 hq2
    rw [hI q hq] at hq1 hq2
    exact h1 (q - p) (by omega) i hi i' hi' hq1.2 hq2.2
  · intro i hi
    obtain ⟨q, hq, hqI⟩ := h2 i hi
    exact ⟨q + p, by omega, (hI (q + p) (by omega) i).mpr ⟨by omega, by simpa using hqI⟩⟩
  · intro i hi q hq q' hq' hq1 hq2
    rw [hI q hq] at hq1
    rw [hI q' hq'] at hq2
    have := h3 i hi (q - p) (by omega) (q' - p) (by omega) hq1.2 hq2.2
    omega

theorem owF_pause_tag {r : TRow n} {p : ℕ} (hp : 1 ≤ p) (hpc : p < r.2.length) (q : ℕ) :
    (N.pauseMove r p).2.getD q none =
      if q = p then none else if q = p - 1 then r.2.getD p none else r.2.getD q none := by
  simp only [pauseMove, List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases h1 : q = p
  · subst h1
    simp [hpc]
  · rw [if_neg (Ne.symm h1), if_neg h1]
    by_cases h2 : q = p - 1
    · subst h2
      simp [show p - 1 < r.2.length by omega]
    · rw [if_neg (Ne.symm h2), if_neg h2]

theorem owF_pause_row {r : TRow n} {p : ℕ} (hpc : p < r.1.length) (q : ℕ) :
    (N.pauseMove r p).1[q]? = if q = p then r.1[(p + 1) % r.1.length]? else r.1[q]? := by
  simp only [pauseMove, List.getElem?_set]
  by_cases h1 : q = p
  · subst h1
    rw [if_pos rfl, if_pos hpc, if_pos rfl, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (Nat.mod_lt _ (by omega)), Option.getD_some]
  · rw [if_neg (Ne.symm h1), if_neg h1]

/-- A pause move `(a, a, b) ↦ (a, b, b)` keeps the row matched to the word. -/
theorem owF_rowRep_pause {r : TRow n} {W : List (Fin n)} {G : List (Tri n)} {c p : ℕ} (h : owF_RowRep r W G c)
    (hp : 1 ≤ p) (hpc : p < c) (hn : r.2.getD (p - 1) none = none) (hs : (r.2.getD p none).isSome = true) :
    owF_RowRep (N.pauseMove r p) W G c := by
  obtain ⟨hl1, hl2, hiff, htag, hcov, huniq⟩ := h
  have hT := owF_pause_tag (N := N) hp (by omega : p < r.2.length)
  have hR : ∀ q, (N.pauseMove r p).1[q]? = if q = p then r.1[(p + 1) % c]? else r.1[q]? := by
    intro q
    rw [owF_pause_row (by omega), hl1]
  have hmod : ∀ q < c, ((q + 1) % c = p ↔ q = p - 1) := by
    intro q hq
    constructor
    · intro h
      by_cases h' : q + 1 < c
      · rw [Nat.mod_eq_of_lt h'] at h
        omega
      · rw [show q + 1 = c by omega, Nat.mod_self] at h
        omega
    · intro h
      rw [h, show p - 1 + 1 = p by omega, Nat.mod_eq_of_lt hpc]
  have hpp : (p + 1) % c ≠ p := by
    by_cases h' : p + 1 < c
    · rw [Nat.mod_eq_of_lt h']
      omega
    · rw [show p + 1 = c by omega, Nat.mod_self]
      omega
  have hrow : r.1[p - 1]? = r.1[p]? := by
    have h1 := (hiff (p - 1) (by omega)).not
    rw [hn, (hmod (p - 1) (by omega)).mpr rfl] at h1
    simpa using h1
  obtain ⟨g₀, hg₀⟩ := Option.isSome_iff_exists.mp hs
  have hmove : r.1[p]? ≠ r.1[(p + 1) % c]? := (hiff p hpc).mp (by rw [hg₀]; rfl)
  refine ⟨by simp [pauseMove, hl1], by simp [pauseMove, hl2], ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [hT, hR, hR]
    by_cases h1 : q = p
    · subst h1
      rw [if_pos rfl, if_pos rfl, if_neg hpp]
      simp
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : q = p - 1
      · subst h2
        rw [if_pos rfl, if_pos ((hmod _ hq).mpr rfl), hg₀, hrow]
        simpa using hmove
      · rw [if_neg h2, if_neg (fun h => h2 ((hmod q hq).mp h))]
        exact hiff q hq
  · intro q hq g hg
    rw [hT] at hg
    by_cases h1 : q = p
    · rw [if_pos h1] at hg
      exact absurd hg (by simp)
    · rw [if_neg h1] at hg
      by_cases h2 : q = p - 1
      · rw [if_pos h2] at hg
        obtain ⟨i, hi, hGi, h1', h2'⟩ := htag p hpc g hg
        refine ⟨i, hi, hGi, ?_, ?_⟩
        · rw [hR, if_neg h1, h2, hrow, h1']
        · rw [(hmod q hq).mpr h2, hR, if_pos rfl, h2']
      · rw [if_neg h2] at hg
        obtain ⟨i, hi, hGi, h1', h2'⟩ := htag q hq g hg
        refine ⟨i, hi, hGi, ?_, ?_⟩
        · rw [hR, if_neg h1, h1']
        · rw [hR, if_neg (fun h => h2 ((hmod q hq).mp h)), h2']
  · intro i hi
    obtain ⟨q, hq, hqG⟩ := hcov i hi
    by_cases h1 : q = p
    · refine ⟨p - 1, by omega, ?_⟩
      rw [hT, if_neg (by omega), if_pos rfl, ← h1, hqG]
    · by_cases h2 : q = p - 1
      · refine ⟨p, hpc, ?_⟩
        rw [hT, if_pos rfl, ← hqG, h2, hn]
      · refine ⟨q, hq, ?_⟩
        rw [hT, if_neg h1, if_neg h2, hqG]
  · intro q hq q' hq' g h1 h2
    rw [hT] at h1 h2
    have key : ∀ x < c, (if x = p then none else if x = p - 1 then r.2.getD p none else r.2.getD x none) = some g →
        x ≠ p ∧ r.2.getD (if x = p - 1 then p else x) none = some g := by
      intro x hx hxg
      by_cases hx1 : x = p
      · rw [if_pos hx1] at hxg
        exact absurd hxg (by simp)
      · rw [if_neg hx1] at hxg
        refine ⟨hx1, ?_⟩
        by_cases hx2 : x = p - 1
        · rw [if_pos hx2] at hxg ⊢
          exact hxg
        · rw [if_neg hx2] at hxg ⊢
          exact hxg
    obtain ⟨hq1, hqg⟩ := key q hq h1
    obtain ⟨hq1', hqg'⟩ := key q' hq' h2
    have := huniq _ (by split_ifs <;> omega) _ (by split_ifs <;> omega) g hqg hqg'
    split_ifs at this <;> omega

/-- The pause moves sliding a passage from slot `k + D` down to slot `k` over empty slots. -/
theorem owF_slide {W : List (Fin n)} {G : List (Tri n)} {c k : ℕ} :
    ∀ (D : ℕ) (r : TRow n), owF_RowRep r W G c → k + D < c →
      (∀ d < D, r.2.getD (k + d) none = none) → (r.2.getD (k + D) none).isSome = true →
      (∀ x ∈ ((List.range D).reverse.map fun d => k + d + 1).scanl N.pauseMove r, owF_RowRep x W G c) ∧
      owF_RowRep (((List.range D).reverse.map fun d => k + d + 1).foldl N.pauseMove r) W G c ∧
      ∀ q, (((List.range D).reverse.map fun d => k + d + 1).foldl N.pauseMove r).2.getD q none =
        if q = k then r.2.getD (k + D) none else if k < q ∧ q ≤ k + D then none else r.2.getD q none := by
  intro D
  induction D with
  | zero =>
    intro r hr hkc hnone hsome
    simp only [List.range_zero, List.reverse_nil, List.map_nil, List.scanl_nil, List.mem_singleton,
      List.foldl_nil]
    refine ⟨fun x hx => hx ▸ hr, hr, fun q => ?_⟩
    split_ifs with h1 h2
    · rw [h1, Nat.add_zero]
    · omega
    · rfl
  | succ D ih =>
    intro r hr hkc hnone hsome
    have hl2 : r.2.length = c := hr.2.1
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
      List.scanl_cons, List.foldl_cons]
    have hT := owF_pause_tag (N := N) (r := r) (p := k + D + 1) (by omega) (by omega)
    have hstep := owF_rowRep_pause (N := N) hr (p := k + D + 1) (by omega) (by omega)
      (by rw [show k + D + 1 - 1 = k + D by omega]; exact hnone D (by omega)) hsome
    obtain ⟨ih1, ih1', ih2⟩ := ih (N.pauseMove r (k + D + 1)) hstep (by omega)
      (fun d hd => by rw [hT, if_neg (by omega), if_neg (by omega)]; exact hnone d (by omega))
      (by rw [hT, if_neg (by omega), if_pos (by omega)]; exact hsome)
    refine ⟨fun x hx => ?_, ih1', fun q => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hr
      · exact ih1 x hx
    · rw [ih2 q, hT, hT, show k + (D + 1) = k + D + 1 by omega]
      by_cases h1 : q = k
      · rw [if_pos h1, if_pos h1, if_neg (by omega), if_pos (by omega)]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : k < q ∧ q ≤ k + D
        · rw [if_pos h2, if_pos (by omega)]
        · rw [if_neg h2]
          by_cases h3 : q = k + D + 1
          · rw [if_pos h3, if_pos (by omega)]
          · rw [if_neg h3, if_neg (by omega), if_neg (by omega)]

/-- The pause moves of `packMoves` keep a matched row matched. -/
theorem owF_pack {W : List (Fin n)} {G : List (Tri n)} {c : ℕ} (r : TRow n) (hr : owF_RowRep r W G c) :
    ∀ x ∈ (packMoves r.2).scanl N.pauseMove r, owF_RowRep x W G c := by
  have hl2 : r.2.length = c := hr.2.1
  set ps := (List.range r.2.length).filter fun q => (r.2.getD q none).isSome with hps
  have hsort : ps.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hmem : ∀ q, q ∈ ps ↔ q < c ∧ (r.2.getD q none).isSome = true := by
    intro q
    rw [hps, List.mem_filter, List.mem_range, hl2]
  have hpsc : ∀ J < ps.length, ps.getD J 0 < c := by
    intro J hJ
    rw [owF_getD_of_lt _ hJ]
    exact ((hmem _).mp (List.getElem_mem hJ)).1
  have hpsS : ∀ J < ps.length, (r.2.getD (ps.getD J 0) none).isSome = true := by
    intro J hJ
    rw [owF_getD_of_lt _ hJ]
    exact ((hmem _).mp (List.getElem_mem hJ)).2
  have hpsJ : ∀ J < ps.length, J ≤ ps.getD J 0 := by
    intro J
    induction J with
    | zero => intro _; omega
    | succ J ih =>
      intro hJ
      have h1 := owF_sorted_lt hsort (show J < J + 1 by omega) hJ
      have h2 := ih (by omega)
      show J + 1 ≤ ps.getD (J + 1) 0
      omega
  have hgap : ∀ J < ps.length, ∀ q, (J = 0 ∨ ps.getD (J - 1) 0 < q) → q < ps.getD J 0 → r.2.getD q none = none := by
    intro J hJ q hq1 hq2
    by_contra hne
    have hqc : q < c := lt_trans hq2 (hpsc J hJ)
    have hq : q ∈ ps := (hmem q).mpr ⟨hqc, Option.isSome_iff_ne_none.mpr hne⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [← owF_getD_of_lt 0 hi] at hq1 hq2
    by_cases hiJ : i < J
    · rcases hq1 with h0 | h0
      · omega
      · have := owF_sorted_le hsort (show i ≤ J - 1 by omega) (by omega)
        omega
    · have := owF_sorted_le hsort (show J ≤ i by omega) hi
      omega
  have key : ∀ J ≤ ps.length,
      (∀ x ∈ ((List.range J).flatMap fun j => (List.range (ps.getD j 0 - j)).reverse.map fun d => j + d + 1).scanl
        N.pauseMove r, owF_RowRep x W G c) ∧
      owF_RowRep (((List.range J).flatMap fun j => (List.range (ps.getD j 0 - j)).reverse.map
        fun d => j + d + 1).foldl N.pauseMove r) W G c ∧
      ∀ q, (((List.range J).flatMap fun j => (List.range (ps.getD j 0 - j)).reverse.map
        fun d => j + d + 1).foldl N.pauseMove r).2.getD q none =
        if q < J then r.2.getD (ps.getD q 0) none else if (J = 0 ∨ ps.getD (J - 1) 0 < q) then r.2.getD q none
          else none := by
    intro J
    induction J with
    | zero =>
      intro _
      simp only [List.range_zero, List.flatMap_nil, List.scanl_nil, List.mem_singleton, List.foldl_nil]
      refine ⟨fun x hx => hx ▸ hr, hr, fun q => ?_⟩
      simp
    | succ J ih =>
      intro hJ
      obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
      set rJ := ((List.range J).flatMap fun j => (List.range (ps.getD j 0 - j)).reverse.map
        fun d => j + d + 1).foldl N.pauseMove r with hrJ
      have hD : J + (ps.getD J 0 - J) = ps.getD J 0 := by have := hpsJ J (by omega); omega
      obtain ⟨hs1, hs1', hs2⟩ := owF_slide (N := N) (W := W) (G := G) (c := c) (k := J) (ps.getD J 0 - J) rJ ih2
        (by rw [hD]; exact hpsc J (by omega))
        (fun d hd => by
          rw [ih3, if_neg (by omega)]
          split_ifs with h1
          · exact hgap J (by omega) _ h1 (by omega)
          · rfl)
        (by
          rw [hD, ih3, if_neg (by have := hpsJ J (by omega); omega), if_pos ?_]
          · exact hpsS J (by omega)
          · rcases Nat.eq_zero_or_pos J with h0 | h0
            · exact Or.inl h0
            · exact Or.inr (owF_sorted_lt hsort (by omega) (by omega)))
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.scanl_append, List.foldl_append]
      refine ⟨fun x hx => ?_, hs1', fun q => ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · exact ih1 x hx
        · exact hs1 x (List.mem_of_mem_tail hx)
      · rw [hs2, hD, Nat.add_sub_cancel, ih3, ih3]
        have hJps := hpsJ J (by omega)
        have hlt : J = 0 ∨ ps.getD (J - 1) 0 < ps.getD J 0 := by
          rcases Nat.eq_zero_or_pos J with h0 | h0
          · exact Or.inl h0
          · exact Or.inr (owF_sorted_lt hsort (by omega) (by omega))
        by_cases h1 : q = J
        · subst h1
          rw [if_pos rfl, if_pos (show q < q + 1 by omega), if_neg (show ¬ ps.getD q 0 < q by omega), if_pos hlt]
        · rw [if_neg h1]
          by_cases h2 : J < q ∧ q ≤ ps.getD J 0
          · rw [if_pos h2, if_neg (show ¬ q < J + 1 by omega),
              if_neg (show ¬ (J + 1 = 0 ∨ ps.getD J 0 < q) by omega)]
          · rw [if_neg h2]
            by_cases h3 : q < J
            · rw [if_pos h3, if_pos (show q < J + 1 by omega)]
            · have h4 : ps.getD J 0 < q := by omega
              rw [if_neg h3, if_pos (show J = 0 ∨ ps.getD (J - 1) 0 < q by omega),
                if_neg (show ¬ q < J + 1 by omega), if_pos (show J + 1 = 0 ∨ ps.getD J 0 < q from Or.inr h4)]
  have := (key ps.length le_rfl).1
  intro x hx
  exact this x hx

/-- The frames of `toNF` of a matched row are matched. -/
theorem owF_toNF_rep {W : List (Fin n)} {G : List (Tri n)} {c : ℕ} {r : TRow n} (hr : owF_RowRep r W G c) :
    ∀ x ∈ (N.toNF r).1, owF_RowRep x W G c := by
  intro x hx
  unfold toNF at hx
  dsimp only at hx
  split at hx
  · simp at hx
  · rename_i q₀ _
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
      exact owF_rowRep_rotate hr (k + 1)
    · exact owF_pack _ (owF_rowRep_rotate hr q₀) x (List.mem_of_mem_tail hx)

theorem owF_moveCols_sorted (W : List (Fin n)) : (moveCols W).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem owF_mod_ne_self {m i d : ℕ} (hi : i < m) (hd1 : 1 ≤ d) (hd2 : d < m) : (i + d) % m ≠ i := by
  rw [owF_mod_two (by omega)]
  split_ifs <;> omega

/-- A cyclic word does not move exactly once. -/
theorem owF_moveCols_ne_one (W : List (Fin n)) : (moveCols W).length ≠ 1 := by
  intro h
  obtain ⟨i₀, hi₀⟩ := List.length_eq_one_iff.mp h
  have hmem : ∀ i, i ∈ moveCols W ↔ i = i₀ := by
    intro i
    rw [hi₀, List.mem_singleton]
  have hi₀m := owF_mem_moveCols.mp ((hmem i₀).mpr rfl)
  have hw := owF_walk (W := W) (a := i₀) (d₁ := 1) rfl (W.length - 1) (fun d hd1 hd2 hmv =>
    owF_mod_ne_self hi₀m.1 hd1 (by omega) ((hmem _).mp hmv))
  rw [show i₀ + (1 + (W.length - 1)) = i₀ + W.length by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hi₀m.1] at hw
  exact hi₀m.2 hw

theorem owF_length_filter_range (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((List.range m).filter fun i => decide (P i)).length = ∑ i ∈ Finset.range m, if P i then 1 else 0 := by
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range), List.toFinset_filter,
    List.toFinset_range, Finset.card_filter]
  simp only [decide_eq_true_eq]

theorem owF_length_moveCols_mem {W : List (Fin n)} {m : ℕ} (hm : W.length = m) :
    (moveCols W).length = ∑ i ∈ Finset.range m, if i ∈ moveCols W then 1 else 0 := by
  rw [← owF_length_filter_range m (· ∈ moveCols W)]
  congr 1
  unfold moveCols
  rw [hm]
  refine List.filter_congr fun i hi => ?_
  have hi' : i < m := List.mem_range.mp hi
  simp [hm, hi']

theorem owF_sum_two {f g : ℕ → ℕ} {m a b : ℕ} (ha : a < m) (hb : b < m) (hab : a ≠ b)
    (h : ∀ i < m, i ≠ a → i ≠ b → f i = g i) :
    (∑ i ∈ Finset.range m, f i) + g a + g b = (∑ i ∈ Finset.range m, g i) + f a + f b := by
  have hb' : b ∈ (Finset.range m).erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_range.mpr hb⟩
  rw [← Finset.add_sum_erase _ f (Finset.mem_range.mpr ha), ← Finset.add_sum_erase _ f hb',
    ← Finset.add_sum_erase _ g (Finset.mem_range.mpr ha), ← Finset.add_sum_erase _ g hb']
  have : ∑ x ∈ ((Finset.range m).erase a).erase b, f x = ∑ x ∈ ((Finset.range m).erase a).erase b, g x :=
    Finset.sum_congr rfl fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_range] at hi
      exact h i hi.2.2 hi.2.1 hi.1
  rw [this]
  ring

theorem owF_selOK_of_sorted {L mv : List ℕ} {m : ℕ} (hL : L.Pairwise (· < ·)) (hℓ : 2 ≤ L.length)
    (hLm : ∀ x ∈ L, x < m) (hsub : ∀ i ∈ mv, i ∈ L) : owF_SelOK L mv m L.length := by
  refine owF_selOK_sorted hL hℓ (fun q hq => ?_) (fun i hi => ?_)
  · rw [owF_getD_of_lt _ hq]
    exact hLm _ (List.getElem_mem hq)
  · obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp (hsub i hi)
    exact ⟨j, hj, by rw [owF_getD_of_lt _ hj, hji]⟩

theorem owF_sorted_last {L : List ℕ} {m : ℕ} (hL : L.Pairwise (· < ·)) (hlt : ∀ x ∈ L, x < m)
    (hm : m - 1 ∈ L) : L = L.dropLast ++ [m - 1] := by
  have hne : L ≠ [] := List.ne_nil_of_mem hm
  have hd := List.dropLast_append_getLast hne
  have hl : L.getLast hne < m := hlt _ (List.getLast_mem hne)
  rw [← hd] at hL hm
  rw [List.pairwise_append] at hL
  rcases List.mem_append.mp hm with h | h
  · have := hL.2.2 _ h _ (List.mem_singleton_self _)
    omega
  · rw [List.mem_singleton] at h
    rw [← h] at hd
    exact hd.symm

theorem owF_sorted_head {L : List ℕ} (hL : L.Pairwise (· < ·)) (h0 : 0 ∈ L) : L = 0 :: L.tail := by
  cases L with
  | nil => simp at h0
  | cons a B =>
    rw [List.pairwise_cons] at hL
    rcases List.mem_cons.mp h0 with h | h
    · rw [← h]
      rfl
    · have := hL.1 0 h
      omega

theorem owF_selOK_rot {L mv : List ℕ} {m c : ℕ} (hL : L.Pairwise (· < ·)) (hc : L.length = c) (h2 : 2 ≤ c)
    (hlt : ∀ x ∈ L, x < m) (hmem : ∀ i ∈ mv, i ∈ L) (k : ℕ) : owF_SelOK (L.rotate k) mv m c := by
  subst hc
  exact owF_selOK_rotate (owF_selOK_of_sorted hL h2 hlt hmem) k

theorem owF_selOK_map {M mv : List ℕ} {m c : ℕ} {φ : ℕ → ℕ} (hM : M.Pairwise (· < ·)) (hc : M.length = c)
    (h2 : 2 ≤ c) (hφ : ∀ a ∈ M, ∀ b ∈ M, a < b → φ a < φ b) (hlt : ∀ a ∈ M, φ a < m)
    (hmem : ∀ i ∈ mv, ∃ a ∈ M, φ a = i) : owF_SelOK (M.map φ) mv m c := by
  have h := owF_selOK_rot (L := M.map φ) (mv := mv) (m := m) (c := c)
    (List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun ha hb hab => hφ _ ha _ hb hab) hM))
    (by rw [List.length_map]; exact hc) h2
    (fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact hlt a ha)
    (fun i hi => by obtain ⟨a, ha, rfl⟩ := hmem i hi; exact List.mem_map.mpr ⟨a, ha, rfl⟩) 0
  rwa [List.rotate_zero] at h

/-- The two selections of a flip suit the two words. -/
theorem owF_flipSel_ok {W₀ W₁ : List (Fin n)} {m j c : ℕ} (hm0 : W₀.length = m) (hm1 : W₁.length = m)
    (hm2 : 2 ≤ m) (hj : j < m) (hdiff : ∀ i, i ≠ j → W₀[i]? = W₁[i]?) (hne : W₀[j]? ≠ W₁[j]?)
    (hc0 : (moveCols W₀).length ≤ c) (hc1 : (moveCols W₁).length ≤ c) :
    (flipSel W₀ W₁ j c).1.length = c ∧ (flipSel W₀ W₁ j c).2.length = c ∧
      owF_SelOK (flipSel W₀ W₁ j c).1 (moveCols W₀) m c ∧
      owF_SelOK (flipSel W₀ W₁ j c).2 (moveCols W₁) m c := by
  have hjm_lt : (j + m - 1) % m < m := Nat.mod_lt _ (by omega)
  have hjm1 : ((j + m - 1) % m + 1) % m = j := by
    rw [Nat.mod_add_mod, show j + m - 1 + 1 = j + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have hj1 : (j + 1) % m ≠ j := owF_mod_ne_self hj le_rfl (by omega)
  have hjm_ne : (j + m - 1) % m ≠ j := by
    intro h
    have h' := hjm1
    rw [h] at h'
    exact hj1 h'
  simp only [flipSel, hm0]
  set jm := (j + m - 1) % m with hjm
  set M₀ := moveCols W₀ with hM₀
  set M₁ := moveCols W₁ with hM₁
  have hmv0 : ∀ i, i ∈ M₀ ↔ i < m ∧ W₀[i]? ≠ W₀[(i + 1) % m]? := fun i => by rw [hM₀, owF_mem_moveCols, hm0]
  have hmv1 : ∀ i, i ∈ M₁ ↔ i < m ∧ W₁[i]? ≠ W₁[(i + 1) % m]? := fun i => by rw [hM₁, owF_mem_moveCols, hm1]
  have hsucc : ∀ i < m, (i + 1) % m = j → i = jm := fun i hi h =>
    owF_mod_add_cancel hi hjm_lt (h.trans hjm1.symm)
  have hagree : ∀ i, i ≠ jm → i ≠ j → (i ∈ M₀ ↔ i ∈ M₁) := by
    intro i h1 h2
    rw [hmv0, hmv1]
    constructor
    · rintro ⟨hi, h⟩
      refine ⟨hi, ?_⟩
      rwa [← hdiff i h2, ← hdiff ((i + 1) % m) (fun h' => h1 (hsucc i hi h'))]
    · rintro ⟨hi, h⟩
      refine ⟨hi, ?_⟩
      rwa [hdiff i h2, hdiff ((i + 1) % m) (fun h' => h1 (hsucc i hi h'))]
  have hQ : W₀[(j + 1) % m]? = W₁[(j + 1) % m]? := hdiff _ hj1
  have hjK : j ∈ M₀ ∨ j ∈ M₁ := by
    by_contra hcon
    rw [not_or] at hcon
    have h0 : W₀[j]? = W₀[(j + 1) % m]? := by
      by_contra h
      exact hcon.1 ((hmv0 j).mpr ⟨hj, h⟩)
    have h1 : W₁[j]? = W₁[(j + 1) % m]? := by
      by_contra h
      exact hcon.2 ((hmv1 j).mpr ⟨hj, h⟩)
    exact hne (by rw [h0, h1, hQ])
  have hjmK : jm ∈ M₀ ∨ jm ∈ M₁ := by
    by_contra hcon
    rw [not_or] at hcon
    have h0 : W₀[jm]? = W₀[j]? := by
      by_contra h
      exact hcon.1 ((hmv0 jm).mpr ⟨hjm_lt, by rwa [hjm1]⟩)
    have h1 : W₁[jm]? = W₁[j]? := by
      by_contra h
      exact hcon.2 ((hmv1 jm).mpr ⟨hjm_lt, by rwa [hjm1]⟩)
    exact hne (by rw [← h0, ← h1, hdiff jm hjm_ne])
  set K := (List.range m).filter fun i => decide (i ∈ M₀ ∨ i ∈ M₁) with hKdef
  have hKs : K.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hKmem : ∀ i, i ∈ K ↔ i < m ∧ (i ∈ M₀ ∨ i ∈ M₁) := by
    intro i
    rw [hKdef, List.mem_filter, List.mem_range, decide_eq_true_eq]
  have hKm : ∀ x ∈ K, x < m := fun x hx => ((hKmem x).mp hx).1
  have hK2 : 2 ≤ K.length := by
    have hnd : K.Nodup := List.Nodup.filter _ List.nodup_range
    rw [← List.toFinset_card_of_nodup hnd]
    have hsub : ({jm, j} : Finset ℕ) ⊆ K.toFinset := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [List.mem_toFinset, hKmem]
      rcases hx with rfl | rfl
      · exact ⟨hjm_lt, hjmK⟩
      · exact ⟨hj, hjK⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hjm_ne] at this
  have hlenK : K.length = ∑ i ∈ Finset.range m, if (i ∈ M₀ ∨ i ∈ M₁) then 1 else 0 :=
    owF_length_filter_range m _
  have hlen0 := owF_length_moveCols_mem hm0
  have hlen1 := owF_length_moveCols_mem hm1
  rw [← hM₀] at hlen0
  rw [← hM₁] at hlen1
  have hcnt0 := owF_sum_two (f := fun i => if (i ∈ M₀ ∨ i ∈ M₁) then 1 else 0)
    (g := fun i => if i ∈ M₀ then 1 else 0) hjm_lt hj hjm_ne (fun i _ h1 h2 => by
      simp only
      by_cases h : i ∈ M₀
      · rw [if_pos (Or.inl h), if_pos h]
      · rw [if_neg h, if_neg (by rw [not_or]; exact ⟨h, fun h' => h ((hagree i h1 h2).mpr h')⟩)])
  have hcnt1 := owF_sum_two (f := fun i => if (i ∈ M₀ ∨ i ∈ M₁) then 1 else 0)
    (g := fun i => if i ∈ M₁ then 1 else 0) hjm_lt hj hjm_ne (fun i _ h1 h2 => by
      simp only
      by_cases h : i ∈ M₁
      · rw [if_pos (Or.inr h), if_pos h]
      · rw [if_neg h, if_neg (by rw [not_or]; exact ⟨fun h' => h ((hagree i h1 h2).mp h'), h⟩)])
  simp only [if_pos hjK, if_pos hjmK] at hcnt0 hcnt1
  rw [← hlenK, ← hlen0] at hcnt0
  rw [← hlenK, ← hlen1] at hcnt1
  split_ifs with hK
  · -- both rows use `K`, padded
    obtain ⟨a, K', hK'⟩ : ∃ a K', K = a :: K' := by
      cases hc : K with
      | nil => rw [hc] at hK2; simp at hK2
      | cons a K' => exact ⟨a, K', rfl⟩
    have hsplit : List.replicate (c - K.length + 1) (K.headD 0) ++ K.tail =
        List.replicate (c - K.length) (K.getD 0 0) ++ K := by
      rw [hK', List.replicate_succ', List.append_assoc]
      rfl
    have hsel : ∀ mv : List ℕ, (∀ i ∈ mv, i ∈ K) →
        owF_SelOK (List.replicate (c - K.length + 1) (K.headD 0) ++ K.tail) mv m c := by
      intro mv hmv
      rw [hsplit]
      have := owF_selOK_pad (by omega : 1 ≤ K.length) (owF_selOK_of_sorted hKs hK2 hKm hmv) (c - K.length)
      rwa [show c - K.length + K.length = c by omega] at this
    have hl : (List.replicate (c - K.length + 1) (K.headD 0) ++ K.tail).length = c := by
      rw [hsplit, List.length_append, List.length_replicate]
      omega
    exact ⟨hl, hl, hsel _ fun i hi => (hKmem i).mpr ⟨((hmv0 i).mp hi).1, Or.inl hi⟩,
      hsel _ fun i hi => (hKmem i).mpr ⟨((hmv1 i).mp hi).1, Or.inr hi⟩⟩
  · rename_i hjm0
    have hj0 : j ∉ M₀ := fun h => by rw [if_pos hjm0, if_pos h] at hcnt0; omega
    have hj1 : j ∈ M₁ := hjK.resolve_left hj0
    have hjm1' : jm ∉ M₁ := fun h => by rw [if_pos h, if_pos hj1] at hcnt1; omega
    have hl0 : M₀.length = c := by rw [if_pos hjm0, if_neg hj0] at hcnt0; omega
    have hne1 : M₀.length ≠ 1 := owF_moveCols_ne_one W₀
    have hpos : 0 < M₀.length := List.length_pos_of_mem hjm0
    have hs0 : M₀.Pairwise (· < ·) := owF_moveCols_sorted W₀
    have hlt0 : ∀ x ∈ M₀, x < m := fun x hx => ((hmv0 x).mp hx).1
    dsimp only
    refine ⟨hl0, by rw [List.length_map, hl0], ?_, ?_⟩
    · have := owF_selOK_rot hs0 hl0 (by omega) hlt0 (fun i hi => hi) 0
      rwa [List.rotate_zero] at this
    · rcases Nat.eq_zero_or_pos j with hj00 | hj00
      · have hjmv : jm = m - 1 := by rw [hjm, hj00, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        have hB := owF_sorted_last hs0 hlt0 (hjmv ▸ hjm0)
        have hsB := hs0
        rw [hB, List.pairwise_append] at hsB
        have hBlt : ∀ b ∈ M₀.dropLast, b < m - 1 := fun b hb =>
          hsB.2.2 b hb _ (List.mem_singleton_self _)
        have hmap : (M₀.map fun i => if i = jm then j else i) = (0 :: M₀.dropLast).rotate 1 := by
          rw [List.rotate_cons_succ, List.rotate_zero]
          conv_lhs => rw [hB]
          rw [List.map_append, List.map_singleton, if_pos hjmv.symm, hj00]
          congr 1
          conv_rhs => rw [← List.map_id M₀.dropLast]
          exact List.map_congr_left fun b hb => if_neg (by have := hBlt b hb; omega)
        rw [hmap]
        refine owF_selOK_rot ?_ ?_ (by omega) ?_ ?_ 1
        · rw [List.pairwise_cons]
          refine ⟨fun b hb => Nat.pos_of_ne_zero fun h => hj0 ?_, hsB.1⟩
          rw [hj00, ← h, hB]
          exact List.mem_append.mpr (Or.inl hb)
        · rw [List.length_cons, List.length_dropLast, hl0]
          omega
        · intro x hx
          rcases List.mem_cons.mp hx with h | h
          · omega
          · have := hBlt x h
            omega
        · intro i hi
          by_cases hij : i = j
          · rw [hij, hj00]
            exact List.mem_cons.mpr (Or.inl rfl)
          · have hijm : i ≠ jm := fun h => hjm1' (h ▸ hi)
            have hi0 : i ∈ M₀ := (hagree i hijm hij).mpr hi
            rw [hB] at hi0
            rcases List.mem_append.mp hi0 with h | h
            · exact List.mem_cons.mpr (Or.inr h)
            · exact absurd ((List.mem_singleton.mp h).trans hjmv.symm) hijm
      · have hjmv : jm = j - 1 := by
          rw [hjm, show j + m - 1 = j - 1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        refine owF_selOK_map hs0 hl0 (by omega) (fun a ha b hb hab => ?_) (fun a ha => ?_) (fun i hi => ?_)
        · have ha' : a ≠ j := fun h => hj0 (h ▸ ha)
          have hb' : b ≠ j := fun h => hj0 (h ▸ hb)
          split_ifs <;> omega
        · have := hlt0 a ha
          split_ifs <;> omega
        · by_cases hij : i = j
          · exact ⟨jm, hjm0, by show (if jm = jm then j else jm) = i; rw [if_pos rfl, hij]⟩
          · have hijm : i ≠ jm := fun h => hjm1' (h ▸ hi)
            exact ⟨i, (hagree i hijm hij).mpr hi, by show (if i = jm then j else i) = i; rw [if_neg hijm]⟩
  · rename_i hjm0
    have hjm1'' : jm ∈ M₁ := hjmK.resolve_left hjm0
    have hj1 : j ∉ M₁ := fun h => by rw [if_pos hjm1'', if_pos h] at hcnt1; omega
    have hj0 : j ∈ M₀ := hjK.resolve_right hj1
    have hl0 : M₀.length = c := by rw [if_neg hjm0, if_pos hj0] at hcnt0; omega
    have hne1 : M₀.length ≠ 1 := owF_moveCols_ne_one W₀
    have hpos : 0 < M₀.length := List.length_pos_of_mem hj0
    have hs0 : M₀.Pairwise (· < ·) := owF_moveCols_sorted W₀
    have hlt0 : ∀ x ∈ M₀, x < m := fun x hx => ((hmv0 x).mp hx).1
    dsimp only
    refine ⟨hl0, by rw [List.length_map, hl0], ?_, ?_⟩
    · have := owF_selOK_rot hs0 hl0 (by omega) hlt0 (fun i hi => hi) 0
      rwa [List.rotate_zero] at this
    · rcases Nat.eq_zero_or_pos j with hj00 | hj00
      · have hjmv : jm = m - 1 := by rw [hjm, hj00, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        have hB := owF_sorted_head hs0 (hj00 ▸ hj0)
        have hsB := hs0
        rw [hB, List.pairwise_cons] at hsB
        have hmap : (M₀.map fun i => if i = j then jm else i) =
            (M₀.tail ++ [m - 1]).rotate M₀.tail.length := by
          rw [List.rotate_append_length_eq]
          conv_lhs => rw [hB]
          rw [List.map_cons, if_pos hj00.symm, hjmv, List.singleton_append]
          congr 1
          conv_rhs => rw [← List.map_id M₀.tail]
          exact List.map_congr_left fun b hb => if_neg (by have := hsB.1 b hb; omega)
        rw [hmap]
        refine owF_selOK_rot ?_ ?_ (by omega) ?_ ?_ _
        · rw [List.pairwise_append]
          refine ⟨hsB.2, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          rw [List.mem_singleton] at hb
          rw [hb]
          have haM : a ∈ M₀ := by rw [hB]; exact List.mem_cons.mpr (Or.inr ha)
          have := hlt0 a haM
          have : a ≠ m - 1 := fun h => hjm0 (by rw [hjmv, ← h]; exact haM)
          omega
        · rw [List.length_append, List.length_singleton, List.length_tail, hl0]
          omega
        · intro x hx
          rcases List.mem_append.mp hx with h | h
          · exact hlt0 x (by rw [hB]; exact List.mem_cons.mpr (Or.inr h))
          · rw [List.mem_singleton] at h
            omega
        · intro i hi
          by_cases hijm : i = jm
          · rw [hijm, hjmv]
            exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
          · have hij : i ≠ j := fun h => hj1 (h ▸ hi)
            have hi0 : i ∈ M₀ := (hagree i hijm hij).mpr hi
            rw [hB] at hi0
            rcases List.mem_cons.mp hi0 with h | h
            · exact absurd (h.trans hj00.symm) hij
            · exact List.mem_append.mpr (Or.inl h)
      · have hjmv : jm = j - 1 := by
          rw [hjm, show j + m - 1 = j - 1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        refine owF_selOK_map hs0 hl0 (by omega) (fun a ha b hb hab => ?_) (fun a ha => ?_) (fun i hi => ?_)
        · have ha' : a ≠ jm := fun h => hjm0 (h ▸ ha)
          have hb' : b ≠ jm := fun h => hjm0 (h ▸ hb)
          split_ifs <;> omega
        · have := hlt0 a ha
          split_ifs <;> omega
        · by_cases hijm : i = jm
          · exact ⟨j, hj0, by show (if j = j then jm else j) = i; rw [if_pos rfl, hijm]⟩
          · have hij : i ≠ j := fun h => hj1 (h ▸ hi)
            exact ⟨i, (hagree i hijm hij).mpr hi, by show (if i = j then jm else i) = i; rw [if_neg hij]⟩

/-- The class of a triple of bits: `1` for `(true, false, false)`, `2` for `(false, true, false)` and
`(true, false, true)`, `3` for `(true, true, false)`, and `0` for the four other triples. In use the triple is
`faceBits σ Z g`, the bits of the edges `pq`, `pr`, `qr` of a face `g` with vertices `p, q, r` in increasing rank, and
a nonzero class names the edge `pq`, `pr` or `qr` (see `owF_pe`). -/
def owF_cls : Bool × Bool × Bool → ℕ
  | (true, false, false) => 1
  | (false, true, false) => 2
  | (true, false, true) => 2
  | (true, true, false) => 3
  | _ => 0

/-- If `rankSort σ g`, the three vertices of `g` sorted by rank, is a list `[p, q, r]`: `upair p q` for `κ = 1`,
`upair p r` for `κ = 2`, and `upair q r` for every other `κ`, `0` included. Otherwise `(g.1, g.1)`. -/
def owF_pe (σ : Order n) (g : Tri n) (κ : ℕ) : Fin n × Fin n :=
  match rankSort σ g with
  | [p, q, r] => if κ = 1 then upair p q else if κ = 2 then upair p r else upair q r
  | _ => (g.1, g.1)

/-- Each of the three bits that is `true` in `β` is `true` in `β'`, place by place. Nothing is asserted of the places
where `β` is `false`. -/
def owF_ble (β β' : Bool × Bool × Bool) : Prop :=
  (β.1 = true → β'.1 = true) ∧ (β.2.1 = true → β'.2.1 = true) ∧ (β.2.2 = true → β'.2.2 = true)

theorem owF_ble_total {β β' : Bool × Bool × Bool} (h : owF_ble β β') {β'' : Bool × Bool × Bool}
    (h' : owF_ble β' β'') : owF_ble β β'' :=
  ⟨fun x => h'.1 (h.1 x), fun x => h'.2.1 (h.2.1 x), fun x => h'.2.2 (h.2.2 x)⟩

theorem owF_ble_refl (β : Bool × Bool × Bool) : owF_ble β β := ⟨id, id, id⟩

/-- Below a class of majority `0`, as long as the majority stays `0`, the bits do not change. -/
theorem owF_ble_pre {β β' : Bool × Bool × Bool} (h : owF_ble β β') (hc : owF_cls β ≠ 0)
    (hm : majority β' = false) : β' = β := by
  obtain ⟨a, b, d⟩ := β
  obtain ⟨a', b', d'⟩ := β'
  obtain ⟨h1, h2, h3⟩ := h
  revert h1 h2 h3 hc hm
  revert a b d a' b' d'
  decide

/-- Above a class of majority `1`, back to where the majority is `1`, the bits do not change. -/
theorem owF_ble_post {β β' : Bool × Bool × Bool} (h : owF_ble β β') (hc : owF_cls β' ≠ 0)
    (hm : majority β = true) : β = β' := by
  obtain ⟨a, b, d⟩ := β
  obtain ⟨a', b', d'⟩ := β'
  obtain ⟨h1, h2, h3⟩ := h
  revert h1 h2 h3 hc hm
  revert a b d a' b' d'
  decide

/-- Comparable bits of the same nonzero class are equal. -/
theorem owF_ble_block {β β' : Bool × Bool × Bool} (h : owF_ble β β') (hc : owF_cls β = owF_cls β')
    (hc0 : owF_cls β ≠ 0) : β = β' := by
  obtain ⟨a, b, d⟩ := β
  obtain ⟨a', b', d'⟩ := β'
  obtain ⟨h1, h2, h3⟩ := h
  revert h1 h2 h3 hc hc0
  revert a b d a' b' d'
  decide

theorem owF_ble_maj {β β' : Bool × Bool × Bool} (h : owF_ble β β') (hm : majority β = true) :
    majority β' = true := by
  obtain ⟨a, b, d⟩ := β
  obtain ⟨a', b', d'⟩ := β'
  obtain ⟨h1, h2, h3⟩ := h
  revert h1 h2 h3 hm
  revert a b d a' b' d'
  decide

theorem owF_faceBits_mono (σ : Order n) {Z Z' : Finset (Fin n × Fin n)} (h : Z ⊆ Z') (f : Tri n) :
    owF_ble (faceBits σ Z f) (faceBits σ Z' f) := by
  obtain ⟨p, q, r, hr⟩ := List.length_eq_three.mp (rankSort_length σ f)
  simp only [owF_ble, faceBits, hr, decide_eq_true_eq]
  exact ⟨fun x => h x, fun x => h x, fun x => h x⟩

theorem owF_ring_mem {X : Finset (Fin n)} (hX : N.Good X) {e : Fin n × Fin n} (he : e ∈ N.ring X) :
    e.1 ∈ X ∧ e.2 ∉ X ∧ e ∈ dirEdges N.faces :=
  N.mem_cutList.mp ((N.ring_cycle hX).1.mem_iff.mp he)

theorem owF_ring_nodup {X : Finset (Fin n)} (hX : N.Good X) : (N.ring X).Nodup :=
  (N.ring_cycle hX).1.nodup_iff.mpr (N.cutList_nodup X)

theorem owF_upair_eq {a b c d : Fin n} (h : upair a b = upair c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold upair at h
  rw [Prod.mk.injEq] at h
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
  · rw [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd] at h
    exact Or.inl h
  · rw [min_eq_left hab, max_eq_right hab, min_eq_right hcd, max_eq_left hcd] at h
    exact Or.inr h
  · rw [min_eq_right hab, max_eq_left hab, min_eq_left hcd, max_eq_right hcd] at h
    exact Or.inr ⟨h.2, h.1⟩
  · rw [min_eq_right hab, max_eq_left hab, min_eq_right hcd, max_eq_left hcd] at h
    exact Or.inl ⟨h.2, h.1⟩

theorem owF_ring_upair_inj {X : Finset (Fin n)} (hX : N.Good X) {e e' : Fin n × Fin n} (he : e ∈ N.ring X)
    (he' : e' ∈ N.ring X) (h : upair e.1 e.2 = upair e'.1 e'.2) : e = e' := by
  have h1 := owF_ring_mem hX he
  have h2 := owF_ring_mem hX he'
  rcases owF_upair_eq h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Prod.ext ha hb
  · exact absurd (ha ▸ h1.1) h2.2.1

theorem owF_ringFaces_nodup {X : Finset (Fin n)} (hX : N.Good X) : (N.ringFaces X).Nodup := by
  unfold ringFaces
  refine (owF_ring_nodup hX).map_on fun e he e' he' h => ?_
  have h' : N.faceOf e.1 e.2 = N.faceOf e'.1 e'.2 := h
  have h1 := owF_ring_mem hX he
  have h2 := owF_ring_mem hX he'
  have hf1 := (N.faceOf_spec (u := e.1) (w := e.2) h1.2.2).2
  have hf2 := (N.faceOf_spec (u := e'.1) (w := e'.2) h2.2.2).2
  rw [h'] at hf1
  have := Tri.out_edge_unique hf1 hf2 h1.1 h1.2.1 h2.1 h2.2.1
  exact Prod.ext (congrArg Prod.fst this) (congrArg Prod.snd this)

theorem owF_ringWord_length (X : Finset (Fin n)) (Z : Finset (Fin n × Fin n)) :
    (N.ringWord X Z).length = (N.ring X).length := by
  simp [ringWord]

theorem owF_ringFaces_length (X : Finset (Fin n)) : (N.ringFaces X).length = (N.ring X).length := by
  simp [ringFaces]

/-- Ring position `i`: its edge `(x, y)` leaves `X`, and the next edge is `(z, y)` or `(x, z)` for the third corner
`z` of the face of `x → y`. -/
theorem owF_ring_pos {X : Finset (Fin n)} (hX : N.Good X) {i : ℕ} (hi : i < (N.ring X).length) :
    ∃ x y z, (N.ring X)[i]? = some (x, y) ∧ x ∈ X ∧ y ∉ X ∧ (x, y) ∈ (N.faceOf x y).dirEdges ∧
      (y, z) ∈ (N.faceOf x y).dirEdges ∧ (z, x) ∈ (N.faceOf x y).dirEdges ∧ N.faceOf x y ∈ N.faces ∧
      (N.ring X)[(i + 1) % (N.ring X).length]? = some (if z ∈ X then (z, y) else (x, z)) := by
  have hmem := owF_ring_mem hX (List.getElem_mem hi)
  obtain ⟨z, -, h2, h3, hs⟩ := N.ringSucc_spec (x := (N.ring X)[i].1) (y := (N.ring X)[i].2) hmem.1 hmem.2.1
    hmem.2.2
  obtain ⟨hf, h1⟩ := N.faceOf_spec (u := (N.ring X)[i].1) (w := (N.ring X)[i].2) hmem.2.2
  refine ⟨(N.ring X)[i].1, (N.ring X)[i].2, z, by rw [List.getElem?_eq_getElem hi], hmem.1, hmem.2.1, h1, h2, h3,
    hf, ?_⟩
  rw [List.getElem?_eq_getElem (Nat.mod_lt _ (by omega)), ← (N.ring_cycle hX).2.2 i hi, ← hs]

theorem owF_word_get {X : Finset (Fin n)} {Z : Finset (Fin n × Fin n)} {i : ℕ} {x y : Fin n}
    (h : (N.ring X)[i]? = some (x, y)) : (N.ringWord X Z)[i]? = some (if upair x y ∈ Z then y else x) := by
  simp [ringWord, h]

theorem owF_faces_get {X : Finset (Fin n)} {i : ℕ} {x y : Fin n} (h : (N.ring X)[i]? = some (x, y)) :
    (N.ringFaces X).getD i (N.v0, N.v0, N.v0) = N.faceOf x y := by
  simp [ringFaces, List.getD_eq_getElem?_getD, h]

theorem owF_faces_get? {X : Finset (Fin n)} {i : ℕ} {x y : Fin n} (h : (N.ring X)[i]? = some (x, y)) :
    (N.ringFaces X)[i]? = some (N.faceOf x y) := by
  simp [ringFaces, h]

theorem owF_ringU {X : Finset (Fin n)} {i : ℕ} {x y : Fin n} (h : (N.ring X)[i]? = some (x, y)) :
    N.ringU X i = upair x y := by
  simp [ringU, h]

/-- A flip changes the ring word at its own position only. -/
theorem owF_flip_words {X : Finset (Fin n)} (hX : N.Good X) {Z : Finset (Fin n × Fin n)} {j : ℕ}
    (hj : j < (N.ring X).length) (hn : N.ringU X j ∉ Z) :
    (∀ i, i ≠ j → (N.ringWord X Z)[i]? = (N.ringWord X (insert (N.ringU X j) Z))[i]?) ∧
      (N.ringWord X Z)[j]? ≠ (N.ringWord X (insert (N.ringU X j) Z))[j]? := by
  have hRj : (N.ring X)[j]? = some ((N.ring X)[j].1, (N.ring X)[j].2) := by rw [List.getElem?_eq_getElem hj]
  have hU := owF_ringU hRj
  constructor
  · intro i hij
    rcases Nat.lt_or_ge i (N.ring X).length with hi | hi
    · have hRi : (N.ring X)[i]? = some ((N.ring X)[i].1, (N.ring X)[i].2) := by
        rw [List.getElem?_eq_getElem hi]
      rw [owF_word_get hRi, owF_word_get hRi, hU]
      congr 1
      have hne : upair (N.ring X)[i].1 (N.ring X)[i].2 ≠ upair (N.ring X)[j].1 (N.ring X)[j].2 := fun h =>
        hij ((owF_ring_nodup hX).getElem_inj_iff.mp
          (owF_ring_upair_inj hX (List.getElem_mem hi) (List.getElem_mem hj) h))
      simp only [Finset.mem_insert, hne, false_or]
    · rw [List.getElem?_eq_none (by rw [owF_ringWord_length]; omega),
        List.getElem?_eq_none (by rw [owF_ringWord_length]; omega)]
  · rw [owF_word_get hRj, owF_word_get hRj, hU]
    have hm := owF_ring_mem hX (List.getElem_mem hj)
    rw [hU] at hn
    rw [if_neg hn, if_pos (Finset.mem_insert_self _ _)]
    exact fun h => hm.2.1 (Option.some_inj.mp h ▸ hm.1)

theorem owF_mem_ringSet {X : Finset (Fin n)} {i : ℕ} {x y : Fin n} (h : (N.ring X)[i]? = some (x, y)) :
    upair x y ∈ N.ringSet X := by
  simp only [ringSet, List.mem_toFinset, List.mem_map]
  exact ⟨(x, y), List.mem_of_getElem? h, rfl⟩

theorem owF_tube_word0 {X : Finset (Fin n)} {Z : Finset (Fin n × Fin n)} (hd : Disjoint Z (N.ringSet X)) {i : ℕ}
    {x y : Fin n} (h : (N.ring X)[i]? = some (x, y)) : (N.ringWord X Z)[i]? = some x := by
  rw [owF_word_get h, if_neg]
  exact fun hm => Finset.disjoint_left.mp hd hm (owF_mem_ringSet h)

theorem owF_tube_word1 {X : Finset (Fin n)} {Z : Finset (Fin n × Fin n)} {i : ℕ} {x y : Fin n}
    (h : (N.ring X)[i]? = some (x, y)) : (N.ringWord X (Z ∪ N.ringSet X))[i]? = some y := by
  rw [owF_word_get h, if_pos (Finset.mem_union_right _ (owF_mem_ringSet h))]

theorem owF_out_not_mem {σ : Order n} {k : ℕ} {Z : Finset (Fin n × Fin n)} (hZ : N.Between σ k Z) {u w : Fin n}
    (hu : k < σ.rk u) (hw : k < σ.rk w) : upair u w ∉ Z := fun h => by
  have := (hZ.1 _ h).2
  rw [σ.early_upair] at this
  omega

theorem owF_in_mem {σ : Order n} {k : ℕ} {Z : Finset (Fin n × Fin n)} (hZ : N.Between σ k Z) {g : Tri n}
    (hg : g ∈ N.faces) {u w : Fin n} (hu : u ∈ g.verts) (hw : w ∈ g.verts) (huw : u ≠ w) (hu' : σ.rk u ≤ k)
    (hw' : σ.rk w ≤ k) : upair u w ∈ Z :=
  hZ.2 _ (N.upair_mem_uedges_of_verts hg hu hw huw) (by rw [σ.late_upair]; omega)

/-- The face table: at ring position `i` of a state of chain `k`, the word moves exactly when the class of the bits
of the face `g_i` is nonzero, and it then runs along the edge of that class. -/
theorem owF_face_table {σ : Order n} {k : ℕ} (hX : N.Good (σ.X (k + 1))) {Z : Finset (Fin n × Fin n)}
    (hZ : N.Between σ k Z) {i : ℕ} (hi : i < (N.ring (σ.X (k + 1))).length) :
    (i ∈ moveCols (N.ringWord (σ.X (k + 1)) Z) ↔
        owF_cls (faceBits σ Z ((N.ringFaces (σ.X (k + 1))).getD i (N.v0, N.v0, N.v0))) ≠ 0) ∧
      (i ∈ moveCols (N.ringWord (σ.X (k + 1)) Z) →
        upair ((N.ringWord (σ.X (k + 1)) Z).getD i N.v0)
            ((N.ringWord (σ.X (k + 1)) Z).getD ((i + 1) % (N.ringWord (σ.X (k + 1)) Z).length) N.v0) =
          owF_pe σ ((N.ringFaces (σ.X (k + 1))).getD i (N.v0, N.v0, N.v0))
            (owF_cls (faceBits σ Z ((N.ringFaces (σ.X (k + 1))).getD i (N.v0, N.v0, N.v0))))) := by
  obtain ⟨x, y, z, hR, hx, hy, h1, h2, h3, hf, hR'⟩ := owF_ring_pos hX hi
  have hm := owF_ringWord_length (N := N) (σ.X (k + 1)) Z
  have hWi := owF_word_get (Z := Z) hR
  have hWi' : (N.ringWord (σ.X (k + 1)) Z)[(i + 1) % (N.ring (σ.X (k + 1))).length]? =
      some (if z ∈ σ.X (k + 1) then (if upair z y ∈ Z then y else z) else (if upair x z ∈ Z then z else x)) := by
    by_cases hz : z ∈ σ.X (k + 1)
    · rw [if_pos hz] at hR' ⊢
      exact owF_word_get hR'
    · rw [if_neg hz] at hR' ⊢
      exact owF_word_get hR'
  have hmv : i ∈ moveCols (N.ringWord (σ.X (k + 1)) Z) ↔ (if upair x y ∈ Z then y else x) ≠
      (if z ∈ σ.X (k + 1) then (if upair z y ∈ Z then y else z) else (if upair x z ∈ Z then z else x)) := by
    rw [owF_mem_moveCols, hm, hWi, hWi']
    simp [hi]
  rw [hmv, owF_faces_get hR, hm, List.getD_eq_getElem?_getD, hWi, Option.getD_some,
    List.getD_eq_getElem?_getD, hWi', Option.getD_some]
  have hd := N.distinct _ hf
  have hxy : x ≠ y := Tri.ne_of_mem_dirEdges hd h1
  have hyz : y ≠ z := Tri.ne_of_mem_dirEdges hd h2
  have hzx : z ≠ x := Tri.ne_of_mem_dirEdges hd h3
  have hxv := (Tri.mem_verts_of_mem_dirEdges h1).1
  have hyv := (Tri.mem_verts_of_mem_dirEdges h1).2
  have hzv := (Tri.mem_verts_of_mem_dirEdges h2).2
  rw [σ.mem_X] at hx hy
  obtain ⟨p, q, r, hrs, hpq, hqr, hverts⟩ := N.rankSort_spec σ hf
  have hbits : faceBits σ Z (N.faceOf x y) =
      (decide (upair p q ∈ Z), decide (upair p r ∈ Z), decide (upair q r ∈ Z)) := by
    unfold faceBits
    rw [hrs]
  have hpe : ∀ κ, owF_pe σ (N.faceOf x y) κ =
      if κ = 1 then upair p q else if κ = 2 then upair p r else upair q r := by
    intro κ
    unfold owF_pe
    rw [hrs]
  rw [hbits, hpe]
  have hxv' := hxv
  have hyv' := hyv
  have hzv' := hzv
  rw [hverts] at hxv' hyv' hzv'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxv' hyv' hzv'
  have hyx := hxy.symm
  have hzy := hyz.symm
  have hxz := hzx.symm
  by_cases hzX : z ∈ σ.X (k + 1)
  · have hzk : σ.rk z < k + 1 := σ.mem_X.mp hzX
    have hin : upair x z ∈ Z := owF_in_mem hZ hf hxv hzv hxz (by omega) (by omega)
    have hin' : upair z x ∈ Z := by rw [upair_comm]; exact hin
    rw [if_pos hzX]
    clear hR hR' hWi hWi' hmv hbits hpe hrs hverts h1 h2 h3 hd hf hxv hyv hzv hZ hX
    by_cases hA : upair x y ∈ Z <;> by_cases hB : upair z y ∈ Z
    all_goals
      rcases hxv' with rfl | rfl | rfl <;> rcases hyv' with rfl | rfl | rfl <;>
        rcases hzv' with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hxy
        | exact absurd rfl hyz
        | exact absurd rfl hzx
        | (exfalso; omega)
        | (simp [hA, hB, hin, hin', hxy, hyz, hxz, owF_cls] <;> exact upair_comm _ _)
  · have hzk : k < σ.rk z := by have := σ.mem_X.not.mp hzX; omega
    have hout : upair y z ∉ Z := owF_out_not_mem hZ (by omega) hzk
    have hout' : upair z y ∉ Z := by rw [upair_comm]; exact hout
    rw [if_neg hzX]
    clear hR hR' hWi hWi' hmv hbits hpe hrs hverts h1 h2 h3 hd hf hxv hyv hzv hZ hX
    by_cases hA : upair x y ∈ Z <;> by_cases hB : upair x z ∈ Z
    all_goals
      rcases hxv' with rfl | rfl | rfl <;> rcases hyv' with rfl | rfl | rfl <;>
        rcases hzv' with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hxy
        | exact absurd rfl hyz
        | exact absurd rfl hzx
        | (exfalso; omega)
        | (simp [hA, hB, hout, hout', hyx, hyz, hxz, owF_cls] <;> exact upair_comm _ _)

theorem owF_selOK_gen {L mv : List ℕ} {m : ℕ} (hL : L.Pairwise (· < ·)) (hℓ : 2 ≤ L.length)
    (hLm : ∀ q < L.length, L.getD q 0 < m) (hmv : ∀ i ∈ mv, i < m)
    (hone : ∀ q < L.length, ∀ i ∈ mv, ∀ i' ∈ mv, owF_inI L m L.length q i → owF_inI L m L.length q i' → i = i') :
    owF_SelOK L mv m L.length :=
  ⟨hLm, hone, fun i hi => owF_sorted_cover hL hℓ hLm (hmv i hi),
    fun i hi _ hq _ hq' h h' => owF_sorted_unique hL hℓ hLm (hmv i hi) hq hq' h h'⟩

theorem owF_tubeSel_eq (X : Finset (Fin n)) (G : List (Tri n)) (c : ℕ) :
    ∃ i₀ ≤ 1, tubeSel X G c = (List.range c).map fun k => (i₀ + 2 * k) % G.length := by
  cases G with
  | nil => exact ⟨0, by omega, rfl⟩
  | cons g G' =>
    exact ⟨if ([g.1, g.2.1, g.2.2].filter (· ∈ X)).length = 1 then 0 else 1, by split_ifs <;> omega, rfl⟩

theorem owF_sum_shift (f : ℕ → ℕ) (m : ℕ) (hm : 0 < m) :
    ∑ i ∈ Finset.range m, f ((i + 1) % m) = ∑ i ∈ Finset.range m, f i := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ, Nat.mod_self, Finset.sum_range_succ' f]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [Nat.mod_eq_of_lt (by simp at hi; omega)]

/-- `c` of `2c` cyclic places, no two adjacent, alternate. -/
theorem owF_alternate {M : List ℕ} {m c : ℕ} (hm : m = 2 * c) (hc : 0 < c)
    (hlen : M.length = ∑ i ∈ Finset.range m, if i ∈ M then 1 else 0) (hMc : M.length = c)
    (hnc : ∀ i < m, i ∈ M → (i + 1) % m ∉ M) : ∀ i < m, i ∈ M ∨ (i + 1) % m ∈ M := by
  intro i₁ hi₁
  by_contra hcon
  rw [not_or] at hcon
  have hsum : ∑ i ∈ Finset.range m, (if (i + 1) % m ∈ M then 1 else 0) =
      ∑ i ∈ Finset.range m, (if i ∈ M then 1 else 0) :=
    owF_sum_shift (fun i => if i ∈ M then 1 else 0) m (by omega)
  have hlt : ∑ i ∈ Finset.range m, ((if i ∈ M then 1 else 0) + (if (i + 1) % m ∈ M then 1 else 0)) <
      ∑ i ∈ Finset.range m, 1 := by
    apply Finset.sum_lt_sum
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      by_cases h1 : i ∈ M
      · rw [if_pos h1, if_neg (hnc i hi' h1)]
      · rw [if_neg h1]
        split_ifs <;> omega
    · exact ⟨i₁, Finset.mem_range.mpr hi₁, by rw [if_neg hcon.1, if_neg hcon.2]; omega⟩
  rw [Finset.sum_add_distrib, hsum, ← hlen] at hlt
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hlt
  omega

/-- The tube's columns suit a set of columns of which no two are cyclically adjacent. -/
theorem owF_tube_selOK {c i₀ : ℕ} (hc : 2 ≤ c) (hi₀ : i₀ ≤ 1) {mv : List ℕ} (hmv : ∀ i ∈ mv, i < 2 * c)
    (hnc : ∀ i ∈ mv, (i + 1) % (2 * c) ∉ mv) :
    owF_SelOK ((List.range c).map fun k => (i₀ + 2 * k) % (2 * c)) mv (2 * c) c := by
  set L := (List.range c).map fun k => (i₀ + 2 * k) % (2 * c) with hLdef
  have hlen : L.length = c := by simp [hLdef]
  have hget : ∀ q < c, L.getD q 0 = i₀ + 2 * q := by
    intro q hq
    rw [owF_getD_of_lt _ (by rw [hlen]; exact hq)]
    simp only [hLdef, List.getElem_map, List.getElem_range]
    exact Nat.mod_eq_of_lt (by omega)
  have hsort : L.Pairwise (· < ·) := by
    rw [hLdef, List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) List.pairwise_lt_range
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hLm : ∀ q < L.length, L.getD q 0 < 2 * c := fun q hq => by
    rw [hlen] at hq
    rw [hget q hq]
    omega
  have key := owF_selOK_gen hsort (by omega) hLm hmv (fun q hq i hi i' hi' h h' => by
    rw [owF_sorted_inI hsort (by omega) hLm hq (hmv i hi)] at h
    rw [owF_sorted_inI hsort (by omega) hLm hq (hmv i' hi')] at h'
    rw [hlen] at hq h h'
    have hb := hmv i hi
    have hb' := hmv i' hi'
    by_contra hne
    split_ifs at h h' with hq1
    · rw [hget q hq, hget (q + 1) hq1] at h h'
      rcases (show i' = i + 1 ∨ i = i' + 1 by omega) with e | e
      · exact hnc i hi (by rw [Nat.mod_eq_of_lt (by omega), ← e]; exact hi')
      · exact hnc i' hi' (by rw [Nat.mod_eq_of_lt (by omega), ← e]; exact hi)
    · rw [hget q hq, hget 0 (by omega)] at h h'
      rcases (show (i' = i + 1 ∧ i + 1 < 2 * c) ∨ (i = i' + 1 ∧ i' + 1 < 2 * c) ∨
          (i = 2 * c - 1 ∧ i' = 0) ∨ (i' = 2 * c - 1 ∧ i = 0) by omega) with e | e | e | e
      · exact hnc i hi (by rw [Nat.mod_eq_of_lt e.2, ← e.1]; exact hi')
      · exact hnc i' hi' (by rw [Nat.mod_eq_of_lt e.2, ← e.1]; exact hi)
      · exact hnc i hi (by rw [e.1, show 2 * c - 1 + 1 = 2 * c by omega, Nat.mod_self, ← e.2]; exact hi')
      · exact hnc i' hi' (by rw [e.1, show 2 * c - 1 + 1 = 2 * c by omega, Nat.mod_self, ← e.2]; exact hi))
  rwa [hlen] at key

theorem owF_between_insert {σ : Order n} {k : ℕ} (hX : N.Good (σ.X (k + 1))) {x : Finset (Fin n × Fin n)}
    (hx : N.Between σ k x) {j : ℕ} (hj : j < (N.ring (σ.X (k + 1))).length) :
    N.Between σ k (insert (N.ringU (σ.X (k + 1)) j) x) := by
  have hRj : (N.ring (σ.X (k + 1)))[j]? =
      some ((N.ring (σ.X (k + 1)))[j].1, (N.ring (σ.X (k + 1)))[j].2) := by
    rw [List.getElem?_eq_getElem hj]
  have hm := owF_ring_mem hX (List.getElem_mem hj)
  refine ⟨fun e he => ?_, fun e he hl => Finset.mem_insert_of_mem (hx.2 e he hl)⟩
  rcases Finset.mem_insert.mp he with rfl | he
  · rw [owF_ringU hRj]
    refine ⟨N.upair_mem_uedges (u := (N.ring (σ.X (k + 1)))[j].1) (w := (N.ring (σ.X (k + 1)))[j].2) hm.2.2, ?_⟩
    rw [σ.early_upair]
    have := σ.mem_X.mp hm.1
    omega
  · exact hx.1 e he

/-- The tube's columns suit both words of the tube. -/
theorem owF_tube_ok {σ : Order n} {k c : ℕ} (hX : N.Good (σ.X (k + 1))) {x : Finset (Fin n × Fin n)}
    (hx : N.Between σ k x) (hd : Disjoint x (N.ringSet (σ.X (k + 1)))) (hE : N.energy σ x = c)
    (hm : (N.ring (σ.X (k + 1))).length = 2 * c)
    (hbig : ∀ j < (N.ring (σ.X (k + 1))).length, c < N.energy σ (insert (N.ringU (σ.X (k + 1)) j) x)) :
    (tubeSel (σ.X (k + 1)) (N.ringFaces (σ.X (k + 1))) c).length = c ∧
      owF_SelOK (tubeSel (σ.X (k + 1)) (N.ringFaces (σ.X (k + 1))) c)
        (moveCols (N.ringWord (σ.X (k + 1)) x)) (2 * c) c ∧
      owF_SelOK (tubeSel (σ.X (k + 1)) (N.ringFaces (σ.X (k + 1))) c)
        (moveCols (N.ringWord (σ.X (k + 1)) (x ∪ N.ringSet (σ.X (k + 1))))) (2 * c) c := by
  have h3 := (N.ring_cycle hX).2.1
  have hc2 : 2 ≤ c := by omega
  have hm0 := owF_ringWord_length (N := N) (σ.X (k + 1)) x
  have hm1 := owF_ringWord_length (N := N) (σ.X (k + 1)) (x ∪ N.ringSet (σ.X (k + 1)))
  have hcomp : ∀ i < 2 * c, (i ∈ moveCols (N.ringWord (σ.X (k + 1)) (x ∪ N.ringSet (σ.X (k + 1)))) ↔
      i ∉ moveCols (N.ringWord (σ.X (k + 1)) x)) := by
    intro i hi
    obtain ⟨a, b, z, hR, ha, hb, h1, h2, h3', hf, hR'⟩ :=
      owF_ring_pos hX (show i < (N.ring (σ.X (k + 1))).length by omega)
    have hd' := N.distinct _ hf
    have hbz : b ≠ z := Tri.ne_of_mem_dirEdges hd' h2
    have hza : z ≠ a := Tri.ne_of_mem_dirEdges hd' h3'
    have hi' : i < (N.ring (σ.X (k + 1))).length := by omega
    rw [owF_mem_moveCols, owF_mem_moveCols, hm0, hm1, owF_tube_word0 hd hR, owF_tube_word1 hR]
    by_cases hz : z ∈ σ.X (k + 1)
    · rw [if_pos hz] at hR'
      rw [owF_tube_word0 hd hR', owF_tube_word1 hR']
      simp [hza.symm, hi']
    · rw [if_neg hz] at hR'
      rw [owF_tube_word0 hd hR', owF_tube_word1 hR']
      simp [hbz, hi']
  have hlen0 : (moveCols (N.ringWord (σ.X (k + 1)) x)).length = c := by
    rw [N.moves_eq_energy hX hx, hE]
  have hcnt0 := owF_length_moveCols_mem (W := N.ringWord (σ.X (k + 1)) x) (m := 2 * c) (by rw [hm0, hm])
  have hnc : ∀ i < 2 * c, i ∈ moveCols (N.ringWord (σ.X (k + 1)) x) →
      (i + 1) % (2 * c) ∉ moveCols (N.ringWord (σ.X (k + 1)) x) := by
    intro i hi h0 h1
    have hj : (i + 1) % (2 * c) < (N.ring (σ.X (k + 1))).length := by rw [hm]; exact Nat.mod_lt _ (by omega)
    have hRj : (N.ring (σ.X (k + 1)))[(i + 1) % (2 * c)]? = some ((N.ring (σ.X (k + 1)))[(i + 1) % (2 * c)].1,
        (N.ring (σ.X (k + 1)))[(i + 1) % (2 * c)].2) := by
      rw [List.getElem?_eq_getElem hj]
    have hn : N.ringU (σ.X (k + 1)) ((i + 1) % (2 * c)) ∉ x := by
      rw [owF_ringU hRj]
      exact fun h => Finset.disjoint_left.mp hd h (owF_mem_ringSet hRj)
    obtain ⟨hdiff, -⟩ := owF_flip_words hX hj hn
    have hm' := owF_ringWord_length (N := N) (σ.X (k + 1)) (insert (N.ringU (σ.X (k + 1)) ((i + 1) % (2 * c))) x)
    have hij : i ≠ (i + 1) % (2 * c) := fun h => owF_mod_ne_self hi le_rfl (by omega) h.symm
    have hagree : ∀ l < 2 * c, l ≠ i → l ≠ (i + 1) % (2 * c) →
        (l ∈ moveCols (N.ringWord (σ.X (k + 1)) x) ↔
          l ∈ moveCols (N.ringWord (σ.X (k + 1)) (insert (N.ringU (σ.X (k + 1)) ((i + 1) % (2 * c))) x))) := by
      intro l hl e1 e2
      rw [owF_mem_moveCols, owF_mem_moveCols, hm0, hm', hm, hdiff l e2,
        hdiff _ (fun h => e1 (owF_mod_add_cancel hl hi h))]
    have hcnt := owF_sum_two (m := 2 * c) (f := fun l => if l ∈ moveCols (N.ringWord (σ.X (k + 1)) x) then 1 else 0)
      (g := fun l => if l ∈ moveCols (N.ringWord (σ.X (k + 1))
        (insert (N.ringU (σ.X (k + 1)) ((i + 1) % (2 * c))) x)) then 1 else 0)
      hi (Nat.mod_lt _ (by omega)) hij (fun l hl e1 e2 => by simp only [hagree l hl e1 e2])
    have hcnt' := owF_length_moveCols_mem
      (W := N.ringWord (σ.X (k + 1)) (insert (N.ringU (σ.X (k + 1)) ((i + 1) % (2 * c))) x)) (m := 2 * c)
      (by rw [hm', hm])
    rw [← hcnt0, ← hcnt'] at hcnt
    dsimp only at hcnt
    rw [if_pos h0, if_pos h1, N.moves_eq_energy hX (owF_between_insert hX hx hj)] at hcnt
    have := hbig _ hj
    split_ifs at hcnt <;> omega
  have halt := owF_alternate (M := moveCols (N.ringWord (σ.X (k + 1)) x)) (m := 2 * c) rfl (by omega) hcnt0 hlen0
    hnc
  have hb0 : ∀ i ∈ moveCols (N.ringWord (σ.X (k + 1)) x), i < 2 * c := fun i hi => by
    have := (owF_mem_moveCols.mp hi).1
    rw [hm0, hm] at this
    exact this
  have hb1 : ∀ i ∈ moveCols (N.ringWord (σ.X (k + 1)) (x ∪ N.ringSet (σ.X (k + 1)))), i < 2 * c := fun i hi => by
    have := (owF_mem_moveCols.mp hi).1
    rw [hm1, hm] at this
    exact this
  have hnc1 : ∀ i ∈ moveCols (N.ringWord (σ.X (k + 1)) (x ∪ N.ringSet (σ.X (k + 1)))),
      (i + 1) % (2 * c) ∉ moveCols (N.ringWord (σ.X (k + 1)) (x ∪ N.ringSet (σ.X (k + 1)))) := by
    intro i hi1 hi1'
    have hi := hb1 i hi1
    have hi' : (i + 1) % (2 * c) < 2 * c := Nat.mod_lt _ (by omega)
    rcases halt i hi with h | h
    · exact ((hcomp i hi).mp hi1) h
    · exact ((hcomp _ hi').mp hi1') h
  obtain ⟨i₀, hi₀, hts⟩ := owF_tubeSel_eq (σ.X (k + 1)) (N.ringFaces (σ.X (k + 1))) c
  rw [owF_ringFaces_length, hm] at hts
  rw [hts]
  exact ⟨by simp, owF_tube_selOK hc2 hi₀ hb0 (fun i hi => hnc i (hb0 i hi) hi),
    owF_tube_selOK hc2 hi₀ hb1 hnc1⟩

theorem owF_dropLast_mem {α : Type*} {l : List α} {x : α} (h : x ∈ l.dropLast) :
    ∃ i, ∃ hi : i + 1 < l.length, l[i] = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  rw [List.length_dropLast] at hi
  exact ⟨i, by omega, by rw [List.getElem_dropLast]⟩

theorem owF_list_mono {α : Type*} {xs : List (Finset α)}
    (hstep : ∀ i (hi : i + 1 < xs.length), xs[i] ⊆ xs[i + 1]) :
    ∀ i j (hi : i < xs.length) (hj : j < xs.length), i ≤ j → xs[i] ⊆ xs[j] := by
  intro i j hi hj hij
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact Finset.Subset.refl _
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · exact (ih (by omega) (by omega)).trans (hstep j hj)
    · obtain rfl : i = j + 1 := by omega
      exact Finset.Subset.refl _

theorem owF_chainStep_flip {σ : Order n} {X : Finset (Fin n)} {c : ℕ} {x z : Finset (Fin n × Fin n)} {j : ℕ}
    (hst : N.chainStep σ X c x z = .flip j) : j < (N.ring X).length := by
  unfold chainStep at hst
  split at hst
  · rename_i i hi
    injection hst with hij
    subst hij
    exact List.mem_range.mp (List.mem_of_find?_eq_some hi)
  · cases hst

theorem owF_chainStep_tube {σ : Order n} {X : Finset (Fin n)} {c : ℕ} {x z : Finset (Fin n × Fin n)}
    (hst : N.chainStep σ X c x z = .tube) : ∀ j < (N.ring X).length,
      ¬(N.ringU X j ∈ z ∧ N.ringU X j ∉ x ∧ N.energy σ (insert (N.ringU X j) x) ≤ c) := by
  unfold chainStep at hst
  split at hst
  · cases hst
  · rename_i hn
    intro j hj hP
    exact List.find?_eq_none.mp hn j (List.mem_range.mpr hj) (decide_eq_true hP)

theorem owF_applyStep_sup (X : Finset (Fin n)) (x : Finset (Fin n × Fin n)) (st : ChainStep) :
    x ⊆ N.applyStep X x st := by
  cases st with
  | flip i => exact Finset.subset_insert _ _
  | tube => exact Finset.subset_union_left

/-- Along chain `k`, each state steps to the next by the chain's own step, and every state lies between the boxes of
the chain. -/
theorem owF_chain_facts {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {k : ℕ} (hk : k + 2 ≤ n)
    {xs : List (Finset (Fin n × Fin n))}
    (hxs : xs = N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k)
      (N.boxMin σ (k + 1))) :
    (∀ i (hi : i + 1 < xs.length), xs[i + 1] =
        N.applyStep (σ.X (k + 1)) xs[i] (N.chainStep σ (σ.X (k + 1)) c xs[i] (N.boxMin σ (k + 1)))) ∧
      (∀ i (hi : i < xs.length), N.boxMin σ k ⊆ xs[i] ∧ xs[i] ⊆ N.boxMin σ (k + 1)) := by
  subst hxs
  obtain ⟨hhead, hlast, -, hstep⟩ := N.chain_spec h hk
  set xs := N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k)
    (N.boxMin σ (k + 1)) with hxs
  have happ : ∀ i (hi : i + 1 < xs.length), xs[i + 1] =
      N.applyStep (σ.X (k + 1)) xs[i] (N.chainStep σ (σ.X (k + 1)) c xs[i] (N.boxMin σ (k + 1))) := by
    intro i hi
    rcases hstep i hi with ⟨j, hst, -, he⟩ | ⟨hst, -, he, -, -⟩
    · rw [hst, he]
      rfl
    · rw [hst, he]
      rfl
  have hmono := owF_list_mono (xs := xs) (fun i hi => by rw [happ i hi]; exact owF_applyStep_sup _ _ _)
  have hlen : 0 < xs.length := by
    by_contra h0
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at hhead
    simp at hhead
  refine ⟨happ, fun i hi => ⟨?_, ?_⟩⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen] at hhead
    rw [← Option.some_inj.mp hhead]
    exact hmono 0 i hlen hi (Nat.zero_le _)
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
    rw [← Option.some_inj.mp hlast]
    exact hmono i _ hi (by omega) (by omega)

/-- The invariant of a frame `F`: for some `k` with `k + 2 ≤ n`, `F.X = σ.X (k + 1)`, `N.Between σ k F.Z`, and the row
`F.row` with tags `F.tag` represents, in `c` slots (`owF_RowRep`), the ring word `N.ringWord F.X F.Z` with the ring
faces `N.ringFaces F.X` as tags. Not asserted: that `F.X` is good, or a bound on the energy of `F.Z`. -/
def owF_FR (N : Net n) (σ : Order n) (c : ℕ) (F : Frame n) : Prop :=
  ∃ k, k + 2 ≤ n ∧ F.X = σ.X (k + 1) ∧ N.Between σ k F.Z ∧
    owF_RowRep (F.row, F.tag) (N.ringWord F.X F.Z) (N.ringFaces F.X) c

theorem owF_energy_empty (σ : Order n) : N.energy σ ∅ = 0 := by
  have hb : ∀ f, faceBits σ ∅ f = (false, false, false) := by
    intro f
    unfold faceBits
    split <;> simp
  simp [energy, hb, faceCost]

theorem owF_FR_first {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) : owF_FR N σ c (N.movieFrames σ c).1 := by
  have hn := N.four_le
  have hX : N.Good (σ.X 1) := h.1 1 le_rfl (by omega)
  have hZ : N.Between σ 0 ∅ := by
    have := (N.between_boxMin σ 0).1
    rwa [N.boxMin_zero] at this
  have hmv : moveCols (N.ringWord (σ.X 1) ∅) = [] := by
    have := N.moves_eq_energy (k := 0) hX hZ
    rw [owF_energy_empty] at this
    exact List.eq_nil_of_length_eq_zero this
  refine ⟨0, by omega, rfl, hZ, ?_⟩
  show owF_RowRep (N.nfRow (N.ringWord (σ.X 1) ∅) (N.ringFaces (σ.X 1)) c) (N.ringWord (σ.X 1) ∅)
    (N.ringFaces (σ.X 1)) c
  have hnf : N.nfRow (N.ringWord (σ.X 1) ∅) (N.ringFaces (σ.X 1)) c =
      (List.replicate c ((N.ringWord (σ.X 1) ∅).headD N.v0), List.replicate c none) := by
    unfold nfRow
    simp only [hmv, List.argmin_nil]
  rw [hnf]
  refine ⟨by simp, by simp, fun q hq => ?_, fun q hq g hg => ?_, fun i hi => ?_, fun q hq q' hq' g hg => ?_⟩
  · have hc : 0 < c := by omega
    simp [List.getD_eq_getElem?_getD, hq, Nat.mod_lt _ hc]
  · simp [List.getD_eq_getElem?_getD, hq] at hg
  · rw [hmv] at hi
    simp at hi
  · simp [List.getD_eq_getElem?_getD, hq] at hg

/-- A frame of the strip of one chain step is at the state before the step, with the strip's first row or a row
of its normalization, or at the state after, with the strip's second row or a row of its normalization. -/
theorem owF_stepFrames_mem {X : Finset (Fin n)} {c : ℕ} {x : Finset (Fin n × Fin n)} {st : ChainStep}
    {fd : Frame n × Bool} (hfd : fd ∈ N.stepFrames X c x st) :
    fd.1.X = X ∧
      ((fd.1.Z = x ∧ ((fd.1.row, fd.1.tag) = (N.stripRows X c x st).1 ∨
          (fd.1.row, fd.1.tag) ∈ (N.toNF (N.stripRows X c x st).1).1)) ∨
        (fd.1.Z = N.applyStep X x st ∧ ((fd.1.row, fd.1.tag) = (N.stripRows X c x st).2 ∨
          (fd.1.row, fd.1.tag) ∈ (N.toNF (N.stripRows X c x st).2).1))) := by
  simp only [stepFrames, List.mem_append, List.mem_map, List.mem_singleton] at hfd
  rcases hfd with (⟨r, hr, rfl⟩ | rfl) | ⟨rd, hrd, rfl⟩
  · refine ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩
    split at hr
    · simp at hr
    · simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact Or.inr (List.mem_of_mem_dropLast hr)
      · exact Or.inl rfl
  · exact ⟨rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩
  · exact ⟨rfl, Or.inr ⟨rfl, Or.inr (List.of_mem_zip hrd).1⟩⟩

theorem owF_FR_step {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {k : ℕ} (hk : k + 2 ≤ n)
    {x : Finset (Fin n × Fin n)}
    (hx : x ∈ (N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k)
      (N.boxMin σ (k + 1))).dropLast) :
    ∀ fd ∈ N.stepFrames (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1))),
      owF_FR N σ c fd.1 := by
  have hX : N.Good (σ.X (k + 1)) := h.1 (k + 1) (by omega) (by omega)
  obtain ⟨-, -, hall, hstep⟩ := N.chain_spec h hk
  obtain ⟨happ, hle⟩ := owF_chain_facts h hk rfl
  set xs := N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k)
    (N.boxMin σ (k + 1)) with hxs
  obtain ⟨i, hi, rfl⟩ := owF_dropLast_mem hx
  have hB0 := (hall _ (List.getElem_mem (by omega : i < xs.length))).1
  have hE0 := (hall _ (List.getElem_mem (by omega : i < xs.length))).2
  have hB1 := (hall _ (List.getElem_mem hi)).1
  have hE1 := (hall _ (List.getElem_mem hi)).2
  have hm3 := (N.ring_cycle hX).2.1
  have hGnd := owF_ringFaces_nodup hX
  have hGl := owF_ringFaces_length (N := N) (σ.X (k + 1))
  have hW0 := owF_ringWord_length (N := N) (σ.X (k + 1)) xs[i]
  have hrr : owF_RowRep (N.stripRows (σ.X (k + 1)) c xs[i]
        (N.chainStep σ (σ.X (k + 1)) c xs[i] (N.boxMin σ (k + 1)))).1
        (N.ringWord (σ.X (k + 1)) xs[i]) (N.ringFaces (σ.X (k + 1))) c ∧
      owF_RowRep (N.stripRows (σ.X (k + 1)) c xs[i]
        (N.chainStep σ (σ.X (k + 1)) c xs[i] (N.boxMin σ (k + 1)))).2
        (N.ringWord (σ.X (k + 1)) xs[i + 1]) (N.ringFaces (σ.X (k + 1))) c := by
    rcases hstep i hi with ⟨j, hst, hn, he⟩ | ⟨hst, hd, he, hE, hm⟩
    · rw [hst, he]
      have hj := owF_chainStep_flip hst
      obtain ⟨hdiff, hne⟩ := owF_flip_words hX hj hn
      have hW1 := owF_ringWord_length (N := N) (σ.X (k + 1)) (insert (N.ringU (σ.X (k + 1)) j) xs[i])
      have hc0 : (moveCols (N.ringWord (σ.X (k + 1)) xs[i])).length ≤ c := by
        rw [N.moves_eq_energy hX hB0]
        exact hE0
      have hc1 : (moveCols (N.ringWord (σ.X (k + 1)) (insert (N.ringU (σ.X (k + 1)) j) xs[i]))).length ≤ c := by
        rw [← he, N.moves_eq_energy hX hB1]
        exact hE1
      obtain ⟨hl1, hl2, hs1, hs2⟩ := owF_flipSel_ok hW0 hW1 (by omega) hj hdiff hne hc0 hc1
      exact ⟨owF_selRow_rep hW0 hGl hGnd hl1 hs1, owF_selRow_rep hW1 hGl hGnd hl2 hs2⟩
    · rw [hst, he]
      have hbig : ∀ j < (N.ring (σ.X (k + 1))).length,
          c < N.energy σ (insert (N.ringU (σ.X (k + 1)) j) xs[i]) := by
        intro j hj
        have hno := owF_chainStep_tube hst j hj
        have hRj : (N.ring (σ.X (k + 1)))[j]? =
            some ((N.ring (σ.X (k + 1)))[j].1, (N.ring (σ.X (k + 1)))[j].2) := by
          rw [List.getElem?_eq_getElem hj]
        have hin : N.ringU (σ.X (k + 1)) j ∈ N.boxMin σ (k + 1) := by
          apply (hle (i + 1) hi).2
          rw [he, owF_ringU hRj]
          exact Finset.mem_union_right _ (owF_mem_ringSet hRj)
        have hout : N.ringU (σ.X (k + 1)) j ∉ xs[i] := by
          rw [owF_ringU hRj]
          exact fun hm' => Finset.disjoint_left.mp hd hm' (owF_mem_ringSet hRj)
        by_contra hle'
        exact hno ⟨hin, hout, not_lt.mp hle'⟩
      obtain ⟨hl, hs0, hs1⟩ := owF_tube_ok hX hB0 hd hE hm hbig
      have hW1 := owF_ringWord_length (N := N) (σ.X (k + 1)) (xs[i] ∪ N.ringSet (σ.X (k + 1)))
      exact ⟨owF_selRow_rep (hW0.trans hm) (hGl.trans hm) hGnd hl hs0,
        owF_selRow_rep (hW1.trans hm) (hGl.trans hm) hGnd hl hs1⟩
  have hx' := happ i hi
  intro fd hfd
  obtain ⟨hXf, hcase⟩ := owF_stepFrames_mem hfd
  rcases hcase with ⟨hZf, hrf⟩ | ⟨hZf, hrf⟩
  · refine ⟨k, hk, hXf, by rw [hZf]; exact hB0, ?_⟩
    rw [hXf, hZf]
    rcases hrf with hrf | hrf
    · rw [hrf]
      exact hrr.1
    · exact owF_toNF_rep hrr.1 _ hrf
  · rw [← hx'] at hZf
    refine ⟨k, hk, hXf, by rw [hZf]; exact hB1, ?_⟩
    rw [hXf, hZf]
    rcases hrf with hrf | hrf
    · rw [hrf]
      exact hrr.2
    · exact owF_toNF_rep hrr.2 _ hrf

theorem owF_FR_all {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) : ∀ F ∈ N.frameList σ c, owF_FR N σ c F := by
  intro F hF
  simp only [frameList, List.mem_cons, List.mem_map] at hF
  rcases hF with rfl | ⟨fd, hfd, rfl⟩
  · exact owF_FR_first h
  · simp only [movieFrames, List.mem_flatMap, List.mem_range] at hfd
    obtain ⟨k, hk, x, hx, hfd⟩ := hfd
    exact owF_FR_step h (by omega) hx fd hfd

theorem owF_stepFrames_Z {X : Finset (Fin n)} {c : ℕ} {x : Finset (Fin n × Fin n)} {st : ChainStep}
    {fd : Frame n × Bool} (hfd : fd ∈ N.stepFrames X c x st) : x ⊆ fd.1.Z ∧ fd.1.Z ⊆ N.applyStep X x st := by
  rcases (owF_stepFrames_mem hfd).2 with ⟨hZ, -⟩ | ⟨hZ, -⟩
  · rw [hZ]
    exact ⟨Finset.Subset.refl _, owF_applyStep_sup _ _ _⟩
  · rw [hZ]
    exact ⟨owF_applyStep_sup _ _ _, Finset.Subset.refl _⟩

theorem owF_stepFrames_pairwise (X : Finset (Fin n)) (c : ℕ) (x : Finset (Fin n × Fin n)) (st : ChainStep) :
    (N.stepFrames X c x st).Pairwise fun fd fd' => fd.1.Z ⊆ fd'.1.Z := by
  have hsub := owF_applyStep_sup (N := N) X x st
  simp only [stepFrames, List.pairwise_append, List.pairwise_map, List.pairwise_singleton, List.mem_append,
    List.mem_map, List.mem_singleton, true_and]
  refine ⟨⟨List.pairwise_of_forall fun _ _ => Finset.Subset.refl _, ?_⟩,
    List.pairwise_of_forall fun _ _ => Finset.Subset.refl _, ?_⟩
  · rintro a ⟨r, -, rfl⟩ b rfl
    exact hsub
  · rintro a (⟨r, -, rfl⟩ | rfl) b ⟨rd, -, rfl⟩
    · exact hsub
    · exact Finset.Subset.refl _

/-- The frames of chain `k` lie between the boxes `k` and `k + 1`. -/
theorem owF_block_Z {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {k : ℕ} (hk : k + 2 ≤ n) {fd : Frame n × Bool}
    (hfd : fd ∈ (N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k)
      (N.boxMin σ (k + 1))).dropLast.flatMap fun x =>
        N.stepFrames (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1)))) :
    N.boxMin σ k ⊆ fd.1.Z ∧ fd.1.Z ⊆ N.boxMin σ (k + 1) := by
  obtain ⟨happ, hle⟩ := owF_chain_facts h hk rfl
  set xs := N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k)
    (N.boxMin σ (k + 1)) with hxs
  rw [List.mem_flatMap] at hfd
  obtain ⟨x, hx, hfd⟩ := hfd
  obtain ⟨i, hi, rfl⟩ := owF_dropLast_mem hx
  obtain ⟨h1, h2⟩ := owF_stepFrames_Z hfd
  rw [← happ i hi] at h2
  exact ⟨(hle i (by omega)).1.trans h1, h2.trans (hle (i + 1) hi).2⟩

theorem owF_chain_pairwise {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {k : ℕ} (hk : k + 2 ≤ n) :
    ((N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k)
      (N.boxMin σ (k + 1))).dropLast.flatMap fun x =>
        N.stepFrames (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1)))).Pairwise
      fun fd fd' => fd.1.Z ⊆ fd'.1.Z := by
  obtain ⟨happ, -⟩ := owF_chain_facts h hk rfl
  set xs := N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k)
    (N.boxMin σ (k + 1)) with hxs
  have hmono := owF_list_mono (xs := xs) (fun i hi => by rw [happ i hi]; exact owF_applyStep_sup _ _ _)
  rw [List.pairwise_flatMap]
  refine ⟨fun x _ => owF_stepFrames_pairwise _ _ _ _, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij fd hfd fd' hfd'
  have hi' : i + 1 < xs.length := by
    have := hi
    rw [List.length_dropLast] at this
    omega
  have hj' : j + 1 < xs.length := by
    have := hj
    rw [List.length_dropLast] at this
    omega
  rw [List.getElem_dropLast] at hfd hfd'
  have h1 := (owF_stepFrames_Z hfd).2
  have h2 := (owF_stepFrames_Z hfd').1
  rw [← happ i hi'] at h1
  exact h1.trans ((hmono (i + 1) j hi' (by omega) (by omega)).trans h2)

theorem owF_boxMin_mono' (σ : Order n) {a b : ℕ} (hab : a ≤ b) : N.boxMin σ a ⊆ N.boxMin σ b := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact Finset.Subset.refl _
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h | h
    · exact (ih (by omega)).trans (N.boxMin_mono σ b)
    · obtain rfl : a = b + 1 := by omega
      exact Finset.Subset.refl _

/-- The states of the frames increase along the movie. -/
theorem owF_Z_mono {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) :
    (N.frameList σ c).Pairwise fun F F' => F.Z ⊆ F'.Z := by
  have hfirst : (N.movieFrames σ c).1.Z = ∅ := rfl
  simp only [frameList, List.pairwise_cons, List.pairwise_map]
  refine ⟨fun F _ => by rw [hfirst]; exact Finset.empty_subset _, ?_⟩
  simp only [movieFrames]
  rw [List.pairwise_flatMap]
  refine ⟨fun k hk => owF_chain_pairwise h (by rw [List.mem_range] at hk; omega), ?_⟩
  refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
  intro k₁ k₂ hk₁ hk₂ hlt fd hfd fd' hfd'
  rw [List.mem_range] at hk₁ hk₂
  exact (owF_block_Z h (by omega) hfd).2.trans
    ((owF_boxMin_mono' σ (by omega)).trans (owF_block_Z h (by omega) hfd').1)

theorem owF_frameList_length (σ : Order n) (c : ℕ) :
    (N.frameList σ c).length = (N.orderSweep σ c).T + 1 := by
  simp only [frameList, List.length_cons, List.length_map]
  rfl

theorem owF_frameAt_eq (σ : Order n) (c : ℕ) {t : ℕ} (ht : t < (N.frameList σ c).length) :
    N.frameAt σ c t = (N.frameList σ c)[t] :=
  owF_getD_of_lt _ ht

theorem owF_Z_le {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {t t' : ℕ} (htt : t ≤ t')
    (ht' : t' ≤ (N.orderSweep σ c).T) : (N.frameAt σ c t).Z ⊆ (N.frameAt σ c t').Z := by
  have hl := owF_frameList_length (N := N) σ c
  rw [owF_frameAt_eq σ c (by omega : t < (N.frameList σ c).length),
    owF_frameAt_eq σ c (by omega : t' < (N.frameList σ c).length)]
  rcases Nat.lt_or_ge t t' with hlt | hge
  · exact List.pairwise_iff_getElem.mp (owF_Z_mono h) t t' _ _ hlt
  · obtain rfl : t = t' := by omega
    exact Finset.Subset.refl _

/-- Before `τ_F f` the majority on `f` is `0`, from it on `1`. -/
theorem owF_tau_char {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) (f : Tri n) {t : ℕ}
    (ht : t ≤ (N.orderSweep σ c).T) :
    t < N.orderTauF σ c f ↔ majority (faceBits σ (N.frameAt σ c t).Z f) = false := by
  have hl := owF_frameList_length (N := N) σ c
  have htl : t < (N.frameList σ c).length := by omega
  rw [owF_frameAt_eq σ c htl]
  unfold orderTauF
  constructor
  · intro hlt
    exact List.not_of_lt_findIdx hlt
  · intro hm
    by_contra hge
    rw [not_lt] at hge
    have hlt : (N.frameList σ c).findIdx (fun F => majority (faceBits σ F.Z f)) < (N.frameList σ c).length := by
      omega
    have h1 := List.findIdx_getElem (w := hlt)
    have hsub : ((N.frameList σ c)[(N.frameList σ c).findIdx (fun F => majority (faceBits σ F.Z f))]).Z ⊆
        ((N.frameList σ c)[t]).Z := by
      rcases Nat.lt_or_ge ((N.frameList σ c).findIdx (fun F => majority (faceBits σ F.Z f))) t with hlt' | hge'
      · exact List.pairwise_iff_getElem.mp (owF_Z_mono h) _ t _ _ hlt'
      · have : (N.frameList σ c).findIdx (fun F => majority (faceBits σ F.Z f)) = t := by omega
        simp only [this]
        exact Finset.Subset.refl _
    have := owF_ble_maj (owF_faceBits_mono σ hsub f) h1
    rw [hm] at this
    exact Bool.false_ne_true this

theorem owF_frame_FR {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {t : ℕ} (ht : t ≤ (N.orderSweep σ c).T) :
    owF_FR N σ c (N.frameAt σ c t) := by
  have hl := owF_frameList_length (N := N) σ c
  rw [owF_frameAt_eq σ c (by omega : t < (N.frameList σ c).length)]
  exact owF_FR_all h _ (List.getElem_mem _)

/-- What a passage records: its tag `g` is a face whose bits at the passage's frame have nonzero class; the passage
runs along the edge of that class, along the winding of `g` exactly when the majority on `g` is `1`. -/
theorem owF_pass_info {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) (p : (N.orderSweep σ c).Pass) :
    ∃ g, N.orderTag σ c p.1.1 p.1.2 = some g ∧ g ∈ N.faces ∧
      owF_cls (faceBits σ (N.frameAt σ c p.1.1).Z g) ≠ 0 ∧
      p.edge = owF_pe σ g (owF_cls (faceBits σ (N.frameAt σ c p.1.1).Z g)) ∧
      ((p.src, p.dst) ∈ g.dirEdges ↔ majority (faceBits σ (N.frameAt σ c p.1.1).Z g) = true) ∧
      ((p.dst, p.src) ∈ g.dirEdges ↔ majority (faceBits σ (N.frameAt σ c p.1.1).Z g) = false) := by
  have ht : (p.1.1 : ℕ) ≤ (N.orderSweep σ c).T := Nat.lt_succ_iff.mp p.1.1.2
  obtain ⟨k, hk, hXF, hZ, hR⟩ := owF_frame_FR h ht
  have hX : N.Good (σ.X (k + 1)) := h.1 (k + 1) (by omega) (by omega)
  rw [hXF] at hR
  obtain ⟨-, -, hsome, hinfo, -, -⟩ := hR
  dsimp only at hsome hinfo
  have hmv : (N.frameAt σ c p.1.1).row[(p.1.2 : ℕ)]? ≠ (N.frameAt σ c p.1.1).row[((p.1.2 : ℕ) + 1) % c]? := by
    intro heq
    apply p.2
    show (N.frameAt σ c p.1.1).row.getD p.1.2 N.v0 = (N.frameAt σ c p.1.1).row.getD (((p.1.2 : ℕ) + 1) % c) N.v0
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, heq]
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp ((hsome p.1.2 p.1.2.2).mpr hmv)
  obtain ⟨i, hi, hGi, hsrc, hdst⟩ := hinfo p.1.2 p.1.2.2 g hg
  have hi' : i < (N.ring (σ.X (k + 1))).length := by
    have := (owF_mem_moveCols.mp hi).1
    rwa [owF_ringWord_length] at this
  obtain ⟨x, y, z, hRi, -, -, -, -, -, hf, -⟩ := owF_ring_pos hX hi'
  have hgxy : g = N.faceOf x y := by
    rw [owF_faces_get? hRi] at hGi
    exact (Option.some_inj.mp hGi).symm
  have hGd : (N.ringFaces (σ.X (k + 1))).getD i (N.v0, N.v0, N.v0) = g := by
    rw [owF_faces_get hRi, hgxy]
  have hft := owF_face_table hX hZ hi'
  have hor := N.ring_orient hX hZ hi
  dsimp only at hor
  rw [hGd] at hor hft
  have hsrc' : p.src = (N.ringWord (σ.X (k + 1)) (N.frameAt σ c p.1.1).Z).getD i N.v0 := by
    show (N.frameAt σ c p.1.1).row.getD p.1.2 N.v0 = _
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hsrc]
  have hdst' : p.dst = (N.ringWord (σ.X (k + 1)) (N.frameAt σ c p.1.1).Z).getD
      ((i + 1) % (N.ringWord (σ.X (k + 1)) (N.frameAt σ c p.1.1).Z).length) N.v0 := by
    show (N.frameAt σ c p.1.1).row.getD (((p.1.2 : ℕ) + 1) % c) N.v0 = _
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hdst]
  refine ⟨g, hg, hgxy ▸ hf, hft.1.mp hi, ?_, ?_, ?_⟩
  · show upair _ _ = _
    rw [hsrc', hdst']
    exact hft.2 hi
  · rw [hsrc', hdst']
    exact hor.1
  · rw [hsrc', hdst']
    exact hor.2

theorem owF_tag_spec {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) (p : (N.orderSweep σ c).Pass) :
    N.orderTag σ c p.1.1 p.1.2 = some (N.faceOf p.src p.dst) ∨
      N.orderTag σ c p.1.1 p.1.2 = some (N.faceOf p.dst p.src) := by
  obtain ⟨g, hg, hgf, -, -, h1, h2⟩ := owF_pass_info h p
  cases hm : majority (faceBits σ (N.frameAt σ c p.1.1).Z g) with
  | false => exact Or.inr (by rw [hg, N.faceOf_eq_of_mem hgf (h2.mpr hm)])
  | true => exact Or.inl (by rw [hg, N.faceOf_eq_of_mem hgf (h1.mpr hm)])

theorem owF_row_inj {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {p q : (N.orderSweep σ c).Pass}
    (ht : N.orderTag σ c p.1.1 p.1.2 = N.orderTag σ c q.1.1 q.1.2) (hr : p.1.1 = q.1.1) : p = q := by
  obtain ⟨g, hg, -⟩ := owF_pass_info h p
  have ht' : (p.1.1 : ℕ) ≤ (N.orderSweep σ c).T := Nat.lt_succ_iff.mp p.1.1.2
  obtain ⟨_, _, _, _, hR⟩ := owF_frame_FR h ht'
  obtain ⟨-, -, -, -, -, huniq⟩ := hR
  dsimp only at huniq
  have hq : N.orderTag σ c q.1.1 q.1.2 = some g := ht ▸ hg
  rw [← hr] at hq
  have := huniq p.1.2 p.1.2.2 q.1.2 q.1.2.2 g hg hq
  apply Subtype.ext
  exact Prod.ext hr (Fin.ext this)

theorem owF_cls_le (β : Bool × Bool × Bool) : owF_cls β ≤ 3 := by
  obtain ⟨a, b, d⟩ := β
  revert a b d
  decide

theorem owF_pe_inj {σ : Order n} {g : Tri n} (hg : g ∈ N.faces) {κ κ' : ℕ} (h1 : 1 ≤ κ) (h2 : κ ≤ 3)
    (h1' : 1 ≤ κ') (h2' : κ' ≤ 3) (h : owF_pe σ g κ = owF_pe σ g κ') : κ = κ' := by
  obtain ⟨p, q, r, hrs, hpq, hqr, -⟩ := N.rankSort_spec σ hg
  have hpe : ∀ κ, owF_pe σ g κ = if κ = 1 then upair p q else if κ = 2 then upair p r else upair q r := by
    intro κ
    unfold owF_pe
    rw [hrs]
  rw [hpe, hpe] at h
  have hpq' : p ≠ q := fun e => by rw [e] at hpq; exact lt_irrefl _ hpq
  have hqr' : q ≠ r := fun e => by rw [e] at hqr; exact lt_irrefl _ hqr
  have hpr' : p ≠ r := fun e => by rw [e] at hpq; exact lt_asymm hpq hqr
  have e12 : upair p q ≠ upair p r := fun e => by
    rcases owF_upair_eq e with ⟨-, e2⟩ | ⟨e1, -⟩
    · exact hqr' e2
    · exact hpr' e1
  have e13 : upair p q ≠ upair q r := fun e => by
    rcases owF_upair_eq e with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact hpq' e1
    · exact hpr' e1
  have e23 : upair p r ≠ upair q r := fun e => by
    rcases owF_upair_eq e with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact hpq' e1
    · exact hpr' (e1.trans rfl) |>.elim
  interval_cases κ <;> interval_cases κ' <;> simp only [] at h <;> norm_num at h <;>
    first
    | rfl
    | exact absurd h e12
    | exact absurd h.symm e12
    | exact absurd h e13
    | exact absurd h.symm e13
    | exact absurd h e23
    | exact absurd h.symm e23

theorem owF_block_aux {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {p q : (N.orderSweep σ c).Pass} {f : Tri n}
    (he : p.edge = q.edge) (hp : N.orderTag σ c p.1.1 p.1.2 = some f)
    (hq : N.orderTag σ c q.1.1 q.1.2 = some f) (hpq : (p.1.1 : ℕ) ≤ q.1.1) :
    faceBits σ (N.frameAt σ c p.1.1).Z f = faceBits σ (N.frameAt σ c q.1.1).Z f := by
  obtain ⟨g, hg, hgf, hc, hE, -⟩ := owF_pass_info h p
  obtain ⟨g', hg', -, hc', hE', -⟩ := owF_pass_info h q
  have e1 : g = f := Option.some_inj.mp (hg.symm.trans hp)
  have e2 : g' = f := Option.some_inj.mp (hg'.symm.trans hq)
  rw [e1] at hgf hc hE
  rw [e2] at hc' hE'
  have hcls : owF_cls (faceBits σ (N.frameAt σ c p.1.1).Z f) = owF_cls (faceBits σ (N.frameAt σ c q.1.1).Z f) :=
    owF_pe_inj hgf (Nat.one_le_iff_ne_zero.mpr hc) (owF_cls_le _) (Nat.one_le_iff_ne_zero.mpr hc')
      (owF_cls_le _) (hE.symm.trans (he.trans hE'))
  exact owF_ble_block (owF_faceBits_mono σ (owF_Z_le h hpq (Nat.lt_succ_iff.mp q.1.1.2)) f) hcls hc

theorem owF_block {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {p q : (N.orderSweep σ c).Pass} {f : Tri n}
    (he : p.edge = q.edge) (hp : N.orderTag σ c p.1.1 p.1.2 = some f)
    (hq : N.orderTag σ c q.1.1 q.1.2 = some f) :
    ((p.1.1 : ℕ) < N.orderTauF σ c f ↔ (q.1.1 : ℕ) < N.orderTauF σ c f) := by
  rw [owF_tau_char h f (Nat.lt_succ_iff.mp p.1.1.2), owF_tau_char h f (Nat.lt_succ_iff.mp q.1.1.2)]
  rcases le_total (p.1.1 : ℕ) q.1.1 with hpq | hpq
  · rw [owF_block_aux h he hp hq hpq]
  · rw [owF_block_aux h he.symm hq hp hpq]

/-- A face with a vertex in `X` and a vertex outside has a directed edge from `X` to its complement. -/
theorem owF_cut_edge (X : Finset (Fin n)) (f : Tri n) {u w : Fin n} (hu : u ∈ f.verts) (hw : w ∈ f.verts)
    (huX : u ∈ X) (hwX : w ∉ X) : ∃ x y, (x, y) ∈ f.dirEdges ∧ x ∈ X ∧ y ∉ X := by
  obtain ⟨a, b, d⟩ := f
  simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton] at hu hw
  by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> by_cases hd : d ∈ X
  · rcases hw with rfl | rfl | rfl <;> contradiction
  · exact ⟨b, d, by simp [Tri.dirEdges], hb, hd⟩
  · exact ⟨a, b, by simp [Tri.dirEdges], ha, hb⟩
  · exact ⟨a, b, by simp [Tri.dirEdges], ha, hb⟩
  · exact ⟨d, a, by simp [Tri.dirEdges], hd, ha⟩
  · exact ⟨b, d, by simp [Tri.dirEdges], hb, hd⟩
  · exact ⟨d, a, by simp [Tri.dirEdges], hd, ha⟩
  · rcases hu with rfl | rfl | rfl <;> contradiction

/-- A face whose bits at a state of chain `k` have nonzero class is a ring face of the prefix `X_{k+1}`. -/
theorem owF_cut_ring {σ : Order n} {k : ℕ} (hX : N.Good (σ.X (k + 1))) {Z : Finset (Fin n × Fin n)}
    (hZ : N.Between σ k Z) {g : Tri n} (hg : g ∈ N.faces) (hc : owF_cls (faceBits σ Z g) ≠ 0) :
    ∃ i < (N.ring (σ.X (k + 1))).length, (N.ringFaces (σ.X (k + 1)))[i]? = some g := by
  obtain ⟨p, q, r, hrs, hpq, hqr, hverts⟩ := N.rankSort_spec σ hg
  have hbits : faceBits σ Z g = (decide (upair p q ∈ Z), decide (upair p r ∈ Z), decide (upair q r ∈ Z)) := by
    unfold faceBits
    rw [hrs]
  have hpv : p ∈ g.verts := by rw [hverts]; simp
  have hqv : q ∈ g.verts := by rw [hverts]; simp
  have hrv : r ∈ g.verts := by rw [hverts]; simp
  have hpq' : p ≠ q := fun e => by rw [e] at hpq; exact lt_irrefl _ hpq
  have hqr' : q ≠ r := fun e => by rw [e] at hqr; exact lt_irrefl _ hqr
  have hpr' : p ≠ r := fun e => by rw [e] at hpq; exact lt_asymm hpq hqr
  have hpX : p ∈ σ.X (k + 1) := by
    rw [σ.mem_X]
    by_contra hp
    have h1 : upair p q ∉ Z := owF_out_not_mem hZ (by omega) (by omega)
    have h2 : upair p r ∉ Z := owF_out_not_mem hZ (by omega) (by omega)
    have h3 : upair q r ∉ Z := owF_out_not_mem hZ (by omega) (by omega)
    have h0 : faceBits σ Z g = (false, false, false) := by rw [hbits]; simp [h1, h2, h3]
    rw [h0] at hc
    exact hc rfl
  have hrX : r ∉ σ.X (k + 1) := by
    rw [σ.mem_X]
    intro hr
    have h1 : upair p q ∈ Z := owF_in_mem hZ hg hpv hqv hpq' (by omega) (by omega)
    have h2 : upair p r ∈ Z := owF_in_mem hZ hg hpv hrv hpr' (by omega) (by omega)
    have h3 : upair q r ∈ Z := owF_in_mem hZ hg hqv hrv hqr' (by omega) (by omega)
    have h0 : faceBits σ Z g = (true, true, true) := by rw [hbits]; simp [h1, h2, h3]
    rw [h0] at hc
    exact hc rfl
  obtain ⟨x, y, hxy, hx, hy⟩ := owF_cut_edge (σ.X (k + 1)) g hpv hrv hpX hrX
  have hmem : (x, y) ∈ N.ring (σ.X (k + 1)) :=
    (N.ring_cycle hX).1.mem_iff.mpr (N.mem_cutList.mpr ⟨hx, hy, N.mem_dirEdges_of_mem_face hg hxy⟩)
  obtain ⟨i, hi, hRi⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨i, hi, ?_⟩
  have hRi' : (N.ring (σ.X (k + 1)))[i]? = some (x, y) := by rw [List.getElem?_eq_getElem hi, hRi]
  rw [owF_faces_get? hRi', N.faceOf_eq_of_mem hg hxy]

/-- At frame `t`, a face whose bits have nonzero class tags a passage of row `t`. -/
theorem owF_produce {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {t : ℕ} (ht : t ≤ (N.orderSweep σ c).T)
    {g : Tri n} (hg : g ∈ N.faces) (hc : owF_cls (faceBits σ (N.frameAt σ c t).Z g) ≠ 0) :
    ∃ p : (N.orderSweep σ c).Pass, (p.1.1 : ℕ) = t ∧ N.orderTag σ c p.1.1 p.1.2 = some g := by
  obtain ⟨k, hk, hXF, hZ, hR⟩ := owF_frame_FR h ht
  have hX : N.Good (σ.X (k + 1)) := h.1 (k + 1) (by omega) (by omega)
  rw [hXF] at hR
  obtain ⟨hlen, -, hsome, -, hcover, -⟩ := hR
  dsimp only at hlen hsome hcover
  obtain ⟨i, hi, hGi⟩ := owF_cut_ring hX hZ hg hc
  have hgd : (N.ringFaces (σ.X (k + 1))).getD i (N.v0, N.v0, N.v0) = g := by
    rw [List.getD_eq_getElem?_getD, hGi, Option.getD_some]
  have hmv : i ∈ moveCols (N.ringWord (σ.X (k + 1)) (N.frameAt σ c t).Z) :=
    (owF_face_table hX hZ hi).1.mpr (by rw [hgd]; exact hc)
  obtain ⟨q, hq, hqt⟩ := hcover i hmv
  rw [hGi] at hqt
  have hT : t < (N.orderSweep σ c).T + 1 := Nat.lt_succ_of_le ht
  have hmove := (hsome q hq).mp (by rw [hqt]; rfl)
  refine ⟨⟨(⟨t, hT⟩, ⟨q, hq⟩), ?_⟩, rfl, hqt⟩
  intro heq
  apply hmove
  have hq' : q < (N.frameAt σ c t).row.length := by rw [hlen]; exact hq
  have hq1' : (q + 1) % c < (N.frameAt σ c t).row.length := by rw [hlen]; exact Nat.mod_lt _ (by omega)
  change (N.frameAt σ c t).row.getD q N.v0 = (N.frameAt σ c t).row.getD ((q + 1) % c) N.v0 at heq
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq',
    List.getElem?_eq_getElem hq1', Option.getD_some, Option.getD_some] at heq
  rw [List.getElem?_eq_getElem hq', List.getElem?_eq_getElem hq1', heq]

theorem owF_edge_cases {c : ℕ} {S : EdgeSweep N c} (p : S.Pass) :
    (p.src < p.dst ∧ p.edge = (p.src, p.dst)) ∨ (p.dst < p.src ∧ p.edge = (p.dst, p.src)) := by
  have hne : p.src ≠ p.dst := p.2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl ⟨hlt, by show (min p.src p.dst, max p.src p.dst) = _; rw [min_eq_left hlt.le, max_eq_right hlt.le]⟩
  · exact Or.inr ⟨hgt, by show (min p.src p.dst, max p.src p.dst) = _; rw [min_eq_right hgt.le, max_eq_left hgt.le]⟩

/-- The edge of a passage is an edge of the net, its ends in increasing order. -/
theorem owF_edge_mem {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) (p : (N.orderSweep σ c).Pass) :
    p.edge.1 < p.edge.2 ∧ (p.edge.1, p.edge.2) ∈ dirEdges N.faces := by
  obtain ⟨g, -, hgf, -, -, h1, h2⟩ := owF_pass_info h p
  have hsd : (p.src, p.dst) ∈ dirEdges N.faces := by
    cases hm : majority (faceBits σ (N.frameAt σ c p.1.1).Z g) with
    | true => exact N.mem_dirEdges_of_mem_face hgf (h1.mpr hm)
    | false => exact N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hgf (h2.mpr hm))
  rcases owF_edge_cases p with ⟨hlt, he⟩ | ⟨hlt, he⟩
  · rw [he]; exact ⟨hlt, hsd⟩
  · rw [he]; exact ⟨hlt, N.dirEdges_symm _ hsd⟩

/-- A passage is tagged with the face on the left or the face on the right of its edge `a < b`. -/
theorem owF_tag_LR {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) (p : (N.orderSweep σ c).Pass) :
    N.orderTag σ c p.1.1 p.1.2 = some (N.faceOf p.edge.1 p.edge.2) ∨
      N.orderTag σ c p.1.1 p.1.2 = some (N.faceOf p.edge.2 p.edge.1) := by
  rcases owF_edge_cases p with ⟨-, he⟩ | ⟨-, he⟩
  · rw [he]; exact owF_tag_spec h p
  · rw [he]; exact (owF_tag_spec h p).symm

/-- A passage tagged with the left face of its edge runs upward exactly from `τ_F` of that face on. -/
theorem owF_dir_L {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) (p : (N.orderSweep σ c).Pass)
    (ht : N.orderTag σ c p.1.1 p.1.2 = some (N.faceOf p.edge.1 p.edge.2)) :
    (p.src < p.dst ↔ N.orderTauF σ c (N.faceOf p.edge.1 p.edge.2) ≤ p.1.1) := by
  obtain ⟨g, hg, -, -, -, h1, h2⟩ := owF_pass_info h p
  have e1 : g = N.faceOf p.edge.1 p.edge.2 := Option.some_inj.mp (hg.symm.trans ht)
  obtain ⟨-, hL⟩ := N.faceOf_spec (owF_edge_mem h p).2
  rw [← e1] at hL ⊢
  have hT : (p.1.1 : ℕ) ≤ (N.orderSweep σ c).T := Nat.lt_succ_iff.mp p.1.1.2
  rw [← not_lt, owF_tau_char h g hT]
  rcases owF_edge_cases p with ⟨hlt, he⟩ | ⟨hlt, he⟩
  · have hL' : (p.src, p.dst) ∈ g.dirEdges := by rw [he] at hL; exact hL
    have hm := h1.mp hL'
    constructor
    · intro _
      rw [hm]
      decide
    · intro _
      exact hlt
  · have hL' : (p.dst, p.src) ∈ g.dirEdges := by rw [he] at hL; exact hL
    have hm := h2.mp hL'
    constructor
    · intro h'
      exact absurd h' (not_lt.mpr hlt.le)
    · intro h'
      exact absurd hm h'

/-- A passage tagged with the right face of its edge runs upward exactly before `τ_F` of that face. -/
theorem owF_dir_R {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) (p : (N.orderSweep σ c).Pass)
    (ht : N.orderTag σ c p.1.1 p.1.2 = some (N.faceOf p.edge.2 p.edge.1)) :
    (p.src < p.dst ↔ (p.1.1 : ℕ) < N.orderTauF σ c (N.faceOf p.edge.2 p.edge.1)) := by
  obtain ⟨g, hg, -, -, -, h1, h2⟩ := owF_pass_info h p
  have e1 : g = N.faceOf p.edge.2 p.edge.1 := Option.some_inj.mp (hg.symm.trans ht)
  have hE' : (p.edge.2, p.edge.1) ∈ dirEdges N.faces := N.dirEdges_symm _ (owF_edge_mem h p).2
  obtain ⟨-, hR⟩ := N.faceOf_spec hE'
  rw [← e1] at hR ⊢
  have hT : (p.1.1 : ℕ) ≤ (N.orderSweep σ c).T := Nat.lt_succ_iff.mp p.1.1.2
  rw [owF_tau_char h g hT]
  rcases owF_edge_cases p with ⟨hlt, he⟩ | ⟨hlt, he⟩
  · have hR' : (p.dst, p.src) ∈ g.dirEdges := by rw [he] at hR; exact hR
    have hm := h2.mp hR'
    exact ⟨fun _ => hm, fun _ => hlt⟩
  · have hR' : (p.src, p.dst) ∈ g.dirEdges := by rw [he] at hR; exact hR
    have hm := h1.mp hR'
    constructor
    · intro h'
      exact absurd h' (not_lt.mpr hlt.le)
    · intro h'
      exact absurd (hm.symm.trans h') (by decide)

theorem owF_edgeVec_pass {c : ℕ} {S : EdgeSweep N c} (p : S.Pass) :
    edgeVec p.src p.dst (p.edge.1, p.edge.2) = if p.src < p.dst then 1 else -1 := by
  have hne : p.src ≠ p.dst := p.2
  rcases owF_edge_cases p with ⟨hlt, he⟩ | ⟨hlt, he⟩
  · rw [he, if_pos hlt]
    have h2 : (p.src, p.dst) ≠ (p.dst, p.src) := fun e => hne (Prod.mk.inj e).1
    show edgeVec p.src p.dst (p.src, p.dst) = 1
    unfold edgeVec
    rw [if_pos rfl, if_neg h2, sub_zero]
  · rw [he, if_neg (not_lt.mpr hlt.le)]
    have h1 : (p.dst, p.src) ≠ (p.src, p.dst) := fun e => hne (Prod.mk.inj e).2
    show edgeVec p.src p.dst (p.dst, p.src) = -1
    unfold edgeVec
    rw [if_neg h1, if_pos rfl, zero_sub]

theorem owF_edgeVec_off {a b u v : Fin n} (hab : a < b) (h : upair u v ≠ (a, b)) : edgeVec u v (a, b) = 0 := by
  have h1 : (a, b) ≠ (u, v) := by
    intro e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact h (by unfold upair; rw [min_eq_left hab.le, max_eq_right hab.le])
  have h2 : (a, b) ≠ (v, u) := by
    intro e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact h (by unfold upair; rw [min_eq_right hab.le, max_eq_left hab.le])
  unfold edgeVec
  rw [if_neg h1, if_neg h2, sub_self]

/-- The rows `t`, as natural numbers, of the passages `q` of `N.orderSweep σ c` with `q.edge = E` and
`N.orderTag σ c q.1.1 q.1.2 = some f` (`orderTag` reads `none` past the end of a frame's tags); `∅` when there is
none. When `E` is the edge of a passage `p`, this is the set `rows f` in `orderLane` of `p`. Not asserted: that
exactly one matching passage lies on each such row. -/
def owF_rows (N : Net n) (σ : Order n) (c : ℕ) (E : Fin n × Fin n) (f : Tri n) : Finset ℕ :=
  (Finset.univ.filter fun q : (N.orderSweep σ c).Pass => q.edge = E ∧ N.orderTag σ c q.1.1 q.1.2 = some f).image
    fun q => (q.1.1 : ℕ)

theorem owF_lane_eq {σ : Order n} {c : ℕ} (p : (N.orderSweep σ c).Pass) :
    N.orderLane σ c p =
      if N.orderTag σ c p.1.1 p.1.2 = some (N.faceOf p.edge.1 p.edge.2) then
        (if (p.1.1 : ℕ) < N.orderTauF σ c (N.faceOf p.edge.1 p.edge.2) then
          ((owF_rows N σ c p.edge (N.faceOf p.edge.1 p.edge.2)).filter ((p.1.1 : ℕ) < ·)).card
        else ((owF_rows N σ c p.edge (N.faceOf p.edge.1 p.edge.2)).filter (· < (p.1.1 : ℕ))).card)
      else
        (owF_rows N σ c p.edge (N.faceOf p.edge.1 p.edge.2)).card +
          (if (p.1.1 : ℕ) < N.orderTauF σ c (N.faceOf p.edge.2 p.edge.1) then
            ((owF_rows N σ c p.edge (N.faceOf p.edge.2 p.edge.1)).filter (· < (p.1.1 : ℕ))).card
          else ((owF_rows N σ c p.edge (N.faceOf p.edge.2 p.edge.1)).filter ((p.1.1 : ℕ) < ·)).card) := rfl

theorem owF_mem_rows {σ : Order n} {c : ℕ} {E : Fin n × Fin n} {f : Tri n} {t : ℕ} :
    t ∈ owF_rows N σ c E f ↔ ∃ q : (N.orderSweep σ c).Pass, q.edge = E ∧ N.orderTag σ c q.1.1 q.1.2 = some f ∧
      (q.1.1 : ℕ) = t := by
  unfold owF_rows
  rw [Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [Finset.mem_filter] at hq
    exact ⟨q, hq.2.1, hq.2.2, rfl⟩
  · rintro ⟨q, h1, h2, rfl⟩
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩

theorem owF_self_mem {σ : Order n} {c : ℕ} {p : (N.orderSweep σ c).Pass} {E : Fin n × Fin n} {f : Tri n}
    (hE : p.edge = E) (hp : N.orderTag σ c p.1.1 p.1.2 = some f) : (p.1.1 : ℕ) ∈ owF_rows N σ c E f :=
  owF_mem_rows.mpr ⟨p, hE, hp, rfl⟩

/-- One passage per row of an edge and tag. -/
theorem owF_rows_card {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) (E : Fin n × Fin n) (f : Tri n) :
    (owF_rows N σ c E f).card = (Finset.univ.filter fun q : (N.orderSweep σ c).Pass =>
      q.edge = E ∧ N.orderTag σ c q.1.1 q.1.2 = some f).card := by
  unfold owF_rows
  refine Finset.card_image_of_injOn fun q hq q' hq' heq => ?_
  have hq1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
  have hq2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq')).2
  exact owF_row_inj h (hq1.2.trans hq2.2.symm) (Fin.ext heq)

/-- The passages along an edge are its passages tagged with its left face and those tagged with its right face. -/
theorem owF_passCount {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {E : Fin n × Fin n} (hE : E ∈ dirEdges N.faces) :
    (N.orderSweep σ c).passCount E.1 E.2 =
      (owF_rows N σ c E (N.faceOf E.1 E.2)).card + (owF_rows N σ c E (N.faceOf E.2 E.1)).card := by
  rw [owF_rows_card h, owF_rows_card h, ← Finset.card_union_of_disjoint]
  · unfold EdgeSweep.passCount
    congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Prod.mk.eta]
    constructor
    · intro hq
      rcases owF_tag_LR h q with ht | ht
      · left
        rw [hq] at ht
        exact ⟨hq, ht⟩
      · right
        rw [hq] at ht
        exact ⟨hq, ht⟩
    · rintro (⟨hq, -⟩ | ⟨hq, -⟩) <;> exact hq
  · rw [Finset.disjoint_filter]
    intro q _ h1 h2
    exact N.faceOf_ne_swap (u := E.1) (w := E.2) hE (Option.some_inj.mp (h1.2.symm.trans h2.2))

theorem owF_card_filter_lt {L : Finset ℕ} {t : ℕ} (ht : t ∈ L) : (L.filter (t < ·)).card < L.card :=
  Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨t, ht, lt_irrefl t⟩)

theorem owF_card_filter_gt {L : Finset ℕ} {t : ℕ} (ht : t ∈ L) : (L.filter (· < t)).card < L.card :=
  Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨t, ht, lt_irrefl t⟩)

theorem owF_card_gt_mono {L : Finset ℕ} {t t' : ℕ} (ht' : t' ∈ L) (htt : t < t') :
    (L.filter (t' < ·)).card < (L.filter (t < ·)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨t', Finset.mem_filter.mpr ⟨ht', htt⟩, fun hm => lt_irrefl t' (Finset.mem_filter.mp hm).2⟩
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, htt.trans hx.2⟩

theorem owF_card_lt_mono {L : Finset ℕ} {t t' : ℕ} (ht : t ∈ L) (htt : t < t') :
    (L.filter (· < t)).card < (L.filter (· < t')).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨t, Finset.mem_filter.mpr ⟨ht, htt⟩, fun hm => lt_irrefl t (Finset.mem_filter.mp hm).2⟩
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans htt⟩

theorem owF_lane_lt {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) (p : (N.orderSweep σ c).Pass) :
    N.orderLane σ c p < (N.orderSweep σ c).passCount p.edge.1 p.edge.2 := by
  rw [owF_lane_eq, owF_passCount h (E := p.edge) (owF_edge_mem h p).2]
  split_ifs with h1
  · have := owF_card_filter_lt (owF_self_mem rfl h1)
    omega
  · have := owF_card_filter_gt (owF_self_mem rfl h1)
    omega
  · have h1' := (owF_tag_LR h p).resolve_left h1
    have := owF_card_filter_gt (owF_self_mem rfl h1')
    omega
  · have h1' := (owF_tag_LR h p).resolve_left h1
    have := owF_card_filter_lt (owF_self_mem rfl h1')
    omega

theorem owF_lane_inj {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) (p q : (N.orderSweep σ c).Pass)
    (he : p.edge = q.edge) (hl : N.orderLane σ c p = N.orderLane σ c q) : p = q := by
  rw [owF_lane_eq p, owF_lane_eq q, ← he] at hl
  have hq' : ∀ {f : Tri n}, N.orderTag σ c q.1.1 q.1.2 = some f → (q.1.1 : ℕ) ∈ owF_rows N σ c p.edge f :=
    fun hq => owF_self_mem he.symm hq
  have hp' : ∀ {f : Tri n}, N.orderTag σ c p.1.1 p.1.2 = some f → (p.1.1 : ℕ) ∈ owF_rows N σ c p.edge f :=
    fun hp => owF_self_mem rfl hp
  have key : ∀ {f : Tri n}, N.orderTag σ c p.1.1 p.1.2 = some f → N.orderTag σ c q.1.1 q.1.2 = some f →
      (p.1.1 : ℕ) = q.1.1 → p = q := fun hp hq e => owF_row_inj h (hp.trans hq.symm) (Fin.ext e)
  by_cases hpA : N.orderTag σ c p.1.1 p.1.2 = some (N.faceOf p.edge.1 p.edge.2) <;>
    by_cases hqA : N.orderTag σ c q.1.1 q.1.2 = some (N.faceOf p.edge.1 p.edge.2)
  · rw [if_pos hpA, if_pos hqA] at hl
    have hb := owF_block h he hpA hqA
    refine key hpA hqA ?_
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · by_cases hτ : (p.1.1 : ℕ) < N.orderTauF σ c (N.faceOf p.edge.1 p.edge.2)
      · rw [if_pos hτ, if_pos (hb.mp hτ)] at hl
        have := owF_card_gt_mono (hq' hqA) hlt
        omega
      · rw [if_neg hτ, if_neg (fun h' => hτ (hb.mpr h'))] at hl
        have := owF_card_lt_mono (hp' hpA) hlt
        omega
    · by_cases hτ : (p.1.1 : ℕ) < N.orderTauF σ c (N.faceOf p.edge.1 p.edge.2)
      · rw [if_pos hτ, if_pos (hb.mp hτ)] at hl
        have := owF_card_gt_mono (hp' hpA) hlt
        omega
      · rw [if_neg hτ, if_neg (fun h' => hτ (hb.mpr h'))] at hl
        have := owF_card_lt_mono (hq' hqA) hlt
        omega
  · rw [if_pos hpA, if_neg hqA] at hl
    have h1 := owF_card_filter_lt (hp' hpA)
    have h2 := owF_card_filter_gt (hp' hpA)
    split_ifs at hl <;> omega
  · rw [if_neg hpA, if_pos hqA] at hl
    have h1 := owF_card_filter_lt (hq' hqA)
    have h2 := owF_card_filter_gt (hq' hqA)
    split_ifs at hl <;> omega
  · rw [if_neg hpA, if_neg hqA] at hl
    have hpB : N.orderTag σ c p.1.1 p.1.2 = some (N.faceOf p.edge.2 p.edge.1) :=
      (owF_tag_LR h p).resolve_left hpA
    have hqB : N.orderTag σ c q.1.1 q.1.2 = some (N.faceOf p.edge.2 p.edge.1) := by
      have := (owF_tag_LR h q).resolve_left (by rw [← he]; exact hqA)
      rw [← he] at this
      exact this
    have hb := owF_block h he hpB hqB
    refine key hpB hqB ?_
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · by_cases hτ : (p.1.1 : ℕ) < N.orderTauF σ c (N.faceOf p.edge.2 p.edge.1)
      · rw [if_pos hτ, if_pos (hb.mp hτ)] at hl
        have := owF_card_lt_mono (hp' hpB) hlt
        omega
      · rw [if_neg hτ, if_neg (fun h' => hτ (hb.mpr h'))] at hl
        have := owF_card_gt_mono (hq' hqB) hlt
        omega
    · by_cases hτ : (p.1.1 : ℕ) < N.orderTauF σ c (N.faceOf p.edge.2 p.edge.1)
      · rw [if_pos hτ, if_pos (hb.mp hτ)] at hl
        have := owF_card_lt_mono (hq' hqB) hlt
        omega
      · rw [if_neg hτ, if_neg (fun h' => hτ (hb.mpr h'))] at hl
        have := owF_card_gt_mono (hp' hpB) hlt
        omega

/-- A row at which the bits of `f` are those at a passage tagged `f` is a row of that passage's edge and tag. -/
theorem owF_rows_closed {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {p : (N.orderSweep σ c).Pass} {f : Tri n}
    (hp : N.orderTag σ c p.1.1 p.1.2 = some f) {t' : ℕ} (ht' : t' ≤ (N.orderSweep σ c).T)
    (hβ : faceBits σ (N.frameAt σ c t').Z f = faceBits σ (N.frameAt σ c p.1.1).Z f) :
    t' ∈ owF_rows N σ c p.edge f := by
  obtain ⟨g, hg, hgf, hc, hE, -⟩ := owF_pass_info h p
  have e1 : g = f := Option.some_inj.mp (hg.symm.trans hp)
  rw [e1] at hgf hc hE
  rw [← hβ] at hc
  obtain ⟨p', hp't, hp'g⟩ := owF_produce h ht' hgf hc
  obtain ⟨g', hg', -, -, hE', -⟩ := owF_pass_info h p'
  have e2 : g' = f := Option.some_inj.mp (hg'.symm.trans hp'g)
  rw [e2] at hE'
  refine owF_mem_rows.mpr ⟨p', ?_, hp'g, hp't⟩
  rw [hE', hE, hp't, hβ]

theorem owF_rows_up {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {p : (N.orderSweep σ c).Pass} {f : Tri n}
    (hp : N.orderTag σ c p.1.1 p.1.2 = some f) {t' : ℕ} (h1 : (p.1.1 : ℕ) ≤ t') (h2 : t' < N.orderTauF σ c f)
    (hT : t' ≤ (N.orderSweep σ c).T) : t' ∈ owF_rows N σ c p.edge f := by
  obtain ⟨g, hg, -, hc, -⟩ := owF_pass_info h p
  have e1 : g = f := Option.some_inj.mp (hg.symm.trans hp)
  rw [e1] at hc
  exact owF_rows_closed h hp hT
    (owF_ble_pre (owF_faceBits_mono σ (owF_Z_le h h1 hT) f) hc ((owF_tau_char h f hT).mp h2))

theorem owF_rows_down {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {p : (N.orderSweep σ c).Pass} {f : Tri n}
    (hp : N.orderTag σ c p.1.1 p.1.2 = some f) {t' : ℕ} (h1 : N.orderTauF σ c f ≤ t') (h2 : t' ≤ p.1.1) :
    t' ∈ owF_rows N σ c p.edge f := by
  have hpT : (p.1.1 : ℕ) ≤ (N.orderSweep σ c).T := Nat.lt_succ_iff.mp p.1.1.2
  have hT : t' ≤ (N.orderSweep σ c).T := h2.trans hpT
  obtain ⟨g, hg, -, hc, -⟩ := owF_pass_info h p
  have e1 : g = f := Option.some_inj.mp (hg.symm.trans hp)
  rw [e1] at hc
  have hm : majority (faceBits σ (N.frameAt σ c t').Z f) = true := by
    have := (owF_tau_char h f hT).not.mp (not_lt.mpr h1)
    simpa using this
  exact owF_rows_closed h hp hT (owF_ble_post (owF_faceBits_mono σ (owF_Z_le h h2 hpT) f) hc hm)

theorem owF_tauF_le (σ : Order n) (c : ℕ) (f : Tri n) : N.orderTauF σ c f ≤ (N.orderSweep σ c).T + 1 := by
  unfold orderTauF
  rw [← owF_frameList_length σ c]
  exact List.findIdx_le_length

theorem owF_Ico_up {L : Finset ℕ} {τ : ℕ} (hlt : ∀ t ∈ L, t < τ)
    (hup : ∀ t ∈ L, ∀ t', t ≤ t' → t' < τ → t' ∈ L) : L = Finset.Ico (τ - L.card) τ := by
  rcases L.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hL : L = Finset.Ico (L.min' hne) τ := by
      ext t
      rw [Finset.mem_Ico]
      constructor
      · intro ht
        exact ⟨L.min'_le t ht, hlt t ht⟩
      · rintro ⟨h1, h2⟩
        exact hup _ (L.min'_mem hne) t h1 h2
    have hm : L.min' hne < τ := hlt _ (L.min'_mem hne)
    have hc : L.card = τ - L.min' hne := by
      have := congrArg Finset.card hL
      rw [Nat.card_Ico] at this
      exact this
    rw [hc, Nat.sub_sub_self hm.le]
    exact hL

theorem owF_Ico_down {L : Finset ℕ} {τ : ℕ} (hge : ∀ t ∈ L, τ ≤ t)
    (hdown : ∀ t ∈ L, ∀ t', τ ≤ t' → t' ≤ t → t' ∈ L) : L = Finset.Ico τ (τ + L.card) := by
  rcases L.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hL : L = Finset.Ico τ (L.max' hne + 1) := by
      ext t
      rw [Finset.mem_Ico]
      constructor
      · intro ht
        exact ⟨hge t ht, Nat.lt_succ_of_le (L.le_max' t ht)⟩
      · rintro ⟨h1, h2⟩
        exact hdown _ (L.max'_mem hne) t h1 (Nat.lt_succ_iff.mp h2)
    have hm : τ ≤ L.max' hne := hge _ (L.max'_mem hne)
    have hc : L.card = L.max' hne + 1 - τ := by
      have := congrArg Finset.card hL
      rw [Nat.card_Ico] at this
      exact this
    rw [hc, show τ + (L.max' hne + 1 - τ) = L.max' hne + 1 by omega]
    exact hL

theorem owF_mem_Ico_of_eq {L : Finset ℕ} {A B t : ℕ} (hL : L = Finset.Ico A B) (ht : t ∈ L) : A ≤ t ∧ t < B := by
  subst hL
  exact Finset.mem_Ico.mp ht

theorem owF_filter_gt_of_eq {L : Finset ℕ} {A B t : ℕ} (hL : L = Finset.Ico A B) (ht : A ≤ t) :
    (L.filter (t < ·)).card = B - (t + 1) := by
  subst hL
  have : (Finset.Ico A B).filter (t < ·) = Finset.Ico (t + 1) B := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [this, Nat.card_Ico]

theorem owF_filter_lt_of_eq {L : Finset ℕ} {A B t : ℕ} (hL : L = Finset.Ico A B) (ht : t ≤ B) :
    (L.filter (· < t)).card = t - A := by
  subst hL
  have : (Finset.Ico A B).filter (· < t) = Finset.Ico A t := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [this, Nat.card_Ico]

/-- Rows of an edge and tag all before `τ_F` of the tag: they are the interval of rows just before it. -/
theorem owF_rows_pre {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {E : Fin n × Fin n} {f : Tri n}
    (hpre : ∀ t ∈ owF_rows N σ c E f, t < N.orderTauF σ c f) :
    owF_rows N σ c E f = Finset.Ico (N.orderTauF σ c f - (owF_rows N σ c E f).card) (N.orderTauF σ c f) := by
  refine owF_Ico_up hpre fun t ht t' h1 h2 => ?_
  obtain ⟨q, hqE, hq, rfl⟩ := owF_mem_rows.mp ht
  have hT : t' ≤ (N.orderSweep σ c).T := by
    have := owF_tauF_le (N := N) σ c f
    omega
  rw [← hqE]
  exact owF_rows_up h hq h1 h2 hT

/-- Rows of an edge and tag all from `τ_F` of the tag on: they are the interval of rows starting at it. -/
theorem owF_rows_post {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {E : Fin n × Fin n} {f : Tri n}
    (hpost : ∀ t ∈ owF_rows N σ c E f, N.orderTauF σ c f ≤ t) :
    owF_rows N σ c E f = Finset.Ico (N.orderTauF σ c f) (N.orderTauF σ c f + (owF_rows N σ c E f).card) := by
  refine owF_Ico_down hpost fun t ht t' h1 h2 => ?_
  obtain ⟨q, hqE, hq, rfl⟩ := owF_mem_rows.mp ht
  rw [← hqE]
  exact owF_rows_down h hq h1 h2

theorem owF_rows_block {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {E : Fin n × Fin n} {f : Tri n} {t₀ t : ℕ}
    (ht₀ : t₀ ∈ owF_rows N σ c E f) (ht : t ∈ owF_rows N σ c E f) :
    (t₀ < N.orderTauF σ c f ↔ t < N.orderTauF σ c f) := by
  obtain ⟨q₀, hq₀E, hq₀, rfl⟩ := owF_mem_rows.mp ht₀
  obtain ⟨q, hqE, hq, rfl⟩ := owF_mem_rows.mp ht
  exact owF_block h (hq₀E.trans hqE.symm) hq₀ hq

/-- A passage tagged with the left face `f` of its edge: either the rows of the edge tagged `f` are all before
`τ_F f`, the passage runs downward and its lane is `τ_F f - (t + 1)`, or they are all from `τ_F f` on, the passage
runs upward and its lane is `t - τ_F f`; `t` is the row of the passage. -/
theorem owF_Lpass {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {E : Fin n × Fin n} {f : Tri n} {L : Finset ℕ}
    {τ : ℕ} (hf : f = N.faceOf E.1 E.2) (hL : L = owF_rows N σ c E f) (hτ : τ = N.orderTauF σ c f)
    (p : (N.orderSweep σ c).Pass) (hpE : p.edge = E) (hp : N.orderTag σ c p.1.1 p.1.2 = some f) :
    ((∀ s ∈ L, s < τ) ∧ ¬ p.src < p.dst ∧ τ - L.card ≤ (p.1.1 : ℕ) ∧ (p.1.1 : ℕ) < τ ∧
        N.orderLane σ c p = τ - ((p.1.1 : ℕ) + 1)) ∨
      (¬ (∀ s ∈ L, s < τ) ∧ p.src < p.dst ∧ τ ≤ (p.1.1 : ℕ) ∧ (p.1.1 : ℕ) < τ + L.card ∧
        N.orderLane σ c p = (p.1.1 : ℕ) - τ) := by
  subst hL hτ hf hpE
  have hpL := owF_self_mem rfl hp
  have hdir := owF_dir_L h p hp
  have hlane := owF_lane_eq p
  rw [if_pos hp] at hlane
  by_cases ht : (p.1.1 : ℕ) < N.orderTauF σ c (N.faceOf p.edge.1 p.edge.2)
  · rw [if_pos ht] at hlane
    have hpre : ∀ s ∈ owF_rows N σ c p.edge (N.faceOf p.edge.1 p.edge.2),
        s < N.orderTauF σ c (N.faceOf p.edge.1 p.edge.2) := fun s hs => (owF_rows_block h hpL hs).mp ht
    have hI := owF_rows_pre h hpre
    obtain ⟨hA, -⟩ := owF_mem_Ico_of_eq hI hpL
    refine Or.inl ⟨hpre, fun hsd => absurd (hdir.mp hsd) (not_le.mpr ht), hA, ht, ?_⟩
    rw [hlane]
    exact owF_filter_gt_of_eq hI hA
  · rw [if_neg ht] at hlane
    have hpost : ∀ s ∈ owF_rows N σ c p.edge (N.faceOf p.edge.1 p.edge.2),
        N.orderTauF σ c (N.faceOf p.edge.1 p.edge.2) ≤ s :=
      fun s hs => not_lt.mp fun hs' => ht ((owF_rows_block h hpL hs).mpr hs')
    have hI := owF_rows_post h hpost
    obtain ⟨hA, hB⟩ := owF_mem_Ico_of_eq hI hpL
    refine Or.inr ⟨fun hall => ht (hall _ hpL), hdir.mpr (not_lt.mp ht), hA, hB, ?_⟩
    rw [hlane]
    exact owF_filter_lt_of_eq hI hB.le

/-- A passage not tagged with the left face of its edge, so tagged with the right face `f`: either the rows of the
edge tagged `f` are all before `τ_F f`, the passage runs upward and its lane is `#L + (t - (τ_F f - #R))`, or they
are all from `τ_F f` on, the passage runs downward and its lane is `#L + (τ_F f + #R - (t + 1))`; `L` and `R` are
the rows of the edge tagged with its left and right faces, `t` the row of the passage. -/
theorem owF_Rpass {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {E : Fin n × Fin n} {fL fR : Tri n}
    {L R : Finset ℕ} {τ : ℕ} (hfL : fL = N.faceOf E.1 E.2) (hfR : fR = N.faceOf E.2 E.1)
    (hL : L = owF_rows N σ c E fL) (hR : R = owF_rows N σ c E fR) (hτ : τ = N.orderTauF σ c fR)
    (p : (N.orderSweep σ c).Pass) (hpE : p.edge = E) (hp : N.orderTag σ c p.1.1 p.1.2 ≠ some fL) :
    ((∀ s ∈ R, s < τ) ∧ p.src < p.dst ∧ τ - R.card ≤ (p.1.1 : ℕ) ∧ (p.1.1 : ℕ) < τ ∧
        N.orderLane σ c p = L.card + ((p.1.1 : ℕ) - (τ - R.card))) ∨
      (¬ (∀ s ∈ R, s < τ) ∧ ¬ p.src < p.dst ∧ τ ≤ (p.1.1 : ℕ) ∧ (p.1.1 : ℕ) < τ + R.card ∧
        N.orderLane σ c p = L.card + (τ + R.card - ((p.1.1 : ℕ) + 1))) := by
  subst hL hR hτ hfL hfR hpE
  have hp' := (owF_tag_LR h p).resolve_left hp
  have hpR := owF_self_mem rfl hp'
  have hdir := owF_dir_R h p hp'
  have hlane := owF_lane_eq p
  rw [if_neg hp] at hlane
  by_cases ht : (p.1.1 : ℕ) < N.orderTauF σ c (N.faceOf p.edge.2 p.edge.1)
  · rw [if_pos ht] at hlane
    have hpre : ∀ s ∈ owF_rows N σ c p.edge (N.faceOf p.edge.2 p.edge.1),
        s < N.orderTauF σ c (N.faceOf p.edge.2 p.edge.1) := fun s hs => (owF_rows_block h hpR hs).mp ht
    have hI := owF_rows_pre h hpre
    obtain ⟨hA, -⟩ := owF_mem_Ico_of_eq hI hpR
    refine Or.inl ⟨hpre, hdir.mpr ht, hA, ht, ?_⟩
    rw [hlane, owF_filter_lt_of_eq hI ht.le]
  · rw [if_neg ht] at hlane
    have hpost : ∀ s ∈ owF_rows N σ c p.edge (N.faceOf p.edge.2 p.edge.1),
        N.orderTauF σ c (N.faceOf p.edge.2 p.edge.1) ≤ s :=
      fun s hs => not_lt.mp fun hs' => ht ((owF_rows_block h hpR hs).mpr hs')
    have hI := owF_rows_post h hpost
    obtain ⟨hA, hB⟩ := owF_mem_Ico_of_eq hI hpR
    refine Or.inr ⟨fun hall => ht (hall _ hpR), fun hsd => ht (hdir.mp hsd), hA, hB, ?_⟩
    rw [hlane, owF_filter_gt_of_eq hI hA]

theorem owF_faces_nodup : N.faces.Nodup := by
  refine (List.nodup_flatMap.mp N.dirEdges_nodup).2.imp fun {f g} hfg heq => ?_
  subst heq
  obtain ⟨a, b, d⟩ := f
  exact hfg (show (a, b) ∈ Tri.dirEdges (a, b, d) by simp [Tri.dirEdges])
    (show (a, b) ∈ Tri.dirEdges (a, b, d) by simp [Tri.dirEdges])

theorem owF_bdry_pos {f : Tri n} (hd : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) {a b : Fin n}
    (h : (a, b) ∈ f.dirEdges) : f.bdry (a, b) = 1 := by
  obtain ⟨x, y, z⟩ := f
  obtain ⟨hxy, hyz, hzx⟩ : x ≠ y ∧ y ≠ z ∧ z ≠ x := hd
  simp only [Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [Tri.bdry, Tri.dirEdges, edgeVec, hxy, hyz, hzx, hxy.symm, hyz.symm, hzx.symm]

theorem owF_bdry_neg {f : Tri n} (hd : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) {a b : Fin n}
    (h : (b, a) ∈ f.dirEdges) : f.bdry (a, b) = -1 := by
  obtain ⟨x, y, z⟩ := f
  obtain ⟨hxy, hyz, hzx⟩ : x ≠ y ∧ y ≠ z ∧ z ≠ x := hd
  simp only [Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [Tri.bdry, Tri.dirEdges, edgeVec, hxy, hyz, hzx, hxy.symm, hyz.symm, hzx.symm]

theorem owF_bdry_zero {f : Tri n} {a b : Fin n} (h1 : (a, b) ∉ f.dirEdges) (h2 : (b, a) ∉ f.dirEdges) :
    f.bdry (a, b) = 0 := by
  unfold Tri.bdry
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
  have e1 : (a, b) ≠ (d.1, d.2) := fun e => h1 (by rw [e]; exact hd)
  have e2 : (a, b) ≠ (d.2, d.1) := fun e => h2 (by
    have e' : (b, a) = (d.1, d.2) := by
      obtain ⟨ea, eb⟩ := Prod.mk.inj e
      rw [ea, eb]
    rw [e']
    exact hd)
  unfold edgeVec
  rw [if_neg e1, if_neg e2, sub_self]

/-- The boundary of what is covered before row `t`, on an edge `(a, b)`: the indicator of `τ_F (faceOf a b) ≤ t`
minus that of `τ_F (faceOf b a) ≤ t`. -/
theorem owF_covBdry {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {a b : Fin n} (hE : (a, b) ∈ dirEdges N.faces)
    (t : Fin ((N.orderSweep σ c).T + 1)) :
    (N.orderSweep σ c).coveredBdry t (a, b) =
      (if N.orderTauF σ c (N.faceOf a b) ≤ (t : ℕ) then 1 else 0) -
        (if N.orderTauF σ c (N.faceOf b a) ≤ (t : ℕ) then 1 else 0) := by
  have hE' : (b, a) ∈ dirEdges N.faces := N.dirEdges_symm _ hE
  obtain ⟨hfab, hab⟩ := N.faceOf_spec hE
  obtain ⟨hfba, hba⟩ := N.faceOf_spec hE'
  have hne := N.faceOf_ne_swap hE
  unfold EdgeSweep.coveredBdry
  rw [← List.sum_toFinset _ owF_faces_nodup]
  have key : ∀ f ∈ N.faces.toFinset, (if (N.orderSweep σ c).coveredBefore t f then f.bdry (a, b) else 0) =
      (if f = N.faceOf a b then (if N.orderTauF σ c (N.faceOf a b) ≤ (t : ℕ) then (1 : ℤ) else 0) else 0) -
        (if f = N.faceOf b a then (if N.orderTauF σ c (N.faceOf b a) ≤ (t : ℕ) then (1 : ℤ) else 0) else 0) := by
    intro f hf
    rw [List.mem_toFinset] at hf
    have hcov := orderTauF_spec h f hf t
    by_cases h1 : f = N.faceOf a b
    · subst h1
      rw [if_pos rfl, if_neg hne, sub_zero, owF_bdry_pos (N.distinct _ hfab) hab]
      by_cases hc : N.orderTauF σ c (N.faceOf a b) ≤ (t : ℕ)
      · rw [if_pos (hcov.mpr hc), if_pos hc]
      · rw [if_neg (fun h' => hc (hcov.mp h')), if_neg hc]
    · by_cases h2 : f = N.faceOf b a
      · subst h2
        rw [if_neg h1, if_pos rfl, zero_sub, owF_bdry_neg (N.distinct _ hfba) hba]
        by_cases hc : N.orderTauF σ c (N.faceOf b a) ≤ (t : ℕ)
        · rw [if_pos (hcov.mpr hc), if_pos hc]
        · rw [if_neg (fun h' => hc (hcov.mp h')), if_neg hc, neg_zero]
      · rw [if_neg h1, if_neg h2, sub_zero]
        have hz : f.bdry (a, b) = 0 := owF_bdry_zero
          (fun hm => h1 (N.faceOf_eq_of_mem hf hm).symm) (fun hm => h2 (N.faceOf_eq_of_mem hf hm).symm)
        rw [hz, ite_self]
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (List.mem_toFinset.mpr hfab), if_pos (List.mem_toFinset.mpr hfba)]

theorem owF_sum_ge (m τ : ℕ) (h : τ ≤ m) :
    ∑ t : Fin m, (if τ ≤ (t : ℕ) then (1 : ℤ) else 0) = (m : ℤ) - τ := by
  rw [Fin.sum_univ_eq_sum_range (fun t => if τ ≤ t then (1 : ℤ) else 0) m, Finset.sum_boole]
  have : (Finset.range m).filter (fun t => τ ≤ t) = Finset.Ico τ m := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [this, Nat.card_Ico, Nat.cast_sub h]

/-- Summed over the rows, the row chains are the sum of the steps of the passages. -/
theorem owF_sum_rowChain {c : ℕ} (S : EdgeSweep N c) (e : Fin n × Fin n) :
    ∑ t, S.rowChain t e = ∑ p : S.Pass, edgeVec p.src p.dst e := by
  have h1 := Finset.sum_subtype (F := inferInstance)
    (p := fun x : Fin (S.T + 1) × Fin c => S.row x.1 x.2 ≠ S.row x.1 (next x.2))
    (Finset.univ.filter fun x : Fin (S.T + 1) × Fin c => S.row x.1 x.2 ≠ S.row x.1 (next x.2))
    (fun x => by simp) (fun x : Fin (S.T + 1) × Fin c => edgeVec (S.row x.1 x.2) (S.row x.1 (next x.2)) e)
  have h2 : ∑ p : S.Pass, edgeVec p.src p.dst e =
      ∑ x ∈ Finset.univ.filter (fun x : Fin (S.T + 1) × Fin c => S.row x.1 x.2 ≠ S.row x.1 (next x.2)),
        edgeVec (S.row x.1 x.2) (S.row x.1 (next x.2)) e := h1.symm
  rw [h2, Finset.sum_filter_of_ne]
  · unfold EdgeSweep.rowChain
    exact (Fintype.sum_prod_type' (fun t i => edgeVec (S.row t i) (S.row t (next i)) e)).symm
  · intro x _ hx heq
    rw [heq] at hx
    simp [edgeVec] at hx

/-- The junction of an edge `(a, b)`: `τ_F (faceOf b a) - τ_F (faceOf a b)` is the signed number of passages
along it. -/
theorem owF_junction0 {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {a b : Fin n} (hE : (a, b) ∈ dirEdges N.faces) :
    (N.orderTauF σ c (N.faceOf b a) : ℤ) - N.orderTauF σ c (N.faceOf a b) =
      ∑ p : (N.orderSweep σ c).Pass, edgeVec p.src p.dst (a, b) := by
  rw [← owF_sum_rowChain (N.orderSweep σ c) (a, b)]
  have hrc : ∀ t, (N.orderSweep σ c).rowChain t (a, b) = (N.orderSweep σ c).coveredBdry t (a, b) := by
    intro t
    rw [(N.orderSweep σ c).rowChain_eq (orderSweep_foldFreeSign h) t]
    simp
  simp only [hrc, owF_covBdry h hE, Finset.sum_sub_distrib]
  rw [owF_sum_ge _ _ (owF_tauF_le σ c _), owF_sum_ge _ _ (owF_tauF_le σ c _)]
  ring

theorem owF_pass_sum {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {E : Fin n × Fin n} (hE : E ∈ dirEdges N.faces)
    (hlt : E.1 < E.2) {fL fR : Tri n} {L R : Finset ℕ} (hfL : fL = N.faceOf E.1 E.2)
    (hfR : fR = N.faceOf E.2 E.1) (hL : L = owF_rows N σ c E fL) (hR : R = owF_rows N σ c E fR) :
    ∑ p : (N.orderSweep σ c).Pass, edgeVec p.src p.dst E =
      (if ∀ s ∈ L, s < N.orderTauF σ c fL then -(L.card : ℤ) else L.card) +
        (if ∀ s ∈ R, s < N.orderTauF σ c fR then (R.card : ℤ) else -(R.card : ℤ)) := by
  have hne : fL ≠ fR := by rw [hfL, hfR]; exact N.faceOf_ne_swap (u := E.1) (w := E.2) hE
  have hpt : ∀ p : (N.orderSweep σ c).Pass, edgeVec p.src p.dst E =
      (if p.edge = E ∧ N.orderTag σ c p.1.1 p.1.2 = some fL then
        (if ∀ s ∈ L, s < N.orderTauF σ c fL then (-1 : ℤ) else 1) else 0) +
      (if p.edge = E ∧ N.orderTag σ c p.1.1 p.1.2 = some fR then
        (if ∀ s ∈ R, s < N.orderTauF σ c fR then (1 : ℤ) else -1) else 0) := by
    intro p
    by_cases hpE : p.edge = E
    · have hv : edgeVec p.src p.dst E = if p.src < p.dst then 1 else -1 := by
        have := owF_edgeVec_pass p
        rw [hpE] at this
        exact this
      rcases owF_tag_LR h p with ht | ht
      · rw [hpE, ← hfL] at ht
        have ht' : N.orderTag σ c p.1.1 p.1.2 ≠ some fR := fun e => hne (Option.some_inj.mp (ht.symm.trans e))
        rw [if_pos (And.intro hpE ht),
          if_neg (show ¬(p.edge = E ∧ N.orderTag σ c p.1.1 p.1.2 = some fR) from fun hh => ht' hh.2), add_zero]
        rcases owF_Lpass h hfL hL rfl p hpE ht with ⟨hpre, hsd, -⟩ | ⟨hpre, hsd, -⟩
        · rw [if_pos hpre, hv, if_neg hsd]
        · rw [if_neg hpre, hv, if_pos hsd]
      · rw [hpE, ← hfR] at ht
        have ht' : N.orderTag σ c p.1.1 p.1.2 ≠ some fL := fun e => hne (Option.some_inj.mp (e.symm.trans ht))
        rw [if_neg (show ¬(p.edge = E ∧ N.orderTag σ c p.1.1 p.1.2 = some fL) from fun hh => ht' hh.2),
          if_pos (And.intro hpE ht), zero_add]
        rcases owF_Rpass h hfL hfR hL hR rfl p hpE ht' with ⟨hpre, hsd, -⟩ | ⟨hpre, hsd, -⟩
        · rw [if_pos hpre, hv, if_pos hsd]
        · rw [if_neg hpre, hv, if_neg hsd]
    · have h0 : edgeVec p.src p.dst E = 0 := owF_edgeVec_off hlt (fun e => hpE e)
      rw [h0, if_neg (show ¬(p.edge = E ∧ N.orderTag σ c p.1.1 p.1.2 = some fL) from fun hh => hpE hh.1),
        if_neg (show ¬(p.edge = E ∧ N.orderTag σ c p.1.1 p.1.2 = some fR) from fun hh => hpE hh.1), add_zero]
  have hcL : (Finset.univ.filter fun q : (N.orderSweep σ c).Pass =>
      q.edge = E ∧ N.orderTag σ c q.1.1 q.1.2 = some fL).card = L.card := by rw [hL, owF_rows_card h]
  have hcR : (Finset.univ.filter fun q : (N.orderSweep σ c).Pass =>
      q.edge = E ∧ N.orderTag σ c q.1.1 q.1.2 = some fR).card = R.card := by rw [hR, owF_rows_card h]
  rw [Finset.sum_congr rfl fun p _ => hpt p, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const, hcL, hcR, nsmul_eq_mul, nsmul_eq_mul]
  split_ifs <;> ring

/-- The junction of an edge `a < b` in lane terms: `τ_F (faceOf b a) - τ_F (faceOf a b)` is `∓ #L ± #R`, the signs
set by whether the rows `L`, `R` of the edge tagged with its left and right faces come before their face times. -/
theorem owF_junction {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {E : Fin n × Fin n} (hE : E ∈ dirEdges N.faces)
    (hlt : E.1 < E.2) {fL fR : Tri n} {L R : Finset ℕ} (hfL : fL = N.faceOf E.1 E.2)
    (hfR : fR = N.faceOf E.2 E.1) (hL : L = owF_rows N σ c E fL) (hR : R = owF_rows N σ c E fR) :
    (N.orderTauF σ c fR : ℤ) - N.orderTauF σ c fL =
      (if ∀ s ∈ L, s < N.orderTauF σ c fL then -(L.card : ℤ) else L.card) +
        (if ∀ s ∈ R, s < N.orderTauF σ c fR then (R.card : ℤ) else -(R.card : ℤ)) := by
  rw [← owF_pass_sum h hE hlt hfL hfR hL hR, hfL, hfR]
  exact owF_junction0 h (a := E.1) (b := E.2) hE

/-- The arithmetic of the gaps of one edge: from the junction, one function `Γ` gives the time of every gap, `τ_L`
at gap `0`, `τ_R` at gap `m_L + m_R`, and the two sides of every passage in all four cases. -/
theorem owF_arith (τL τR mL mR : ℕ) (pL pR : Prop) [Decidable pL] [Decidable pR]
    (J : (τR : ℤ) - τL = (if pL then -(mL : ℤ) else mL) + (if pR then (mR : ℤ) else -(mR : ℤ)))
    (hL : pL → mL ≤ τL) (hR : pR → mR ≤ τR) :
    ∃ Γ : ℕ → ℕ, Γ 0 = τL ∧ Γ (mL + mR) = τR ∧
      (∀ t, pL → t < τL → τL - mL ≤ t → Γ (τL - (t + 1)) = t + 1 ∧ Γ (τL - (t + 1) + 1) = t) ∧
      (∀ t, ¬pL → τL ≤ t → t < τL + mL → Γ (t - τL) = t ∧ Γ (t - τL + 1) = t + 1) ∧
      (∀ t, pR → τR - mR ≤ t → t < τR →
        Γ (mL + (t - (τR - mR))) = t ∧ Γ (mL + (t - (τR - mR)) + 1) = t + 1) ∧
      (∀ t, ¬pR → τR ≤ t → t < τR + mR →
        Γ (mL + (τR + mR - (t + 1))) = t + 1 ∧ Γ (mL + (τR + mR - (t + 1)) + 1) = t) := by
  refine ⟨fun j => if j ≤ mL then (if pL then τL - j else τL + j) else
    (if pR then τR - (mL + mR - j) else τR + (mL + mR - j)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    by_cases hpL : pL <;> by_cases hpR : pR <;>
      simp only [hpL, hpR, ↓reduceIte, not_true_eq_false, not_false_eq_true, true_implies, false_implies,
        implies_true] at J ⊢ <;>
      (try have hL' := hL hpL) <;> (try have hR' := hR hpR) <;> intros <;> (try split_ifs) <;> omega

/-- The gap times of an edge `a < b`, read through one function `Γ`: `τ_F (faceOf a b)` at gap `0`,
`τ_F (faceOf b a)` at gap `passCount a b`, and the row of each passage and the next row at the gaps on its two sides,
its lane and the lane after. -/
theorem owF_gaps {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {E : Fin n × Fin n} (hE : E ∈ dirEdges N.faces)
    (hlt : E.1 < E.2) :
    ∃ Γ : ℕ → ℕ, Γ 0 = N.orderTauF σ c (N.faceOf E.1 E.2) ∧
      Γ ((N.orderSweep σ c).passCount E.1 E.2) = N.orderTauF σ c (N.faceOf E.2 E.1) ∧
      ∀ p : (N.orderSweep σ c).Pass, p.edge = E →
        (if p.src < p.dst then (p.1.1 : ℕ) else p.1.1 + 1) = Γ (N.orderLane σ c p) ∧
        (if p.src < p.dst then (p.1.1 : ℕ) + 1 else p.1.1) = Γ (N.orderLane σ c p + 1) := by
  obtain ⟨fL, hfL⟩ : ∃ f, f = N.faceOf E.1 E.2 := ⟨_, rfl⟩
  obtain ⟨fR, hfR⟩ : ∃ f, f = N.faceOf E.2 E.1 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = owF_rows N σ c E fL := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = owF_rows N σ c E fR := ⟨_, rfl⟩
  have J := owF_junction h hE hlt hfL hfR hL hR
  have hLle : (∀ s ∈ L, s < N.orderTauF σ c fL) → L.card ≤ N.orderTauF σ c fL := by
    intro hpre
    rw [hL] at hpre ⊢
    have := congrArg Finset.card (owF_rows_pre h hpre)
    rw [Nat.card_Ico] at this
    omega
  have hRle : (∀ s ∈ R, s < N.orderTauF σ c fR) → R.card ≤ N.orderTauF σ c fR := by
    intro hpre
    rw [hR] at hpre ⊢
    have := congrArg Finset.card (owF_rows_pre h hpre)
    rw [Nat.card_Ico] at this
    omega
  obtain ⟨Γ, h0, hP, hLpre, hLpost, hRpre, hRpost⟩ :=
    owF_arith (N.orderTauF σ c fL) (N.orderTauF σ c fR) L.card R.card _ _ J hLle hRle
  refine ⟨Γ, ?_, ?_, ?_⟩
  · rw [h0, hfL]
  · rw [owF_passCount h hE, ← hfL, ← hfR, ← hL, ← hR, hP]
  · intro p hpE
    by_cases hpt : N.orderTag σ c p.1.1 p.1.2 = some fL
    · rcases owF_Lpass h hfL hL rfl p hpE hpt with ⟨hpre, hsd, h1, h2, hl⟩ | ⟨hpre, hsd, h1, h2, hl⟩
      · rw [if_neg hsd, if_neg hsd, hl]
        obtain ⟨e1, e2⟩ := hLpre _ hpre h2 h1
        exact ⟨e1.symm, e2.symm⟩
      · rw [if_pos hsd, if_pos hsd, hl]
        obtain ⟨e1, e2⟩ := hLpost _ hpre h1 h2
        exact ⟨e1.symm, e2.symm⟩
    · rcases owF_Rpass h hfL hfR hL hR rfl p hpE hpt with ⟨hpre, hsd, h1, h2, hl⟩ | ⟨hpre, hsd, h1, h2, hl⟩
      · rw [if_pos hsd, if_pos hsd, hl]
        obtain ⟨e1, e2⟩ := hRpre _ hpre h1 h2
        exact ⟨e1.symm, e2.symm⟩
      · rw [if_neg hsd, if_neg hsd, hl]
        obtain ⟨e1, e2⟩ := hRpost _ hpre h1 h2
        exact ⟨e1.symm, e2.symm⟩

/-- Gap `ℓ + 1` of the edge of a passage in lane `ℓ` is at its row if it runs downward, the next row otherwise. -/
theorem owF_tauG_succ {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) (p : (N.orderSweep σ c).Pass) :
    N.orderTauG σ c p.edge.1 p.edge.2 (N.orderLane σ c p + 1) =
      if p.dst < p.src then (p.1.1 : ℕ) else p.1.1 + 1 := by
  have h1 : N.orderLane σ c p + 1 ≠ 0 := by omega
  have h2 : N.orderLane σ c p + 1 ≤ (N.orderSweep σ c).passCount p.edge.1 p.edge.2 := by
    have := owF_lane_lt h p
    omega
  unfold orderTauG
  rw [if_neg h1, if_pos h2]
  have hset : (Finset.univ.filter fun q : (N.orderSweep σ c).Pass =>
      q.edge = (p.edge.1, p.edge.2) ∧ N.orderLane σ c q = N.orderLane σ c p + 1 - 1) = {p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Nat.add_sub_cancel,
      Prod.mk.eta]
    constructor
    · rintro ⟨hqe, hql⟩
      exact (owF_lane_inj h p q hqe.symm hql.symm).symm
    · rintro rfl
      exact ⟨rfl, rfl⟩
  rw [hset, Finset.sup_singleton]

/-- Every lane below the number of passages of an edge holds a passage. -/
theorem owF_lane_surj {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) (E : Fin n × Fin n) {ℓ : ℕ}
    (hℓ : ℓ < (N.orderSweep σ c).passCount E.1 E.2) :
    ∃ q : (N.orderSweep σ c).Pass, q.edge = E ∧ N.orderLane σ c q = ℓ := by
  have hsub : (Finset.univ.filter fun q : (N.orderSweep σ c).Pass => q.edge = E).image (N.orderLane σ c) ⊆
      Finset.range ((N.orderSweep σ c).passCount E.1 E.2) := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    have hqE := (Finset.mem_filter.mp hq).2
    rw [Finset.mem_range]
    have := owF_lane_lt h q
    rw [hqE] at this
    exact this
  have hcard : (Finset.range ((N.orderSweep σ c).passCount E.1 E.2)).card ≤
      ((Finset.univ.filter fun q : (N.orderSweep σ c).Pass => q.edge = E).image (N.orderLane σ c)).card := by
    rw [Finset.card_range, Finset.card_image_of_injOn]
    · exact le_of_eq rfl
    · intro q hq q' hq' heq
      exact owF_lane_inj h q q'
        ((Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2.trans (Finset.mem_filter.mp (Finset.mem_coe.mp hq')).2.symm)
        heq
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hmem : ℓ ∈ (Finset.univ.filter fun q : (N.orderSweep σ c).Pass => q.edge = E).image (N.orderLane σ c) := by
    rw [heq]
    exact Finset.mem_range.mpr hℓ
  obtain ⟨q, hq, hql⟩ := Finset.mem_image.mp hmem
  exact ⟨q, (Finset.mem_filter.mp hq).2, hql⟩

theorem owF_rightEnd {c : ℕ} {S : EdgeSweep N c} (q : S.Pass) :
    (if q.dst < q.src then (q.1.1 : ℕ) else q.1.1 + 1) = (if q.src < q.dst then (q.1.1 : ℕ) + 1 else q.1.1) := by
  rcases owF_edge_cases q with ⟨hlt, -⟩ | ⟨hlt, -⟩
  · rw [if_neg (not_lt.mpr hlt.le), if_pos hlt]
  · rw [if_pos hlt, if_neg (not_lt.mpr hlt.le)]

/-- The gap times of an edge `a < b` agree with `Γ` of `owF_gaps` up to `passCount a b`. -/
theorem owF_tauG_gaps {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {E : Fin n × Fin n} (hE : E ∈ dirEdges N.faces)
    (hlt : E.1 < E.2) :
    ∃ Γ : ℕ → ℕ, (∀ k ≤ (N.orderSweep σ c).passCount E.1 E.2, N.orderTauG σ c E.1 E.2 k = Γ k) ∧
      Γ ((N.orderSweep σ c).passCount E.1 E.2) = N.orderTauF σ c (N.faceOf E.2 E.1) ∧
      ∀ p : (N.orderSweep σ c).Pass, p.edge = E →
        (if p.src < p.dst then (p.1.1 : ℕ) else p.1.1 + 1) = Γ (N.orderLane σ c p) ∧
        (if p.src < p.dst then (p.1.1 : ℕ) + 1 else p.1.1) = Γ (N.orderLane σ c p + 1) := by
  obtain ⟨Γ, h0, hP, hp⟩ := owF_gaps h hE hlt
  refine ⟨Γ, fun k hk => ?_, hP, hp⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · unfold orderTauG
    rw [if_pos rfl, h0]
  · have hk1 : 1 ≤ k := hk0
    obtain ⟨q, hqE, hql⟩ := owF_lane_surj h E (ℓ := k - 1) (by omega)
    have hs := owF_tauG_succ h q
    rw [hqE, hql, Nat.sub_add_cancel hk1] at hs
    rw [hs, owF_rightEnd q, (hp q hqE).2, hql, Nat.sub_add_cancel hk1]

/-- Every passage is tagged with one of the two faces of its edge. -/
theorem orderTag_spec {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) (p : (N.orderSweep σ c).Pass) :
    N.orderTag σ c p.1.1 p.1.2 = some (N.faceOf p.src p.dst) ∨
      N.orderTag σ c p.1.1 p.1.2 = some (N.faceOf p.dst p.src) := by
  exact owF_tag_spec h p

/-- W2: one passage per row, edge and tag. -/
theorem orderTag_row_inj {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {p q : (N.orderSweep σ c).Pass}
    (he : p.edge = q.edge) (ht : N.orderTag σ c p.1.1 p.1.2 = N.orderTag σ c q.1.1 q.1.2) (hr : p.1.1 = q.1.1) :
    p = q := by
  have _he := he
  exact owF_row_inj h ht hr

/-- W2: the passages of one edge and tag are all before `τ_F` of the tag, or all from it on. -/
theorem orderTag_block {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {p q : (N.orderSweep σ c).Pass} {f : Tri n}
    (he : p.edge = q.edge) (hp : N.orderTag σ c p.1.1 p.1.2 = some f) (hq : N.orderTag σ c q.1.1 q.1.2 = some f) :
    ((p.1.1 : ℕ) < N.orderTauF σ c f ↔ (q.1.1 : ℕ) < N.orderTauF σ c f) := by
  exact owF_block h he hp hq

/-- W3: `lane_lt`. -/
theorem orderLane_lt {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) (p : (N.orderSweep σ c).Pass) :
    N.orderLane σ c p < (N.orderSweep σ c).passCount p.edge.1 p.edge.2 := by
  exact owF_lane_lt h p

/-- W3: `lane_inj`. -/
theorem orderLane_inj {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) (p q : (N.orderSweep σ c).Pass) (he : p.edge = q.edge)
    (hl : N.orderLane σ c p = N.orderLane σ c q) : p = q := by
  exact owF_lane_inj h p q he hl

/-- W3: `tau_left`. -/
theorem orderTauG_left {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) : ∀ f ∈ N.faces, ∀ a b, a < b →
    (a, b) ∈ f.dirEdges → N.orderTauG σ c a b 0 = N.orderTauF σ c f := by
  have _h := h
  intro f hf a b _ hab
  unfold orderTauG
  rw [if_pos rfl, N.faceOf_eq_of_mem hf hab]

/-- W3: `tau_right`. -/
theorem orderTauG_right {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) : ∀ f ∈ N.faces, ∀ a b, a < b →
    (b, a) ∈ f.dirEdges → N.orderTauG σ c a b ((N.orderSweep σ c).passCount a b) = N.orderTauF σ c f := by
  intro f hf a b hlt hba
  have hE : (a, b) ∈ dirEdges N.faces := N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hf hba)
  obtain ⟨Γ, hΓ, hP, -⟩ := owF_tauG_gaps h (E := (a, b)) hE hlt
  have h1 : N.orderTauG σ c a b ((N.orderSweep σ c).passCount a b) = Γ ((N.orderSweep σ c).passCount a b) :=
    hΓ _ le_rfl
  have h2 : Γ ((N.orderSweep σ c).passCount a b) = N.orderTauF σ c (N.faceOf b a) := hP
  rw [h1, h2, N.faceOf_eq_of_mem hf hba]

/-- W3: `tau_lane`, for sign `-1`. -/
theorem orderTauG_lane {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) (p : (N.orderSweep σ c).Pass) :
    N.orderTauG σ c p.edge.1 p.edge.2 (EdgeSweep.inGap (-1) p (N.orderLane σ c p)) = (p.1.1 : ℕ) ∧
      N.orderTauG σ c p.edge.1 p.edge.2 (EdgeSweep.outGap (-1) p (N.orderLane σ c p)) = (p.1.1 : ℕ) + 1 := by
  obtain ⟨hlt, hE⟩ := owF_edge_mem h p
  obtain ⟨Γ, hΓ, -, hp⟩ := owF_tauG_gaps h (E := p.edge) hE hlt
  obtain ⟨hl1, hl2⟩ := hp p rfl
  have hlt' := owF_lane_lt h p
  unfold EdgeSweep.inGap EdgeSweep.outGap
  have hm1 : ¬((-1 : ℤ) = 1) := by decide
  by_cases hsd : p.src < p.dst
  · have hc : ¬(p.src < p.dst ↔ (-1 : ℤ) = 1) := fun hh => hm1 (hh.mp hsd)
    rw [if_neg hc, if_neg hc]
    rw [if_pos hsd] at hl1 hl2
    rw [hΓ _ hlt'.le, hΓ (N.orderLane σ c p + 1) hlt', ← hl1, ← hl2]
    exact ⟨rfl, rfl⟩
  · have hc : (p.src < p.dst ↔ (-1 : ℤ) = 1) := ⟨fun hh => absurd hh hsd, fun hh => absurd hh hm1⟩
    rw [if_pos hc, if_pos hc]
    rw [if_neg hsd] at hl1 hl2
    rw [hΓ (N.orderLane σ c p + 1) hlt', hΓ _ hlt'.le, ← hl1, ← hl2]
    exact ⟨rfl, rfl⟩

/-- The band witness of the movie. -/
def orderBand {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) : (N.orderSweep σ c).BandWitness (-1) where
  lane := N.orderLane σ c
  tauF := N.orderTauF σ c
  tauG := N.orderTauG σ c
  lane_lt := orderLane_lt h
  lane_inj := orderLane_inj h
  tau_face := orderTauF_spec h
  tau_left := orderTauG_left h
  tau_right := orderTauG_right h
  tau_lane := orderTauG_lane h

/-- For a passage `q` and a vertex `v`: the target of `q` if its source is `v`, and its source otherwise. When `v`
is an end of `q` this is the other end; `v` need not be an end (then the result is the source). -/
def owG_oth {c : ℕ} {S : EdgeSweep N c} (v : Fin n) (q : S.Pass) : Fin n :=
  if q.src = v then q.dst else q.src

theorem owG_edge_oth {c : ℕ} {S : EdgeSweep N c} (q : S.Pass) {v : Fin n}
    (hv : q.src = v ∨ q.dst = v) : q.edge = (min v (owG_oth v q), max v (owG_oth v q)) := by
  unfold owG_oth EdgeSweep.Pass.edge
  split_ifs with hs
  · rw [hs]
  · rw [hv.resolve_left hs, min_comm, max_comm]

theorem owG_mem_oth {c : ℕ} {S : EdgeSweep N c} (hS : S.ValidFamily) (q : S.Pass) {v : Fin n}
    (hv : q.src = v ∨ q.dst = v) : (v, owG_oth v q) ∈ dirEdges N.faces := by
  have hm := EdgeSweep.Pass.mem_dirEdges hS q
  unfold owG_oth
  split_ifs with hs
  · rw [← hs]
    exact hm
  · rw [← hv.resolve_left hs]
    exact N.dirEdges_symm _ hm

theorem owG_eq_of_min_max {v a b : Fin n} (h1 : min v a = min v b) (h2 : max v a = max v b) : a = b := by
  rcases le_total v a with ha | ha <;> rcases le_total v b with hb | hb
  · rwa [max_eq_right ha, max_eq_right hb] at h2
  · rw [min_eq_left ha, min_eq_right hb] at h1
    rw [max_eq_right ha, max_eq_left hb] at h2
    exact h2.trans h1
  · rw [min_eq_right ha, min_eq_left hb] at h1
    rw [max_eq_left ha, max_eq_right hb] at h2
    exact h1.trans h2
  · rwa [min_eq_right ha, min_eq_right hb] at h1

/-- The end other than `v` of a passage along `{v, x}` is `x`. -/
theorem owG_oth_eq {c : ℕ} {S : EdgeSweep N c} {q : S.Pass} {v x : Fin n}
    (h : q.edge = (min v x, max v x)) : owG_oth v q = x := by
  have h' := (owG_edge_oth q (q.end_of_edge h)).symm.trans h
  simp only [Prod.mk.injEq] at h'
  exact owG_eq_of_min_max h'.1 h'.2

theorem owG_portKey_eq {c : ℕ} (S : EdgeSweep N c) (lane : S.Pass → ℕ) (v : Fin n) (q : S.Pass) :
    S.portKey lane v q = N.nbrPos v (owG_oth v q) * (c * (S.T + 1) + 1) +
      (if v < owG_oth v q then S.passCount (min v (owG_oth v q)) (max v (owG_oth v q)) - 1 - lane q
        else lane q) := rfl

/-- The number of passages along an edge is below `c (T + 1) + 1`. -/
theorem owG_passCount_lt {c : ℕ} (S : EdgeSweep N c) (a b : Fin n) :
    S.passCount a b < c * (S.T + 1) + 1 := by
  have h : S.passCount a b ≤ Fintype.card (Fin (S.T + 1) × Fin c) :=
    (Finset.card_le_univ _).trans (Fintype.card_subtype_le _)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm] at h
  omega

theorem owG_mul_add_lt {i i' j j' M : ℕ} (hj : j < M) (h : i < i') : i * M + j < i' * M + j' := by
  have h' : (i + 1) * M ≤ i' * M := Nat.mul_le_mul h (le_refl M)
  rw [Nat.add_mul, Nat.one_mul] at h'
  omega

/-- The second summand of a port key is below the multiplier. -/
theorem owG_inner_lt {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {v : Fin n} (q : (N.orderSweep σ c).Pass)
    (hq : q.src = v ∨ q.dst = v) :
    (if v < owG_oth v q then (N.orderSweep σ c).passCount (min v (owG_oth v q)) (max v (owG_oth v q)) - 1 -
        N.orderLane σ c q else N.orderLane σ c q) < c * ((N.orderSweep σ c).T + 1) + 1 := by
  have hl : N.orderLane σ c q < (N.orderSweep σ c).passCount (min v (owG_oth v q)) (max v (owG_oth v q)) := by
    have := orderLane_lt h q
    rw [owG_edge_oth q hq] at this
    exact this
  have hP := owG_passCount_lt (N.orderSweep σ c) (min v (owG_oth v q)) (max v (owG_oth v q))
  split_ifs <;> omega

/-- On one edge, a passage tagged with the face on the left of `a → b` (`a < b` its ends) has a smaller lane
than a passage with the other tag. -/
theorem owG_lane_lt {σ : Order n} {c : ℕ} {p q : (N.orderSweep σ c).Pass} (he : q.edge = p.edge)
    (hp : N.orderTag σ c p.1.1 p.1.2 = some (N.faceOf p.edge.1 p.edge.2))
    (hq : N.orderTag σ c q.1.1 q.1.2 ≠ some (N.faceOf p.edge.1 p.edge.2)) :
    N.orderLane σ c p < N.orderLane σ c q := by
  have hmem : (p.1.1 : ℕ) ∈ (Finset.univ.filter fun r : (N.orderSweep σ c).Pass =>
      r.edge = p.edge ∧ N.orderTag σ c r.1.1 r.1.2 = some (N.faceOf p.edge.1 p.edge.2)).image
        fun r => (r.1.1 : ℕ) :=
    Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hp⟩, rfl⟩
  have h1 : N.orderLane σ c p < ((Finset.univ.filter fun r : (N.orderSweep σ c).Pass =>
      r.edge = p.edge ∧ N.orderTag σ c r.1.1 r.1.2 = some (N.faceOf p.edge.1 p.edge.2)).image
        fun r => (r.1.1 : ℕ)).card := by
    unfold orderLane
    dsimp only
    rw [if_pos hp]
    split_ifs
    · exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨_, hmem, lt_irrefl _⟩)
    · exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨_, hmem, lt_irrefl _⟩)
  have h2 : ((Finset.univ.filter fun r : (N.orderSweep σ c).Pass =>
      r.edge = p.edge ∧ N.orderTag σ c r.1.1 r.1.2 = some (N.faceOf p.edge.1 p.edge.2)).image
        fun r => (r.1.1 : ℕ)).card ≤ N.orderLane σ c q := by
    unfold orderLane
    dsimp only
    rw [he, if_neg hq]
    exact Nat.le_add_right _ _
  omega

/-- Within the band of `{v, x}` at `v`, a passage tagged `faceOf x v` has a smaller key than one tagged
`faceOf v x`. -/
theorem owG_key_lt_band {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {v x : Fin n}
    {q q' : (N.orderSweep σ c).Pass} (hqe : q.edge = (min v x, max v x)) (hqe' : q'.edge = (min v x, max v x))
    (hq : N.orderTag σ c q.1.1 q.1.2 = some (N.faceOf v x))
    (hq' : N.orderTag σ c q'.1.1 q'.1.2 = some (N.faceOf x v)) :
    (N.orderSweep σ c).portKey (N.orderLane σ c) v q' < (N.orderSweep σ c).portKey (N.orderLane σ c) v q := by
  have hS := orderSweep_validFamily h
  have hx : (v, x) ∈ dirEdges N.faces := by
    have := owG_mem_oth hS q (q.end_of_edge hqe)
    rwa [owG_oth_eq hqe] at this
  have hne : N.faceOf v x ≠ N.faceOf x v := N.faceOf_ne_swap hx
  have hvx : v ≠ x := by
    rintro rfl
    exact N.not_mem_dirEdges_self _ hx
  have hl' : N.orderLane σ c q' < (N.orderSweep σ c).passCount (min v x) (max v x) := by
    have := orderLane_lt h q'
    rw [hqe'] at this
    exact this
  rw [owG_portKey_eq, owG_portKey_eq, owG_oth_eq hqe, owG_oth_eq hqe']
  rcases lt_or_gt_of_ne hvx with hlt | hlt
  · have hqv : q.edge = (v, x) := by rw [hqe, min_eq_left hlt.le, max_eq_right hlt.le]
    have hl := owG_lane_lt (p := q) (q := q') (hqe'.trans hqe.symm) (by rw [hqv]; exact hq)
      (by rw [hqv, hq']; exact fun e => hne (Option.some.inj e).symm)
    rw [if_pos hlt, if_pos hlt]
    omega
  · have hqv : q'.edge = (x, v) := by rw [hqe', min_eq_right hlt.le, max_eq_left hlt.le]
    have hl := owG_lane_lt (p := q') (q := q) (hqe.trans hqe'.symm) (by rw [hqv]; exact hq')
      (by rw [hqv, hq]; exact fun e => hne (Option.some.inj e))
    rw [if_neg (not_lt.mpr hlt.le), if_neg (not_lt.mpr hlt.le)]
    omega

/-- The tag of a passage with an end at `v` is one of the two faces of its edge, read from `v`. -/
theorem owG_tag_cases {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {v : Fin n}
    (q : (N.orderSweep σ c).Pass) (hv : q.src = v ∨ q.dst = v) :
    N.orderTag σ c q.1.1 q.1.2 = some (N.faceOf v (owG_oth v q)) ∨
      N.orderTag σ c q.1.1 q.1.2 = some (N.faceOf (owG_oth v q) v) := by
  unfold owG_oth
  rcases orderTag_spec h q with ht | ht
  · split_ifs with hs
    · rw [hs] at ht
      exact Or.inl ht
    · rw [hv.resolve_left hs] at ht
      exact Or.inr ht
  · split_ifs with hs
    · rw [hs] at ht
      exact Or.inr ht
    · rw [hv.resolve_left hs] at ht
      exact Or.inl ht

/-- The position at `v` of a passage `q` of the order sweep: with `x = owG_oth v q`, twice `N.nbrPos v x` (the
degree of `v` when `x` is not found around `v`), plus 1 if the tag of the row and slot of `q` (`orderTag`, `none`
past the ends) is `some (N.faceOf v x)`, and plus 0 otherwise, a `none` tag included (`faceOf` is `(v, v, v)` when
no face has the directed edge `v → x`). `v` need not be an end of `q`. -/
def owG_pos {σ : Order n} {c : ℕ} (v : Fin n) (q : (N.orderSweep σ c).Pass) : ℕ :=
  2 * N.nbrPos v (owG_oth v q) + if N.orderTag σ c q.1.1 q.1.2 = some (N.faceOf v (owG_oth v q)) then 1 else 0

/-- Keys at `v` follow the positions. -/
theorem owG_key_lt_of_pos_lt {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {v : Fin n}
    {q q' : (N.orderSweep σ c).Pass} (hq : q.src = v ∨ q.dst = v) (hq' : q'.src = v ∨ q'.dst = v)
    (hlt : owG_pos v q < owG_pos v q') :
    (N.orderSweep σ c).portKey (N.orderLane σ c) v q < (N.orderSweep σ c).portKey (N.orderLane σ c) v q' := by
  have hS := orderSweep_validFamily h
  have hx := owG_mem_oth hS q hq
  have hx' := owG_mem_oth hS q' hq'
  unfold owG_pos at hlt
  rcases lt_trichotomy (N.nbrPos v (owG_oth v q)) (N.nbrPos v (owG_oth v q')) with hn | hn | hn
  · rw [owG_portKey_eq, owG_portKey_eq]
    exact owG_mul_add_lt (owG_inner_lt h q hq) hn
  · have hxx := N.nbrPos_inj hx hx' hn
    have h1 : N.orderTag σ c q.1.1 q.1.2 ≠ some (N.faceOf v (owG_oth v q)) := by
      intro ht
      rw [if_pos ht] at hlt
      split_ifs at hlt <;> omega
    have h2 : N.orderTag σ c q'.1.1 q'.1.2 = some (N.faceOf v (owG_oth v q')) := by
      by_contra ht
      rw [if_neg ht] at hlt
      split_ifs at hlt <;> omega
    have hq2 := (owG_tag_cases h q hq).resolve_left h1
    rw [hxx] at hq2
    exact owG_key_lt_band h (owG_edge_oth q' hq') (by rw [← hxx]; exact owG_edge_oth q hq) h2 hq2
  · exfalso
    split_ifs at hlt <;> omega

/-- Two passages of one row with an end at `v` and the same position are equal. -/
theorem owG_pos_inj {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {v : Fin n}
    {q q' : (N.orderSweep σ c).Pass} (hr : q.1.1 = q'.1.1) (hq : q.src = v ∨ q.dst = v)
    (hq' : q'.src = v ∨ q'.dst = v) (hpos : owG_pos v q = owG_pos v q') : q = q' := by
  have hS := orderSweep_validFamily h
  have hx := owG_mem_oth hS q hq
  have hx' := owG_mem_oth hS q' hq'
  unfold owG_pos at hpos
  have hn : N.nbrPos v (owG_oth v q) = N.nbrPos v (owG_oth v q') := by
    split_ifs at hpos <;> omega
  have hxx := N.nbrPos_inj hx hx' hn
  have he : q.edge = q'.edge := by rw [owG_edge_oth q hq, owG_edge_oth q' hq', hxx]
  refine orderTag_row_inj h he ?_ hr
  have hne : N.faceOf v (owG_oth v q') ≠ N.faceOf (owG_oth v q') v := N.faceOf_ne_swap hx'
  rcases owG_tag_cases h q hq with t1 | t1 <;> rcases owG_tag_cases h q' hq' with t2 | t2
  · rw [t1, t2, hxx]
  · exfalso
    rw [hxx] at t1
    have t2' : N.orderTag σ c q'.1.1 q'.1.2 ≠ some (N.faceOf v (owG_oth v q')) := by
      rw [t2]
      exact fun e => hne (Option.some.inj e).symm
    rw [hxx, if_pos t1, if_neg t2'] at hpos
    omega
  · exfalso
    rw [hxx] at t1
    have t1' : N.orderTag σ c q.1.1 q.1.2 ≠ some (N.faceOf v (owG_oth v q')) := by
      rw [t1]
      exact fun e => hne (Option.some.inj e).symm
    rw [hxx, if_neg t1', if_pos t2] at hpos
    omega
  · rw [t1, t2, hxx]

/-- Keys at `v` of passages of one row follow the positions, both ways. -/
theorem owG_pos_lt_iff {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {v : Fin n}
    {q q' : (N.orderSweep σ c).Pass} (hr : q.1.1 = q'.1.1) (hq : q.src = v ∨ q.dst = v)
    (hq' : q'.src = v ∨ q'.dst = v) :
    owG_pos v q < owG_pos v q' ↔
      (N.orderSweep σ c).portKey (N.orderLane σ c) v q < (N.orderSweep σ c).portKey (N.orderLane σ c) v q' := by
  refine ⟨owG_key_lt_of_pos_lt h hq hq', fun hk => ?_⟩
  by_contra hn
  rcases lt_or_eq_of_le (not_lt.mp hn) with hlt | heq
  · exact absurd (owG_key_lt_of_pos_lt h hq' hq hlt) (not_lt.mpr hk.le)
  · have := owG_pos_inj h hr.symm hq' hq heq
    subst this
    exact lt_irrefl _ hk

/-- The time-`t` bit of the gap beside a passage of row `t` at its end: `1` below the port, `0` above. -/
theorem owG_bit {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) (p : (N.orderSweep σ c).Pass) (up : Bool) :
    decide (N.orderTauG σ c p.edge.1 p.edge.2 (EdgeSweep.sideGap p.dst p.src (N.orderLane σ c p) up) ≤
      (p.1.1 : ℕ)) = !up := by
  obtain ⟨h1, h2⟩ := orderTauG_lane h p
  have hne : p.src ≠ p.dst := p.2
  unfold EdgeSweep.inGap at h1
  unfold EdgeSweep.outGap at h2
  unfold EdgeSweep.sideGap
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hc : ¬ (p.src < p.dst ↔ (-1 : ℤ) = 1) := by simp [hlt]
    rw [if_neg hc] at h1 h2
    rw [decide_eq_false (not_lt.mpr hlt.le)]
    cases up
    · simp [h1]
    · simp [h2]
  · have hc : (p.src < p.dst ↔ (-1 : ℤ) = 1) := by simp [not_lt.mpr hlt.le]
    rw [if_pos hc] at h1 h2
    rw [decide_eq_true hlt]
    cases up
    · simp [h1]
    · simp [h2]

/-- Cyclic betweenness of naturals. For `dir = true`, `k` lies strictly inside the arc going up from `a` to `b`:
`a < k < b`, or `b < a < k`, or `k < b < a`; for `dir = false`, strictly inside the arc going down from `a` to `b`:
`b < k < a`, or `a < b < k`, or `k < a < b`. False when `a = b`, when `k = a` and when `k = b`. -/
def owG_btw (dir : Bool) (a k b : ℕ) : Prop :=
  if dir then (a < k ∧ k < b) ∨ (b < a ∧ a < k) ∨ (k < b ∧ b < a)
  else (b < k ∧ k < a) ∨ (a < b ∧ b < k) ∨ (k < a ∧ a < b)

theorem owG_arc_logic {dir : Bool} {A Q B a k b : ℕ} (hAB : A ≠ B) (hQA : Q ≠ A) (hQB : Q ≠ B)
    (hab : A < B ↔ a < b) (hba : B < A ↔ b < a) (hqa : Q < A ↔ k < a) (haq : A < Q ↔ a < k)
    (hqb : Q < B ↔ k < b) (hbq : B < Q ↔ b < k) (hfree : ¬ owG_btw dir A Q B) :
    decide (min a b < k ∧ k < max a b) ≠ (dir == decide (a < b)) := by
  have hab' : a ≠ b := by
    rcases lt_or_gt_of_ne hAB with h | h
    · exact (hab.mp h).ne
    · exact (hba.mp h).ne'
  have hka : k ≠ a := by
    rcases lt_or_gt_of_ne hQA with h | h
    · exact (hqa.mp h).ne
    · exact (haq.mp h).ne'
  have hkb : k ≠ b := by
    rcases lt_or_gt_of_ne hQB with h | h
    · exact (hqb.mp h).ne
    · exact (hbq.mp h).ne'
  cases dir
  · simp only [owG_btw, Bool.false_eq_true, if_false] at hfree
    rw [hbq, hqa, hab] at hfree
    rcases lt_or_gt_of_ne hab' with h | h
    · rw [min_eq_left h.le, max_eq_right h.le, decide_eq_true h]
      intro he
      have := of_decide_eq_false (show decide (a < k ∧ k < b) = false from he)
      omega
    · rw [min_eq_right h.le, max_eq_left h.le, decide_eq_false (not_lt.mpr h.le)]
      intro he
      have := of_decide_eq_true (show decide (b < k ∧ k < a) = true from he)
      omega
  · simp only [owG_btw, if_true] at hfree
    rw [haq, hqb, hba] at hfree
    rcases lt_or_gt_of_ne hab' with h | h
    · rw [min_eq_left h.le, max_eq_right h.le, decide_eq_true h]
      intro he
      have := of_decide_eq_true (show decide (a < k ∧ k < b) = true from he)
      omega
    · rw [min_eq_right h.le, max_eq_left h.le, decide_eq_false (not_lt.mpr h.le)]
      intro he
      have := of_decide_eq_false (show decide (b < k ∧ k < a) = false from he)
      omega

theorem owG_beq_beq (x y : Bool) : ((x == y) == y) = x := by
  cases x <;> cases y <;> rfl

/-- The cap condition from positions: if no other port of the row at `v` lies on the arc from the port of `p`
to that of the next passage, going up when `v` is in the prefix and down otherwise, `p` is a cap with
`κ = 1 - [v ∈ X]`. -/
theorem owG_isCap_of_pos {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) (p : (N.orderSweep σ c).Pass)
    (hfree : ∀ q : (N.orderSweep σ c).Pass, q.1.1 = p.1.1 → (q.src = p.dst ∨ q.dst = p.dst) → q ≠ p →
      q ≠ (N.orderSweep σ c).nextPass p →
      ¬ owG_btw (decide (p.dst ∈ N.orderX σ c p.1.1)) (owG_pos p.dst p) (owG_pos p.dst q)
        (owG_pos p.dst ((N.orderSweep σ c).nextPass p))) :
    (N.orderSweep σ c).IsCap (orderBand h) p (!decide (p.dst ∈ N.orderX σ c p.1.1)) := by
  have hp : p.src = p.dst ∨ p.dst = p.dst := Or.inr rfl
  have hp' : ((N.orderSweep σ c).nextPass p).src = p.dst ∨ ((N.orderSweep σ c).nextPass p).dst = p.dst :=
    Or.inl ((N.orderSweep σ c).src_nextPass p)
  have hr' : ((N.orderSweep σ c).nextPass p).1.1 = p.1.1 := rfl
  have hpp' : p ≠ (N.orderSweep σ c).nextPass p := by
    intro he
    have h1 := (N.orderSweep σ c).src_nextPass p
    rw [← he] at h1
    exact p.2 h1
  refine ⟨decide (p.dst ∈ N.orderX σ c p.1.1) ==
    decide ((N.orderSweep σ c).portKey (orderBand h).lane p.dst p <
      (N.orderSweep σ c).portKey (orderBand h).lane p.dst ((N.orderSweep σ c).nextPass p)), ?_, ?_⟩
  · intro q hq hqv hqp hqp'
    have hAB : owG_pos p.dst p ≠ owG_pos p.dst ((N.orderSweep σ c).nextPass p) :=
      fun e => hpp' (owG_pos_inj h hr'.symm hp hp' e)
    have hQA : owG_pos p.dst q ≠ owG_pos p.dst p := fun e => hqp (owG_pos_inj h hq hqv hp e)
    have hQB : owG_pos p.dst q ≠ owG_pos p.dst ((N.orderSweep σ c).nextPass p) :=
      fun e => hqp' (owG_pos_inj h (hq.trans hr'.symm) hqv hp' e)
    exact owG_arc_logic hAB hQA hQB (owG_pos_lt_iff h hr'.symm hp hp') (owG_pos_lt_iff h hr' hp' hp)
      (owG_pos_lt_iff h hq hqv hp) (owG_pos_lt_iff h hq.symm hp hqv)
      (owG_pos_lt_iff h (hq.trans hr'.symm) hqv hp') (owG_pos_lt_iff h (hr'.trans hq.symm) hp' hqv)
      (hfree q hq hqv hqp hqp')
  · show _ = decide (N.orderTauG σ c p.edge.1 p.edge.2 (EdgeSweep.sideGap p.dst p.src (N.orderLane σ c p) _) ≤ _)
    rw [owG_beq_beq, owG_bit h p]

/-- Rotating the map of a range by `a` shifts the argument by `a`, cyclically. -/
theorem owG_rotate_map_range {α : Type*} (f : ℕ → α) (L a : ℕ) :
    ((List.range L).map f).rotate a = (List.range L).map fun d => f ((a + d) % L) := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_rotate, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    rw [Nat.add_comm k a]

/-- The filter of a rotation is a rotation of the filter. -/
theorem owG_filter_rotate {α : Type*} (l : List α) (P : α → Bool) (k : ℕ) :
    List.IsRotated ((l.rotate k).filter P) (l.filter P) := by
  rw [List.rotate_eq_drop_append_take_mod, List.filter_append]
  conv_rhs => rw [← List.take_append_drop (k % l.length) l, List.filter_append]
  exact List.isRotated_append

/-- The filter of a cyclic shift of a range, read from an entry `a % L` whose next entry passing the filter is
`d₁` steps later. -/
theorem owG_split {α : Type*} (f : ℕ → α) (P : α → Bool) {L a d₁ : ℕ} (h1 : 1 ≤ d₁) (h2 : d₁ < L)
    (hP0 : P (f (a % L)) = true) (hP1 : P (f ((a + d₁) % L)) = true)
    (hpause : ∀ d, 1 ≤ d → d < d₁ → P (f ((a + d) % L)) = false) :
    ((List.range L).map fun d => f ((a + d) % L)).filter P =
      f (a % L) :: f ((a + d₁) % L) ::
        ((List.range' (d₁ + 1) (L - d₁ - 1)).map fun d => f ((a + d) % L)).filter P := by
  obtain ⟨k, rfl⟩ : ∃ k, L = d₁ + 1 + k := ⟨L - d₁ - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, d₁ = j + 1 := ⟨d₁ - 1, by omega⟩
  have e1 : List.range (j + 1 + 1 + k) = 0 :: (List.range' 1 j ++ (j + 1) :: List.range' (j + 1 + 1) k) := by
    rw [List.range_eq_range', show j + 1 + 1 + k = (j + (k + 1)) + 1 by omega, List.range'_succ,
      ← List.range'_append_1, List.range'_succ]
    simp only [Nat.zero_add, Nat.add_comm 1 j]
  have e2 : j + 1 + 1 + k - (j + 1) - 1 = k := by omega
  have hnil : ((List.range' 1 j).map fun d => f ((a + d) % (j + 1 + 1 + k))).filter P = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range'_1] at hd
    simp [hpause d hd.1 (by omega)]
  rw [e1, e2, List.map_cons, List.map_append, List.map_cons, List.filter_cons, List.filter_append,
    List.filter_cons, hnil, List.nil_append, Nat.add_zero, if_pos hP0, if_pos hP1]

/-- A `find?` over numbers at most `c`, with default `c`, is at most `c`. -/
theorem owG_getD_le {l : List ℕ} {P : ℕ → Bool} {c : ℕ} (h : ∀ k ∈ l, k ≤ c) : (l.find? P).getD c ≤ c := by
  cases hf : l.find? P with
  | none => simp
  | some k => simpa using h k (List.mem_of_find?_eq_some hf)

/-- Slot `i` of a row with tags `r = (row, tags)` as passage data: the vertex of slot `i`, the vertex of slot
`(i + 1) % row.length`, both read with default `N.v0`, and the tag of slot `i`, read with default `none`. `i` need
not be below `row.length`, and the two vertices need not differ (for the empty row both are `N.v0`). -/
def owG_sd (N : Net n) (r : TRow n) (i : ℕ) : Fin n × Fin n × Option (Tri n) :=
  (r.1.getD i N.v0, r.1.getD ((i + 1) % r.1.length) N.v0, r.2.getD i none)

/-- The passages of a row with tags `r = (row, tags)`: the data `owG_sd N r i` for `i = 0, …, row.length - 1`, in
increasing order of `i`, keeping those whose two vertices differ; `[]` for the empty row. The slot numbers are not
kept. -/
def owG_mv (N : Net n) (r : TRow n) : List (Fin n × Fin n × Option (Tri n)) :=
  ((List.range r.1.length).map (owG_sd N r)).filter fun d => decide (d.1 ≠ d.2.1)

/-- The position at `v` of passage data `d = (a, b, g)`: with `x = b` if `a = v` and `x = a` otherwise, twice
`N.nbrPos v x` (the degree of `v` when `x` is not found around `v`), plus 1 if `g = some (N.faceOf v x)`, and plus 0
otherwise, `g = none` included (`faceOf` is `(v, v, v)` when no face has the directed edge `v → x`). `v` need not be
`a` or `b`. -/
def owG_dpos (N : Net n) (v : Fin n) (d : Fin n × Fin n × Option (Tri n)) : ℕ :=
  2 * N.nbrPos v (if d.1 = v then d.2.1 else d.1) +
    if d.2.2 = some (N.faceOf v (if d.1 = v then d.2.1 else d.1)) then 1 else 0

/-- The free-arc condition on a list `L` of passage data, read cyclically: for every rotation `μ :: μ' :: rest` of
`L`, with `v` the second vertex of `μ`, no `ν` in `rest` whose first or second vertex is `v` has `owG_dpos N v ν`
strictly inside the arc from `owG_dpos N v μ` to `owG_dpos N v μ'` (`owG_btw`), going up if `v ∈ X` and down
otherwise. Nothing is asserted of `ν` without an end at `v`, nor that `μ'` has an end at `v`; vacuous when `L` has
fewer than three entries. -/
def owG_Free (N : Net n) (X : Finset (Fin n)) (L : List (Fin n × Fin n × Option (Tri n))) : Prop :=
  ∀ μ μ' rest, List.IsRotated (μ :: μ' :: rest) L → ∀ ν ∈ rest, (ν.1 = μ.2.1 ∨ ν.2.1 = μ.2.1) →
    ¬ owG_btw (decide (μ.2.1 ∈ X)) (owG_dpos N μ.2.1 μ) (owG_dpos N μ.2.1 ν) (owG_dpos N μ.2.1 μ')

/-- The arc condition is invariant under rotation. -/
theorem owG_free_rot {X : Finset (Fin n)} {L L' : List (Fin n × Fin n × Option (Tri n))}
    (h : owG_Free N X L) (hr : List.IsRotated L L') : owG_Free N X L' :=
  fun μ μ' rest h' => h μ μ' rest (h'.trans hr.symm)

/-- The arc condition at a passage of the movie from the arc condition of its frame. -/
theorem owG_hfree {σ : Order n} {c : ℕ} (p : (N.orderSweep σ c).Pass)
    (hlen : (N.frameAt σ c p.1.1).row.length = c)
    (hfr : owG_Free N (N.orderX σ c p.1.1)
      (owG_mv N ((N.frameAt σ c p.1.1).row, (N.frameAt σ c p.1.1).tag))) :
    ∀ q : (N.orderSweep σ c).Pass, q.1.1 = p.1.1 → (q.src = p.dst ∨ q.dst = p.dst) → q ≠ p →
      q ≠ (N.orderSweep σ c).nextPass p →
      ¬ owG_btw (decide (p.dst ∈ N.orderX σ c p.1.1)) (owG_pos p.dst p) (owG_pos p.dst q)
        (owG_pos p.dst ((N.orderSweep σ c).nextPass p)) := by
  intro q hq hqv hqp hqp'
  have hc : 0 < c := Nat.zero_lt_of_lt p.1.2.isLt
  have hsd : ∀ s : (N.orderSweep σ c).Pass, s.1.1 = p.1.1 →
      owG_sd N ((N.frameAt σ c p.1.1).row, (N.frameAt σ c p.1.1).tag) s.1.2 =
        (s.src, s.dst, N.orderTag σ c s.1.1 s.1.2) := by
    intro s hs
    have e : ((s.1.1 : Fin _) : ℕ) = (p.1.1 : ℕ) := congrArg Fin.val hs
    show _ = ((N.frameAt σ c s.1.1).row.getD s.1.2 N.v0,
      (N.frameAt σ c s.1.1).row.getD ((s.1.2 + 1) % c) N.v0, (N.frameAt σ c s.1.1).tag.getD s.1.2 none)
    rw [e]
    simp only [owG_sd, hlen]
  have hslot : ∀ (k : ℕ) (hk : k < c),
      (owG_sd N ((N.frameAt σ c p.1.1).row, (N.frameAt σ c p.1.1).tag) k).1 =
        (N.orderSweep σ c).row p.1.1 ⟨k, hk⟩ ∧
      (owG_sd N ((N.frameAt σ c p.1.1).row, (N.frameAt σ c p.1.1).tag) k).2.1 =
        (N.orderSweep σ c).row p.1.1 (next ⟨k, hk⟩) := by
    intro k hk
    simp only [owG_sd, hlen]
    exact ⟨rfl, rfl⟩
  have hle : (N.orderSweep σ c).nextOffset p ≤ c := by
    unfold EdgeSweep.nextOffset
    exact owG_getD_le fun k hk => by rw [List.mem_range'_1] at hk; omega
  have hoff1 := ((N.orderSweep σ c).nextOffset_spec p).1
  have hoff2 : (N.orderSweep σ c).nextOffset p < c := by
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      have h1 := (N.orderSweep σ c).src_nextPass p
      have h2 : ((N.orderSweep σ c).nextPass p).src = p.src := by
        show (N.orderSweep σ c).row p.1.1 (EdgeSweep.slotAdd p.1.2 ((N.orderSweep σ c).nextOffset p)) =
          (N.orderSweep σ c).row p.1.1 p.1.2
        rw [h, EdgeSweep.slotAdd_self]
      exact p.2 (h2.symm.trans h1)
  have hmv : owG_mv N ((N.frameAt σ c p.1.1).row, (N.frameAt σ c p.1.1).tag) =
      ((List.range c).map (owG_sd N ((N.frameAt σ c p.1.1).row, (N.frameAt σ c p.1.1).tag))).filter
        fun d => decide (d.1 ≠ d.2.1) := by
    show ((List.range (N.frameAt σ c p.1.1).row.length).map _).filter _ = _
    rw [hlen]
  have hpi : (p.1.2 : ℕ) % c = p.1.2 := Nat.mod_eq_of_lt p.1.2.isLt
  have hnext : ((N.orderSweep σ c).nextPass p).1.2 =
      ⟨((p.1.2 : ℕ) + (N.orderSweep σ c).nextOffset p) % c, Nat.mod_lt _ hc⟩ := rfl
  have hspl := owG_split (owG_sd N ((N.frameAt σ c p.1.1).row, (N.frameAt σ c p.1.1).tag))
    (fun d => decide (d.1 ≠ d.2.1)) (a := p.1.2) hoff1 hoff2
    (by
      rw [hpi, hsd p rfl]
      exact decide_eq_true p.2)
    (by
      have := hsd ((N.orderSweep σ c).nextPass p) rfl
      rw [hnext] at this
      rw [this]
      exact decide_eq_true ((N.orderSweep σ c).nextPass p).2)
    (by
      intro d hd1 hd2
      obtain ⟨e1, e2⟩ := hslot (((p.1.2 : ℕ) + d) % c) (Nat.mod_lt _ hc)
      have hp := ((N.orderSweep σ c).nextOffset_spec p).2 d hd1 hd2
      simp only [decide_eq_false_iff_not, not_not]
      rw [e1, e2]
      exact hp)
  rw [hpi] at hspl
  have hrot := owG_filter_rotate ((List.range c).map
    (owG_sd N ((N.frameAt σ c p.1.1).row, (N.frameAt σ c p.1.1).tag))) (fun d => decide (d.1 ≠ d.2.1)) p.1.2
  rw [owG_rotate_map_range, hspl, ← hmv] at hrot
  have hmem : owG_sd N ((N.frameAt σ c p.1.1).row, (N.frameAt σ c p.1.1).tag) q.1.2 ∈
      ((List.range' ((N.orderSweep σ c).nextOffset p + 1) (c - (N.orderSweep σ c).nextOffset p - 1)).map
        fun d => owG_sd N ((N.frameAt σ c p.1.1).row, (N.frameAt σ c p.1.1).tag)
          (((p.1.2 : ℕ) + d) % c)).filter fun d => decide (d.1 ≠ d.2.1) := by
    rw [List.mem_filter]
    refine ⟨List.mem_map.mpr ⟨((q.1.2 : ℕ) + c - p.1.2) % c, ?_, ?_⟩, ?_⟩
    · rw [List.mem_range'_1]
      have hq2 := q.1.2.isLt
      have hp2 := p.1.2.isLt
      have hne : (q.1.2 : ℕ) ≠ p.1.2 := by
        intro e
        exact hqp (Subtype.ext (Prod.ext hq (Fin.ext e)))
      have hne' : (q.1.2 : ℕ) ≠ ((p.1.2 : ℕ) + (N.orderSweep σ c).nextOffset p) % c := by
        intro e
        exact hqp' (Subtype.ext (Prod.ext hq (by rw [hnext]; exact Fin.ext e)))
      have hnp : ∀ d, 1 ≤ d → d < (N.orderSweep σ c).nextOffset p → (q.1.2 : ℕ) ≠ ((p.1.2 : ℕ) + d) % c := by
        intro d hd1 hd2 e
        have hp := ((N.orderSweep σ c).nextOffset_spec p).2 d hd1 hd2
        apply q.2
        have e' : q.1.2 = EdgeSweep.slotAdd p.1.2 d := Fin.ext e
        rw [hq, e']
        exact hp
      -- the offset of q from p
      rcases Nat.lt_or_ge (q.1.2 : ℕ) p.1.2 with hlt | hge
      · have hv : ((q.1.2 : ℕ) + c - p.1.2) % c = (q.1.2 : ℕ) + c - p.1.2 := Nat.mod_eq_of_lt (by omega)
        rw [hv]
        have hx : ∀ d, d < c → (p.1.2 + d) % c = (q.1.2 : ℕ) → d = (q.1.2 : ℕ) + c - p.1.2 := by
          intro d hd e
          rcases Nat.lt_or_ge (p.1.2 + d) c with h' | h'
          · rw [Nat.mod_eq_of_lt h'] at e
            omega
          · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at e
            omega
        refine ⟨?_, by omega⟩
        by_contra hcon
        replace hcon := Nat.not_le.mp hcon
        rcases Nat.lt_or_ge ((q.1.2 : ℕ) + c - p.1.2) 1 with h0 | h0
        · omega
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hcon) with h3 | h3
        · exact hnp _ h0 h3 (by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega)
        · exact hne' (by
            rw [← h3, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega)
      · have hv : ((q.1.2 : ℕ) + c - p.1.2) % c = (q.1.2 : ℕ) - p.1.2 := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hv]
        refine ⟨?_, by omega⟩
        by_contra hcon
        replace hcon := Nat.not_le.mp hcon
        rcases Nat.lt_or_ge ((q.1.2 : ℕ) - p.1.2) 1 with h0 | h0
        · exact hne (by omega)
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hcon) with h3 | h3
        · exact hnp _ h0 h3 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        · exact hne' (by rw [← h3, Nat.mod_eq_of_lt (by omega)]; omega)
    · congr 1
      have hq2 := q.1.2.isLt
      have hp2 := p.1.2.isLt
      rcases Nat.lt_or_ge (q.1.2 : ℕ) p.1.2 with hlt | hge
      · rw [Nat.mod_eq_of_lt (show (q.1.2 : ℕ) + c - p.1.2 < c by omega)]
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_sub_mod (show c ≤ (q.1.2 : ℕ) + c - p.1.2 by omega),
          Nat.mod_eq_of_lt (show (q.1.2 : ℕ) + c - p.1.2 - c < c by omega)]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
    · rw [hsd q hq]
      exact decide_eq_true q.2
  have key := hfr _ _ _ hrot _ hmem
  rw [hsd p rfl, hsd q hq] at key
  have hn := hsd ((N.orderSweep σ c).nextPass p) rfl
  rw [hnext] at hn
  rw [hn] at key
  exact key hqv

/-- The arithmetic of an arc of ports: with spokes `P₁, P₁ + 1, …, P₁ + d - 1` modulo `deg`, a port `lo` just
below spoke `P₁` and a port `hi` just above spoke `P₁ + d - 1`, a port `2 w + b` on another spoke `w` is not on the
arc from `lo` up to `hi`. -/
theorem owG_arc_core {deg P₁ d lo hi w b : ℕ} (hP : P₁ < deg) (hd : 1 ≤ d) (hw : w < deg) (hb : b ≤ 1)
    (hlo : lo = 2 * ((P₁ + deg - 1) % deg) + 1 ∨ lo = 2 * P₁)
    (hhi : hi = 2 * ((P₁ + d - 1) % deg) + 1 ∨ hi = 2 * (((P₁ + d - 1) % deg + 1) % deg))
    (hsp : ∀ i, i < d → w ≠ (P₁ + i) % deg) :
    ¬ owG_btw true lo (2 * w + b) hi := by
  have hdeg : 0 < deg := by omega
  have hk : (P₁ + (w + deg - P₁) % deg) % deg = w := by
    rw [Nat.add_mod_mod, show P₁ + (w + deg - P₁) = w + deg by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hw]
  have hge : d ≤ (w + deg - P₁) % deg := by
    by_contra hlt
    exact hsp _ (by omega) hk.symm
  have hlt : (w + deg - P₁) % deg < deg := Nat.mod_lt _ hdeg
  have e1 : (P₁ = 0 ∧ (P₁ + deg - 1) % deg = deg - 1) ∨ (1 ≤ P₁ ∧ (P₁ + deg - 1) % deg = P₁ - 1) := by
    rcases Nat.eq_zero_or_pos P₁ with h | h
    · exact Or.inl ⟨h, by rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]⟩
    · exact Or.inr ⟨h, by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega⟩
  have e2 : (P₁ + d - 1 < deg ∧ (P₁ + d - 1) % deg = P₁ + d - 1) ∨
      (deg ≤ P₁ + d - 1 ∧ (P₁ + d - 1) % deg = P₁ + d - 1 - deg) := by
    rcases Nat.lt_or_ge (P₁ + d - 1) deg with h | h
    · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
    · exact Or.inr ⟨h, by rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]⟩
  have e3 : ((P₁ + d - 1) % deg + 1 < deg ∧ ((P₁ + d - 1) % deg + 1) % deg = (P₁ + d - 1) % deg + 1) ∨
      ((P₁ + d - 1) % deg + 1 = deg ∧ ((P₁ + d - 1) % deg + 1) % deg = 0) := by
    have := Nat.mod_lt (P₁ + d - 1) hdeg
    rcases Nat.lt_or_ge ((P₁ + d - 1) % deg + 1) deg with h | h
    · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
    · refine Or.inr ⟨by omega, ?_⟩
      rw [show (P₁ + d - 1) % deg + 1 = deg by omega, Nat.mod_self]
  have e4 : (w + deg - P₁ < deg ∧ (w + deg - P₁) % deg = w + deg - P₁) ∨
      (deg ≤ w + deg - P₁ ∧ (w + deg - P₁) % deg = w + deg - P₁ - deg) := by
    rcases Nat.lt_or_ge (w + deg - P₁) deg with h | h
    · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
    · exact Or.inr ⟨h, by rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]⟩
  clear hk hsp
  generalize (P₁ + deg - 1) % deg = A at *
  generalize ((P₁ + d - 1) % deg + 1) % deg = C at *
  generalize (P₁ + d - 1) % deg = B at *
  generalize (w + deg - P₁) % deg = O at *
  unfold owG_btw
  simp only [if_true]
  omega

/-- `k` from `(k + 1) mod deg`. -/
theorem owG_pred {k P deg : ℕ} (hk : k < deg) (h : P = (k + 1) % deg) : k = (P + deg - 1) % deg := by
  rcases Nat.lt_or_ge (k + 1) deg with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h
    rw [h, show k + 1 + deg - 1 = k + deg by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · rw [show k + 1 = deg by omega, Nat.mod_self] at h
    rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

/-- A shift by `0 < k < m` changes the residue modulo `m`. -/
theorem owG_mod_ne {x k m : ℕ} (hk : 0 < k) (hkm : k < m) : (x + k) % m ≠ x % m := by
  intro h
  have h1 := Nat.mod_add_div (x + k) m
  have h2 := Nat.mod_add_div x m
  have hd : (x + k) / m = x / m ∨ (x + k) / m = x / m + 1 := by
    have : (x + k) / m ≤ (x + m) / m := Nat.div_le_div_right (by omega)
    rw [Nat.add_div_right _ (by omega)] at this
    have : x / m ≤ (x + k) / m := Nat.div_le_div_right (by omega)
    omega
  rcases hd with hd | hd
  · rw [hd] at h1
    omega
  · rw [hd, Nat.mul_add, Nat.mul_one] at h1
    omega

theorem owG_getD_eq {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- Ring edge `i` of `X`, the index read modulo the length `len` of `N.ring X`: entry `i % len` of `N.ring X`, and
`(N.v0, N.v0)` when the ring is empty. -/
def owG_e (N : Net n) (X : Finset (Fin n)) (i : ℕ) : Fin n × Fin n :=
  (N.ring X).getD (i % (N.ring X).length) (N.v0, N.v0)

/-- Letter `i` of the word of the state `Z` on the ring of `X`: for `(x, y) = owG_e N X i`, `y` if `upair x y ∈ Z`
and `x` otherwise. For a ring of length `len > 0` this is entry `i % len` of `N.ringWord X Z`; for the empty ring
it is `N.v0`. -/
def owG_w (N : Net n) (X : Finset (Fin n)) (Z : Finset (Fin n × Fin n)) (i : ℕ) : Fin n :=
  if upair (owG_e N X i).1 (owG_e N X i).2 ∈ Z then (owG_e N X i).2 else (owG_e N X i).1

theorem owG_e_get {X : Finset (Fin n)} (hX : N.Good X) (i : ℕ) :
    owG_e N X i = (N.ring X)[i % (N.ring X).length]'(Nat.mod_lt _ (by have := (N.ring_cycle hX).2.1; omega)) := by
  unfold owG_e
  exact owG_getD_eq _ _ _ _

theorem owG_e_mem {X : Finset (Fin n)} (hX : N.Good X) (i : ℕ) :
    (owG_e N X i).1 ∈ X ∧ (owG_e N X i).2 ∉ X ∧ owG_e N X i ∈ dirEdges N.faces := by
  have h : owG_e N X i ∈ N.cutList X := by
    rw [owG_e_get hX]
    exact (N.ring_cycle hX).1.subset (List.getElem_mem _)
  exact N.mem_cutList.mp h

theorem owG_e_succ {X : Finset (Fin n)} (hX : N.Good X) (i : ℕ) :
    N.ringSucc X (owG_e N X i) = owG_e N X (i + 1) := by
  have hm := (N.ring_cycle hX).2.1
  rw [owG_e_get hX, owG_e_get hX, (N.ring_cycle hX).2.2 _ (Nat.mod_lt _ (by omega))]
  congr 1
  rw [Nat.mod_add_mod]

theorem owG_e_inj {X : Finset (Fin n)} (hX : N.Good X) {i j : ℕ} (h : owG_e N X i = owG_e N X j) :
    i % (N.ring X).length = j % (N.ring X).length := by
  have hnd : (N.ring X).Nodup := (N.ring_cycle hX).1.nodup_iff.mpr (N.cutList_nodup X)
  rw [owG_e_get hX, owG_e_get hX] at h
  exact (hnd.getElem_inj_iff).mp h

/-- One step along the ring: the face of ring edge `i` is `x → y → y'` when the step keeps `x` (and then
`x' = x`), and `x → y → x'` when it keeps `y` (and then `y' = y`). -/
theorem owG_pivot {X : Finset (Fin n)} (hX : N.Good X) {i : ℕ} {x y x' y' : Fin n}
    (he : owG_e N X i = (x, y)) (he' : owG_e N X (i + 1) = (x', y')) :
    N.faceOf x y ∈ N.faces ∧ (x, y) ∈ (N.faceOf x y).dirEdges ∧ x ∈ X ∧ y ∉ X ∧ x' ∈ X ∧ y' ∉ X ∧
      ((x' = x ∧ (y, y') ∈ (N.faceOf x y).dirEdges ∧ (y', x) ∈ (N.faceOf x y).dirEdges) ∨
        (y' = y ∧ (y, x') ∈ (N.faceOf x y).dirEdges ∧ (x', x) ∈ (N.faceOf x y).dirEdges)) := by
  obtain ⟨hx, hy, hxy⟩ := owG_e_mem hX i
  obtain ⟨hx', hy', -⟩ := owG_e_mem hX (i + 1)
  rw [he] at hx hy hxy
  rw [he'] at hx' hy'
  obtain ⟨hf, hfe⟩ := N.faceOf_spec hxy
  obtain ⟨z, -, h2, h3, hs⟩ := N.ringSucc_spec hx hy hxy
  have hsucc := owG_e_succ hX i
  rw [he, he', hs] at hsucc
  refine ⟨hf, hfe, hx, hy, hx', hy', ?_⟩
  by_cases hz : z ∈ X
  · rw [if_pos hz] at hsucc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsucc
    exact Or.inr ⟨rfl, h2, h3⟩
  · rw [if_neg hz] at hsucc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsucc
    exact Or.inl ⟨rfl, h2, h3⟩

theorem owG_w_eq {X : Finset (Fin n)} {Z : Finset (Fin n × Fin n)} {i : ℕ} {x y : Fin n}
    (he : owG_e N X i = (x, y)) : owG_w N X Z i = x ∨ owG_w N X Z i = y := by
  unfold owG_w
  rw [he]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- A passage of the word between `v ∈ X` and `w ∉ X` runs along ring edge `b` or `b + 1`. -/
theorem owG_cutmove {X : Finset (Fin n)} (hX : N.Good X) (Z : Finset (Fin n × Fin n)) (b : ℕ) {v w : Fin n}
    (hv : v ∈ X) (hw : w ∉ X)
    (h : (owG_w N X Z b = v ∧ owG_w N X Z (b + 1) = w) ∨ (owG_w N X Z b = w ∧ owG_w N X Z (b + 1) = v)) :
    owG_e N X b = (v, w) ∨ owG_e N X (b + 1) = (v, w) := by
  rcases he : owG_e N X b with ⟨x, y⟩
  rcases he' : owG_e N X (b + 1) with ⟨x', y'⟩
  obtain ⟨-, -, hx, hy, hx', hy', hc⟩ := owG_pivot hX he he'
  have h1 := owG_w_eq (Z := Z) he
  have h2 := owG_w_eq (Z := Z) he'
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hxv : x = v := by
      rcases h1 with h1 | h1
      · exact h1.symm.trans ha
      · rw [h1] at ha; exact absurd (ha ▸ hv) hy
    have hyw : y' = w := by
      rcases h2 with h2 | h2
      · rw [h2] at hb; exact absurd (hb ▸ hx') hw
      · exact h2.symm.trans hb
    subst hxv hyw
    rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
  · have hyw : y = w := by
      rcases h1 with h1 | h1
      · rw [h1] at ha; exact absurd (ha ▸ hx) hw
      · exact h1.symm.trans ha
    have hxv : x' = v := by
      rcases h2 with h2 | h2
      · exact h2.symm.trans hb
      · rw [h2] at hb; exact absurd (hb ▸ hv) hy'
    subst hxv hyw
    rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Consecutive distinct letters of a word are joined by a directed edge of the net. -/
theorem owG_w_adj {X : Finset (Fin n)} (hX : N.Good X) (Z : Finset (Fin n × Fin n)) (b : ℕ)
    (h : owG_w N X Z b ≠ owG_w N X Z (b + 1)) : (owG_w N X Z b, owG_w N X Z (b + 1)) ∈ dirEdges N.faces := by
  rcases he : owG_e N X b with ⟨x, y⟩
  rcases he' : owG_e N X (b + 1) with ⟨x', y'⟩
  obtain ⟨hf, -, -, -, -, -, hc⟩ := owG_pivot hX he he'
  have hm : ∀ {s t : Fin n}, (s, t) ∈ (N.faceOf x y).dirEdges → (s, t) ∈ dirEdges N.faces :=
    fun hst => N.mem_dirEdges_of_mem_face hf hst
  have hm' : ∀ {s t : Fin n}, (t, s) ∈ (N.faceOf x y).dirEdges → (s, t) ∈ dirEdges N.faces :=
    fun hst => N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hf hst)
  have hxy : (x, y) ∈ (N.faceOf x y).dirEdges := (owG_pivot hX he he').2.1
  rcases owG_w_eq (Z := Z) he with h1 | h1 <;> rcases owG_w_eq (Z := Z) he' with h2 | h2 <;>
    rw [h1, h2] at h ⊢ <;> rcases hc with ⟨rfl, h3, h4⟩ | ⟨rfl, h3, h4⟩ <;>
    first
    | exact absurd rfl h
    | exact hm hxy
    | exact hm' hxy
    | exact hm h3
    | exact hm' h3
    | exact hm h4
    | exact hm' h4

/-- The position bit of a passage along `v → w` tagged with the face on its left. -/
theorem owG_bit_one {g : Tri n} (hg : g ∈ N.faces) {v w : Fin n} (h : (v, w) ∈ g.dirEdges) :
    (if some g = some (N.faceOf v w) then 1 else 0) = 1 := by
  rw [N.faceOf_eq_of_mem hg h, if_pos rfl]

/-- The position bit of a passage along `v → w` tagged with the face on its right. -/
theorem owG_bit_zero {g : Tri n} (hg : g ∈ N.faces) {v w : Fin n} (h : (w, v) ∈ g.dirEdges) :
    (if some g = some (N.faceOf v w) then 1 else 0) = 0 := by
  have h1 : (v, w) ∈ dirEdges N.faces := N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hg h)
  have h2 := N.faceOf_ne_swap h1
  rw [N.faceOf_eq_of_mem hg h] at h2
  rw [if_neg]
  intro e
  exact h2 (Option.some.inj e).symm

theorem owG_dpos_src (v t : Fin n) (tg : Option (Tri n)) :
    owG_dpos N v (v, t, tg) = 2 * N.nbrPos v t + if tg = some (N.faceOf v t) then 1 else 0 := by
  simp only [owG_dpos, if_true]

theorem owG_dpos_dst {s v : Fin n} (h : s ≠ v) (tg : Option (Tri n)) :
    owG_dpos N v (s, v, tg) = 2 * N.nbrPos v s + if tg = some (N.faceOf v s) then 1 else 0 := by
  simp only [owG_dpos, if_neg h]

/-- Positions around `v` step by one along the link. -/
theorem owG_link {g : Tri n} (hg : g ∈ N.faces) {v a b : Fin n} (h1 : (v, a) ∈ g.dirEdges)
    (h2 : (a, b) ∈ g.dirEdges) : N.nbrPos v b = (N.nbrPos v a + 1) % (linkOf N.faces v).length := by
  have hs := N.succAt_eq_of_mem (N.mem_linkOf_of_face hg h1 h2)
  rw [← hs]
  exact N.nbrPos_succAt (N.mem_dirEdges_of_mem_face hg h1)

theorem owG_ne_of_mem {g : Tri n} (hg : g ∈ N.faces) {a b : Fin n} (h : (a, b) ∈ g.dirEdges) : a ≠ b :=
  Tri.ne_of_mem_dirEdges (N.distinct g hg) h

theorem owG_btw_false (A Q B : ℕ) : owG_btw false A Q B ↔ owG_btw true B Q A := by
  unfold owG_btw
  simp only [Bool.false_eq_true, if_false, if_true]

theorem owG_ite_le (p : Prop) [Decidable p] : (if p then 1 else 0) ≤ 1 := by
  split <;> omega

/-- The position at `v` of a passage with an end at `v`: twice the position of its other end, plus a bit. -/
theorem owG_dpos_touch {v s t : Fin n} (tg : Option (Tri n)) (hst : s ≠ t) (h : s = v ∨ t = v) :
    ∃ w bt, owG_dpos N v (s, t, tg) = 2 * N.nbrPos v w + bt ∧ bt ≤ 1 ∧ ((s = v ∧ t = w) ∨ (s = w ∧ t = v)) := by
  rcases h with rfl | rfl
  · exact ⟨t, _, owG_dpos_src s t tg, owG_ite_le _, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨s, _, owG_dpos_dst hst tg, owG_ite_le _, Or.inr ⟨rfl, rfl⟩⟩

/-- The port at `v ∈ X` of the passage of a ring word arriving at `v` from slot `a`. -/
theorem owG_lo_up {X : Finset (Fin n)} (hX : N.Good X) (Z : Finset (Fin n × Fin n)) {a : ℕ} {v : Fin n}
    (hx' : (owG_e N X (a + 1)).1 = v) (hsv : owG_w N X Z a ≠ v) :
    owG_dpos N v (owG_w N X Z a, v, some (N.faceOf (owG_e N X a).1 (owG_e N X a).2)) =
        2 * ((N.nbrPos v (owG_e N X (a + 1)).2 + (linkOf N.faces v).length - 1) %
          (linkOf N.faces v).length) + 1 ∨
      owG_dpos N v (owG_w N X Z a, v, some (N.faceOf (owG_e N X a).1 (owG_e N X a).2)) =
        2 * N.nbrPos v (owG_e N X (a + 1)).2 := by
  rcases he : owG_e N X a with ⟨x, y⟩
  rcases he' : owG_e N X (a + 1) with ⟨x', y'⟩
  rw [he'] at hx'
  have hs := owG_w_eq (Z := Z) he
  generalize owG_w N X Z a = s at hs hsv ⊢
  dsimp only at hx' ⊢
  obtain ⟨hf, hxy, -, -, -, -, hc⟩ := owG_pivot hX he he'
  subst hx'
  rw [owG_dpos_dst hsv]
  rcases hc with ⟨hxx, h3, h4⟩ | ⟨hyy, h3, h4⟩
  · subst hxx
    obtain rfl : s = y := hs.resolve_left hsv
    left
    rw [owG_bit_one hf hxy, owG_pred (N.nbrPos_lt (N.mem_dirEdges_of_mem_face hf hxy)) (owG_link hf hxy h3)]
  · subst hyy
    rcases hs with rfl | rfl
    · left
      rw [owG_bit_one hf h4, owG_pred (N.nbrPos_lt (N.mem_dirEdges_of_mem_face hf h4)) (owG_link hf h4 hxy)]
    · right
      rw [owG_bit_zero hf h3, Nat.add_zero]

/-- The port at `v ∈ X` of the passage of a ring word leaving `v` from slot `b`. -/
theorem owG_hi_up {X : Finset (Fin n)} (hX : N.Good X) (Z : Finset (Fin n × Fin n)) {b : ℕ} {v : Fin n}
    (hx : (owG_e N X b).1 = v) (htv : owG_w N X Z (b + 1) ≠ v) :
    owG_dpos N v (v, owG_w N X Z (b + 1), some (N.faceOf (owG_e N X b).1 (owG_e N X b).2)) =
        2 * N.nbrPos v (owG_e N X b).2 + 1 ∨
      owG_dpos N v (v, owG_w N X Z (b + 1), some (N.faceOf (owG_e N X b).1 (owG_e N X b).2)) =
        2 * ((N.nbrPos v (owG_e N X b).2 + 1) % (linkOf N.faces v).length) := by
  rcases he : owG_e N X b with ⟨x, y⟩
  rcases he' : owG_e N X (b + 1) with ⟨x', y'⟩
  rw [he] at hx
  have ht := owG_w_eq (Z := Z) he'
  generalize owG_w N X Z (b + 1) = t at ht htv ⊢
  dsimp only at hx ⊢
  obtain ⟨hf, hxy, -, -, -, -, hc⟩ := owG_pivot hX he he'
  subst hx
  rw [owG_dpos_src]
  rcases hc with ⟨hxx, h3, h4⟩ | ⟨hyy, h3, h4⟩
  · subst hxx
    obtain rfl : t = y' := ht.resolve_left htv
    right
    rw [owG_bit_zero hf h4, owG_link hf hxy h3, Nat.add_zero]
  · subst hyy
    rcases ht with rfl | rfl
    · right
      rw [owG_bit_zero hf h4, owG_link hf hxy h3, Nat.add_zero]
    · left
      rw [owG_bit_one hf hxy]

/-- The port at `v ∉ X` of the passage of a ring word leaving `v` from slot `b`. -/
theorem owG_lo_down {X : Finset (Fin n)} (hX : N.Good X) (Z : Finset (Fin n × Fin n)) {b : ℕ} {v : Fin n}
    (hy : (owG_e N X b).2 = v) (htv : owG_w N X Z (b + 1) ≠ v) :
    owG_dpos N v (v, owG_w N X Z (b + 1), some (N.faceOf (owG_e N X b).1 (owG_e N X b).2)) =
        2 * ((N.nbrPos v (owG_e N X b).1 + (linkOf N.faces v).length - 1) % (linkOf N.faces v).length) + 1 ∨
      owG_dpos N v (v, owG_w N X Z (b + 1), some (N.faceOf (owG_e N X b).1 (owG_e N X b).2)) =
        2 * N.nbrPos v (owG_e N X b).1 := by
  rcases he : owG_e N X b with ⟨x, y⟩
  rcases he' : owG_e N X (b + 1) with ⟨x', y'⟩
  rw [he] at hy
  have ht := owG_w_eq (Z := Z) he'
  generalize owG_w N X Z (b + 1) = t at ht htv ⊢
  dsimp only at hy ⊢
  obtain ⟨hf, hxy, -, -, -, -, hc⟩ := owG_pivot hX he he'
  subst hy
  rw [owG_dpos_src]
  rcases hc with ⟨hxx, h3, h4⟩ | ⟨hyy, h3, h4⟩
  · subst hxx
    rcases ht with rfl | rfl
    · right
      rw [owG_bit_zero hf hxy, Nat.add_zero]
    · left
      rw [owG_bit_one hf h3, owG_pred (N.nbrPos_lt (N.mem_dirEdges_of_mem_face hf h3)) (owG_link hf h3 h4)]
  · subst hyy
    obtain rfl : t = x' := ht.resolve_right htv
    left
    rw [owG_bit_one hf h3, owG_pred (N.nbrPos_lt (N.mem_dirEdges_of_mem_face hf h3)) (owG_link hf h3 h4)]

/-- The port at `v ∉ X` of the passage of a ring word arriving at `v` from slot `a`. -/
theorem owG_hi_down {X : Finset (Fin n)} (hX : N.Good X) (Z : Finset (Fin n × Fin n)) {a : ℕ} {v : Fin n}
    (hy' : (owG_e N X (a + 1)).2 = v) (hsv : owG_w N X Z a ≠ v) :
    owG_dpos N v (owG_w N X Z a, v, some (N.faceOf (owG_e N X a).1 (owG_e N X a).2)) =
        2 * N.nbrPos v (owG_e N X (a + 1)).1 + 1 ∨
      owG_dpos N v (owG_w N X Z a, v, some (N.faceOf (owG_e N X a).1 (owG_e N X a).2)) =
        2 * ((N.nbrPos v (owG_e N X (a + 1)).1 + 1) % (linkOf N.faces v).length) := by
  rcases he : owG_e N X a with ⟨x, y⟩
  rcases he' : owG_e N X (a + 1) with ⟨x', y'⟩
  rw [he'] at hy'
  have hs := owG_w_eq (Z := Z) he
  generalize owG_w N X Z a = s at hs hsv ⊢
  dsimp only at hy' ⊢
  obtain ⟨hf, hxy, -, -, -, -, hc⟩ := owG_pivot hX he he'
  subst hy'
  rw [owG_dpos_dst hsv]
  rcases hc with ⟨hxx, h3, h4⟩ | ⟨hyy, h3, h4⟩
  · subst hxx
    rcases hs with rfl | rfl
    · left
      rw [owG_bit_one hf h4]
    · right
      rw [owG_bit_zero hf h3, owG_link hf h4 hxy, Nat.add_zero]
  · subst hyy
    obtain rfl : s = x := hs.resolve_right hsv
    right
    rw [owG_bit_zero hf hxy, owG_link hf h3 h4, Nat.add_zero]

/-- The free arc of a ring word at a vertex of `X`. -/
theorem owG_word_up {X : Finset (Fin n)} (hX : N.Good X) (Z : Finset (Fin n × Fin n)) {a d₁ d : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁d : d₁ < d) (hdm : d < (N.ring X).length)
    (hmA : owG_w N X Z a ≠ owG_w N X Z (a + 1))
    (hmB : owG_w N X Z (a + d₁) ≠ owG_w N X Z (a + d₁ + 1))
    (hpause : ∀ j, 1 ≤ j → j < d₁ → owG_w N X Z (a + j) = owG_w N X Z (a + j + 1))
    (hmC : owG_w N X Z (a + d) ≠ owG_w N X Z (a + d + 1))
    (htouch : owG_w N X Z (a + d) = owG_w N X Z (a + 1) ∨ owG_w N X Z (a + d + 1) = owG_w N X Z (a + 1))
    (hv : owG_w N X Z (a + 1) ∈ X) :
    ¬ owG_btw true
      (owG_dpos N (owG_w N X Z (a + 1))
        (owG_w N X Z a, owG_w N X Z (a + 1), some (N.faceOf (owG_e N X a).1 (owG_e N X a).2)))
      (owG_dpos N (owG_w N X Z (a + 1)) (owG_w N X Z (a + d), owG_w N X Z (a + d + 1),
        some (N.faceOf (owG_e N X (a + d)).1 (owG_e N X (a + d)).2)))
      (owG_dpos N (owG_w N X Z (a + 1)) (owG_w N X Z (a + d₁), owG_w N X Z (a + d₁ + 1),
        some (N.faceOf (owG_e N X (a + d₁)).1 (owG_e N X (a + d₁)).2))) := by
  generalize hvdef : owG_w N X Z (a + 1) = v at *
  have hrun : ∀ j, 1 ≤ j → j ≤ d₁ → owG_w N X Z (a + j) = v := by
    intro j hj1 hj2
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact hvdef
      · rw [← ih hj (by omega)]
        exact (hpause j hj (by omega)).symm
  have hxrun : ∀ j, 1 ≤ j → j ≤ d₁ → (owG_e N X (a + j)).1 = v := by
    intro j hj1 hj2
    have hy := (owG_e_mem hX (a + j)).2.1
    rcases owG_w_eq (Z := Z)
      (rfl : owG_e N X (a + j) = ((owG_e N X (a + j)).1, (owG_e N X (a + j)).2)) with h | h
    · exact h.symm.trans (hrun j hj1 hj2)
    · rw [hrun j hj1 hj2] at h
      exact absurd (h ▸ hv) hy
  have hdir : ∀ j, 1 ≤ j → j ≤ d₁ → (v, (owG_e N X (a + j)).2) ∈ dirEdges N.faces := by
    intro j hj1 hj2
    have h := (owG_e_mem hX (a + j)).2.2
    rwa [← hxrun j hj1 hj2]
  have hsucc : ∀ j, 1 ≤ j → j < d₁ → N.nbrPos v (owG_e N X (a + j + 1)).2 =
      (N.nbrPos v (owG_e N X (a + j)).2 + 1) % (linkOf N.faces v).length := by
    intro j hj1 hj2
    have hx := hxrun j hj1 hj2.le
    have hx' := hxrun (j + 1) (by omega) hj2
    rw [show a + (j + 1) = a + j + 1 from (Nat.add_assoc a j 1).symm] at hx'
    rcases he : owG_e N X (a + j) with ⟨x, y⟩
    rcases he' : owG_e N X (a + j + 1) with ⟨x', y'⟩
    rw [he] at hx
    rw [he'] at hx'
    dsimp only at hx hx' ⊢
    obtain ⟨hf, hxy, -, -, -, -, hc⟩ := owG_pivot hX he he'
    subst hx
    rcases hc with ⟨-, h3, -⟩ | ⟨-, -, h4⟩
    · exact owG_link hf hxy h3
    · exact absurd hx' (owG_ne_of_mem hf h4)
  obtain ⟨P₁, hP₁⟩ : ∃ P, N.nbrPos v (owG_e N X (a + 1)).2 = P := ⟨_, rfl⟩
  have hP₁lt : P₁ < (linkOf N.faces v).length := hP₁ ▸ N.nbrPos_lt (hdir 1 le_rfl hd₁)
  have hspk : ∀ j, 1 ≤ j → j ≤ d₁ →
      N.nbrPos v (owG_e N X (a + j)).2 = (P₁ + j - 1) % (linkOf N.faces v).length := by
    intro j hj1 hj2
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · show N.nbrPos v (owG_e N X (a + 1)).2 = (P₁ + 1 - 1) % _
        rw [hP₁, Nat.add_sub_cancel, Nat.mod_eq_of_lt hP₁lt]
      · rw [show a + (j + 1) = a + j + 1 from (Nat.add_assoc a j 1).symm, hsucc j hj (by omega),
          ih hj (by omega), Nat.mod_add_mod]
        congr 1
        omega
  have hlo := owG_lo_up hX Z (hxrun 1 le_rfl hd₁) hmA
  rw [hP₁] at hlo
  have hW1 := hrun d₁ hd₁ le_rfl
  have hmB' : owG_w N X Z (a + d₁ + 1) ≠ v := by
    rw [← hW1]
    exact hmB.symm
  have hhi := owG_hi_up hX Z (hxrun d₁ hd₁ le_rfl) hmB'
  rw [hspk d₁ hd₁ le_rfl] at hhi
  rw [hW1]
  obtain ⟨w, bt, hQ, hbt, hmv⟩ := owG_dpos_touch (v := v)
    (some (N.faceOf (owG_e N X (a + d)).1 (owG_e N X (a + d)).2)) hmC htouch
  have hvw : (v, w) ∈ dirEdges N.faces := by
    have hadj := owG_w_adj hX Z (a + d) hmC
    rcases hmv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hadj
      exact hadj
    · rw [h1, h2] at hadj
      exact N.dirEdges_symm _ hadj
  have hsp : ∀ i, i < d₁ → N.nbrPos v w ≠ (P₁ + i) % (linkOf N.faces v).length := by
    intro i hi heq
    have hi1 : 1 ≤ i + 1 := by omega
    have hspi := hspk (i + 1) hi1 (by omega)
    rw [show P₁ + (i + 1) - 1 = P₁ + i by omega, ← heq] at hspi
    have hwy : (owG_e N X (a + (i + 1))).2 = w := N.nbrPos_inj (hdir _ hi1 (by omega)) hvw hspi
    have hwX : w ∉ X := hwy ▸ (owG_e_mem hX (a + (i + 1))).2.1
    have hei : owG_e N X (a + (i + 1)) = (v, w) := Prod.ext (hxrun _ hi1 (by omega)) hwy
    rcases owG_cutmove hX Z (a + d) hv hwX hmv with h | h
    · have := owG_e_inj hX (hei.trans h.symm)
      exact owG_mod_ne (m := (N.ring X).length) (x := a + (i + 1)) (k := d - i - 1) (by omega) (by omega)
        (by rw [show a + (i + 1) + (d - i - 1) = a + d by omega]; exact this.symm)
    · have := owG_e_inj hX (hei.trans h.symm)
      exact owG_mod_ne (m := (N.ring X).length) (x := a + (i + 1)) (k := d - i) (by omega) (by omega)
        (by rw [show a + (i + 1) + (d - i) = a + d + 1 by omega]; exact this.symm)
  rw [hQ]
  exact owG_arc_core hP₁lt hd₁ (N.nbrPos_lt hvw) hbt hlo hhi hsp

/-- The free arc of a ring word at a vertex outside `X`. -/
theorem owG_word_down {X : Finset (Fin n)} (hX : N.Good X) (Z : Finset (Fin n × Fin n)) {a d₁ d : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁d : d₁ < d) (hdm : d < (N.ring X).length)
    (hmA : owG_w N X Z a ≠ owG_w N X Z (a + 1))
    (hmB : owG_w N X Z (a + d₁) ≠ owG_w N X Z (a + d₁ + 1))
    (hpause : ∀ j, 1 ≤ j → j < d₁ → owG_w N X Z (a + j) = owG_w N X Z (a + j + 1))
    (hmC : owG_w N X Z (a + d) ≠ owG_w N X Z (a + d + 1))
    (htouch : owG_w N X Z (a + d) = owG_w N X Z (a + 1) ∨ owG_w N X Z (a + d + 1) = owG_w N X Z (a + 1))
    (hv : owG_w N X Z (a + 1) ∉ X) :
    ¬ owG_btw false
      (owG_dpos N (owG_w N X Z (a + 1))
        (owG_w N X Z a, owG_w N X Z (a + 1), some (N.faceOf (owG_e N X a).1 (owG_e N X a).2)))
      (owG_dpos N (owG_w N X Z (a + 1)) (owG_w N X Z (a + d), owG_w N X Z (a + d + 1),
        some (N.faceOf (owG_e N X (a + d)).1 (owG_e N X (a + d)).2)))
      (owG_dpos N (owG_w N X Z (a + 1)) (owG_w N X Z (a + d₁), owG_w N X Z (a + d₁ + 1),
        some (N.faceOf (owG_e N X (a + d₁)).1 (owG_e N X (a + d₁)).2))) := by
  generalize hvdef : owG_w N X Z (a + 1) = v at *
  have hrun : ∀ j, 1 ≤ j → j ≤ d₁ → owG_w N X Z (a + j) = v := by
    intro j hj1 hj2
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact hvdef
      · rw [← ih hj (by omega)]
        exact (hpause j hj (by omega)).symm
  have hyrun : ∀ j, 1 ≤ j → j ≤ d₁ → (owG_e N X (a + j)).2 = v := by
    intro j hj1 hj2
    have hx := (owG_e_mem hX (a + j)).1
    rcases owG_w_eq (Z := Z)
      (rfl : owG_e N X (a + j) = ((owG_e N X (a + j)).1, (owG_e N X (a + j)).2)) with h | h
    · rw [hrun j hj1 hj2] at h
      exact absurd (h ▸ hx) hv
    · exact h.symm.trans (hrun j hj1 hj2)
  have hdir : ∀ j, 1 ≤ j → j ≤ d₁ → (v, (owG_e N X (a + j)).1) ∈ dirEdges N.faces := by
    intro j hj1 hj2
    have h := N.dirEdges_symm _ (owG_e_mem hX (a + j)).2.2
    rwa [hyrun j hj1 hj2] at h
  have hsucc : ∀ j, 1 ≤ j → j < d₁ → N.nbrPos v (owG_e N X (a + j)).1 =
      (N.nbrPos v (owG_e N X (a + j + 1)).1 + 1) % (linkOf N.faces v).length := by
    intro j hj1 hj2
    have hy := hyrun j hj1 hj2.le
    have hy' := hyrun (j + 1) (by omega) hj2
    rw [show a + (j + 1) = a + j + 1 from (Nat.add_assoc a j 1).symm] at hy'
    rcases he : owG_e N X (a + j) with ⟨x, y⟩
    rcases he' : owG_e N X (a + j + 1) with ⟨x', y'⟩
    rw [he] at hy
    rw [he'] at hy'
    dsimp only at hy hy' ⊢
    obtain ⟨hf, -, -, -, -, -, hc⟩ := owG_pivot hX he he'
    subst hy
    rcases hc with ⟨-, h3, -⟩ | ⟨-, h3, h4⟩
    · exact absurd hy'.symm (owG_ne_of_mem hf h3)
    · exact owG_link hf h3 h4
  obtain ⟨P₁, hP₁⟩ : ∃ P, N.nbrPos v (owG_e N X (a + d₁)).1 = P := ⟨_, rfl⟩
  have hP₁lt : P₁ < (linkOf N.faces v).length := hP₁ ▸ N.nbrPos_lt (hdir d₁ hd₁ le_rfl)
  have hspk : ∀ k, k < d₁ →
      N.nbrPos v (owG_e N X (a + (d₁ - k))).1 = (P₁ + k) % (linkOf N.faces v).length := by
    intro k hk
    induction k with
    | zero => rw [Nat.sub_zero, hP₁, Nat.add_zero, Nat.mod_eq_of_lt hP₁lt]
    | succ k ih =>
      have h1 := hsucc (d₁ - (k + 1)) (by omega) (by omega)
      rw [show a + (d₁ - (k + 1)) + 1 = a + (d₁ - k) by omega, ih (by omega), Nat.mod_add_mod] at h1
      rw [h1, Nat.add_assoc]
  have hW1 := hrun d₁ hd₁ le_rfl
  have hmB' : owG_w N X Z (a + d₁ + 1) ≠ v := by
    rw [← hW1]
    exact hmB.symm
  have hlo := owG_lo_down hX Z (hyrun d₁ hd₁ le_rfl) hmB'
  rw [hP₁] at hlo
  have hhi := owG_hi_down hX Z (hyrun 1 le_rfl hd₁) hmA
  have hx1 := hspk (d₁ - 1) (by omega)
  rw [show a + (d₁ - (d₁ - 1)) = a + 1 by omega, show P₁ + (d₁ - 1) = P₁ + d₁ - 1 by omega] at hx1
  rw [hx1] at hhi
  rw [hW1]
  obtain ⟨w, bt, hQ, hbt, hmv⟩ := owG_dpos_touch (v := v)
    (some (N.faceOf (owG_e N X (a + d)).1 (owG_e N X (a + d)).2)) hmC htouch
  have hvw : (v, w) ∈ dirEdges N.faces := by
    have hadj := owG_w_adj hX Z (a + d) hmC
    rcases hmv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hadj
      exact hadj
    · rw [h1, h2] at hadj
      exact N.dirEdges_symm _ hadj
  have hsp : ∀ i, i < d₁ → N.nbrPos v w ≠ (P₁ + i) % (linkOf N.faces v).length := by
    intro i hi heq
    have hspi := hspk i hi
    rw [← heq] at hspi
    have hj1 : 1 ≤ d₁ - i := by omega
    have hwx : (owG_e N X (a + (d₁ - i))).1 = w := N.nbrPos_inj (hdir _ hj1 (by omega)) hvw hspi
    have hwX : w ∈ X := hwx ▸ (owG_e_mem hX (a + (d₁ - i))).1
    have hei : owG_e N X (a + (d₁ - i)) = (w, v) := Prod.ext hwx (hyrun _ hj1 (by omega))
    rcases owG_cutmove hX Z (a + d) hwX hv hmv.symm with h | h
    · have := owG_e_inj hX (hei.trans h.symm)
      exact owG_mod_ne (m := (N.ring X).length) (x := a + (d₁ - i)) (k := d - (d₁ - i)) (by omega) (by omega)
        (by rw [show a + (d₁ - i) + (d - (d₁ - i)) = a + d by omega]; exact this.symm)
    · have := owG_e_inj hX (hei.trans h.symm)
      exact owG_mod_ne (m := (N.ring X).length) (x := a + (d₁ - i)) (k := d + 1 - (d₁ - i)) (by omega) (by omega)
        (by rw [show a + (d₁ - i) + (d + 1 - (d₁ - i)) = a + d + 1 by omega]; exact this.symm)
  rw [owG_btw_false, hQ]
  exact owG_arc_core hP₁lt hd₁ (N.nbrPos_lt hvw) hbt hlo hhi hsp

/-- A face has at most one directed edge from `X` to its complement. -/
theorem owG_cut_uniq {X : Finset (Fin n)} {g : Tri n} {a b a' b' : Fin n} (h : (a, b) ∈ g.dirEdges)
    (h' : (a', b') ∈ g.dirEdges) (ha : a ∈ X) (hb : b ∉ X) (ha' : a' ∈ X) (hb' : b' ∉ X) :
    (a, b) = (a', b') := by
  obtain ⟨p, q, r⟩ := g
  simp only [Tri.dirEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h h'
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | rfl | contradiction

/-- Distinct ring edges lie on distinct faces. -/
theorem owG_face_inj {X : Finset (Fin n)} (hX : N.Good X) {i j : ℕ}
    (h : N.faceOf (owG_e N X i).1 (owG_e N X i).2 = N.faceOf (owG_e N X j).1 (owG_e N X j).2) :
    i % (N.ring X).length = j % (N.ring X).length := by
  apply owG_e_inj hX
  rcases hi : owG_e N X i with ⟨x, y⟩
  rcases hj : owG_e N X j with ⟨x', y'⟩
  rw [hi, hj] at h
  obtain ⟨-, hxy, hx, hy, -⟩ := owG_pivot hX hi
    (rfl : owG_e N X (i + 1) = ((owG_e N X (i + 1)).1, (owG_e N X (i + 1)).2))
  obtain ⟨-, hxy', hx', hy', -⟩ := owG_pivot hX hj
    (rfl : owG_e N X (j + 1) = ((owG_e N X (j + 1)).1, (owG_e N X (j + 1)).2))
  dsimp only at h
  rw [h] at hxy
  exact owG_cut_uniq hxy hxy' hx hy hx' hy'

theorem owG_e_mod (X : Finset (Fin n)) (i : ℕ) : owG_e N X (i % (N.ring X).length) = owG_e N X i := by
  unfold owG_e
  rw [Nat.mod_mod]

theorem owG_w_mod (X : Finset (Fin n)) (Z : Finset (Fin n × Fin n)) (i : ℕ) :
    owG_w N X Z (i % (N.ring X).length) = owG_w N X Z i := by
  unfold owG_w
  rw [owG_e_mod]

theorem owG_w_mod1 (X : Finset (Fin n)) (Z : Finset (Fin n × Fin n)) (i : ℕ) :
    owG_w N X Z (i % (N.ring X).length + 1) = owG_w N X Z (i + 1) := by
  have h1 := owG_w_mod (N := N) X Z (i % (N.ring X).length + 1)
  rw [Nat.mod_add_mod] at h1
  rw [← h1, owG_w_mod]

/-- Column `i` of the word of `Z` on the ring of `X` as passage data: letters `i` and `i + 1` (`owG_w`, indices read
modulo the ring's length) and the tag `some (N.faceOf x y)` of the ring edge `(x, y) = owG_e N X i` (`faceOf` is
`(x, x, x)` when no face has the directed edge `x → y`). The tag is `some` also when the two letters are equal (no
move at `i`). -/
def owG_sw (N : Net n) (X : Finset (Fin n)) (Z : Finset (Fin n × Fin n)) (i : ℕ) :
    Fin n × Fin n × Option (Tri n) :=
  (owG_w N X Z i, owG_w N X Z (i + 1), some (N.faceOf (owG_e N X i).1 (owG_e N X i).2))

theorem owG_sw_mod (X : Finset (Fin n)) (Z : Finset (Fin n × Fin n)) (i : ℕ) :
    owG_sw N X Z (i % (N.ring X).length) = owG_sw N X Z i := by
  unfold owG_sw
  rw [owG_w_mod, owG_w_mod1, owG_e_mod]

/-- Two rotations of a list without repetitions with the same head are equal. -/
theorem owG_rot_head {α : Type*} {l t₁ t₂ : List α} {x : α} (hnd : l.Nodup)
    (h₁ : List.IsRotated (x :: t₁) l) (h₂ : List.IsRotated (x :: t₂) l) : t₁ = t₂ := by
  obtain ⟨k, hk⟩ := h₁.trans h₂.symm
  have hnd₁ : (x :: t₁).Nodup := h₁.nodup_iff.mpr hnd
  have hlen : 0 < (x :: t₁).length := by simp
  have hl' : 0 < ((x :: t₁).rotate k).length := by simp
  have h0 : ((x :: t₁).rotate k)[0]'hl' = (x :: t₁)[0]'hlen := by
    simp only [hk, List.getElem_cons_zero]
  rw [List.getElem_rotate] at h0
  have h1 := (List.Nodup.getElem_inj_iff hnd₁).mp h0
  rw [Nat.zero_add] at h1
  rw [← List.rotate_mod, h1, List.rotate_zero] at hk
  exact (List.cons.inj hk).2

/-- The free arc of the word of any state on the ring of a good `X`. -/
theorem owG_free_word {X : Finset (Fin n)} (hX : N.Good X) (Z : Finset (Fin n × Fin n)) :
    owG_Free N X (((List.range (N.ring X).length).map (owG_sw N X Z)).filter fun d => decide (d.1 ≠ d.2.1)) := by
  have hm3 : 3 ≤ (N.ring X).length := (N.ring_cycle hX).2.1
  generalize hm : (N.ring X).length = m at hm3
  have hmod : ∀ i, owG_sw N X Z (i % m) = owG_sw N X Z i := fun i => hm ▸ owG_sw_mod X Z i
  have hnd : (((List.range m).map (owG_sw N X Z)).filter fun d => decide (d.1 ≠ d.2.1)).Nodup := by
    apply List.Nodup.filter
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj hij
    have h3 := Option.some.inj (congrArg (fun d => d.2.2) hij)
    have := owG_face_inj hX h3
    rw [hm, Nat.mod_eq_of_lt (List.mem_range.mp hi), Nat.mod_eq_of_lt (List.mem_range.mp hj)] at this
    exact this
  intro μ μ' rest hrot ν hν htouch
  have hnd' := hrot.nodup_iff.mpr hnd
  have hμ := hrot.mem_iff.mp (List.mem_cons_self ..)
  have hμ' := hrot.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq] at hμ hμ'
  obtain ⟨⟨a, ha, rfl⟩, hPa⟩ := hμ
  obtain ⟨⟨b, hb, rfl⟩, hPb⟩ := hμ'
  have hab : a ≠ b := by
    rintro rfl
    exact (List.nodup_cons.mp hnd').1 (List.mem_cons_self ..)
  have hex : ∃ d, 1 ≤ d ∧ d < m ∧ (owG_sw N X Z ((a + d) % m)).1 ≠ (owG_sw N X Z ((a + d) % m)).2.1 := by
    refine ⟨(b + m - a) % m, ?_, Nat.mod_lt _ (by omega), ?_⟩
    · rcases Nat.lt_or_gt_of_ne hab with h | h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
    · have : (a + (b + m - a) % m) % m = b := by
        rw [Nat.add_mod_mod, show a + (b + m - a) = b + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
      rw [this]
      exact hPb
  classical
  obtain ⟨d₁, hd1, hd1m, hPd1, hmin⟩ : ∃ d₁, 1 ≤ d₁ ∧ d₁ < m ∧
      (owG_sw N X Z ((a + d₁) % m)).1 ≠ (owG_sw N X Z ((a + d₁) % m)).2.1 ∧
      ∀ d, 1 ≤ d → d < d₁ → (owG_sw N X Z ((a + d) % m)).1 = (owG_sw N X Z ((a + d) % m)).2.1 := by
    obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
    refine ⟨Nat.find hex, h1, h2, h3, fun d hd1 hd2 => ?_⟩
    by_contra hne
    exact Nat.find_min hex hd2 ⟨hd1, by omega, hne⟩
  have hsplit := owG_split (owG_sw N X Z) (fun d => decide (d.1 ≠ d.2.1)) hd1 hd1m
    (by rw [hmod]; simpa using hPa) (by simpa using hPd1) (fun d h1 h2 => by simpa using hmin d h1 h2)
  have hrot2 := owG_filter_rotate ((List.range m).map (owG_sw N X Z)) (fun d => decide (d.1 ≠ d.2.1)) a
  rw [owG_rotate_map_range, hsplit, Nat.mod_eq_of_lt ha] at hrot2
  have heq := owG_rot_head hnd hrot hrot2
  obtain ⟨hb', rfl⟩ := List.cons.inj heq
  simp only [List.mem_filter, List.mem_map, List.mem_range'_1, decide_eq_true_eq] at hν
  obtain ⟨⟨d, ⟨hd2, hd3⟩, rfl⟩, hPd⟩ := hν
  rw [hb', hmod, hmod] at *
  have hpause : ∀ j, 1 ≤ j → j < d₁ → owG_w N X Z (a + j) = owG_w N X Z (a + j + 1) := by
    intro j h1 h2
    have := hmin j h1 h2
    rw [hmod] at this
    exact this
  have hPd1' : owG_w N X Z (a + d₁) ≠ owG_w N X Z (a + d₁ + 1) := hPd1
  have hdm : d < (N.ring X).length := by omega
  unfold owG_sw at htouch hPd hPa ⊢
  dsimp only at htouch hPd hPa ⊢
  by_cases hv : owG_w N X Z (a + 1) ∈ X
  · rw [decide_eq_true hv]
    exact owG_word_up hX Z hd1 (by omega) hdm hPa hPd1' hpause hPd htouch hv
  · rw [decide_eq_false hv]
    exact owG_word_down hX Z hd1 (by omega) hdm hPa hPd1' hpause hPd htouch hv

/-- The tags of a row with tags `r = (row, tags)` mark exactly its passages: for each slot `i < row.length`, the tag
of slot `i` (default `none`, used when `tags` is shorter) is `some` if and only if the vertices of slots `i` and
`(i + 1) % row.length` differ (both in range, so the default `N.v0` is not used). Nothing is asserted of the faces
of the tags, nor of entries of `tags` from `row.length` on; true for the empty row. -/
def owG_Inv (N : Net n) (r : TRow n) : Prop :=
  ∀ i < r.1.length, (r.2.getD i none).isSome = true ↔ r.1.getD i N.v0 ≠ r.1.getD ((i + 1) % r.1.length) N.v0

theorem owG_gap_mod {x g m : ℕ} (hm : 0 < m) : ((x + g) % m + m - x % m) % m = g % m := by
  rw [Nat.add_mod]
  have h1 := Nat.mod_lt x hm
  have h2 := Nat.mod_lt g hm
  rcases Nat.lt_or_ge (x % m + g % m) m with h | h
  · rw [Nat.mod_eq_of_lt h, show x % m + g % m + m - x % m = g % m + m by omega, Nat.add_mod_right, Nat.mod_mod]
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (show x % m + g % m - m < m by omega),
      show x % m + g % m - m + m - x % m = g % m by omega, Nat.mod_mod]

theorem owG_mem_moveCols {W : List (Fin n)} {m : ℕ} (hW : W.length = m) (hm : 0 < m) (u : ℕ) :
    u % m ∈ moveCols W ↔ W.getD (u % m) N.v0 ≠ W.getD ((u + 1) % m) N.v0 := by
  have h1 : u % m < W.length := by rw [hW]; exact Nat.mod_lt _ hm
  have h2 : (u + 1) % m < W.length := by rw [hW]; exact Nat.mod_lt _ hm
  unfold moveCols
  rw [List.mem_filter, List.mem_range, List.getElem?_eq_getElem h1, owG_getD_eq _ _ _ h1, owG_getD_eq _ _ _ h2]
  rw [hW, Nat.mod_add_mod, List.getElem?_eq_getElem h2]
  simp [Nat.mod_lt _ hm]

theorem owG_const {W : List (Fin n)} {m : ℕ} (hW : W.length = m) (hm : 0 < m) {a d₁ : ℕ} :
    ∀ d₂, d₁ ≤ d₂ → (∀ d, d₁ ≤ d → d < d₂ → (a + d) % m ∉ moveCols W) →
      W.getD ((a + d₁) % m) N.v0 = W.getD ((a + d₂) % m) N.v0 := by
  intro d₂ h12 hno
  induction d₂ with
  | zero =>
    obtain rfl : d₁ = 0 := by omega
    rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h12 with h | h
    · rw [h]
    · rw [ih (by omega) (fun d h1 h2 => hno d h1 (by omega))]
      have := hno k (by omega) (by omega)
      rw [owG_mem_moveCols hW hm] at this
      rw [← Nat.add_assoc]
      exact not_not.mp this

theorem owG_range_split {α : Type*} (f : ℕ → α) {g d₀ : ℕ} (h : d₀ < g) :
    (List.range g).map f = (List.range d₀).map f ++ f d₀ :: (List.range' (d₀ + 1) (g - d₀ - 1)).map f := by
  obtain ⟨k, rfl⟩ : ∃ k, g = d₀ + 1 + k := ⟨g - d₀ - 1, by omega⟩
  rw [show d₀ + 1 + k - d₀ - 1 = k by omega, List.range_eq_range', List.range_eq_range',
    show d₀ + 1 + k = d₀ + (k + 1) by omega, ← List.range'_append_1, Nat.zero_add, List.range'_succ, List.map_append,
    List.map_cons]

/-- One gap of a selection, holding at most one move of the word: its slot of the selected row, filtered to a
passage, is the filtered list of the passages of the word in the gap, and its tag marks a passage. -/
theorem owG_gap {W : List (Fin n)} {G : List (Tri n)} {m : ℕ} (hW : W.length = m) (hG : G.length = m) (hm : 0 < m)
    (a g : ℕ) (hone : ∀ u u', a ≤ u → u < u' → u' < a + g → u % m ∈ moveCols W → u' % m ∈ moveCols W → False) :
    (([(W.getD (a % m) N.v0, W.getD ((a + g) % m) N.v0,
        (((List.range g).map fun d => (a + d) % m).find? fun i => decide (i ∈ moveCols W)).bind fun i => G[i]?)].filter
          (fun d => decide (d.1 ≠ d.2.1))) =
        ((List.range g).map fun d => owG_sd N (W, G.map some) ((a + d) % m)).filter (fun d => decide (d.1 ≠ d.2.1))) ∧
      (((((List.range g).map fun d => (a + d) % m).find? fun i => decide (i ∈ moveCols W)).bind
        fun i => G[i]?).isSome = true ↔ W.getD (a % m) N.v0 ≠ W.getD ((a + g) % m) N.v0) := by
  have hsd : ∀ u, owG_sd N (W, G.map some) (u % m) =
      (W.getD (u % m) N.v0, W.getD ((u + 1) % m) N.v0, some (G[u % m]'(by rw [hG]; exact Nat.mod_lt _ hm))) := by
    intro u
    have h1 : u % m < (G.map some).length := by rw [List.length_map, hG]; exact Nat.mod_lt _ hm
    unfold owG_sd
    dsimp only
    rw [hW, Nat.mod_add_mod, owG_getD_eq _ _ _ h1, List.getElem_map]
  by_cases hex : ∃ d, d < g ∧ (a + d) % m ∈ moveCols W
  · obtain ⟨d₀, hd₀, hmv⟩ := hex
    have hoth : ∀ d, d < g → d ≠ d₀ → (a + d) % m ∉ moveCols W := by
      intro d hd hne hmv'
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact hone (a + d) (a + d₀) (by omega) (by omega) (by omega) hmv' hmv
      · exact hone (a + d₀) (a + d) (by omega) (by omega) (by omega) hmv hmv'
    have hc1 : W.getD (a % m) N.v0 = W.getD ((a + d₀) % m) N.v0 := by
      have := owG_const (N := N) hW hm (a := a) (d₁ := 0) d₀ (Nat.zero_le _)
        (fun d _ h2 => hoth d (by omega) (by omega))
      rwa [Nat.add_zero] at this
    have hc2 : W.getD ((a + d₀ + 1) % m) N.v0 = W.getD ((a + g) % m) N.v0 := by
      have := owG_const (N := N) hW hm (a := a) (d₁ := d₀ + 1) g (by omega)
        (fun d h1 h2 => hoth d h2 (by omega))
      rwa [← Nat.add_assoc] at this
    have hne : W.getD ((a + d₀) % m) N.v0 ≠ W.getD ((a + d₀ + 1) % m) N.v0 :=
      (owG_mem_moveCols hW hm (a + d₀)).mp hmv
    have hfind : (((List.range g).map fun d => (a + d) % m).find? fun i => decide (i ∈ moveCols W)) =
        some ((a + d₀) % m) := by
      rw [owG_range_split _ hd₀, List.find?_append, List.find?_eq_none.mpr, Option.none_or, List.find?_cons_of_pos]
      · simpa using hmv
      · intro x hx
        simp only [List.mem_map, List.mem_range] at hx
        obtain ⟨d, hd, rfl⟩ := hx
        simpa using hoth d (by omega) (by omega)
    rw [hfind, Option.bind_some, List.getElem?_eq_getElem (by rw [hG]; exact Nat.mod_lt _ hm), Option.isSome_some, hc1,
      ← hc2]
    refine ⟨?_, by simpa using hne⟩
    have hnil1 : ((List.range d₀).map fun d => owG_sd N (W, G.map some) ((a + d) % m)).filter
        (fun d => decide (d.1 ≠ d.2.1)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨d, hd, rfl⟩ := hx
      have := hoth d (by omega) (by omega)
      rw [owG_mem_moveCols hW hm, not_not] at this
      rw [hsd]
      simpa using this
    have hnil2 : ((List.range' (d₀ + 1) (g - d₀ - 1)).map fun d => owG_sd N (W, G.map some) ((a + d) % m)).filter
        (fun d => decide (d.1 ≠ d.2.1)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      simp only [List.mem_map, List.mem_range'_1] at hx
      obtain ⟨d, hd, rfl⟩ := hx
      have := hoth d (by omega) (by omega)
      rw [owG_mem_moveCols hW hm, not_not] at this
      rw [hsd]
      simpa using this
    have hP : (fun d : Fin n × Fin n × Option (Tri n) => decide (d.1 ≠ d.2.1))
        (W.getD ((a + d₀) % m) N.v0, W.getD ((a + d₀ + 1) % m) N.v0,
          some (G[(a + d₀) % m]'(by rw [hG]; exact Nat.mod_lt _ hm))) = true := by
      simpa using hne
    rw [owG_range_split _ hd₀, List.filter_append, hnil1, hsd, List.nil_append,
      List.filter_cons_of_pos (p := fun d : Fin n × Fin n × Option (Tri n) => decide (d.1 ≠ d.2.1)) hP,
      List.filter_cons_of_pos (p := fun d : Fin n × Fin n × Option (Tri n) => decide (d.1 ≠ d.2.1)) hP, hnil2,
      List.filter_nil]
  · simp only [not_exists, not_and] at hex
    have hc : W.getD (a % m) N.v0 = W.getD ((a + g) % m) N.v0 := by
      have := owG_const (N := N) hW hm (a := a) (d₁ := 0) g (Nat.zero_le _) (fun d _ h2 => hex d h2)
      rwa [Nat.add_zero] at this
    have hfind : (((List.range g).map fun d => (a + d) % m).find? fun i => decide (i ∈ moveCols W)) = none := by
      apply List.find?_eq_none.mpr
      intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨d, hd, rfl⟩ := hx
      simpa using hex d hd
    rw [hfind, hc]
    refine ⟨?_, by simp⟩
    rw [List.filter_eq_nil_iff.mpr, List.filter_eq_nil_iff.mpr]
    · intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨d, hd, rfl⟩ := hx
      have := hex d hd
      rw [owG_mem_moveCols hW hm, not_not] at this
      rw [hsd]
      simpa using this
    · intro x hx
      simp at hx
      subst hx
      simp

theorem owG_mono_le {E : ℕ → ℕ} {L : ℕ} (hmono : ∀ q, q < L → E q ≤ E (q + 1)) {q₁ q₂ : ℕ} (h12 : q₁ ≤ q₂)
    (h2 : q₂ ≤ L) : E q₁ ≤ E q₂ := by
  induction q₂ with
  | zero =>
    obtain rfl : q₁ = 0 := by omega
    exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h12 with h | h
    · rw [h]
    · exact (ih (by omega) (by omega)).trans (hmono k (by omega))

/-- A full turn read from `E 0` is the concatenation of the gaps `[E q, E (q + 1))`. -/
theorem owG_decomp {α : Type*} (F : ℕ → α) (E : ℕ → ℕ) {m L : ℕ} (hmono : ∀ q, q < L → E q ≤ E (q + 1))
    (hEL : E L = E 0 + m) :
    (List.range m).map (fun d => F ((E 0 + d) % m)) =
      (List.range L).flatMap fun q => (List.range (E (q + 1) - E q)).map fun d => F ((E q + d) % m) := by
  have key : ∀ Q, Q ≤ L → (List.range (E Q - E 0)).map (fun d => F ((E 0 + d) % m)) =
      (List.range Q).flatMap fun q => (List.range (E (q + 1) - E q)).map fun d => F ((E q + d) % m) := by
    intro Q hQ
    induction Q with
    | zero => simp
    | succ Q ih =>
      have h0 : E 0 ≤ E Q := owG_mono_le hmono (Nat.zero_le _) (by omega)
      have h1 : E Q ≤ E (Q + 1) := hmono Q (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← ih (by omega),
        show E (Q + 1) - E 0 = (E Q - E 0) + (E (Q + 1) - E Q) by omega, List.range_add, List.map_append,
        List.map_map]
      congr 1
      apply List.map_congr_left
      intro d _
      simp only [Function.comp]
      congr 2
      omega
  have := key L le_rfl
  rwa [hEL, Nat.add_sub_cancel_left] at this

theorem owG_filter_map_eq {α β : Type*} (l : List α) (f : α → β) (P : β → Bool) :
    (l.map f).filter P = l.flatMap fun q => [f q].filter P := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.filter_cons, ih, List.flatMap_cons, List.filter_cons, List.filter_nil]
    split <;> rfl

theorem owG_flatMap_congr {α β : Type*} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a (List.mem_cons_self ..),
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem owG_getD_map {α β : Type*} (l : List α) (f : α → β) (i : ℕ) (d : α) (e : β) (h : i < l.length) :
    (l.map f).getD i e = f (l.getD i d) := by
  rw [owG_getD_eq _ _ _ (by rw [List.length_map]; exact h), List.getElem_map, owG_getD_eq _ _ _ h]

/-- A selected row of a word `W`, its selection `s` lifted to a nondecreasing `E` with `E L = E 0 + m` and every
gap `[E q, E (q + 1))` shorter than a turn and holding at most one move: the row tags exactly its passages, and its
passages, in order from slot 0, are those of `W` from column `E 0` around. -/
theorem owG_selRow {W : List (Fin n)} {G : List (Tri n)} {m L : ℕ} (hW : W.length = m) (hG : G.length = m)
    (hm : 0 < m) {s : List ℕ} (hsL : s.length = L) (E : ℕ → ℕ)
    (hmono : ∀ q, q < L → E q ≤ E (q + 1)) (hEL : E L = E 0 + m) (hlo : E 0 < E (L - 1))
    (hhi : E (L - 1) < E L) (hs : ∀ q, q < L → s.getD q 0 = E q % m)
    (hone : ∀ q, q < L → ∀ u u', E q ≤ u → u < u' → u' < E (q + 1) → u % m ∈ moveCols W →
      u' % m ∈ moveCols W → False) :
    (N.selRow W G s).1.length = L ∧ (N.selRow W G s).2.length = L ∧ owG_Inv N (N.selRow W G s) ∧
      owG_mv N (N.selRow W G s) = ((List.range m).map fun d => owG_sd N (W, G.map some) ((E 0 + d) % m)).filter
        fun d => decide (d.1 ≠ d.2.1) := by
  have hL2 : 2 ≤ L := by
    by_contra h
    have : L - 1 = 0 := by omega
    rw [this] at hlo
    omega
  have hlen1 : (N.selRow W G s).1.length = L := by simp [Net.selRow, hsL]
  have hlen2 : (N.selRow W G s).2.length = L := by simp [Net.selRow, hsL]
  have hgap : ∀ q, q < L → E (q + 1) - E q < m := by
    intro q hq
    have h0 : E 0 ≤ E q := owG_mono_le hmono (Nat.zero_le _) hq.le
    rcases Nat.lt_or_ge (q + 1) L with h | h
    · have := owG_mono_le hmono (show q + 1 ≤ L - 1 by omega) (by omega)
      omega
    · have hq' : q = L - 1 := by omega
      rw [hq', show L - 1 + 1 = L by omega]
      omega
  have hnext : ∀ q, q < L → s.getD ((q + 1) % L) 0 = E (q + 1) % m := by
    intro q hq
    rcases Nat.lt_or_ge (q + 1) L with h | h
    · rw [Nat.mod_eq_of_lt h, hs _ h]
    · have hq' : q + 1 = L := by omega
      rw [hq', Nat.mod_self, hs 0 (by omega), hEL, Nat.add_mod_right]
  have h1 : ∀ q, q < L → (N.selRow W G s).1.getD q N.v0 = W.getD (E q % m) N.v0 := by
    intro q hq
    simp only [Net.selRow]
    rw [owG_getD_map _ _ _ 0 _ (by rw [hsL]; exact hq), hs q hq]
  have h2 : ∀ q, q < L → (N.selRow W G s).1.getD ((q + 1) % L) N.v0 = W.getD (E (q + 1) % m) N.v0 := by
    intro q hq
    simp only [Net.selRow]
    rw [owG_getD_map _ _ _ 0 _ (by rw [hsL]; exact Nat.mod_lt _ (by omega)), hnext q hq]
  have htag : ∀ q, q < L → (N.selRow W G s).2.getD q none =
      (((List.range (E (q + 1) - E q)).map fun d => (E q + d) % m).find? fun i => decide (i ∈ moveCols W)).bind
        fun i => G[i]? := by
    intro q hq
    obtain ⟨g, hg⟩ : ∃ g, E (q + 1) = E q + g := ⟨E (q + 1) - E q, by have := hmono q hq; omega⟩
    have hgm : g < m := by have := hgap q hq; omega
    have hb := hnext q hq
    rw [hg] at hb
    rw [hg, Nat.add_sub_cancel_left]
    simp only [Net.selRow]
    rw [owG_getD_eq _ _ _ (by simp [hsL, hq]), List.getElem_map, List.getElem_range]
    rw [hs q hq, hsL, hb, hW, owG_gap_mod hm, Nat.mod_eq_of_lt hgm]
    simp only [Nat.mod_add_mod]
  have hsd : ∀ q, q < L → owG_sd N (N.selRow W G s) q =
      (W.getD (E q % m) N.v0, W.getD ((E q + (E (q + 1) - E q)) % m) N.v0,
        (((List.range (E (q + 1) - E q)).map fun d => (E q + d) % m).find? fun i => decide (i ∈ moveCols W)).bind
          fun i => G[i]?) := by
    intro q hq
    rw [Nat.add_sub_cancel' (hmono q hq)]
    unfold owG_sd
    rw [hlen1, h1 q hq, h2 q hq, htag q hq]
  refine ⟨hlen1, hlen2, ?_, ?_⟩
  · intro i hi
    rw [hlen1] at hi ⊢
    rw [htag i hi, h1 i hi, h2 i hi]
    have := (owG_gap (N := N) hW hG hm (E i) (E (i + 1) - E i)
      (fun u u' h1 h2 h3 => hone i hi u u' h1 h2 (by omega))).2
    rw [Nat.add_sub_cancel' (hmono i hi)] at this
    exact this
  · unfold owG_mv
    rw [hlen1, owG_filter_map_eq, owG_decomp _ E hmono hEL, List.filter_flatMap]
    apply owG_flatMap_congr
    intro q hq
    rw [List.mem_range] at hq
    rw [hsd q hq]
    exact (owG_gap (N := N) hW hG hm (E q) (E (q + 1) - E q)
      (fun u u' h1 h2 h3 => hone q hq u u' h1 h2 (by omega))).1

theorem owG_e_lt {X : Finset (Fin n)} {i : ℕ} (hi : i < (N.ring X).length) :
    owG_e N X i = (N.ring X)[i] := by
  unfold owG_e
  rw [Nat.mod_eq_of_lt hi]
  exact owG_getD_eq _ _ _ hi

theorem owG_sd_word {X : Finset (Fin n)} (Z : Finset (Fin n × Fin n)) {i : ℕ}
    (hi : i < (N.ring X).length) :
    owG_sd N (N.ringWord X Z, (N.ringFaces X).map some) i = owG_sw N X Z i := by
  have hl : (N.ringWord X Z).length = (N.ring X).length := List.length_map ..
  have hw : ∀ j, j < (N.ring X).length → (N.ringWord X Z).getD j N.v0 = owG_w N X Z j := by
    intro j hj
    unfold Net.ringWord owG_w
    rw [owG_getD_eq _ _ _ (by rw [List.length_map]; exact hj), List.getElem_map, owG_e_lt hj]
  unfold owG_sd owG_sw
  dsimp only
  rw [hl, hw i hi, hw _ (Nat.mod_lt _ (by omega)), owG_w_mod,
    owG_getD_eq _ _ _ (by simp [Net.ringFaces, hi]), List.getElem_map]
  unfold Net.ringFaces
  rw [List.getElem_map, owG_e_lt hi]

/-- A row with tags `r = (row, tags)` is in order: `tags` has the length of `row`, the tags mark exactly the
passages (`owG_Inv N r`), and the passages `owG_mv N r`, in slot order and read cyclically, satisfy
`owG_Free N X`. Not asserted: which faces the tags are, or that consecutive vertices of `row` are adjacent. -/
def owG_OK (N : Net n) (X : Finset (Fin n)) (r : TRow n) : Prop :=
  r.2.length = r.1.length ∧ owG_Inv N r ∧ owG_Free N X (owG_mv N r)

/-- A selected row of the word of a state on the ring of a good `X` is in order. -/
theorem owG_ok_selRow {X : Finset (Fin n)} (hX : N.Good X) (Z : Finset (Fin n × Fin n)) {L : ℕ} {s : List ℕ}
    (hsL : s.length = L) (E : ℕ → ℕ)
    (hmono : ∀ q, q < L → E q ≤ E (q + 1)) (hEL : E L = E 0 + (N.ring X).length) (hlo : E 0 < E (L - 1))
    (hhi : E (L - 1) < E L) (hs : ∀ q, q < L → s.getD q 0 = E q % (N.ring X).length)
    (hone : ∀ q, q < L → ∀ u u', E q ≤ u → u < u' → u' < E (q + 1) → u % (N.ring X).length ∈ moveCols (N.ringWord X Z) →
      u' % (N.ring X).length ∈ moveCols (N.ringWord X Z) → False) :
    owG_OK N X (N.selRow (N.ringWord X Z) (N.ringFaces X) s) ∧ (N.selRow (N.ringWord X Z) (N.ringFaces X) s).1.length = L := by
  have hm3 : 3 ≤ (N.ring X).length := (N.ring_cycle hX).2.1
  obtain ⟨h1, h2, hinv, hmv⟩ := owG_selRow (N := N) (W := N.ringWord X Z) (G := N.ringFaces X)
    (by simp [Net.ringWord]) (by simp [Net.ringFaces]) (by omega) hsL E hmono hEL hlo hhi hs hone
  refine ⟨⟨by rw [h1, h2], hinv, ?_⟩, h1⟩
  rw [hmv]
  have hr := owG_filter_rotate ((List.range (N.ring X).length).map (owG_sw N X Z)) (fun d => decide (d.1 ≠ d.2.1)) (E 0)
  rw [owG_rotate_map_range] at hr
  have hc : ((List.range (N.ring X).length).map fun d => owG_sw N X Z ((E 0 + d) % (N.ring X).length)) =
      (List.range (N.ring X).length).map fun d =>
        owG_sd N (N.ringWord X Z, (N.ringFaces X).map some) ((E 0 + d) % (N.ring X).length) := by
    apply List.map_congr_left
    intro d _
    rw [owG_sd_word Z (Nat.mod_lt _ (by omega))]
  rw [hc] at hr
  exact owG_free_rot (owG_free_word hX Z) hr.symm

theorem owG_getD_rotate {α : Type*} (l : List α) (k i : ℕ) (d : α) (hi : i < l.length) :
    (l.rotate k).getD i d = l.getD ((i + k) % l.length) d := by
  rw [owG_getD_eq _ _ _ (by rw [List.length_rotate]; exact hi), List.getElem_rotate,
    owG_getD_eq _ _ _ (Nat.mod_lt _ (by omega))]

/-- A rotation of a row in order is in order. -/
theorem owG_ok_rotate {X : Finset (Fin n)} {r : TRow n} (h : owG_OK N X r) (k : ℕ) :
    owG_OK N X (r.1.rotate k, r.2.rotate k) := by
  obtain ⟨hl, hinv, hfr⟩ := h
  generalize hL : r.1.length = L at hl
  have c1 : ∀ i, i < L → (r.1.rotate k).getD i N.v0 = r.1.getD ((k + i) % L) N.v0 := by
    intro i hi
    rw [owG_getD_rotate _ _ _ _ (by rw [hL]; exact hi), hL, Nat.add_comm i k]
  have c2 : ∀ i, i < L → (r.1.rotate k).getD ((i + 1) % L) N.v0 = r.1.getD (((k + i) % L + 1) % L) N.v0 := by
    intro i hi
    rw [owG_getD_rotate _ _ _ _ (by rw [hL]; exact Nat.mod_lt _ (by omega)), hL, Nat.mod_add_mod, Nat.mod_add_mod,
      show i + 1 + k = k + i + 1 by omega]
  have c3 : ∀ i, i < L → (r.2.rotate k).getD i none = r.2.getD ((k + i) % L) none := by
    intro i hi
    rw [owG_getD_rotate _ _ _ _ (by rw [hl]; exact hi), hl, Nat.add_comm i k]
  have hsd : ∀ i, i < L → owG_sd N (r.1.rotate k, r.2.rotate k) i = owG_sd N r ((k + i) % L) := by
    intro i hi
    unfold owG_sd
    dsimp only
    rw [List.length_rotate, hL, c1 i hi, c2 i hi, c3 i hi]
  refine ⟨by simp [hl, hL], ?_, ?_⟩
  · intro i hi
    rw [List.length_rotate, hL] at hi ⊢
    have hj : (k + i) % L < L := Nat.mod_lt _ (by omega)
    have := hinv ((k + i) % L) (by rw [hL]; exact hj)
    rw [hL] at this
    rw [c1 i hi, c2 i hi, c3 i hi]
    exact this
  · have hmv : owG_mv N (r.1.rotate k, r.2.rotate k) = (((List.range L).map (owG_sd N r)).rotate k).filter
        fun d => decide (d.1 ≠ d.2.1) := by
      unfold owG_mv
      rw [owG_rotate_map_range]
      dsimp only
      rw [List.length_rotate, hL]
      congr 1
      exact List.map_congr_left fun i hi => hsd i (List.mem_range.mp hi)
    have hr := owG_filter_rotate ((List.range L).map (owG_sd N r)) (fun d => decide (d.1 ≠ d.2.1)) k
    rw [← hmv] at hr
    have : owG_mv N r = ((List.range L).map (owG_sd N r)).filter fun d => decide (d.1 ≠ d.2.1) := by
      unfold owG_mv
      rw [hL]
    rw [this] at hfr
    exact owG_free_rot hfr hr.symm

theorem owG_getD_set {α : Type*} (l : List α) (i j : ℕ) (a d : α) (hj : j < l.length) :
    (l.set i a).getD j d = if i = j then a else l.getD j d := by
  rw [owG_getD_eq _ _ _ (by rw [List.length_set]; exact hj), List.getElem_set, owG_getD_eq _ _ _ hj]

theorem owG_getD_range_map {α : Type*} (f : ℕ → α) {L i : ℕ} (d : α) (hi : i < L) :
    ((List.range L).map f).getD i d = f i := by
  rw [owG_getD_eq _ _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

theorem owG_ext_getD {α : Type*} {l l' : List α} (d : α) (hl : l.length = l'.length)
    (h : ∀ i, i < l.length → l.getD i d = l'.getD i d) : l = l' := by
  apply List.ext_getElem hl
  intro i h1 h2
  rw [← owG_getD_eq l i d h1, ← owG_getD_eq l' i d h2]
  exact h i h1

theorem owG_filter_swap {α : Type*} (P : α → Bool) (l₁ l₂ : List α) (a b c : α) (ha : P a = false)
    (hc : P c = false) : (l₁ ++ a :: b :: l₂).filter P = (l₁ ++ b :: c :: l₂).filter P := by
  simp [List.filter_cons, ha, hc]

/-- A pause move keeps a row in order, and its passages. -/
theorem owG_ok_pause {X : Finset (Fin n)} {r : TRow n} (h : owG_OK N X r) {p : ℕ} (hp1 : 1 ≤ p)
    (hpL : p < r.1.length) (hfree : r.2.getD (p - 1) none = none) :
    owG_OK N X (N.pauseMove r p) ∧ (N.pauseMove r p).1.length = r.1.length := by
  obtain ⟨hl, hinv, hfr⟩ := h
  generalize hL : r.1.length = L at hl hpL
  have h1L : (N.pauseMove r p).1.length = L := by
    unfold Net.pauseMove
    rw [List.length_set, hL]
  have h2L : (N.pauseMove r p).2.length = L := by
    unfold Net.pauseMove
    rw [List.length_set, List.length_set, hl]
  have hrow : ∀ i, i < L → (N.pauseMove r p).1.getD i N.v0 =
      if i = p then r.1.getD ((p + 1) % L) N.v0 else r.1.getD i N.v0 := by
    intro i hi
    unfold Net.pauseMove
    dsimp only
    rw [owG_getD_set _ _ _ _ _ (by rw [hL]; exact hi), hL]
    by_cases hip : i = p
    · rw [if_pos hip.symm, if_pos hip]
    · rw [if_neg (Ne.symm hip), if_neg hip]
  have htag : ∀ i, i < L → (N.pauseMove r p).2.getD i none =
      if i = p then none else if i = p - 1 then r.2.getD p none else r.2.getD i none := by
    intro i hi
    unfold Net.pauseMove
    dsimp only
    rw [owG_getD_set _ _ _ _ _ (by rw [List.length_set, hl]; exact hi),
      owG_getD_set _ _ _ _ _ (by rw [hl]; exact hi)]
    by_cases hip : i = p
    · rw [if_pos hip.symm, if_pos hip]
    · rw [if_neg (Ne.symm hip), if_neg hip]
      by_cases hiq : i = p - 1
      · rw [if_pos hiq.symm, if_pos hiq]
      · rw [if_neg (Ne.symm hiq), if_neg hiq]
  have hpp : (p + 1) % L ≠ p := by
    intro e
    rcases Nat.lt_or_ge (p + 1) L with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at e
      omega
    · rw [show p + 1 = L by omega, Nat.mod_self] at e
      omega
  have hpause : r.1.getD (p - 1) N.v0 = r.1.getD p N.v0 := by
    by_contra hne
    have := (hinv (p - 1) (by rw [hL]; omega)).mpr
      (by rw [hL, show p - 1 + 1 = p by omega, Nat.mod_eq_of_lt hpL]; exact hne)
    rw [hfree] at this
    exact absurd this (by simp)
  have hsd : ∀ i, i < L → owG_sd N (N.pauseMove r p) i =
      if i = p - 1 then owG_sd N r p
      else if i = p then (r.1.getD ((p + 1) % L) N.v0, r.1.getD ((p + 1) % L) N.v0, none)
      else owG_sd N r i := by
    intro i hi
    have hi1 : (i + 1) % L < L := Nat.mod_lt _ (by omega)
    unfold owG_sd
    rw [h1L, hrow i hi, hrow _ hi1, htag i hi, hL]
    by_cases hq : i = p - 1
    · have hip : i ≠ p := by omega
      have hnext : (i + 1) % L = p := by
        rw [show i + 1 = p by omega]
        exact Nat.mod_eq_of_lt hpL
      simp only [if_pos hq, if_neg hip, if_pos hnext]
      rw [hq, hpause]
    · by_cases hip : i = p
      · subst hip
        simp only [if_neg hq, if_neg hpp, if_true]
      · have hnext : (i + 1) % L ≠ p := by
          intro e
          rcases Nat.lt_or_ge (i + 1) L with h' | h'
          · rw [Nat.mod_eq_of_lt h'] at e
            omega
          · rw [show i + 1 = L by omega, Nat.mod_self] at e
            omega
        simp only [if_neg hq, if_neg hip, if_neg hnext]
  have hmv : owG_mv N (N.pauseMove r p) = owG_mv N r := by
    unfold owG_mv
    rw [h1L, hL]
    have hsplit : ∀ f : ℕ → Fin n × Fin n × Option (Tri n), (List.range L).map f =
        (List.range (p - 1)).map f ++ f (p - 1) :: f p :: (List.range' (p + 1) (L - p - 1)).map f := by
      intro f
      rw [owG_range_split f (show p - 1 < L by omega), show p - 1 + 1 = p by omega,
        show L - (p - 1) - 1 = (L - p - 1) + 1 by omega, List.range'_succ, List.map_cons]
    have e1 : (List.range (p - 1)).map (owG_sd N (N.pauseMove r p)) = (List.range (p - 1)).map (owG_sd N r) :=
      List.map_congr_left fun i hi => by
        have := List.mem_range.mp hi
        rw [hsd i (by omega), if_neg (by omega), if_neg (by omega)]
    have e2 : (List.range' (p + 1) (L - p - 1)).map (owG_sd N (N.pauseMove r p)) =
        (List.range' (p + 1) (L - p - 1)).map (owG_sd N r) :=
      List.map_congr_left fun i hi => by
        have := List.mem_range'_1.mp hi
        rw [hsd i (by omega), if_neg (by omega), if_neg (by omega)]
    have e3 : owG_sd N (N.pauseMove r p) (p - 1) = owG_sd N r p := by
      rw [hsd _ (by omega), if_pos rfl]
    have e4 : owG_sd N (N.pauseMove r p) p =
        (r.1.getD ((p + 1) % L) N.v0, r.1.getD ((p + 1) % L) N.v0, none) := by
      rw [hsd _ hpL, if_neg (by omega), if_pos rfl]
    have e5 : (owG_sd N r (p - 1)).1 = (owG_sd N r (p - 1)).2.1 := by
      unfold owG_sd
      dsimp only
      rw [hL, show p - 1 + 1 = p by omega, Nat.mod_eq_of_lt hpL]
      exact hpause
    rw [hsplit, hsplit, e1, e2, e3, e4]
    exact (owG_filter_swap _ _ _ _ _ _ (by simp [e5]) (by simp)).symm
  refine ⟨⟨by rw [h2L, h1L], ?_, by rw [hmv]; exact hfr⟩, by rw [h1L]⟩
  intro i hi
  rw [h1L] at hi
  show ((owG_sd N (N.pauseMove r p) i).2.2.isSome = true ↔
    (owG_sd N (N.pauseMove r p) i).1 ≠ (owG_sd N (N.pauseMove r p) i).2.1)
  rw [hsd i hi]
  by_cases hq : i = p - 1
  · rw [if_pos hq]
    exact hinv p (by rw [hL]; exact hpL)
  · rw [if_neg hq]
    by_cases hip : i = p
    · rw [if_pos hip]
      simp
    · rw [if_neg hip]
      exact hinv i (by rw [hL]; exact hi)

/-- The tags after a pause move at slot `p`: the tag of slot `p` (default `none`) is written at slot `p - 1`, then
slot `p` is set to `none`; a write out of range changes nothing, so the length is kept. For `p = 0` the result is
`t.set 0 none`. -/
def owG_tstep (t : List (Option (Tri n))) (p : ℕ) : List (Option (Tri n)) :=
  (t.set (p - 1) (t.getD p none)).set p none

/-- A schedule of pause moves is admissible from the tags `t` on `L` slots: each move `p` has `1 ≤ p < L` and
slot `p - 1` untagged in the current tags (`none`, also when out of range), the next move being tested on the tags
`owG_tstep` gives. The empty schedule is admissible. Not asserted: that slot `p` is tagged, or that `t` has length
`L`. -/
def owG_adm (L : ℕ) : List (Option (Tri n)) → List ℕ → Prop
  | _, [] => True
  | t, p :: rest => 1 ≤ p ∧ p < L ∧ t.getD (p - 1) none = none ∧ owG_adm L (owG_tstep t p) rest

/-- Along an admissible schedule of pause moves, a row stays in order. -/
theorem owG_ok_scan {X : Finset (Fin n)} : ∀ (sched : List ℕ) (r : TRow n), owG_OK N X r →
    owG_adm r.1.length r.2 sched → ∀ y ∈ sched.scanl N.pauseMove r, owG_OK N X y ∧ y.1.length = r.1.length
  | [], r, h, _, y, hy => by
    rw [List.scanl_nil, List.mem_singleton] at hy
    subst hy
    exact ⟨h, rfl⟩
  | p :: rest, r, h, hadm, y, hy => by
    obtain ⟨hp1, hpL, hfree, hrest⟩ := hadm
    rw [List.scanl_cons, List.mem_cons] at hy
    obtain ⟨h', hl'⟩ := owG_ok_pause h hp1 hpL hfree
    rcases hy with rfl | hy
    · exact ⟨h, rfl⟩
    · have := owG_ok_scan rest (N.pauseMove r p) h' (by rw [hl']; exact hrest) y hy
      rw [hl'] at this
      exact this

theorem owG_adm_append (L : ℕ) : ∀ (l₁ l₂ : List ℕ) (t : List (Option (Tri n))),
    owG_adm L t l₁ → owG_adm L (l₁.foldl owG_tstep t) l₂ → owG_adm L t (l₁ ++ l₂)
  | [], _, _, _, h₂ => h₂
  | _ :: l₁, l₂, _, ⟨a, b, c, h₁⟩, h₂ => ⟨a, b, c, owG_adm_append L l₁ l₂ _ h₁ h₂⟩

/-- The tagged slots of a list of tags `t`: the indices `q < t.length` whose entry is `some`, in increasing order;
`[]` when no entry is `some`. -/
def owG_ps (t : List (Option (Tri n))) : List ℕ := (List.range t.length).filter fun q => (t.getD q none).isSome

theorem owG_ps_spec (t : List (Option (Tri n))) :
    (owG_ps t).Pairwise (· < ·) ∧ (∀ q ∈ owG_ps t, q < t.length) ∧
      ∀ q, q < t.length → ((t.getD q none).isSome = true ↔ q ∈ owG_ps t) := by
  refine ⟨List.pairwise_lt_range.filter _, fun q hq => List.mem_range.mp (List.mem_filter.mp hq).1,
    fun q hq => ?_⟩
  unfold owG_ps
  rw [List.mem_filter, List.mem_range]
  exact ⟨fun h => ⟨hq, h⟩, fun h => h.2⟩

theorem owG_sorted_lt {l : List ℕ} (h : l.Pairwise (· < ·)) {i j : ℕ} (hij : i < j) (hj : j < l.length) :
    l.getD i 0 < l.getD j 0 := by
  rw [owG_getD_eq _ _ _ (by omega), owG_getD_eq _ _ _ hj]
  exact List.pairwise_iff_getElem.mp h i j (by omega) hj hij

theorem owG_sorted_ge {l : List ℕ} (h : l.Pairwise (· < ·)) : ∀ j, j < l.length → j ≤ l.getD j 0
  | 0, _ => Nat.zero_le _
  | j + 1, hj => by
    have := owG_sorted_ge h j (by omega)
    have := owG_sorted_lt h (show j < j + 1 by omega) hj
    omega

theorem owG_mem_getD {l : List ℕ} {v : ℕ} (h : v ∈ l) : ∃ r, r < l.length ∧ l.getD r 0 = v := by
  obtain ⟨r, hr, e⟩ := List.mem_iff_getElem.mp h
  exact ⟨r, hr, by rw [owG_getD_eq _ _ _ hr]; exact e⟩

theorem owG_getD_dflt {l : List ℕ} {j : ℕ} (d d' : ℕ) (hj : j < l.length) : l.getD j d = l.getD j d' := by
  rw [owG_getD_eq _ _ _ hj, owG_getD_eq _ _ _ hj]

/-- The tags while packing, a list of the length of `t`. With `s = owG_ps t` and `P = s.getD j t.length` (the slot
of tagged entry `j`, or `t.length` when at most `j` slots are tagged), entry `i` is: for `i < j`, the tag of slot
`s.getD i 0` (slot `0` when `i ≥ s.length`); otherwise, if `i + e = P`, the tag of slot `P` (`none` when
`P = t.length`); otherwise, if `P < i`, the tag of slot `i`; otherwise `none`. Meant for `j ≤ s.length` and
`j + e ≤ P`: the first `j` tags in slots `0, …, j - 1`, tag `j` (if `j < s.length`) moved down `e` slots to slot
`P - e`, the later tags in place; neither condition is assumed. -/
def owG_pk (t : List (Option (Tri n))) (j e : ℕ) : List (Option (Tri n)) :=
  (List.range t.length).map fun i =>
    if i < j then t.getD ((owG_ps t).getD i 0) none
    else if i + e = (owG_ps t).getD j t.length then t.getD ((owG_ps t).getD j t.length) none
    else if (owG_ps t).getD j t.length < i then t.getD i none else none

theorem owG_pk_zero (t : List (Option (Tri n))) : owG_pk t 0 0 = t := by
  obtain ⟨hs, hlt, hmem⟩ := owG_ps_spec t
  apply owG_ext_getD none (by simp [owG_pk])
  intro i hi
  have hi' : i < t.length := by simpa [owG_pk] using hi
  unfold owG_pk
  rw [owG_getD_range_map _ _ hi']
  simp only [Nat.not_lt_zero, if_false, Nat.add_zero]
  by_cases h1 : i = (owG_ps t).getD 0 t.length
  · rw [if_pos h1, ← h1]
  · rw [if_neg h1]
    by_cases h2 : (owG_ps t).getD 0 t.length < i
    · rw [if_pos h2]
    · rw [if_neg h2]
      cases ht : t.getD i none with
      | none => rfl
      | some f =>
        exfalso
        have hin := (hmem i hi').mp (by rw [ht]; rfl)
        obtain ⟨r, hr, e⟩ := owG_mem_getD hin
        have h0 : 0 < (owG_ps t).length := by omega
        rw [owG_getD_dflt _ 0 h0] at h1 h2
        rcases Nat.eq_zero_or_pos r with hr0 | hr0
        · subst hr0
          exact h1 e.symm
        · have := owG_sorted_lt hs hr0 hr
          omega

theorem owG_pk_step (t : List (Option (Tri n))) {j e : ℕ} (hj : j < (owG_ps t).length)
    (he : e < (owG_ps t).getD j t.length - j) :
    owG_adm t.length (owG_pk t j e) [(owG_ps t).getD j t.length - e] ∧
      owG_tstep (owG_pk t j e) ((owG_ps t).getD j t.length - e) = owG_pk t j (e + 1) := by
  obtain ⟨hs, hlt, hmem⟩ := owG_ps_spec t
  have hPL : (owG_ps t).getD j t.length < t.length := by
    rw [owG_getD_dflt _ 0 hj]
    exact hlt _ (by rw [owG_getD_eq _ _ _ hj]; exact List.getElem_mem hj)
  generalize hP : (owG_ps t).getD j t.length = P at hPL he
  have hlen : (owG_pk t j e).length = t.length := by simp [owG_pk]
  have hat : ∀ i, i < t.length → (owG_pk t j e).getD i none =
      if i < j then t.getD ((owG_ps t).getD i 0) none
      else if i + e = P then t.getD P none
      else if P < i then t.getD i none else none := by
    intro i hi
    unfold owG_pk
    rw [owG_getD_range_map _ _ hi, hP]
  refine ⟨⟨by omega, by omega, ?_, trivial⟩, ?_⟩
  · rw [hat _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · apply owG_ext_getD none (by unfold owG_tstep; simp [owG_pk])
    intro i hi
    have hi' : i < t.length := by unfold owG_tstep at hi; simpa [owG_pk] using hi
    have hpv : (owG_pk t j e).getD (P - e) none = t.getD P none := by
      rw [hat _ (by omega), if_neg (by omega), if_pos (by omega)]
    unfold owG_tstep
    rw [owG_getD_set _ _ _ _ _ (by rw [List.length_set, hlen]; exact hi'),
      owG_getD_set _ _ _ _ _ (by rw [hlen]; exact hi'), hpv, hat i hi']
    unfold owG_pk
    rw [owG_getD_range_map _ _ hi', hP]
    split_ifs <;> first | rfl | omega

theorem owG_pk_next (t : List (Option (Tri n))) {j : ℕ} (hj : j < (owG_ps t).length) :
    owG_pk t j ((owG_ps t).getD j t.length - j) = owG_pk t (j + 1) 0 := by
  obtain ⟨hs, hlt, hmem⟩ := owG_ps_spec t
  have hPj : j ≤ (owG_ps t).getD j t.length := by
    rw [owG_getD_dflt _ 0 hj]
    exact owG_sorted_ge hs j hj
  have hPP : (owG_ps t).getD j t.length < (owG_ps t).getD (j + 1) t.length := by
    rcases Nat.lt_or_ge (j + 1) (owG_ps t).length with h' | h'
    · rw [owG_getD_dflt _ 0 hj, owG_getD_dflt _ 0 h']
      exact owG_sorted_lt hs (show j < j + 1 by omega) h'
    · have e : (owG_ps t).getD (j + 1) t.length = t.length := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      rw [e, owG_getD_dflt _ 0 hj]
      exact hlt _ (by rw [owG_getD_eq _ _ _ hj]; exact List.getElem_mem hj)
  have hgap : ∀ i, (owG_ps t).getD j t.length < i → i < (owG_ps t).getD (j + 1) t.length → i < t.length →
      t.getD i none = none := by
    intro i h1 h2 hi
    cases ht : t.getD i none with
    | none => rfl
    | some f =>
      exfalso
      have hin := (hmem i hi).mp (by rw [ht]; rfl)
      obtain ⟨r, hr, e⟩ := owG_mem_getD hin
      rw [owG_getD_dflt _ 0 hj] at h1
      rcases Nat.lt_or_ge j r with hjr | hjr
      · rcases Nat.lt_or_ge (j + 1) (owG_ps t).length with h' | h'
        · rw [owG_getD_dflt _ 0 h'] at h2
          rcases Nat.eq_or_lt_of_le (show j + 1 ≤ r by omega) with h3 | h3
          · subst h3
            omega
          · have := owG_sorted_lt hs h3 hr
            omega
        · omega
      · rcases Nat.eq_or_lt_of_le hjr with h3 | h3
        · subst h3
          omega
        · have := owG_sorted_lt hs h3 hj
          omega
  apply owG_ext_getD none (by simp [owG_pk])
  intro i hi
  have hi' : i < t.length := by simpa [owG_pk] using hi
  unfold owG_pk
  rw [owG_getD_range_map _ _ hi', owG_getD_range_map _ _ hi']
  have hj0 : (owG_ps t).getD j 0 = (owG_ps t).getD j t.length := owG_getD_dflt _ _ hj
  generalize hP : (owG_ps t).getD j t.length = P at hPj hPP hgap hj0
  generalize hP' : (owG_ps t).getD (j + 1) t.length = P' at hPP hgap
  rcases lt_trichotomy i j with hij | hij | hij
  · have h1 : i < j + 1 := by omega
    simp only [if_pos hij, if_pos h1]
  · subst hij
    have h1 : ¬ i < i := lt_irrefl _
    have h2 : i + (P - i) = P := by omega
    have h3 : i < i + 1 := by omega
    simp only [if_neg h1, if_pos h2, if_pos h3, hj0]
  · have h1 : ¬ i < j := by omega
    have h2 : ¬ i + (P - j) = P := by omega
    have h3 : ¬ i < j + 1 := by omega
    simp only [if_neg h1, if_neg h2, if_neg h3, Nat.add_zero]
    split_ifs <;> first | rfl | (exfalso; omega) | exact hgap i (by omega) (by omega) hi' |
      exact (hgap i (by omega) (by omega) hi').symm | (subst_vars; rfl)

/-- The schedule of the moves of passage `j` while packing. -/
theorem owG_pk_block (t : List (Option (Tri n))) {j : ℕ} (hj : j < (owG_ps t).length) :
    ∀ g', g' ≤ (owG_ps t).getD j t.length - j →
      owG_adm t.length (owG_pk t j ((owG_ps t).getD j t.length - j - g'))
          (((List.range g').reverse).map fun d => j + d + 1) ∧
        (((List.range g').reverse).map fun d => j + d + 1).foldl owG_tstep
          (owG_pk t j ((owG_ps t).getD j t.length - j - g')) = owG_pk t j ((owG_ps t).getD j t.length - j)
  | 0, _ => by simp [owG_adm]
  | g' + 1, hg => by
    obtain ⟨ih1, ih2⟩ := owG_pk_block t hj g' (by omega)
    have hPj : j ≤ (owG_ps t).getD j t.length := by
      rw [owG_getD_dflt _ 0 hj]
      exact owG_sorted_ge (owG_ps_spec t).1 j hj
    obtain ⟨⟨a1, a2, a3, -⟩, st⟩ := owG_pk_step t hj (e := (owG_ps t).getD j t.length - j - (g' + 1)) (by omega)
    have hp : (owG_ps t).getD j t.length - ((owG_ps t).getD j t.length - j - (g' + 1)) = j + g' + 1 := by omega
    have he1 : (owG_ps t).getD j t.length - j - (g' + 1) + 1 = (owG_ps t).getD j t.length - j - g' := by omega
    rw [hp, he1] at st
    rw [hp] at a1 a2 a3
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]
    refine ⟨⟨a1, a2, a3, ?_⟩, ?_⟩
    · rw [st]
      exact ih1
    · rw [List.foldl_cons, st]
      exact ih2

/-- The schedule of `packMoves` is admissible. -/
theorem owG_adm_pack (t : List (Option (Tri n))) : owG_adm t.length t (packMoves t) := by
  have key : ∀ j, j ≤ (owG_ps t).length →
      owG_adm t.length t ((List.range j).flatMap fun j =>
          ((List.range ((owG_ps t).getD j 0 - j)).reverse.map fun d => j + d + 1)) ∧
        ((List.range j).flatMap fun j =>
          ((List.range ((owG_ps t).getD j 0 - j)).reverse.map fun d => j + d + 1)).foldl owG_tstep t =
          owG_pk t j 0 := by
    intro j
    induction j with
    | zero => intro _; simp [owG_adm, owG_pk_zero]
    | succ j ih =>
      intro hj
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hPj : j ≤ (owG_ps t).getD j t.length := by
        rw [owG_getD_dflt _ 0 (show j < (owG_ps t).length by omega)]
        exact owG_sorted_ge (owG_ps_spec t).1 j (by omega)
      obtain ⟨b1, b2⟩ := owG_pk_block t (show j < (owG_ps t).length by omega)
        ((owG_ps t).getD j t.length - j) le_rfl
      rw [Nat.sub_self] at b1 b2
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [owG_getD_dflt _ t.length (show j < (owG_ps t).length by omega)]
      refine ⟨owG_adm_append _ _ _ _ ih1 ?_, ?_⟩
      · rw [ih2]
        exact b1
      · rw [List.foldl_append, ih2, b2, owG_pk_next t (show j < (owG_ps t).length by omega)]
  have := (key (owG_ps t).length le_rfl).1
  unfold packMoves
  exact this

/-- Every frame of the transport of a row in order is in order, with as many slots. -/
theorem owG_ok_toNF {X : Finset (Fin n)} {r : TRow n} (h : owG_OK N X r) :
    ∀ y ∈ (N.toNF r).1, owG_OK N X y ∧ y.1.length = r.1.length := by
  intro y hy
  unfold Net.toNF at hy
  dsimp only at hy
  split at hy
  · simp at hy
  · rename_i q₀ _
    simp only [List.mem_append] at hy
    rcases hy with hy | hy
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hy
      exact ⟨owG_ok_rotate h (k + 1), List.length_rotate ..⟩
    · have h' := owG_ok_rotate h q₀
      have hl : (r.2.rotate q₀).length = (r.1.rotate q₀).length := by
        rw [List.length_rotate, List.length_rotate]
        exact h.1
      have hadm := owG_adm_pack (r.2.rotate q₀)
      rw [hl] at hadm
      have := owG_ok_scan (packMoves (r.2.rotate q₀)) (r.1.rotate q₀, r.2.rotate q₀) h' hadm y
        (List.mem_of_mem_tail hy)
      exact ⟨this.1, this.2.trans (List.length_rotate ..)⟩

theorem owG_hone_of_hit {E : ℕ → ℕ} {L : ℕ} {P : ℕ → Prop} (hmono : ∀ q, q < L → E q ≤ E (q + 1))
    (hhit : ∀ u, E 0 ≤ u → u < E L → P u → ∃ q, q < L ∧ E q = u) :
    ∀ q, q < L → ∀ u u', E q ≤ u → u < u' → u' < E (q + 1) → P u → P u' → False := by
  intro q hq u u' h1 h2 h3 _ hP'
  have h0 : E 0 ≤ E q := owG_mono_le hmono (Nat.zero_le q) hq.le
  have hL : E (q + 1) ≤ E L := owG_mono_le hmono (Nat.succ_le_of_lt hq) le_rfl
  obtain ⟨q', hq', e⟩ := hhit u' (by omega) (by omega) hP'
  rcases Nat.lt_or_ge q q' with h | h
  · have : E (q + 1) ≤ E q' := owG_mono_le hmono (show q + 1 ≤ q' by omega) hq'.le
    omega
  · have := owG_mono_le hmono h hq.le
    omega

/-- `E` lifts the list `s` of columns modulo `m`: `E q ≤ E (q + 1)` for `q < s.length`, `E s.length = E 0 + m`,
`E 0 < E (s.length - 1) < E s.length` (so `s` has at least two entries and `m ≥ 2`), entry `q` of `s` is `E q % m`
for `q < s.length`, and for each `q < s.length` at most one `u` with `E q ≤ u < E (q + 1)` has `P (u % m)`. Not
asserted: that `E` is strictly increasing, or that `s` is sorted. -/
def owG_Lift (m : ℕ) (P : ℕ → Prop) (s : List ℕ) (E : ℕ → ℕ) : Prop :=
  (∀ q, q < s.length → E q ≤ E (q + 1)) ∧ E s.length = E 0 + m ∧ E 0 < E (s.length - 1) ∧
    E (s.length - 1) < E s.length ∧ (∀ q, q < s.length → s.getD q 0 = E q % m) ∧
    ∀ q, q < s.length → ∀ u u', E q ≤ u → u < u' → u' < E (q + 1) → P (u % m) → P (u' % m) → False

theorem owG_ok_lift {X : Finset (Fin n)} (hX : N.Good X) (Z : Finset (Fin n × Fin n)) {s : List ℕ} {E : ℕ → ℕ}
    (h : owG_Lift (N.ring X).length (fun v => v ∈ moveCols (N.ringWord X Z)) s E) :
    owG_OK N X (N.selRow (N.ringWord X Z) (N.ringFaces X) s) ∧
      (N.selRow (N.ringWord X Z) (N.ringFaces X) s).1.length = s.length := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact owG_ok_selRow hX Z rfl E h1 h2 h3 h4 h5 h6

/-- Entry `q` of `t` for `q < t.length`, and the first entry plus `m`, `t.getD 0 0 + m`, for every `q ≥ t.length`
(`m` for the empty list). Used as the lift of a sorted list of columns; `t` is not assumed sorted. -/
def owG_E0 (t : List ℕ) (m q : ℕ) : ℕ := if q < t.length then t.getD q 0 else t.getD 0 0 + m

theorem owG_E0_lt {t : List ℕ} {m q : ℕ} (hq : q < t.length) : owG_E0 t m q = t.getD q 0 := if_pos hq

theorem owG_E0_len (t : List ℕ) (m : ℕ) (hL : 1 ≤ t.length) : owG_E0 t m t.length = owG_E0 t m 0 + m := by
  unfold owG_E0
  rw [if_neg (lt_irrefl _), if_pos (show 0 < t.length by omega)]

theorem owG_getD_mem {l : List ℕ} {q : ℕ} (hq : q < l.length) : l.getD q 0 ∈ l := by
  rw [owG_getD_eq _ _ _ hq]
  exact List.getElem_mem hq

theorem owG_sorted_le {l : List ℕ} (h : l.Pairwise (· ≤ ·)) {i j : ℕ} (hij : i ≤ j) (hj : j < l.length) :
    l.getD i 0 ≤ l.getD j 0 := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · rw [owG_getD_eq _ _ _ (by omega), owG_getD_eq _ _ _ hj]
    exact List.pairwise_iff_getElem.mp h i j (by omega) hj hlt

theorem owG_E0_mono {t : List ℕ} {m : ℕ} (hsort : t.Pairwise (· ≤ ·)) (hlt : ∀ v ∈ t, v < m) :
    ∀ q, q < t.length → owG_E0 t m q ≤ owG_E0 t m (q + 1) := by
  intro q hq
  rw [owG_E0_lt hq]
  rcases Nat.lt_or_ge (q + 1) t.length with h | h
  · rw [owG_E0_lt h]
    exact owG_sorted_le hsort (Nat.le_succ q) h
  · rw [show q + 1 = t.length by omega, owG_E0_len t m (by omega), owG_E0_lt (show 0 < t.length by omega)]
    have := hlt _ (owG_getD_mem hq)
    omega

theorem owG_E0_smono {t : List ℕ} {m : ℕ} (hsort : t.Pairwise (· < ·)) (hlt : ∀ v ∈ t, v < m) :
    ∀ q, q < t.length → owG_E0 t m q < owG_E0 t m (q + 1) := by
  intro q hq
  rw [owG_E0_lt hq]
  rcases Nat.lt_or_ge (q + 1) t.length with h | h
  · rw [owG_E0_lt h]
    exact owG_sorted_lt hsort (show q < q + 1 by omega) h
  · rw [show q + 1 = t.length by omega, owG_E0_len t m (by omega), owG_E0_lt (show 0 < t.length by omega)]
    have := hlt _ (owG_getD_mem hq)
    omega

theorem owG_E0_hit {t : List ℕ} {m : ℕ} (hsort : t.Pairwise (· ≤ ·)) (hlt : ∀ v ∈ t, v < m) (hL : 1 ≤ t.length)
    (u : ℕ) (_h1 : owG_E0 t m 0 ≤ u) (h2 : u < owG_E0 t m t.length) (h3 : u % m ∈ t) :
    ∃ q, q < t.length ∧ owG_E0 t m q = u := by
  have h0 : 0 < t.length := by omega
  have h0m := hlt _ (owG_getD_mem h0)
  rw [owG_E0_len t m hL] at h2
  rw [owG_E0_lt h0] at h2
  obtain ⟨q, hq, e⟩ := owG_mem_getD h3
  rcases Nat.lt_or_ge u m with hu | hu
  · rw [Nat.mod_eq_of_lt hu] at e
    exact ⟨q, hq, by rw [owG_E0_lt hq, e]⟩
  · exfalso
    have hmod : u % m = u - m := by
      rw [Nat.mod_eq_sub_mod hu, Nat.mod_eq_of_lt (show u - m < m by omega)]
    have := owG_sorted_le hsort (Nat.zero_le q) hq
    omega

theorem owG_two {l : List ℕ} (h : l.Pairwise (· < ·)) (hl : 2 ≤ l.length) : ∃ a ∈ l, ∃ b ∈ l, a < b :=
  ⟨l.getD 0 0, owG_getD_mem (by omega), l.getD 1 0, owG_getD_mem (by omega), owG_sorted_lt h (by omega) (by omega)⟩

theorem owG_lift_sorted {m : ℕ} {P : ℕ → Prop} {t : List ℕ} (hsort : t.Pairwise (· ≤ ·)) (hlt : ∀ v ∈ t, v < m)
    (hP : ∀ v, v < m → P v → v ∈ t) (h2 : ∃ a ∈ t, ∃ b ∈ t, a < b) : owG_Lift m P t (owG_E0 t m) := by
  obtain ⟨a, ha, b, hb, hab⟩ := h2
  obtain ⟨qa, hqa, ea⟩ := owG_mem_getD ha
  obtain ⟨qb, hqb, eb⟩ := owG_mem_getD hb
  have hL : 1 ≤ t.length := by omega
  have h0 : 0 < t.length := by omega
  have hm : 0 < m := by have := hlt _ ha; omega
  have hmono := owG_E0_mono hsort hlt
  refine ⟨hmono, owG_E0_len t m hL, ?_, ?_, ?_, owG_hone_of_hit hmono ?_⟩
  · rw [owG_E0_lt h0, owG_E0_lt (show t.length - 1 < t.length by omega)]
    have := owG_sorted_le hsort (Nat.zero_le qa) hqa
    have := owG_sorted_le hsort (show qb ≤ t.length - 1 by omega) (show t.length - 1 < t.length by omega)
    omega
  · rw [owG_E0_len t m hL, owG_E0_lt h0, owG_E0_lt (show t.length - 1 < t.length by omega)]
    have := hlt _ (owG_getD_mem (show t.length - 1 < t.length by omega))
    omega
  · intro q hq
    rw [owG_E0_lt hq, Nat.mod_eq_of_lt (hlt _ (owG_getD_mem hq))]
  · intro u h1 h2' h3
    exact owG_E0_hit hsort hlt hL u h1 h2' (hP _ (Nat.mod_lt _ hm) h3)

theorem owG_sub_one_mod {u m : ℕ} (hu : 1 ≤ u) (hm : 0 < m) : (u - 1) % m = (u % m + m - 1) % m := by
  apply owG_pred (Nat.mod_lt _ hm)
  rw [Nat.mod_add_mod, Nat.sub_add_cancel hu]

/-- Moving the column `a` of a sorted list of columns one step up, to `b`, a column not in the list. -/
theorem owG_lift_up {m : ℕ} {P : ℕ → Prop} {t : List ℕ} (hsort : t.Pairwise (· < ·)) (hlt : ∀ v ∈ t, v < m)
    (hL : 2 ≤ t.length) {r a b : ℕ} (hr : r < t.length) (hra : t.getD r 0 = a)
    (hb : b = (a + 1) % m) (hbt : b ∉ t) (hP : ∀ v, v < m → (P v ↔ (v ∈ t ∧ v ≠ a) ∨ v = b)) :
    owG_Lift m P (t.map fun i => if i = a then b else i)
      (fun q => owG_E0 t m q + if q = r ∨ q = r + t.length then 1 else 0) := by
  have h0 : 0 < t.length := by omega
  have hm : 0 < m := by have := hlt _ (owG_getD_mem hr); omega
  have hsort' : t.Pairwise (· ≤ ·) := hsort.imp le_of_lt
  have F1 : ∀ q, q < t.length → owG_E0 t m q = t.getD q 0 := fun q hq => owG_E0_lt hq
  have F2 : owG_E0 t m t.length = owG_E0 t m 0 + m := owG_E0_len t m (by omega)
  have F3 : ∀ q, q < t.length → owG_E0 t m q < owG_E0 t m (q + 1) := owG_E0_smono hsort hlt
  have Fm : ∀ q, q < t.length → owG_E0 t m q % m = t.getD q 0 := fun q hq => by
    rw [F1 q hq, Nat.mod_eq_of_lt (hlt _ (owG_getD_mem hq))]
  have FmL : owG_E0 t m t.length % m = t.getD 0 0 := by rw [F2, Nat.add_mod_right, Fm 0 h0]
  have F6 : ∀ q, q < t.length → t.getD q 0 = a → q = r := by
    intro q hq e
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := owG_sorted_lt hsort h hr
      omega
    · have := owG_sorted_lt hsort h hq
      omega
  have ha : a < m := by rw [← hra]; exact hlt _ (owG_getD_mem hr)
  have Fr : owG_E0 t m r = a := by rw [F1 r hr, hra]
  have F7 : ∀ q, q ≤ t.length → owG_E0 t m q % m ≠ b := by
    intro q hq e
    apply hbt
    rcases Nat.lt_or_ge q t.length with h | h
    · rw [Fm q h] at e
      rw [← e]
      exact owG_getD_mem h
    · rw [show q = t.length by omega, FmL] at e
      rw [← e]
      exact owG_getD_mem h0
  have F9 : ∀ q, q ≤ t.length → owG_E0 t m q ≠ a + 1 := by
    intro q hq e
    exact F7 q hq (by rw [e, ← hb])
  have hit0 := owG_E0_hit hsort' hlt (by omega)
  have hmono0 : ∀ q, q < t.length → owG_E0 t m q ≤ owG_E0 t m (q + 1) := fun q hq => (F3 q hq).le
  have F0 : r ≠ 0 ∨ owG_E0 t m 0 = a := by
    rcases Nat.eq_zero_or_pos r with h | h
    · right
      rw [← h]
      exact Fr
    · left
      omega
  have FL : r ≠ t.length - 1 ∨ owG_E0 t m (t.length - 1) = a := by
    by_cases h : r = t.length - 1
    · right
      rw [← h]
      exact Fr
    · left
      exact h
  have hmono : ∀ q, q < (t.map fun i => if i = a then b else i).length →
      (fun q => owG_E0 t m q + if q = r ∨ q = r + t.length then 1 else 0) q ≤
        (fun q => owG_E0 t m q + if q = r ∨ q = r + t.length then 1 else 0) (q + 1) := by
    intro q hq
    rw [List.length_map] at hq
    have := F3 q hq
    show owG_E0 t m q + _ ≤ owG_E0 t m (q + 1) + _
    split_ifs <;> omega
  refine ⟨hmono, ?_, ?_, ?_, ?_, owG_hone_of_hit hmono ?_⟩
  · rw [List.length_map]
    show owG_E0 t m t.length + _ = owG_E0 t m 0 + _ + m
    rw [F2]
    split_ifs <;> omega
  · rw [List.length_map]
    show owG_E0 t m 0 + _ < owG_E0 t m (t.length - 1) + _
    have m01 : owG_E0 t m 0 < owG_E0 t m 1 := F3 0 h0
    have m1L := owG_mono_le hmono0 (show 1 ≤ t.length - 1 by omega) (show t.length - 1 ≤ t.length by omega)
    have := F9 (t.length - 1) (by omega)
    split_ifs <;> omega
  · rw [List.length_map]
    show owG_E0 t m (t.length - 1) + _ < owG_E0 t m t.length + _
    have h1 := F3 (t.length - 1) (by omega)
    rw [show t.length - 1 + 1 = t.length by omega] at h1
    have := F9 t.length le_rfl
    split_ifs <;> omega
  · intro q hq
    rw [List.length_map] at hq
    rw [owG_getD_map t _ q 0 0 hq]
    show (if t.getD q 0 = a then b else t.getD q 0) =
      (owG_E0 t m q + if q = r ∨ q = r + t.length then 1 else 0) % m
    by_cases hqr : q = r
    · rw [hqr, if_pos hra, if_pos (Or.inl rfl), Fr, hb]
    · have hqa : t.getD q 0 ≠ a := fun e => hqr (F6 q hq e)
      have hc : ¬(q = r ∨ q = r + t.length) := by omega
      rw [if_neg hqa, if_neg hc, Nat.add_zero, Fm q hq]
  · intro u h1 h2 h3
    rw [List.length_map] at h2
    change owG_E0 t m 0 + (if 0 = r ∨ 0 = r + t.length then 1 else 0) ≤ u at h1
    change u < owG_E0 t m t.length + (if t.length = r ∨ t.length = r + t.length then 1 else 0) at h2
    rw [List.length_map]
    rw [hP _ (Nat.mod_lt _ hm)] at h3
    rcases h3 with ⟨h3, h4⟩ | h3
    · have hu1 : u < owG_E0 t m t.length := by
        by_contra hcon
        have hr0 : r = 0 := by split_ifs at h2 <;> omega
        have hu : u = owG_E0 t m t.length := by split_ifs at h2 <;> omega
        apply h4
        rw [hu, FmL]
        rw [hr0] at hra
        exact hra
      obtain ⟨q, hq, e⟩ := hit0 u (by split_ifs at h1 <;> omega) hu1 h3
      have hqr : q ≠ r := by
        intro hq'
        apply h4
        rw [← e, hq', Fm r hr, hra]
      have hc : ¬(q = r ∨ q = r + t.length) := by omega
      refine ⟨q, hq, ?_⟩
      show owG_E0 t m q + _ = u
      rw [if_neg hc, e, Nat.add_zero]
    · have hu0 : owG_E0 t m 0 < u := by
        have : owG_E0 t m 0 ≠ u := fun e => F7 0 (Nat.zero_le _) (by rw [e, h3])
        split_ifs at h1 <;> omega
      have hmod : (u - 1) % m = a := by
        rw [owG_sub_one_mod (u := u) (by omega) hm, h3]
        exact (owG_pred ha hb).symm
      have hu1 : u - 1 < owG_E0 t m t.length := by split_ifs at h2 <;> omega
      obtain ⟨q, hq, e⟩ := hit0 (u - 1) (by omega) hu1 (by rw [hmod, ← hra]; exact owG_getD_mem hr)
      have hqr : q = r := F6 q hq (by rw [← Fm q hq, e, hmod])
      refine ⟨r, hr, ?_⟩
      show owG_E0 t m r + _ = u
      rw [if_pos (Or.inl rfl)]
      rw [hqr] at e
      omega

/-- Moving the column `a` of a sorted list of columns one step down, to `b`, a column not in the list. -/
theorem owG_lift_down {m : ℕ} {P : ℕ → Prop} {t : List ℕ} (hsort : t.Pairwise (· < ·)) (hlt : ∀ v ∈ t, v < m)
    (hL : 2 ≤ t.length) {r a b : ℕ} (hr : r < t.length) (hra : t.getD r 0 = a) (hbm : b < m)
    (hb : a = (b + 1) % m) (hbt : b ∉ t) (hP : ∀ v, v < m → (P v ↔ (v ∈ t ∧ v ≠ a) ∨ v = b)) :
    owG_Lift m P (t.map fun i => if i = a then b else i)
      (fun q => owG_E0 t m q + m - if q = r ∨ q = r + t.length then 1 else 0) := by
  have h0 : 0 < t.length := by omega
  have hm : 0 < m := by omega
  have hsort' : t.Pairwise (· ≤ ·) := hsort.imp le_of_lt
  have F1 : ∀ q, q < t.length → owG_E0 t m q = t.getD q 0 := fun q hq => owG_E0_lt hq
  have F2 : owG_E0 t m t.length = owG_E0 t m 0 + m := owG_E0_len t m (by omega)
  have F3 : ∀ q, q < t.length → owG_E0 t m q < owG_E0 t m (q + 1) := owG_E0_smono hsort hlt
  have Fm : ∀ q, q < t.length → owG_E0 t m q % m = t.getD q 0 := fun q hq => by
    rw [F1 q hq, Nat.mod_eq_of_lt (hlt _ (owG_getD_mem hq))]
  have FmL : owG_E0 t m t.length % m = t.getD 0 0 := by rw [F2, Nat.add_mod_right, Fm 0 h0]
  have F6 : ∀ q, q < t.length → t.getD q 0 = a → q = r := by
    intro q hq e
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := owG_sorted_lt hsort h hr
      omega
    · have := owG_sorted_lt hsort h hq
      omega
  have ha : a < m := by rw [← hra]; exact hlt _ (owG_getD_mem hr)
  have hba : b = (a + m - 1) % m := owG_pred hbm hb
  have Fr : owG_E0 t m r = a := by rw [F1 r hr, hra]
  have F7 : ∀ q, q ≤ t.length → owG_E0 t m q % m ≠ b := by
    intro q hq e
    apply hbt
    rcases Nat.lt_or_ge q t.length with h | h
    · rw [Fm q h] at e
      rw [← e]
      exact owG_getD_mem h
    · rw [show q = t.length by omega, FmL] at e
      rw [← e]
      exact owG_getD_mem h0
  have F11 : ∀ q, q ≤ t.length → owG_E0 t m q + 1 ≠ a := by
    intro q hq e
    apply F7 q hq
    rw [hba, ← e, show owG_E0 t m q + 1 + m - 1 = owG_E0 t m q + m by omega, Nat.add_mod_right]
  have F12 : ∀ q, q ≤ t.length → owG_E0 t m q ≠ a + m - 1 := by
    intro q hq e
    exact F7 q hq (by rw [e, ← hba])
  have hit0 := owG_E0_hit hsort' hlt (by omega)
  have hmono0 : ∀ q, q < t.length → owG_E0 t m q ≤ owG_E0 t m (q + 1) := fun q hq => (F3 q hq).le
  have F0 : r ≠ 0 ∨ owG_E0 t m 0 = a := by
    rcases Nat.eq_zero_or_pos r with h | h
    · right
      rw [← h]
      exact Fr
    · left
      omega
  have FL : r ≠ t.length - 1 ∨ owG_E0 t m (t.length - 1) = a := by
    by_cases h : r = t.length - 1
    · right
      rw [← h]
      exact Fr
    · left
      exact h
  have hmono : ∀ q, q < (t.map fun i => if i = a then b else i).length →
      (fun q => owG_E0 t m q + m - if q = r ∨ q = r + t.length then 1 else 0) q ≤
        (fun q => owG_E0 t m q + m - if q = r ∨ q = r + t.length then 1 else 0) (q + 1) := by
    intro q hq
    rw [List.length_map] at hq
    have := F3 q hq
    show owG_E0 t m q + m - _ ≤ owG_E0 t m (q + 1) + m - _
    split_ifs <;> omega
  refine ⟨hmono, ?_, ?_, ?_, ?_, owG_hone_of_hit hmono ?_⟩
  · rw [List.length_map]
    show owG_E0 t m t.length + m - _ = owG_E0 t m 0 + m - _ + m
    rw [F2]
    split_ifs <;> omega
  · rw [List.length_map]
    show owG_E0 t m 0 + m - _ < owG_E0 t m (t.length - 1) + m - _
    have m01 : owG_E0 t m 0 < owG_E0 t m 1 := F3 0 h0
    have m1L := owG_mono_le hmono0 (show 1 ≤ t.length - 1 by omega) (show t.length - 1 ≤ t.length by omega)
    have := F11 0 (Nat.zero_le _)
    split_ifs <;> omega
  · rw [List.length_map]
    show owG_E0 t m (t.length - 1) + m - _ < owG_E0 t m t.length + m - _
    have h1 := F3 (t.length - 1) (by omega)
    rw [show t.length - 1 + 1 = t.length by omega] at h1
    have := F12 (t.length - 1) (by omega)
    split_ifs <;> omega
  · intro q hq
    rw [List.length_map] at hq
    rw [owG_getD_map t _ q 0 0 hq]
    show (if t.getD q 0 = a then b else t.getD q 0) =
      (owG_E0 t m q + m - if q = r ∨ q = r + t.length then 1 else 0) % m
    by_cases hqr : q = r
    · rw [hqr, if_pos hra, if_pos (Or.inl rfl), Fr, hba]
    · have hqa : t.getD q 0 ≠ a := fun e => hqr (F6 q hq e)
      have hc : ¬(q = r ∨ q = r + t.length) := by omega
      rw [if_neg hqa, if_neg hc, Nat.sub_zero, Nat.add_mod_right, Fm q hq]
  · intro u h1 h2 h3
    rw [List.length_map] at h2
    change owG_E0 t m 0 + m - (if 0 = r ∨ 0 = r + t.length then 1 else 0) ≤ u at h1
    change u < owG_E0 t m t.length + m - (if t.length = r ∨ t.length = r + t.length then 1 else 0) at h2
    rw [List.length_map]
    rw [hP _ (Nat.mod_lt _ hm)] at h3
    rw [F2] at h2
    rcases h3 with ⟨h3, h4⟩ | h3
    · have hu0 : owG_E0 t m 0 + m ≤ u := by
        by_contra hcon
        have hr0 : r = 0 := by split_ifs at h1 <;> omega
        have hu : u = a + m - 1 := by
          rcases F0 with h | h
          · omega
          · split_ifs at h1 <;> omega
        apply hbt
        rw [hba, ← hu]
        exact h3
      have hsub : (u - m) % m = u % m := (Nat.mod_eq_sub_mod (by omega)).symm
      obtain ⟨q, hq, e⟩ := hit0 (u - m) (by omega) (by rw [F2]; split_ifs at h2 <;> omega)
        (by rw [hsub]; exact h3)
      have hqr : q ≠ r := by
        intro hq'
        apply h4
        rw [← hsub, ← e, hq', Fm r hr, hra]
      have hc : ¬(q = r ∨ q = r + t.length) := by omega
      refine ⟨q, hq, ?_⟩
      show owG_E0 t m q + m - _ = u
      rw [if_neg hc, e]
      omega
    · have hge : m ≤ u + 1 := by split_ifs at h1 <;> omega
      have hvmod : (u + 1 - m) % m = a := by
        rw [← Nat.mod_eq_sub_mod hge, ← Nat.mod_add_mod, h3, hb]
      have hv1 : u + 1 - m < owG_E0 t m t.length := by
        by_contra hcon
        have hr0 : r ≠ 0 := by split_ifs at h2 with hc <;> omega
        have hv : u + 1 - m = owG_E0 t m t.length := by rw [F2]; split_ifs at h2 <;> omega
        apply hr0
        exact (F6 0 h0 (by rw [← FmL, ← hv, hvmod])).symm
      obtain ⟨q, hq, e⟩ := hit0 (u + 1 - m) (by split_ifs at h1 <;> omega) hv1
        (by rw [hvmod, ← hra]; exact owG_getD_mem hr)
      have hqr : q = r := F6 q hq (by rw [← Fm q hq, e, hvmod])
      refine ⟨r, hr, ?_⟩
      show owG_E0 t m r + m - _ = u
      rw [if_pos (Or.inl rfl)]
      rw [hqr] at e
      omega

/-- The tube's columns `i₀ + 2k`: one column with `P` in each gap if no two consecutive columns have `P`. -/
theorem owG_lift_tube {m c i₀ : ℕ} {P : ℕ → Prop} (hm : m = 2 * c) (hc : 2 ≤ c)
    (hpair : ∀ u, P (u % m) → P ((u + 1) % m) → False) :
    owG_Lift m P ((List.range c).map fun k => (i₀ + 2 * k) % m) (fun k => i₀ + 2 * k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [List.length_map, List.length_range]
  · intro q _
    omega
  · omega
  · omega
  · omega
  · intro q hq
    exact owG_getD_range_map _ _ hq
  · intro q _ u u' h1 h2 h3 hP hP'
    have hu' : u' = u + 1 := by omega
    rw [hu'] at hP'
    exact hpair u hP hP'

theorem owG_mv_ne_one (M : Net n) {W : List (Fin n)} {m : ℕ} (hW : W.length = m) (hm : 0 < m) :
    (moveCols W).length ≠ 1 := by
  intro h1
  obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp h1
  have humem : u ∈ moveCols W := by rw [hu]; exact List.mem_singleton_self u
  have hum : u < m := by
    have := (List.mem_filter.mp humem).1
    rw [List.mem_range, hW] at this
    exact this
  have hmv := (owG_mem_moveCols (N := M) hW hm u).mp (by rw [Nat.mod_eq_of_lt hum]; exact humem)
  have := owG_const (N := M) hW hm (a := u) (d₁ := 1) m (by omega) (fun d hd1 hd2 hmem => by
    rw [hu, List.mem_singleton] at hmem
    exact owG_mod_ne (x := u) (k := d) (by omega) hd2 (hmem.trans (Nat.mod_eq_of_lt hum).symm))
  rw [Nat.add_mod_right] at this
  exact hmv this.symm

theorem owG_const_all {W : List (Fin n)} {m : ℕ} (hW : W.length = m) (hm : 0 < m) (h0 : moveCols W = [])
    {i : ℕ} (hi : i < m) : W.getD i N.v0 = W.getD 0 N.v0 := by
  have := owG_const (N := N) hW hm (a := 0) (d₁ := 0) i (Nat.zero_le _) (fun d _ _ hmem => by
    rw [h0] at hmem
    simp at hmem)
  simp only [Nat.zero_add, Nat.zero_mod, Nat.mod_eq_of_lt hi] at this
  exact this.symm

theorem owG_mv_lt {W : List (Fin n)} {m : ℕ} (hW : W.length = m) : ∀ v ∈ moveCols W, v < m := by
  intro v hv
  have := (List.mem_filter.mp hv).1
  rw [List.mem_range, hW] at this
  exact this

theorem owG_mv_sorted (W : List (Fin n)) : (moveCols W).Pairwise (· < ·) := List.pairwise_lt_range.filter _

/-- The two selections of a flip at column `j`, between words that differ exactly at `j`, each move at most `c`
times. -/
theorem owG_flipSel {W₀ W₁ : List (Fin n)} {m j c : ℕ} (hW0 : W₀.length = m) (hW1 : W₁.length = m) (hm : 3 ≤ m)
    (hj : j < m) (hagree : ∀ i, i < m → i ≠ j → W₁.getD i N.v0 = W₀.getD i N.v0)
    (hdiff : W₁.getD j N.v0 ≠ W₀.getD j N.v0) (hc : 0 < c) (hA : (moveCols W₀).length ≤ c)
    (hB : (moveCols W₁).length ≤ c) :
    (∃ E, owG_Lift m (fun v => v ∈ moveCols W₀) (flipSel W₀ W₁ j c).1 E) ∧
      (∃ E, owG_Lift m (fun v => v ∈ moveCols W₁) (flipSel W₀ W₁ j c).2 E) ∧
      (flipSel W₀ W₁ j c).1.length = c ∧ (flipSel W₀ W₁ j c).2.length = c := by
  have hm0 : 0 < m := by omega
  have hAs := owG_mv_sorted W₀
  have hBs := owG_mv_sorted W₁
  have hAlt := owG_mv_lt hW0
  have hBlt := owG_mv_lt hW1
  have hA1 := owG_mv_ne_one N hW0 hm0
  have hB1 := owG_mv_ne_one N hW1 hm0
  obtain ⟨jm, hjm⟩ : ∃ jm, jm = (j + m - 1) % m := ⟨_, rfl⟩
  have hjm_lt : jm < m := by rw [hjm]; exact Nat.mod_lt _ hm0
  have hjm1 : (jm + 1) % m = j := by
    rw [hjm, Nat.mod_add_mod, show j + m - 1 + 1 = j + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have hjmj : jm ≠ j := by
    intro e
    have h1 := owG_mod_ne (x := j) (k := 1) (m := m) (by omega) (by omega)
    rw [Nat.mod_eq_of_lt hj] at h1
    rw [e] at hjm1
    exact h1 hjm1
  have hcols : ∀ u, u < m → u ≠ j → u ≠ jm → (u ∈ moveCols W₁ ↔ u ∈ moveCols W₀) := by
    intro u hu h1 h2
    have hu1 : (u + 1) % m ≠ j := by
      intro e
      apply h2
      rw [hjm]
      exact owG_pred hu e.symm
    rw [← Nat.mod_eq_of_lt hu, owG_mem_moveCols (N := N) hW1 hm0, owG_mem_moveCols (N := N) hW0 hm0,
      Nat.mod_eq_of_lt hu, hagree u hu h1, hagree _ (Nat.mod_lt _ hm0) hu1]
  unfold flipSel
  dsimp only
  rw [hW0, ← hjm]
  generalize hKdef : (List.range m).filter (fun i => decide (i ∈ moveCols W₀ ∨ i ∈ moveCols W₁)) = K
  have hKmem : ∀ v, v ∈ K ↔ v < m ∧ (v ∈ moveCols W₀ ∨ v ∈ moveCols W₁) := by
    intro v
    rw [← hKdef, List.mem_filter, List.mem_range, decide_eq_true_iff]
  have hKs : K.Pairwise (· < ·) := by rw [← hKdef]; exact List.pairwise_lt_range.filter _
  have hKnd : K.Nodup := by rw [← hKdef]; exact List.nodup_range.filter _
  by_cases hK : K.length ≤ c
  · -- both rows select `K`, its first column repeated
    rw [if_pos hK]
    have htwo : ∃ a ∈ K, ∃ b ∈ K, a < b := by
      rcases Nat.lt_or_ge 1 (moveCols W₀).length with h2 | h2
      · obtain ⟨a, ha, b, hb, hab⟩ := owG_two hAs h2
        exact ⟨a, (hKmem a).mpr ⟨hAlt a ha, Or.inl ha⟩, b, (hKmem b).mpr ⟨hAlt b hb, Or.inl hb⟩, hab⟩
      rcases Nat.lt_or_ge 1 (moveCols W₁).length with h3 | h3
      · obtain ⟨a, ha, b, hb, hab⟩ := owG_two hBs h3
        exact ⟨a, (hKmem a).mpr ⟨hBlt a ha, Or.inr ha⟩, b, (hKmem b).mpr ⟨hBlt b hb, Or.inr hb⟩, hab⟩
      exfalso
      have h0 : moveCols W₀ = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h1 : moveCols W₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hi : (j + 1) % m < m := Nat.mod_lt _ hm0
      have hij : (j + 1) % m ≠ j := by
        have := owG_mod_ne (x := j) (k := 1) (m := m) (by omega) (by omega)
        rwa [Nat.mod_eq_of_lt hj] at this
      apply hdiff
      rw [owG_const_all (N := N) hW1 hm0 h1 hj, owG_const_all (N := N) hW0 hm0 h0 hj,
        ← owG_const_all (N := N) hW1 hm0 h1 hi, ← owG_const_all (N := N) hW0 hm0 h0 hi, hagree _ hi hij]
    have hKne : K ≠ [] := by
      intro e
      obtain ⟨a, ha, -⟩ := htwo
      rw [e] at ha
      simp at ha
    obtain ⟨k0, Kt, hKc⟩ := List.exists_cons_of_ne_nil hKne
    have hK' := hK
    rw [hKc, List.length_cons] at hK'
    have hsub : ∀ v ∈ K, v ∈ List.replicate (c - K.length + 1) (K.headD 0) ++ K.tail := by
      intro v hv
      rw [hKc] at hv ⊢
      simp only [List.headD_cons, List.tail_cons, List.length_cons]
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
      · exact List.mem_append_right _ hv
    have hsort : (List.replicate (c - K.length + 1) (K.headD 0) ++ K.tail).Pairwise (· ≤ ·) := by
      rw [hKc]
      simp only [List.headD_cons, List.tail_cons, List.length_cons]
      rw [hKc] at hKs
      have hc' := List.pairwise_cons.mp hKs
      refine List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), hc'.2.imp le_of_lt, ?_⟩
      intro a ha b hb
      rw [List.eq_of_mem_replicate ha]
      exact (hc'.1 b hb).le
    have hlt : ∀ v ∈ List.replicate (c - K.length + 1) (K.headD 0) ++ K.tail, v < m := by
      intro v hv
      rw [hKc] at hv
      simp only [List.headD_cons, List.tail_cons, List.length_cons] at hv
      rcases List.mem_append.mp hv with hv | hv
      · rw [List.eq_of_mem_replicate hv]
        exact ((hKmem k0).mp (by rw [hKc]; exact List.mem_cons_self)).1
      · exact ((hKmem v).mp (by rw [hKc]; exact List.mem_cons_of_mem _ hv)).1
    have hlen : (List.replicate (c - K.length + 1) (K.headD 0) ++ K.tail).length = c := by
      rw [hKc]
      simp only [List.headD_cons, List.tail_cons, List.length_cons, List.length_append, List.length_replicate]
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := htwo
    have htwo' : ∃ a ∈ List.replicate (c - K.length + 1) (K.headD 0) ++ K.tail,
        ∃ b ∈ List.replicate (c - K.length + 1) (K.headD 0) ++ K.tail, a < b := ⟨a, hsub a ha, b, hsub b hb, hab⟩
    exact ⟨⟨_, owG_lift_sorted hsort hlt (fun v hv hP => hsub v ((hKmem v).mpr ⟨hv, Or.inl hP⟩)) htwo'⟩,
      ⟨_, owG_lift_sorted hsort hlt (fun v hv hP => hsub v ((hKmem v).mpr ⟨hv, Or.inr hP⟩)) htwo'⟩, hlen, hlen⟩
  · -- the relabel case
    rw [if_neg hK]
    have hbex : ∃ b, b ∈ K ∧ b ∉ moveCols W₀ := by
      by_contra hcon
      simp only [not_exists, not_and, not_not] at hcon
      have := (List.subperm_of_subset hKnd (fun v hv => hcon v hv)).length_le
      omega
    have haex : ∃ a, a ∈ K ∧ a ∉ moveCols W₁ := by
      by_contra hcon
      simp only [not_exists, not_and, not_not] at hcon
      have := (List.subperm_of_subset hKnd (fun v hv => hcon v hv)).length_le
      omega
    obtain ⟨b, hbK, hbA⟩ := hbex
    obtain ⟨a, haK, haB⟩ := haex
    have hbB : b ∈ moveCols W₁ := ((hKmem b).mp hbK).2.resolve_left hbA
    have haA : a ∈ moveCols W₀ := ((hKmem a).mp haK).2.resolve_right haB
    have hbm : b < m := ((hKmem b).mp hbK).1
    have ham : a < m := ((hKmem a).mp haK).1
    have hb2 : b = j ∨ b = jm := by
      by_contra hcon
      simp only [not_or] at hcon
      exact hbA ((hcols b hbm hcon.1 hcon.2).mp hbB)
    have ha2 : a = j ∨ a = jm := by
      by_contra hcon
      simp only [not_or] at hcon
      exact haB ((hcols a ham hcon.1 hcon.2).mpr haA)
    have hab : a ≠ b := fun e => hbA (e ▸ haA)
    have hAc : (moveCols W₀).length = c := by
      have hsub : K ⊆ b :: moveCols W₀ := by
        intro v hv
        rcases (hKmem v).mp hv with ⟨hvm, hv' | hv'⟩
        · exact List.mem_cons_of_mem _ hv'
        · by_cases hvA : v ∈ moveCols W₀
          · exact List.mem_cons_of_mem _ hvA
          · have h2 : v = j ∨ v = jm := by
              by_contra hcon
              simp only [not_or] at hcon
              exact hvA ((hcols v hvm hcon.1 hcon.2).mp hv')
            have hva : v ≠ a := fun e => hvA (e ▸ haA)
            have : v = b := by omega
            rw [this]
            exact List.mem_cons_self
      have := (List.subperm_of_subset hKnd hsub).length_le
      simp only [List.length_cons] at this
      omega
    have hA2 : 2 ≤ (moveCols W₀).length := by omega
    refine ⟨⟨_, owG_lift_sorted (hAs.imp le_of_lt) hAlt (fun v _ h => h) (owG_two hAs hA2)⟩, ?_, hAc,
      by rw [List.length_map]; exact hAc⟩
    by_cases hjmA : jm ∈ moveCols W₀
    · have ha' : a = jm := by
        rcases ha2 with h | h
        · exfalso
          have : b = jm := by omega
          exact hbA (this ▸ hjmA)
        · exact h
      have hb' : b = j := by omega
      have hmap : ((moveCols W₀).map fun i => if jm ∈ moveCols W₀ then (if i = jm then j else i)
          else (if i = j then jm else i)) = (moveCols W₀).map fun i => if i = jm then j else i := by
        apply List.map_congr_left
        intro i _
        rw [if_pos hjmA]
      rw [hmap]
      obtain ⟨r, hr, hra⟩ := owG_mem_getD hjmA
      refine ⟨_, owG_lift_up hAs hAlt hA2 hr hra hjm1.symm (by rw [← hb']; exact hbA) ?_⟩
      intro v hv
      show v ∈ moveCols W₁ ↔ _
      constructor
      · intro hvB
        by_cases hvb : v = j
        · exact Or.inr hvb
        · left
          have hvjm : v ≠ jm := fun e => haB (by rw [ha', ← e]; exact hvB)
          exact ⟨(hcols v hv hvb hvjm).mp hvB, hvjm⟩
      · rintro (⟨hvA, hvjm⟩ | hvj)
        · by_cases hvb : v = j
          · rw [hvb, ← hb']
            exact hbB
          · exact (hcols v hv hvb hvjm).mpr hvA
        · rw [hvj, ← hb']
          exact hbB
    · have ha' : a = j := by
        rcases ha2 with h | h
        · exact h
        · exact absurd (h ▸ haA) hjmA
      have hb' : b = jm := by omega
      have hmap : ((moveCols W₀).map fun i => if jm ∈ moveCols W₀ then (if i = jm then j else i)
          else (if i = j then jm else i)) = (moveCols W₀).map fun i => if i = j then jm else i := by
        apply List.map_congr_left
        intro i _
        rw [if_neg hjmA]
      rw [hmap]
      have hjA : j ∈ moveCols W₀ := ha' ▸ haA
      obtain ⟨r, hr, hra⟩ := owG_mem_getD hjA
      refine ⟨_, owG_lift_down hAs hAlt hA2 hr hra hjm_lt hjm1.symm hjmA ?_⟩
      intro v hv
      show v ∈ moveCols W₁ ↔ _
      constructor
      · intro hvB
        by_cases hvb : v = jm
        · exact Or.inr hvb
        · left
          have hvj : v ≠ j := fun e => haB (by rw [ha', ← e]; exact hvB)
          exact ⟨(hcols v hv hvj hvb).mp hvB, hvj⟩
      · rintro (⟨hvA, hvj⟩ | hvjm)
        · by_cases hvb : v = jm
          · rw [hvb, ← hb']
            exact hbB
          · exact (hcols v hv hvj hvb).mpr hvA
        · rw [hvjm, ← hb']
          exact hbB

/-- If `c` of the `2c` cyclic columns have `Q` and no two consecutive ones do, every column without `Q` follows
one with `Q`. -/
theorem owG_alt_fill {m c : ℕ} (hm : m = 2 * c) (Q : ℕ → Bool)
    (hlen : ((List.range m).filter Q).length = c)
    (halt : ∀ v, v < m → Q v = true → Q ((v + 1) % m) = false) {v : ℕ} (hv : v < m) (hvS : Q v = false) :
    ∃ u, u < m ∧ Q u = true ∧ (u + 1) % m = v := by
  have hm0 : 0 < m := by omega
  have htot := List.length_eq_length_filter_add (l := List.range m) Q
  rw [List.length_range, hlen] at htot
  have hsub : ((List.range m).filter Q).map (fun u => (u + 1) % m) ⊆ (List.range m).filter fun x => !Q x := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    rw [List.mem_filter, List.mem_range] at hu
    rw [List.mem_filter, List.mem_range]
    exact ⟨Nat.mod_lt _ hm0, by rw [halt u hu.1 hu.2]; rfl⟩
  have hnd : (((List.range m).filter Q).map (fun u => (u + 1) % m)).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb e => ?_) (List.nodup_range.filter _)
    rw [List.mem_filter, List.mem_range] at ha hb
    calc a = ((a + 1) % m + m - 1) % m := owG_pred ha.1 rfl
      _ = ((b + 1) % m + m - 1) % m := by rw [e]
      _ = b := (owG_pred hb.1 rfl).symm
  have hperm := (List.subperm_of_subset hnd hsub).perm_of_length_le (by rw [List.length_map]; omega)
  have hvT : v ∈ (List.range m).filter fun x => !Q x := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨hv, by rw [hvS]; rfl⟩
  obtain ⟨u, hu, e⟩ := List.mem_map.mp (hperm.symm.subset hvT)
  rw [List.mem_filter, List.mem_range] at hu
  exact ⟨u, hu.1, hu.2, e⟩

theorem owG_filter_mv_len {W : List (Fin n)} {m : ℕ} (hW : W.length = m) :
    ((List.range m).filter fun v => decide (v ∈ moveCols W)).length = (moveCols W).length := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _)
    (List.Pairwise.imp (fun h => ne_of_lt h) (owG_mv_sorted W))).mpr
  intro v
  rw [List.mem_filter, List.mem_range, decide_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨owG_mv_lt hW v h, h⟩⟩

/-- The tube's two selections, on words whose moves are complementary, the first with `c` moves no two of them
consecutive. -/
theorem owG_tubeSel {W₀ W₁ : List (Fin n)} {m c : ℕ} (hW0 : W₀.length = m) (hm : m = 2 * c) (hc : 2 ≤ c)
    (hcomp : ∀ u, u < m → (u ∈ moveCols W₀ ↔ u ∉ moveCols W₁)) (hA : (moveCols W₀).length = c)
    (halt : ∀ u, u < m → u ∈ moveCols W₀ → (u + 1) % m ∉ moveCols W₀) (i₀ : ℕ) :
    owG_Lift m (fun v => v ∈ moveCols W₀) ((List.range c).map fun k => (i₀ + 2 * k) % m) (fun k => i₀ + 2 * k) ∧
      owG_Lift m (fun v => v ∈ moveCols W₁) ((List.range c).map fun k => (i₀ + 2 * k) % m)
        (fun k => i₀ + 2 * k) := by
  have hm0 : 0 < m := by omega
  refine ⟨owG_lift_tube hm hc fun u h1 h2 => ?_, owG_lift_tube hm hc fun u h1 h2 => ?_⟩
  · apply halt _ (Nat.mod_lt _ hm0) h1
    rw [Nat.mod_add_mod]
    exact h2
  · have h1' : u % m ∉ moveCols W₀ := fun h => (hcomp _ (Nat.mod_lt _ hm0)).mp h h1
    have h2' : (u + 1) % m ∉ moveCols W₀ := fun h => (hcomp _ (Nat.mod_lt _ hm0)).mp h h2
    obtain ⟨w, hw, hwA, e⟩ := owG_alt_fill hm (fun v => decide (v ∈ moveCols W₀))
      (by rw [owG_filter_mv_len hW0, hA])
      (fun v hv h => decide_eq_false (halt v hv (of_decide_eq_true h)))
      (Nat.mod_lt _ hm0) (decide_eq_false h2')
    apply h1'
    have : w = u % m := by
      calc w = ((w + 1) % m + m - 1) % m := owG_pred hw rfl
        _ = ((u % m + 1) % m + m - 1) % m := by rw [e, Nat.mod_add_mod]
        _ = u % m := (owG_pred (Nat.mod_lt _ hm0) rfl).symm
    rw [← this]
    exact of_decide_eq_true hwA

theorem owG_word_len (X : Finset (Fin n)) (Z : Finset (Fin n × Fin n)) :
    (N.ringWord X Z).length = (N.ring X).length :=
  List.length_map ..

theorem owG_word_getD {X : Finset (Fin n)} (Z : Finset (Fin n × Fin n)) {i : ℕ} (hi : i < (N.ring X).length) :
    (N.ringWord X Z).getD i N.v0 = owG_w N X Z i := by
  unfold Net.ringWord owG_w
  rw [owG_getD_eq _ _ _ (by rw [List.length_map]; exact hi), List.getElem_map, owG_e_lt hi]

theorem owG_ringU_eq {X : Finset (Fin n)} {j : ℕ} (hj : j < (N.ring X).length) :
    N.ringU X j = upair (owG_e N X j).1 (owG_e N X j).2 := by
  unfold Net.ringU
  rw [List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some, owG_e_lt hj]

theorem owG_ringU_mem {X : Finset (Fin n)} {j : ℕ} (hj : j < (N.ring X).length) : N.ringU X j ∈ N.ringSet X := by
  unfold Net.ringSet
  rw [List.mem_toFinset, owG_ringU_eq hj, owG_e_lt hj]
  exact List.mem_map.mpr ⟨_, List.getElem_mem hj, rfl⟩

/-- Two cut edges with the same unordered pair are equal. -/
theorem owG_upair_cut {X : Finset (Fin n)} {a b a' b' : Fin n} (ha : a ∈ X) (hb : b ∉ X) (ha' : a' ∈ X)
    (hb' : b' ∉ X) (h : upair a b = upair a' b') : a = a' ∧ b = b' := by
  unfold upair at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have hab : a ≠ b' := fun e => hb' (by rw [← e]; exact ha)
  have hba : b ≠ a' := fun e => hb (by rw [e]; exact ha')
  rcases le_total a b with h3 | h3 <;> rcases le_total a' b' with h4 | h4
  · rw [min_eq_left h3, min_eq_left h4] at h1
    rw [max_eq_right h3, max_eq_right h4] at h2
    exact ⟨h1, h2⟩
  · rw [min_eq_left h3, min_eq_right h4] at h1
    exact absurd h1 hab
  · rw [min_eq_right h3, min_eq_left h4] at h1
    exact absurd h1 hba
  · rw [min_eq_right h3, min_eq_right h4] at h1
    rw [max_eq_left h3, max_eq_left h4] at h2
    exact ⟨h2, h1⟩

theorem owG_upair_inj {X : Finset (Fin n)} (hX : N.Good X) {i j : ℕ}
    (h : upair (owG_e N X i).1 (owG_e N X i).2 = upair (owG_e N X j).1 (owG_e N X j).2) :
    i % (N.ring X).length = j % (N.ring X).length := by
  obtain ⟨hi1, hi2, -⟩ := owG_e_mem hX i
  obtain ⟨hj1, hj2, -⟩ := owG_e_mem hX j
  obtain ⟨e1, e2⟩ := owG_upair_cut hi1 hi2 hj1 hj2 h
  exact owG_e_inj hX (Prod.ext e1 e2)

theorem owG_w_insert_ne {X : Finset (Fin n)} (hX : N.Good X) (Z : Finset (Fin n × Fin n)) {i j : ℕ}
    (hi : i < (N.ring X).length) (hj : j < (N.ring X).length) (hij : i ≠ j) :
    owG_w N X (insert (N.ringU X j) Z) i = owG_w N X Z i := by
  have hne : upair (owG_e N X i).1 (owG_e N X i).2 ≠ N.ringU X j := by
    rw [owG_ringU_eq hj]
    intro e
    have := owG_upair_inj hX e
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
    exact hij this
  unfold owG_w
  simp only [Finset.mem_insert, hne, false_or]

theorem owG_w_insert_eq {X : Finset (Fin n)} (Z : Finset (Fin n × Fin n)) {j : ℕ} (hj : j < (N.ring X).length) :
    owG_w N X (insert (N.ringU X j) Z) j = (owG_e N X j).2 := by
  unfold owG_w
  rw [if_pos (Finset.mem_insert.mpr (Or.inl (owG_ringU_eq hj).symm))]

theorem owG_w_not {X : Finset (Fin n)} (Z : Finset (Fin n × Fin n)) {j : ℕ} (hj : j < (N.ring X).length)
    (h : N.ringU X j ∉ Z) : owG_w N X Z j = (owG_e N X j).1 := by
  unfold owG_w
  rw [if_neg (by rw [← owG_ringU_eq hj]; exact h)]

theorem owG_e_ringSet {X : Finset (Fin n)} (hX : N.Good X) (i : ℕ) :
    upair (owG_e N X i).1 (owG_e N X i).2 ∈ N.ringSet X := by
  have hm : 0 < (N.ring X).length := by have := (N.ring_cycle hX).2.1; omega
  rw [← owG_e_mod X i, ← owG_ringU_eq (Nat.mod_lt i hm)]
  exact owG_ringU_mem (Nat.mod_lt i hm)

theorem owG_w_disj {X : Finset (Fin n)} (hX : N.Good X) {Z : Finset (Fin n × Fin n)} (h : Disjoint Z (N.ringSet X))
    (i : ℕ) : owG_w N X Z i = (owG_e N X i).1 := by
  unfold owG_w
  rw [if_neg (fun h' => Finset.disjoint_left.mp h h' (owG_e_ringSet hX i))]

theorem owG_w_union {X : Finset (Fin n)} (hX : N.Good X) (Z : Finset (Fin n × Fin n)) (i : ℕ) :
    owG_w N X (Z ∪ N.ringSet X) i = (owG_e N X i).2 := by
  unfold owG_w
  rw [if_pos (Finset.mem_union_right _ (owG_e_ringSet hX i))]

/-- Two words agreeing off column `j` move at the same columns other than `j - 1` and `j`. -/
theorem owG_cols_agree {W₀ W₁ : List (Fin n)} {m j : ℕ} (hW0 : W₀.length = m) (hW1 : W₁.length = m) (hm0 : 0 < m)
    (hagree : ∀ i, i < m → i ≠ j → W₁.getD i N.v0 = W₀.getD i N.v0) {u : ℕ} (hu : u < m) (h1 : u ≠ j)
    (h2 : (u + 1) % m ≠ j) : (u ∈ moveCols W₁ ↔ u ∈ moveCols W₀) := by
  rw [← Nat.mod_eq_of_lt hu, owG_mem_moveCols (N := N) hW1 hm0, owG_mem_moveCols (N := N) hW0 hm0,
    Nat.mod_eq_of_lt hu, hagree u hu h1, hagree _ (Nat.mod_lt _ hm0) h2]

/-- The strip of a flip: both rows in order, with `c` slots. -/
theorem owG_ok_flip {X : Finset (Fin n)} (hX : N.Good X) {c j : ℕ} (hc : 0 < c) (x : Finset (Fin n × Fin n))
    (hj : j < (N.ring X).length) (hjx : N.ringU X j ∉ x) (hA : (moveCols (N.ringWord X x)).length ≤ c)
    (hB : (moveCols (N.ringWord X (insert (N.ringU X j) x))).length ≤ c) :
    (owG_OK N X (N.stripRows X c x (.flip j)).1 ∧ (N.stripRows X c x (.flip j)).1.1.length = c) ∧
      (owG_OK N X (N.stripRows X c x (.flip j)).2 ∧ (N.stripRows X c x (.flip j)).2.1.length = c) := by
  have hm3 : 3 ≤ (N.ring X).length := (N.ring_cycle hX).2.1
  obtain ⟨⟨E₀, hE₀⟩, ⟨E₁, hE₁⟩, hL₀, hL₁⟩ := owG_flipSel (N := N) (owG_word_len X x)
    (owG_word_len X (insert (N.ringU X j) x)) hm3 hj
    (fun i hi hij => by rw [owG_word_getD _ hi, owG_word_getD _ hi, owG_w_insert_ne hX x hi hj hij])
    (by
      rw [owG_word_getD _ hj, owG_word_getD _ hj, owG_w_insert_eq x hj, owG_w_not x hj hjx]
      intro e
      exact (owG_e_mem hX j).2.1 (by rw [e]; exact (owG_e_mem hX j).1))
    hc hA hB
  obtain ⟨ok0, len0⟩ := owG_ok_lift hX x hE₀
  obtain ⟨ok1, len1⟩ := owG_ok_lift hX (insert (N.ringU X j) x) hE₁
  exact ⟨⟨ok0, len0.trans hL₀⟩, ⟨ok1, len1.trans hL₁⟩⟩

/-- The strip of the tube: both rows in order, with `c` slots. -/
theorem owG_ok_tube {X : Finset (Fin n)} (hX : N.Good X) {c : ℕ} {x : Finset (Fin n × Fin n)}
    (hdisj : Disjoint x (N.ringSet X)) (hm : (N.ring X).length = 2 * c)
    (hA : (moveCols (N.ringWord X x)).length = c)
    (halt : ∀ u, u < (N.ring X).length → u ∈ moveCols (N.ringWord X x) →
      (u + 1) % (N.ring X).length ∉ moveCols (N.ringWord X x)) :
    (owG_OK N X (N.stripRows X c x .tube).1 ∧ (N.stripRows X c x .tube).1.1.length = c) ∧
      (owG_OK N X (N.stripRows X c x .tube).2 ∧ (N.stripRows X c x .tube).2.1.length = c) := by
  have hm3 : 3 ≤ (N.ring X).length := (N.ring_cycle hX).2.1
  have hm0 : 0 < (N.ring X).length := by omega
  have hc : 2 ≤ c := by omega
  have hG : (N.ringFaces X).length = (N.ring X).length := List.length_map ..
  obtain ⟨i₀, hsel⟩ : ∃ i₀, tubeSel X (N.ringFaces X) c =
      (List.range c).map fun k => (i₀ + 2 * k) % (N.ringFaces X).length := ⟨_, rfl⟩
  rw [hG] at hsel
  have hcomp : ∀ u, u < (N.ring X).length →
      (u ∈ moveCols (N.ringWord X x) ↔ u ∉ moveCols (N.ringWord X (x ∪ N.ringSet X))) := by
    intro u hu
    have hu1 : (u + 1) % (N.ring X).length < (N.ring X).length := Nat.mod_lt _ hm0
    rw [← Nat.mod_eq_of_lt hu, owG_mem_moveCols (N := N) (owG_word_len X _) hm0,
      owG_mem_moveCols (N := N) (owG_word_len X _) hm0, Nat.mod_eq_of_lt hu,
      owG_word_getD _ hu, owG_word_getD _ hu, owG_word_getD _ hu1, owG_word_getD _ hu1,
      owG_w_mod, owG_w_mod, owG_w_disj hX hdisj, owG_w_disj hX hdisj, owG_w_union hX, owG_w_union hX]
    obtain ⟨-, -, -, -, -, -, hcase⟩ := owG_pivot hX
      (rfl : owG_e N X u = ((owG_e N X u).1, (owG_e N X u).2))
      (rfl : owG_e N X (u + 1) = ((owG_e N X (u + 1)).1, (owG_e N X (u + 1)).2))
    have hne : owG_e N X (u + 1) ≠ owG_e N X u := by
      intro e
      exact owG_mod_ne (x := u) (k := 1) (by omega) (by omega) (owG_e_inj hX e)
    rcases hcase with ⟨e1, -, -⟩ | ⟨e2, -, -⟩
    · exact ⟨fun h => absurd e1.symm h, fun h => absurd
        (fun e : (owG_e N X u).2 = (owG_e N X (u + 1)).2 => hne (Prod.ext e1 e.symm)) h⟩
    · exact ⟨fun _ h => h e2.symm, fun _ e => hne (Prod.ext e.symm e2)⟩
  obtain ⟨hL0, hL1⟩ := owG_tubeSel (owG_word_len X x) hm hc hcomp hA halt i₀
  obtain ⟨ok0, len0⟩ := owG_ok_lift hX x hL0
  obtain ⟨ok1, len1⟩ := owG_ok_lift hX (x ∪ N.ringSet X) hL1
  have hs : ((List.range c).map fun k => (i₀ + 2 * k) % (N.ring X).length).length = c := by simp
  show (owG_OK N X (N.selRow (N.ringWord X x) (N.ringFaces X) (tubeSel X (N.ringFaces X) c)) ∧
      (N.selRow (N.ringWord X x) (N.ringFaces X) (tubeSel X (N.ringFaces X) c)).1.length = c) ∧
    (owG_OK N X (N.selRow (N.ringWord X (x ∪ N.ringSet X)) (N.ringFaces X) (tubeSel X (N.ringFaces X) c)) ∧
      (N.selRow (N.ringWord X (x ∪ N.ringSet X)) (N.ringFaces X) (tubeSel X (N.ringFaces X) c)).1.length = c)
  rw [hsel]
  exact ⟨⟨ok0, len0.trans hs⟩, ⟨ok1, len1.trans hs⟩⟩

theorem owG_flip_lt {σ : Order n} {X : Finset (Fin n)} {c : ℕ} {x z : Finset (Fin n × Fin n)} {j : ℕ}
    (hst : N.chainStep σ X c x z = .flip j) : j < (N.ring X).length := by
  unfold Net.chainStep at hst
  split at hst
  · rename_i i hf
    injection hst with e
    subst e
    exact List.mem_range.mp (List.mem_of_find?_eq_some hf)
  · cases hst

/-- At a tube step the word of the state has no two consecutive moves: flipping the ring edge between them would
not raise the energy, and the chain would have flipped it. -/
theorem owG_tube_alt {σ : Order n} {c k : ℕ} (hX : N.Good (σ.X (k + 1))) {x z : Finset (Fin n × Fin n)}
    (hst : N.chainStep σ (σ.X (k + 1)) c x z = .tube) (hdisj : Disjoint x (N.ringSet (σ.X (k + 1))))
    (hz : N.ringSet (σ.X (k + 1)) ⊆ z) (hx : N.Between σ k x)
    (hx' : N.Between σ k (x ∪ N.ringSet (σ.X (k + 1)))) (hE : N.energy σ x ≤ c) :
    ∀ u, u < (N.ring (σ.X (k + 1))).length → u ∈ moveCols (N.ringWord (σ.X (k + 1)) x) →
      (u + 1) % (N.ring (σ.X (k + 1))).length ∉ moveCols (N.ringWord (σ.X (k + 1)) x) := by
  intro u hu hmu hmj
  have hm0 : 0 < (N.ring (σ.X (k + 1))).length := by omega
  have hj : (u + 1) % (N.ring (σ.X (k + 1))).length < (N.ring (σ.X (k + 1))).length := Nat.mod_lt _ hm0
  have hmem := owG_ringU_mem (N := N) hj
  have hbtw : N.Between σ k (insert (N.ringU (σ.X (k + 1)) ((u + 1) % (N.ring (σ.X (k + 1))).length)) x) := by
    refine ⟨fun e he => hx'.1 e ?_, fun e he hl => Finset.mem_insert_of_mem (hx.2 e he hl)⟩
    rcases Finset.mem_insert.mp he with rfl | he
    · exact Finset.mem_union_right _ hmem
    · exact Finset.mem_union_left _ he
  have hsub : ∀ v ∈ moveCols (N.ringWord (σ.X (k + 1))
      (insert (N.ringU (σ.X (k + 1)) ((u + 1) % (N.ring (σ.X (k + 1))).length)) x)),
      v ∈ moveCols (N.ringWord (σ.X (k + 1)) x) := by
    intro v hv
    have hvm : v < (N.ring (σ.X (k + 1))).length := owG_mv_lt (owG_word_len _ _) v hv
    by_cases h1 : v = (u + 1) % (N.ring (σ.X (k + 1))).length
    · rw [h1]
      exact hmj
    by_cases h2 : v = u
    · rw [h2]
      exact hmu
    have h3 : (v + 1) % (N.ring (σ.X (k + 1))).length ≠ (u + 1) % (N.ring (σ.X (k + 1))).length := by
      intro e
      exact h2 ((owG_pred hvm e.symm).trans (owG_pred hu rfl).symm)
    exact (owG_cols_agree (N := N) (owG_word_len _ _) (owG_word_len _ _) hm0
      (fun i hi hij => by rw [owG_word_getD _ hi, owG_word_getD _ hi, owG_w_insert_ne hX x hi hj hij])
      hvm h1 h3).mp hv
  have hle := (List.subperm_of_subset (List.Pairwise.imp (fun h => ne_of_lt h) (owG_mv_sorted _)) hsub).length_le
  rw [N.moves_eq_energy hX hbtw, N.moves_eq_energy hX hx] at hle
  unfold Net.chainStep at hst
  split at hst
  · cases hst
  · rename_i hf
    rw [List.find?_eq_none] at hf
    exact hf _ (List.mem_range.mpr hj)
      (decide_eq_true ⟨hz hmem, fun h => Finset.disjoint_left.mp hdisj h hmem, by omega⟩)

theorem owG_chain_mono {xs : List (Finset (Fin n × Fin n))}
    (hstep : ∀ (i : ℕ) (hi : i + 1 < xs.length), xs[i] ⊆ xs[i + 1]) :
    ∀ (i j : ℕ) (hij : i ≤ j) (hj : j < xs.length), xs[i] ⊆ xs[j] := by
  intro i j hij hj
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ d ih => exact (ih (by omega) (by omega)).trans (hstep (i + d) (by omega))

theorem owG_chain_last {xs : List (Finset (Fin n × Fin n))} {z : Finset (Fin n × Fin n)}
    (hstep : ∀ (i : ℕ) (hi : i + 1 < xs.length), xs[i] ⊆ xs[i + 1]) (hlast : xs.getLast? = some z) :
    ∀ (i : ℕ) (hi : i < xs.length), xs[i] ⊆ z := by
  intro i hi
  have hz : xs[xs.length - 1]'(by omega) = z := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  have := owG_chain_mono hstep i (xs.length - 1) (by omega) (by omega)
  rw [hz] at this
  exact this

/-- Both strip rows of a step of chain `k` are in order, with `c` slots. -/
theorem owG_ok_strip {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) (hc : 0 < c) {k : ℕ} (hk : k + 2 ≤ n)
    {x : Finset (Fin n × Fin n)}
    (hx : x ∈ (N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k)
      (N.boxMin σ (k + 1))).dropLast) :
    (owG_OK N (σ.X (k + 1))
        (N.stripRows (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1)))).1 ∧
        (N.stripRows (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1)))).1.1.length = c) ∧
      (owG_OK N (σ.X (k + 1))
        (N.stripRows (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1)))).2 ∧
        (N.stripRows (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1)))).2.1.length = c) := by
  have hX : N.Good (σ.X (k + 1)) := h.1 (k + 1) (by omega) (by omega)
  obtain ⟨-, hlast, hall, hstep⟩ := N.chain_spec h hk
  set xs := N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k)
    (N.boxMin σ (k + 1)) with hxs
  obtain ⟨i, hi, rfl⟩ : ∃ i, ∃ hi : i + 1 < xs.length, xs[i] = x := by
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_dropLast] at hi
    exact ⟨i, by omega, by rw [← e, List.getElem_dropLast]⟩
  have hmono : ∀ (i : ℕ) (hi : i + 1 < xs.length), xs[i] ⊆ xs[i + 1] := by
    intro i' hi'
    rcases hstep i' hi' with ⟨j, -, -, e⟩ | ⟨-, -, e, -, -⟩
    · rw [e]
      exact Finset.subset_insert _ _
    · rw [e]
      exact Finset.subset_union_left
  have hA := hall _ (List.getElem_mem (show i < xs.length by omega))
  have hB := hall _ (List.getElem_mem hi)
  rcases hstep i hi with ⟨j, hst, hjx, hnext⟩ | ⟨hst, hdisj, hnext, hE, hm⟩
  · rw [hst]
    rw [hnext] at hB
    apply owG_ok_flip hX hc _ (owG_flip_lt hst) hjx
    · rw [N.moves_eq_energy hX hA.1]
      exact hA.2
    · rw [N.moves_eq_energy hX hB.1]
      exact hB.2
  · have hz : N.ringSet (σ.X (k + 1)) ⊆ N.boxMin σ (k + 1) := by
      have := owG_chain_last hmono hlast (i + 1) hi
      rw [hnext] at this
      exact Finset.subset_union_right.trans this
    rw [hnext] at hB
    have halt := owG_tube_alt hX hst hdisj hz hA.1 hB.1 hA.2
    rw [hst]
    exact owG_ok_tube hX hdisj hm (by rw [N.moves_eq_energy hX hA.1]; exact hE) halt

/-- Every frame of the movie after the first is in order, with `c` slots. -/
theorem owG_frames_ok {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) (hc : 0 < c) :
    ∀ F ∈ (N.movieFrames σ c).2, owG_OK N F.1.X (F.1.row, F.1.tag) ∧ F.1.row.length = c := by
  intro F hF
  unfold Net.movieFrames at hF
  dsimp only at hF
  obtain ⟨k, hk, hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨x, hx, hF⟩ := List.mem_flatMap.mp hF
  rw [List.mem_range] at hk
  have hk2 : k + 2 ≤ n := by omega
  obtain ⟨⟨ok1, len1⟩, ⟨ok2, len2⟩⟩ := owG_ok_strip h hc hk2 hx
  unfold Net.stepFrames at hF
  dsimp only at hF
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hF
  rcases hF with (⟨r, hr, rfl⟩ | rfl) | ⟨⟨r, d⟩, hrd, rfl⟩
  · split at hr
    · simp at hr
    · simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · have := owG_ok_toNF ok1 r (List.dropLast_subset _ hr)
        exact ⟨this.1, this.2.trans len1⟩
      · exact ⟨ok1, len1⟩
  · exact ⟨ok2, len2⟩
  · have := owG_ok_toNF ok2 r (List.of_mem_zip hrd).1
    exact ⟨this.1, this.2.trans len2⟩

/-- The frame of a passage is in order, with `c` slots. -/
theorem owG_frame_pass {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) (p : (N.orderSweep σ c).Pass) :
    owG_OK N (N.orderX σ c p.1.1) ((N.frameAt σ c p.1.1).row, (N.frameAt σ c p.1.1).tag) ∧
      (N.frameAt σ c p.1.1).row.length = c := by
  have hc : 0 < c := Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.2.isLt
  have ht0 : (p.1.1 : ℕ) ≠ 0 := by
    intro e
    apply p.2
    have h0 : p.1.1 = 0 := Fin.ext (by simp [e])
    rw [h0]
    exact (orderSweep_validFamily h).2.1 _ _
  have hT : (p.1.1 : ℕ) ≤ (N.movieFrames σ c).2.length := Nat.lt_succ_iff.mp p.1.1.isLt
  obtain ⟨t, ht⟩ : ∃ t, (p.1.1 : ℕ) = t + 1 := ⟨(p.1.1 : ℕ) - 1, by omega⟩
  have htT : t < (N.movieFrames σ c).2.length := by omega
  have hF : N.frameAt σ c p.1.1 = ((N.movieFrames σ c).2[t]'htT).1 := by
    unfold Net.frameAt Net.frameList
    rw [ht, List.getD_cons_succ, owG_getD_eq _ _ _ (by rw [List.length_map]; exact htT), List.getElem_map]
  have := owG_frames_ok h hc _ (List.getElem_mem htT)
  unfold Net.orderX
  rw [hF]
  exact this

/-- W4: every turn is a cap, with `κ = 1` before its vertex joins the prefix and `0` after. -/
theorem orderSweep_isCap {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) (p : (N.orderSweep σ c).Pass) :
    (N.orderSweep σ c).IsCap (orderBand h) p (!decide (p.dst ∈ N.orderX σ c p.1.1)) := by
  obtain ⟨hok, hlen⟩ := owG_frame_pass h p
  exact owG_isCap_of_pos h p (owG_hfree p hlen hok.2.2)

/-- Every frame of the block of one chain step carries the prefix of its chain. -/
private theorem owE_stepFrames_X (X : Finset (Fin n)) (c : ℕ) (x : Finset (Fin n × Fin n)) (st : ChainStep) :
    ∀ p ∈ N.stepFrames X c x st, p.1.X = X := by
  intro p hp
  simp only [stepFrames, List.mem_append, List.mem_map, List.mem_singleton] at hp
  rcases hp with (⟨r, -, rfl⟩ | rfl) | ⟨rd, -, rfl⟩ <;> rfl

/-- The prefixes of the frames increase along the movie. -/
private theorem owE_frameList_X (σ : Order n) (c : ℕ) :
    ((N.frameList σ c).map Frame.X).Pairwise (· ⊆ ·) := by
  have hX : ∀ {i j : ℕ}, i ≤ j → σ.X i ⊆ σ.X j := fun hij v hv => by
    rw [Order.mem_X] at hv ⊢
    omega
  have hmem : ∀ k, ∀ p ∈ ((N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k)
      (N.boxMin σ (k + 1))).dropLast.flatMap fun x => N.stepFrames (σ.X (k + 1)) c x
        (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1)))), p.1.X = σ.X (k + 1) := by
    intro k p hp
    obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp hp
    exact owE_stepFrames_X _ _ _ _ p hx
  have hall : ∀ p ∈ (N.movieFrames σ c).2, ∃ k, p.1.X = σ.X (k + 1) := by
    intro p hp
    obtain ⟨k, -, hp⟩ := List.mem_flatMap.mp hp
    exact ⟨k, hmem k p hp⟩
  have htail : ((N.movieFrames σ c).2.map fun p => p.1.X).Pairwise (· ⊆ ·) := by
    rw [List.pairwise_map]
    show List.Pairwise _ ((List.range (n - 1)).flatMap _)
    rw [List.pairwise_flatMap]
    refine ⟨fun k _ => List.pairwise_of_forall_mem_list fun a ha b hb => ?_, ?_⟩
    · rw [hmem k a ha, hmem k b hb]
    · refine List.pairwise_lt_range.imp ?_
      intro k k' hkk' a ha b hb
      rw [hmem k a ha, hmem k' b hb]
      exact hX (by omega)
  have hhead : (N.movieFrames σ c).1.X = σ.X 1 := rfl
  simp only [frameList, List.map_cons, List.map_map]
  refine List.Pairwise.cons ?_ ?_
  · intro A hA
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA
    obtain ⟨k, hk⟩ := hall p hp
    rw [hhead, Function.comp_apply, hk]
    exact hX (by omega)
  · simpa [Function.comp_def] using htail

/-- The prefixes annotating the frames increase. -/
theorem orderX_mono {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {t t' : ℕ} (ht : t ≤ t')
    (ht' : t' ≤ (N.orderSweep σ c).T) : N.orderX σ c t ⊆ N.orderX σ c t' := by
  have _ := h
  have hP := owE_frameList_X (N := N) σ c
  have hlen : (N.frameList σ c).length = (N.orderSweep σ c).T + 1 := by simp [frameList, orderSweep]
  rcases Nat.lt_or_eq_of_le ht with hlt | rfl
  · have hij := List.pairwise_iff_getElem.mp hP t t' (by simp; omega) (by simp; omega) hlt
    simp only [List.getElem_map] at hij
    simp only [orderX, frameAt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show t < (N.frameList σ c).length by omega),
      List.getElem?_eq_getElem (show t' < (N.frameList σ c).length by omega), Option.getD_some]
    exact hij
  · exact subset_rfl

/-- W5: the witness, `noncross` by the Cap Lemma. -/
def orderWitness {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) : (N.orderSweep σ c).NRWitness (-1) :=
  (orderBand h).toNRWitness (EdgeSweep.noncross_of_caps (orderSweep_validFamily h) (orderBand h) _
    (orderSweep_isCap h) fun p q hpq ht hp => by
      have hq := orderX_mono h ht.le (by omega)
      simp only [Bool.not_eq_false', decide_eq_true_eq] at hp ⊢
      exact hpq ▸ hq hp)

/-- W6: no retreat, a constant row read as a point. -/
theorem orderSweep_noRetreatPoint {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) : (N.orderSweep σ c).NoRetreatPoint :=
  ⟨-1, orderSweep_foldFreeSign h, ⟨orderWitness h⟩⟩

end Net

end Chambers
