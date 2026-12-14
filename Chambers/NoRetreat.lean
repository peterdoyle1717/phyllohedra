import Chambers.EdgeSweep
import Chambers.Hex.Surface

/-!
# No retreat

A fold-free sweepout by edge loops has *no retreat* when its rows can be drawn as nested simple closed curves close
to the edges, each bounding the region swept so far. In finite form: every passage of a row along an edge `{a < b}`
gets a lane of that edge's band, one order of lanes for all rows; consecutive passages of a row are joined around
their common vertex by chords that do not cross; and every face and every gap of a band gets a sweep time, the faces'
times reading off the faces covered so far, and the two gaps beside each passage of row `t` having times `t` and
`t + 1`.

Two readings of the constant rows: `NoRetreatPoint` (a constant row is a point and bounds nothing) and
`NoRetreat := NoRetreatPoint ∧ KeepsVertices` (a constant row is a small circle at its vertex). `NC` is a necessary
condition, proved here from the witness.
-/

namespace Chambers

variable {n : ℕ}

/-! ## Passages -/

namespace EdgeSweep

variable {N : Net n} {c : ℕ} (S : EdgeSweep N c)

/-- The passages: the slots `i` of the rows `t` where the row moves (a pause is not a passage). -/
abbrev Pass : Type := {p : Fin (S.T + 1) × Fin c // S.row p.1 p.2 ≠ S.row p.1 (next p.2)}

variable {S}

/-- The vertex a passage leaves: `row t i`. -/
def Pass.src (p : S.Pass) : Fin n := S.row p.1.1 p.1.2

/-- The vertex a passage reaches: `row t (next i)`. -/
def Pass.dst (p : S.Pass) : Fin n := S.row p.1.1 (next p.1.2)

/-- The edge of a passage, `(min, max)`. -/
def Pass.edge (p : S.Pass) : Fin n × Fin n := (min p.src p.dst, max p.src p.dst)

variable (S)

/-- The number of passages along the edge `(a, b)`. -/
def passCount (a b : Fin n) : ℕ := (Finset.univ.filter fun p : S.Pass => p.edge = (a, b)).card

/-- The slot `i + k mod c`. -/
def slotAdd (i : Fin c) (k : ℕ) : Fin c := ⟨(i.val + k) % c, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- The least `k`, `1 ≤ k ≤ c`, for which slot `i + k mod c` of the row of `p` is a passage (`k = c` gives `p`
itself; `c` is also the default of the search, never reached). -/
def nextOffset (p : S.Pass) : ℕ :=
  ((List.range' 1 c).find? fun k =>
    decide (S.row p.1.1 (slotAdd p.1.2 k) ≠ S.row p.1.1 (next (slotAdd p.1.2 k)))).getD c

theorem slotAdd_self (i : Fin c) : slotAdd i c = i := Fin.ext (by simp [slotAdd, Nat.mod_eq_of_lt i.isLt])

theorem next_slotAdd (i : Fin c) (k : ℕ) : next (slotAdd i k) = slotAdd i (k + 1) :=
  Fin.ext (by simp only [next, slotAdd]; rw [Nat.mod_add_mod, Nat.add_assoc])

theorem slotAdd_one (i : Fin c) : slotAdd i 1 = next i := rfl

theorem nextOffset_isPass (p : S.Pass) :
    S.row p.1.1 (slotAdd p.1.2 (S.nextOffset p)) ≠ S.row p.1.1 (next (slotAdd p.1.2 (S.nextOffset p))) := by
  unfold nextOffset
  cases h : (List.range' 1 c).find? fun k =>
      decide (S.row p.1.1 (slotAdd p.1.2 k) ≠ S.row p.1.1 (next (slotAdd p.1.2 k))) with
  | none => simpa only [Option.getD_none, slotAdd_self] using p.2
  | some k => simpa only [Option.getD_some, decide_eq_true_eq] using List.find?_some h

/-- The next passage of the same row: the passage `(t, i + k mod c)` for the least `k`, `1 ≤ k ≤ c`. -/
def nextPass (p : S.Pass) : S.Pass := ⟨(p.1.1, slotAdd p.1.2 (S.nextOffset p)), S.nextOffset_isPass p⟩

/-- The search of `nextOffset` lands in `[1, c]`, past pauses only. -/
theorem nextOffset_spec (p : S.Pass) :
    1 ≤ S.nextOffset p ∧ ∀ j, 1 ≤ j → j < S.nextOffset p →
      S.row p.1.1 (slotAdd p.1.2 j) = S.row p.1.1 (next (slotAdd p.1.2 j)) := by
  have hc : 0 < c := Nat.zero_lt_of_lt p.1.2.isLt
  unfold nextOffset
  cases h : (List.range' 1 c).find? fun k =>
      decide (S.row p.1.1 (slotAdd p.1.2 k) ≠ S.row p.1.1 (next (slotAdd p.1.2 k))) with
  | none =>
    rw [List.find?_range'_eq_none] at h
    simp only [Option.getD_none]
    refine ⟨hc, fun j hj1 hj2 => ?_⟩
    simpa using h j hj1 (by omega)
  | some k =>
    rw [List.find?_range'_eq_some] at h
    obtain ⟨-, hk, hlt⟩ := h
    rw [List.mem_range'_1] at hk
    simp only [Option.getD_some]
    refine ⟨hk.1, fun j hj1 hj2 => ?_⟩
    simpa using hlt j hj1 hj2

/-- The `nextPass` lemma: the next passage leaves from where the passage arrives (the slots between are pauses). -/
theorem src_nextPass (p : S.Pass) : (S.nextPass p).src = p.dst := by
  obtain ⟨h1, hpause⟩ := S.nextOffset_spec p
  have key : ∀ j, 1 ≤ j → j ≤ S.nextOffset p → S.row p.1.1 (slotAdd p.1.2 j) = S.row p.1.1 (slotAdd p.1.2 1) := by
    intro j hj1 hj2
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rfl
      · rw [← ih hj (by omega), ← next_slotAdd, hpause j hj (by omega)]
  show S.row p.1.1 (slotAdd p.1.2 (S.nextOffset p)) = S.row p.1.1 (next p.1.2)
  rw [key _ h1 le_rfl, slotAdd_one]

/-! ## Covered so far, sign, gaps -/

/-- The faces covered by the steps `0 … t − 1`. -/
def coveredBefore (t : ℕ) (f : Tri n) : Prop :=
  ∃ s : Fin S.T, s.val < t ∧ ∃ i, ∃ x ∈ S.square s i, faceMatch x f ≠ 0

instance (t : ℕ) (f : Tri n) : Decidable (S.coveredBefore t f) := inferInstanceAs (Decidable (∃ _, _))

/-- Fold-free with signed count `σ` on every face. -/
def FoldFreeSign (σ : ℤ) : Prop := S.FoldFree ∧ ∀ f ∈ N.faces, S.signedCount f = σ

instance (σ : ℤ) : Decidable (S.FoldFreeSign σ) := inferInstanceAs (Decidable (_ ∧ _))

variable {S}

/-- The gap on the swept side of the passage `p` at lane `ℓ`: its sweep time is the row of `p` (`tau_lane`). -/
def inGap (σ : ℤ) (p : S.Pass) (ℓ : ℕ) : ℕ := if (p.src < p.dst ↔ σ = 1) then ℓ + 1 else ℓ

/-- The gap on the unswept side of the passage `p` at lane `ℓ`: its sweep time is one more than the row of `p`. -/
def outGap (σ : ℤ) (p : S.Pass) (ℓ : ℕ) : ℕ := if (p.src < p.dst ↔ σ = 1) then ℓ else ℓ + 1

variable (S)

end EdgeSweep

/-! ## Order around a vertex -/

namespace Net

variable (N : Net n)

/-- The successor of `x` around `v`: the `y` with `(x, y)` in the link of `v` (`x` if none). -/
def succAt (v x : Fin n) : Fin n := ((linkOf N.faces v).lookup x).getD x

/-- The position of `w` around `v`: the least `j` below the degree of `v` with `(succAt v)^[j] x₀ = w`, `x₀` the first
coordinate of the first pair of the link of `v` (the degree if none). -/
def nbrPos (v w : Fin n) : ℕ :=
  let L := linkOf N.faces v
  let x₀ := (L.head?.map Prod.fst).getD v
  ((List.range L.length).find? fun j => decide ((N.succAt v)^[j] x₀ = w)).getD L.length

end Net

/-- The chords `ab` and `xy` of a circle cross. -/
def Interleave (a b x y : ℕ) : Prop := ¬((min a b < x ∧ x < max a b) ↔ (min a b < y ∧ y < max a b))

instance (a b x y : ℕ) : Decidable (Interleave a b x y) := inferInstanceAs (Decidable (¬ _))

namespace EdgeSweep

variable {N : Net n} {c : ℕ} (S : EdgeSweep N c)

/-! ## Ports and noncrossing -/

/-- The key of the port of the passage `p` at its end `v`, `w` the other end: `nbrPos v w * M + pos`, a single
natural number, so that the order is lexicographic in `(nbrPos, pos)`. -/
def portKey (lane : S.Pass → ℕ) (v : Fin n) (p : S.Pass) : ℕ :=
  let w := if p.src = v then p.dst else p.src
  let M := c * (S.T + 1) + 1
  let pos := if v < w then S.passCount (min v w) (max v w) - 1 - lane p else lane p
  N.nbrPos v w * M + pos

/-- The chords joining consecutive passages of the rows, around their common vertex, do not cross. -/
def Noncross (lane : S.Pass → ℕ) : Prop :=
  ∀ v (p q : S.Pass), p ≠ q → p.dst = v → q.dst = v →
    ¬ Interleave (S.portKey lane v p) (S.portKey lane v (S.nextPass p)) (S.portKey lane v q)
      (S.portKey lane v (S.nextPass q))

instance (lane : S.Pass → ℕ) : Decidable (S.Noncross lane) := inferInstanceAs (Decidable (∀ _, _))

/-! ## The witness -/

/-- A witness of no retreat with sign `σ`: lanes, sweep times of the faces and of the gaps of the bands. -/
structure NRWitness (σ : ℤ) where
  /-- The lane of a passage in the band of its edge. -/
  lane : S.Pass → ℕ
  /-- The sweep time of a face. -/
  tauF : Tri n → ℕ
  /-- The sweep time of gap `k` of the band of `{a < b}`. -/
  tauG : Fin n → Fin n → ℕ → ℕ
  lane_lt : ∀ p, lane p < S.passCount p.edge.1 p.edge.2
  lane_inj : ∀ p q, p.edge = q.edge → lane p = lane q → p = q
  noncross : S.Noncross lane
  tau_face : ∀ f ∈ N.faces, ∀ t : Fin (S.T + 1), (S.coveredBefore t f ↔ tauF f ≤ (t : ℕ))
  tau_left : ∀ f ∈ N.faces, ∀ a b, a < b → (a, b) ∈ f.dirEdges → tauG a b 0 = tauF f
  tau_right : ∀ f ∈ N.faces, ∀ a b, a < b → (b, a) ∈ f.dirEdges → tauG a b (S.passCount a b) = tauF f
  tau_lane : ∀ p, tauG p.edge.1 p.edge.2 (inGap σ p (lane p)) = (p.1.1 : ℕ) ∧
    tauG p.edge.1 p.edge.2 (outGap σ p (lane p)) = (p.1.1 : ℕ) + 1

/-! ## A necessary condition -/

/-- Some passage of row `t` has the edge `(a, b)`. -/
def passesEdge (t : Fin (S.T + 1)) (a b : Fin n) : Prop := ∃ p : S.Pass, p.1.1 = t ∧ p.edge = (a, b)

/-- `v` is on row `t`. -/
def onRow (t : Fin (S.T + 1)) (v : Fin n) : Prop := ∃ i, S.row t i = v

/-- Row `t` is not constant. -/
def Nonconst (t : Fin (S.T + 1)) : Prop := ∃ i j, S.row t i ≠ S.row t j

instance (t : Fin (S.T + 1)) (a b : Fin n) : Decidable (S.passesEdge t a b) := inferInstanceAs (Decidable (∃ _, _))

instance (t : Fin (S.T + 1)) (v : Fin n) : Decidable (S.onRow t v) := inferInstanceAs (Decidable (∃ _, _))

instance (t : Fin (S.T + 1)) : Decidable (S.Nonconst t) := inferInstanceAs (Decidable (∃ _, _))

/-- (E): an edge a row passes and a later row does not has both its faces covered before the later row; an edge a
row passes and an earlier row does not has neither face covered before the earlier row. -/
def NC_E : Prop :=
  ∀ t s : Fin (S.T + 1), t < s → ∀ a b : Fin n, a < b →
    (S.passesEdge t a b → ¬ S.passesEdge s a b →
      ∀ f ∈ N.faces, ((a, b) ∈ f.dirEdges ∨ (b, a) ∈ f.dirEdges) → S.coveredBefore s f) ∧
    (S.passesEdge s a b → ¬ S.passesEdge t a b →
      ∀ f ∈ N.faces, ((a, b) ∈ f.dirEdges ∨ (b, a) ∈ f.dirEdges) → ¬ S.coveredBefore t f)

/-- (V): a vertex on a nonconstant row and not on a later row has its star covered before the later row; a vertex on
a nonconstant row and not on an earlier row has no face of its star covered before the earlier row. -/
def NC_V : Prop :=
  ∀ t s : Fin (S.T + 1), t < s → ∀ v : Fin n,
    (S.Nonconst t → S.onRow t v → ¬ S.onRow s v → ∀ f ∈ N.faces, v ∈ f.verts → S.coveredBefore s f) ∧
    (S.Nonconst s → S.onRow s v → ¬ S.onRow t v → ∀ f ∈ N.faces, v ∈ f.verts → ¬ S.coveredBefore t f)

/-- (K): a constant row has no face covered before it and every earlier row constant, or every face covered before
it and every later row constant. -/
def NC_K : Prop :=
  ∀ t : Fin (S.T + 1), ¬ S.Nonconst t →
    ((∀ f ∈ N.faces, ¬ S.coveredBefore t f) ∧ ∀ s : Fin (S.T + 1), s < t → ¬ S.Nonconst s) ∨
    ((∀ f ∈ N.faces, S.coveredBefore t f) ∧ ∀ s : Fin (S.T + 1), t < s → ¬ S.Nonconst s)

/-- The necessary condition NC. -/
def NC : Prop := S.NC_E ∧ S.NC_V ∧ S.NC_K

set_option synthInstance.maxSize 4096 in
instance : Decidable S.NC_E := inferInstanceAs (Decidable (∀ _, _))

set_option synthInstance.maxSize 4096 in
instance : Decidable S.NC_V := inferInstanceAs (Decidable (∀ _, _))

set_option synthInstance.maxSize 4096 in
instance : Decidable S.NC_K := inferInstanceAs (Decidable (∀ _, _))

instance : Decidable S.NC := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-! ## No retreat -/

/-- Constant rows kept at their vertices: (V) without its two `Nonconst` hypotheses. -/
def KeepsVertices : Prop :=
  ∀ t s : Fin (S.T + 1), t < s → ∀ v,
    (S.onRow t v → ¬ S.onRow s v → ∀ f ∈ N.faces, v ∈ f.verts → S.coveredBefore s f) ∧
    (S.onRow s v → ¬ S.onRow t v → ∀ f ∈ N.faces, v ∈ f.verts → ¬ S.coveredBefore t f)

set_option synthInstance.maxSize 4096 in
instance : Decidable S.KeepsVertices := inferInstanceAs (Decidable (∀ _, _))

/-- No retreat, a constant row read as a point that bounds nothing. -/
def NoRetreatPoint : Prop := ∃ σ : ℤ, S.FoldFreeSign σ ∧ Nonempty (S.NRWitness σ)

/-- No retreat, a constant row read as a small circle at its vertex. -/
def NoRetreat : Prop := S.NoRetreatPoint ∧ S.KeepsVertices

end EdgeSweep

/-- The least length of a sweepout with no retreat, constant rows read as points (`⊤` if there is none). -/
noncomputable def cNRPoint (N : Net n) : ℕ∞ := ⨅ (c : ℕ) (_ : ∃ S : EdgeSweep N c, S.NoRetreatPoint), (c : ℕ∞)

/-- The least length of a sweepout with no retreat (`⊤` if there is none). -/
noncomputable def cNR (N : Net n) : ℕ∞ := ⨅ (c : ℕ) (_ : ∃ S : EdgeSweep N c, S.NoRetreat), (c : ℕ∞)

/-! ## First consequences -/

namespace EdgeSweep

variable {N : Net n} {c : ℕ} {S : EdgeSweep N c}

/-- A sweepout has at least one step: with none there are no triangles, and every face has signed count `0`. -/
theorem IsSweep.T_pos (h : S.IsSweep) : 0 < S.T := by
  rcases Nat.eq_zero_or_pos S.T with h0 | h0
  · exfalso
    have hnil : S.triangles = [] := List.eq_nil_of_length_eq_zero (by rw [S.length_triangles, h0, mul_zero])
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ N.faces_ne_nil
    have hs : S.signedCount f = 0 := by simp [signedCount, hnil]
    rcases h.2 with h1 | h1 <;> simp [h1 f hf] at hs
  · exact h0

theorem NoRetreatPoint.foldFree (h : S.NoRetreatPoint) : S.FoldFree := by
  obtain ⟨σ, hσ, -⟩ := h
  exact hσ.1

theorem NoRetreat.noRetreatPoint (h : S.NoRetreat) : S.NoRetreatPoint := h.1

end EdgeSweep

theorem cFF_le_cNRPoint (N : Net n) : cFF N ≤ cNRPoint N :=
  le_iInf₂ fun c ⟨S, hS⟩ => iInf₂_le c ⟨S, hS.foldFree⟩

theorem cNRPoint_le_cNR (N : Net n) : cNRPoint N ≤ cNR N :=
  le_iInf₂ fun c ⟨S, hS⟩ => iInf₂_le c ⟨S, hS.noRetreatPoint⟩

theorem cFF_le_cNR (N : Net n) : cFF N ≤ cNR N := (cFF_le_cNRPoint N).trans (cNRPoint_le_cNR N)

/-! ## Links -/

namespace Tri

theorem ne_of_mem_dirEdges {f : Tri n} (hd : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) {u w : Fin n}
    (h : (u, w) ∈ f.dirEdges) : u ≠ w := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨hab, hbc, hca⟩ := hd
  simp only [dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption

/-- The pair `(y, z)` of the link of `v` from the face `f`: `f` has the edges `v → y → z → v`. -/
theorem linkAt_spec {v y z : Fin n} {f : Tri n} (h : linkAt v f = some (y, z)) :
    (v, y) ∈ f.dirEdges ∧ (y, z) ∈ f.dirEdges ∧ (z, v) ∈ f.dirEdges := by
  obtain ⟨a, b, c⟩ := f
  simp only [linkAt] at h
  split_ifs at h with h1 h2 h3 <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> subst_vars <;> simp [dirEdges]

theorem linkAt_isSome {v : Fin n} {f : Tri n} (h : v ∈ f.verts) : ∃ y z, linkAt v f = some (y, z) := by
  obtain ⟨a, b, c⟩ := f
  simp only [verts, Finset.mem_insert, Finset.mem_singleton] at h
  simp only [linkAt]
  split_ifs with h1 h2 h3
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · rcases h with rfl | rfl | rfl <;> simp_all

theorem linkAt_of_mem_dirEdges {f : Tri n} (hd : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) {v x : Fin n}
    (h : (v, x) ∈ f.dirEdges) : ∃ z, linkAt v f = some (x, z) := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨hab, hbc, hca⟩ := hd
  simp only [dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨c, by simp [linkAt]⟩
  · exact ⟨a, by simp [linkAt, hab]⟩
  · exact ⟨b, by simp [linkAt, hbc, hca.symm]⟩

/-- A directed edge of a face, or its reverse, as `(min, max)`. -/
theorem minmax_mem_dirEdges {f : Tri n} {u w : Fin n} (h : (u, w) ∈ f.dirEdges) :
    (min u w, max u w) ∈ f.dirEdges ∨ (max u w, min u w) ∈ f.dirEdges := by
  rcases le_total u w with huw | huw
  · left; rwa [min_eq_left huw, max_eq_right huw]
  · right; rwa [min_eq_right huw, max_eq_left huw]

end Tri

theorem mem_linkSupport_of_mem_dirEdges {faces : List (Tri n)}
    (hd : ∀ f ∈ faces, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) {v x : Fin n} {f : Tri n} (hf : f ∈ faces)
    (h : (v, x) ∈ f.dirEdges) : x ∈ linkSupport faces v := by
  obtain ⟨z, hz⟩ := Tri.linkAt_of_mem_dirEdges (hd f hf) h
  exact List.mem_map.mpr ⟨(x, z), List.mem_filterMap.mpr ⟨f, hf, hz⟩, rfl⟩

/-! ## NC from the witness -/

namespace EdgeSweep

variable {N : Net n} {c : ℕ} {S : EdgeSweep N c}

theorem Pass.edge_lt (p : S.Pass) : p.edge.1 < p.edge.2 := min_lt_max.mpr p.2

/-- A passage moves along a directed edge of the net. -/
theorem Pass.mem_dirEdges (hS : S.ValidFamily) (p : S.Pass) : (p.src, p.dst) ∈ dirEdges N.faces :=
  (hS.1 p.1.1 p.1.2).resolve_left p.2

/-- A face of the edge of a passage. -/
theorem Pass.exists_face (hS : S.ValidFamily) (p : S.Pass) :
    ∃ f ∈ N.faces, (p.edge.1, p.edge.2) ∈ f.dirEdges ∨ (p.edge.2, p.edge.1) ∈ f.dirEdges := by
  obtain ⟨f, hf, he⟩ := List.mem_flatMap.mp (p.mem_dirEdges hS)
  exact ⟨f, hf, Tri.minmax_mem_dirEdges he⟩

/-- A passage along the edge `{v, x}` has `v` as an end. -/
theorem Pass.end_of_edge (p : S.Pass) {v x : Fin n} (h : p.edge = (min v x, max v x)) :
    p.src = v ∨ p.dst = v := by
  simp only [Pass.edge, Prod.mk.injEq] at h
  rcases le_total v x with hvx | hvx
  · rw [min_eq_left hvx] at h
    rcases min_choice p.src p.dst with h' | h' <;> rw [h'] at h
    · exact Or.inl h.1
    · exact Or.inr h.1
  · rw [max_eq_left hvx] at h
    rcases max_choice p.src p.dst with h' | h' <;> rw [h'] at h
    · exact Or.inl h.2
    · exact Or.inr h.2

theorem slotAdd_zero (i : Fin c) : slotAdd i 0 = i := Fin.ext (by simp [slotAdd, Nat.mod_eq_of_lt i.isLt])

/-- A nonconstant row through `v` has a passage leaving `v`. -/
theorem exists_pass_src {t : Fin (S.T + 1)} {v : Fin n} (hn : S.Nonconst t) (hv : S.onRow t v) :
    ∃ p : S.Pass, p.1.1 = t ∧ p.src = v := by
  classical
  obtain ⟨i, hi⟩ := hv
  have hreach : ∀ j : Fin c, slotAdd i (j.val + c - i.val) = j := fun j =>
    Fin.ext (by
      simp only [slotAdd]
      rw [show i.val + (j.val + c - i.val) = j.val + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
  have hex : ∃ k, S.row t (slotAdd i k) ≠ v := by
    obtain ⟨j, j', hjj'⟩ := hn
    by_cases hj : S.row t j = v
    · exact ⟨j'.val + c - i.val, by rw [hreach j', ← hj]; exact fun h => hjj' h.symm⟩
    · exact ⟨j.val + c - i.val, by rw [hreach j]; exact hj⟩
  have hm : S.row t (slotAdd i (Nat.find hex)) ≠ v := Nat.find_spec hex
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, slotAdd_zero] at hm
    exact hm hi
  have hprev : S.row t (slotAdd i (Nat.find hex - 1)) = v := by
    by_contra h
    exact Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex) h
  refine ⟨⟨(t, slotAdd i (Nat.find hex - 1)), ?_⟩, rfl, hprev⟩
  rw [hprev, next_slotAdd, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)]
  exact fun h => hm h.symm

/-- A constant row has no passage. -/
theorem pass_ne_of_const {t : Fin (S.T + 1)} (ht : ¬ S.Nonconst t) (p : S.Pass) : p.1.1 ≠ t := by
  intro h
  exact ht ⟨p.1.2, next p.1.2, h ▸ p.2⟩

variable {σ : ℤ} (w : S.NRWitness σ)

namespace NRWitness

/-- The lanes of a band fill `[0, n_e)`. -/
theorem exists_lane {a b : Fin n} {k : ℕ} (hk : k < S.passCount a b) :
    ∃ p : S.Pass, p.edge = (a, b) ∧ w.lane p = k := by
  classical
  have hmem : ∀ p : S.Pass, p ∈ Finset.univ.filter (fun p : S.Pass => p.edge = (a, b)) ↔ p.edge = (a, b) := by
    intro p
    simp
  have hinj : Set.InjOn w.lane (Finset.univ.filter fun p : S.Pass => p.edge = (a, b)) := by
    intro p hp q hq hpq
    have hp' := (hmem p).mp hp
    have hq' := (hmem q).mp hq
    exact w.lane_inj p q (hp'.trans hq'.symm) hpq
  have hsub : (Finset.univ.filter fun p : S.Pass => p.edge = (a, b)).image w.lane ⊆
      Finset.range (S.passCount a b) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have hp' := (hmem p).mp hp
    have := w.lane_lt p
    rw [hp'] at this
    exact Finset.mem_range.mpr this
  have hcard : ((Finset.univ.filter fun p : S.Pass => p.edge = (a, b)).image w.lane).card = S.passCount a b := by
    rw [Finset.card_image_of_injOn hinj]
    rfl
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
  have hk' : k ∈ (Finset.univ.filter fun p : S.Pass => p.edge = (a, b)).image w.lane := by
    rw [heq]
    exact Finset.mem_range.mpr hk
  obtain ⟨p, hp, hpk⟩ := Finset.mem_image.mp hk'
  exact ⟨p, (hmem p).mp hp, hpk⟩

/-- The two gaps beside the lane of a passage of row `t` have times `t` and `t + 1`. -/
theorem gap_times (p : S.Pass) :
    (w.tauG p.edge.1 p.edge.2 (w.lane p) = p.1.1 ∨ w.tauG p.edge.1 p.edge.2 (w.lane p) = (p.1.1 : ℕ) + 1) ∧
      (w.tauG p.edge.1 p.edge.2 (w.lane p + 1) = p.1.1 ∨
        w.tauG p.edge.1 p.edge.2 (w.lane p + 1) = (p.1.1 : ℕ) + 1) := by
  obtain ⟨h1, h2⟩ := w.tau_lane p
  unfold inGap at h1
  unfold outGap at h2
  split_ifs at h1 h2
  · exact ⟨Or.inr h2, Or.inl h1⟩
  · exact ⟨Or.inl h1, Or.inr h2⟩

/-- The band lemma: if row `r` has no passage on `{a, b}`, every gap of its band is on the same side of `r` as
gap `0`. -/
theorem band {a b : Fin n} {r : ℕ} (hr : ∀ p : S.Pass, p.edge = (a, b) → (p.1.1 : ℕ) ≠ r) :
    ∀ k ≤ S.passCount a b, (w.tauG a b k ≤ r ↔ w.tauG a b 0 ≤ r) := by
  intro k hk
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    obtain ⟨p, hpe, hpk⟩ := w.exists_lane (a := a) (b := b) (k := k) (by omega)
    have hg := w.gap_times p
    rw [hpe, hpk] at hg
    have hne := hr p hpe
    rw [← ih (by omega)]
    rcases hg with ⟨h1 | h1, h2 | h2⟩ <;> rw [h1, h2] <;> omega

/-- The faces of an edge that row `r` does not pass have their times on the side of `r` of the band's gaps. -/
theorem face_band {a b : Fin n} {r : ℕ} (hr : ∀ p : S.Pass, p.edge = (a, b) → (p.1.1 : ℕ) ≠ r) (hab : a < b)
    {f : Tri n} (hf : f ∈ N.faces) (he : (a, b) ∈ f.dirEdges ∨ (b, a) ∈ f.dirEdges) :
    w.tauF f ≤ r ↔ w.tauG a b 0 ≤ r := by
  rcases he with he | he
  · rw [w.tau_left f hf a b hab he]
  · rw [← w.tau_right f hf a b hab he]
    exact w.band hr _ le_rfl

/-- At a vertex `v` that row `r` does not pass through, the time of every face at `v` is on the side of `r` of the
band of any edge at `v`: consecutive faces around `v` share an edge at `v`, and the link joins them all. -/
theorem vertex_band {r : ℕ} {v x : Fin n} (hv : ∀ q : S.Pass, (q.1.1 : ℕ) = r → q.src ≠ v ∧ q.dst ≠ v)
    (hx : (v, x) ∈ dirEdges N.faces) {f : Tri n} (hf : f ∈ N.faces) (hvf : v ∈ f.verts) :
    w.tauF f ≤ r ↔ w.tauG (min v x) (max v x) 0 ≤ r := by
  have step1 : ∀ g ∈ N.faces, ∀ y, ((v, y) ∈ g.dirEdges ∨ (y, v) ∈ g.dirEdges) →
      (w.tauF g ≤ r ↔ w.tauG (min v y) (max v y) 0 ≤ r) := by
    intro g hg y hy
    have hvy : v ≠ y := by
      rcases hy with hy | hy
      · exact Tri.ne_of_mem_dirEdges (N.distinct g hg) hy
      · exact (Tri.ne_of_mem_dirEdges (N.distinct g hg) hy).symm
    have hr : ∀ q : S.Pass, q.edge = (min v y, max v y) → (q.1.1 : ℕ) ≠ r := by
      intro q hq hqr
      rcases q.end_of_edge hq with h | h
      · exact (hv q hqr).1 h
      · exact (hv q hqr).2 h
    refine w.face_band hr (min_lt_max.mpr hvy) hg ?_
    rcases hy with hy | hy
    · exact Tri.minmax_mem_dirEdges hy
    · rw [min_comm, max_comm]
      exact Tri.minmax_mem_dirEdges hy
  have step2 : ∀ y z, LinkRel N.faces v y z →
      (w.tauG (min v y) (max v y) 0 ≤ r ↔ w.tauG (min v z) (max v z) 0 ≤ r) := by
    intro y z hyz
    obtain ⟨g, hg, hl⟩ := List.mem_filterMap.mp hyz
    obtain ⟨h1, -, h3⟩ := Tri.linkAt_spec hl
    exact (step1 g hg y (Or.inl h1)).symm.trans (step1 g hg z (Or.inr h3))
  obtain ⟨y, z, hl⟩ := Tri.linkAt_isSome hvf
  obtain ⟨h1, -, -⟩ := Tri.linkAt_spec hl
  have hy : y ∈ linkSupport N.faces v :=
    List.mem_map.mpr ⟨(y, z), List.mem_filterMap.mpr ⟨f, hf, hl⟩, rfl⟩
  obtain ⟨g, hg, hxg⟩ := List.mem_flatMap.mp hx
  have hxs : x ∈ linkSupport N.faces v := mem_linkSupport_of_mem_dirEdges N.distinct hg hxg
  have hxy : w.tauG (min v x) (max v x) 0 ≤ r ↔ w.tauG (min v y) (max v y) 0 ≤ r :=
    reflTransGen_closed (s := fun u => (w.tauG (min v x) (max v x) 0 ≤ r ↔ w.tauG (min v u) (max v u) 0 ≤ r))
      (fun a b hab h => h.trans (step2 a b hab)) ((N.link v).2 x hxs y hy) Iff.rfl
  rw [step1 f hf y (Or.inl h1)]
  exact hxy.symm

/-- At a vertex that row `r` does not pass through, all faces have their times on the same side of `r`. -/
theorem vertex_same {r : ℕ} {v : Fin n} (hv : ∀ q : S.Pass, (q.1.1 : ℕ) = r → q.src ≠ v ∧ q.dst ≠ v)
    {f f' : Tri n} (hf : f ∈ N.faces) (hvf : v ∈ f.verts) (hf' : f' ∈ N.faces) (hvf' : v ∈ f'.verts) :
    w.tauF f ≤ r ↔ w.tauF f' ≤ r := by
  obtain ⟨y, z, hl⟩ := Tri.linkAt_isSome hvf
  obtain ⟨h1, -, -⟩ := Tri.linkAt_spec hl
  have hx : (v, y) ∈ dirEdges N.faces := List.mem_flatMap.mpr ⟨f, hf, h1⟩
  rw [w.vertex_band hv hx hf hvf, w.vertex_band hv hx hf' hvf']

/-- The faces of the edge of a passage `p`, at a row `r` with no passage on that edge: their times are on the side
of `r` of the gap below the lane of `p`. -/
theorem face_pass {a b : Fin n} {r : ℕ} {p : S.Pass} (hpe : p.edge = (a, b))
    (hr : ∀ q : S.Pass, q.edge = (a, b) → (q.1.1 : ℕ) ≠ r) (hab : a < b) {f : Tri n} (hf : f ∈ N.faces)
    (he : (a, b) ∈ f.dirEdges ∨ (b, a) ∈ f.dirEdges) :
    w.tauF f ≤ r ↔ w.tauG p.edge.1 p.edge.2 (w.lane p) ≤ r := by
  have hl : w.lane p ≤ S.passCount a b := by
    have := w.lane_lt p
    rw [hpe] at this
    exact this.le
  rw [w.face_band hr hab hf he, ← w.band hr (w.lane p) hl, hpe]

include w in
theorem nc_E : S.NC_E := by
  intro t s hts a b hab
  have hts' : (t : ℕ) < s := hts
  constructor
  · rintro ⟨p, hpt, hpe⟩ hns f hf he
    have hpt' : (p.1.1 : ℕ) = t := congrArg Fin.val hpt
    have hg := w.gap_times p
    rw [w.tau_face f hf s, w.face_pass hpe (fun q hq hqs => hns ⟨q, Fin.ext hqs, hq⟩) hab hf he]
    omega
  · rintro ⟨p, hps, hpe⟩ hnt f hf he
    have hps' : (p.1.1 : ℕ) = s := congrArg Fin.val hps
    have hg := w.gap_times p
    rw [w.tau_face f hf t, w.face_pass hpe (fun q hq hqt => hnt ⟨q, Fin.ext hqt, hq⟩) hab hf he]
    omega

/-- A vertex not on row `r` is the end of no passage of row `r`. -/
theorem not_end_of_not_onRow {r : Fin (S.T + 1)} {v : Fin n} (hv : ¬ S.onRow r v) :
    ∀ q : S.Pass, (q.1.1 : ℕ) = r → q.src ≠ v ∧ q.dst ≠ v := by
  intro q hq
  have hq' : q.1.1 = r := Fin.ext hq
  constructor
  · intro h
    exact hv ⟨q.1.2, hq' ▸ h⟩
  · intro h
    exact hv ⟨next q.1.2, hq' ▸ h⟩

/-- The faces at the source `v` of a passage `p`, at a row `r` with no passage ending at `v`: their times are on
the side of `r` of the gap below the lane of `p`. -/
theorem vertex_pass (hS : S.ValidFamily) {r : ℕ} {p : S.Pass} {v : Fin n} (hpv : p.src = v)
    (hv : ∀ q : S.Pass, (q.1.1 : ℕ) = r → q.src ≠ v ∧ q.dst ≠ v) {f : Tri n} (hf : f ∈ N.faces)
    (hvf : v ∈ f.verts) : w.tauF f ≤ r ↔ w.tauG p.edge.1 p.edge.2 (w.lane p) ≤ r := by
  have he : p.edge = (min v p.dst, max v p.dst) := by rw [Pass.edge, hpv]
  have hx : (v, p.dst) ∈ dirEdges N.faces := by
    rw [← hpv]
    exact p.mem_dirEdges hS
  have hr : ∀ q : S.Pass, q.edge = (min v p.dst, max v p.dst) → (q.1.1 : ℕ) ≠ r := by
    intro q hq hqr
    rcases q.end_of_edge hq with h | h
    · exact (hv q hqr).1 h
    · exact (hv q hqr).2 h
  have hl : w.lane p ≤ S.passCount (min v p.dst) (max v p.dst) := by
    have := w.lane_lt p
    rw [he] at this
    exact this.le
  rw [w.vertex_band hv hx hf hvf, ← w.band hr (w.lane p) hl, he]

include w in
theorem nc_V (hS : S.ValidFamily) : S.NC_V := by
  intro t s hts v
  have hts' : (t : ℕ) < s := hts
  constructor
  · intro hn hvt hvs f hf hvf
    obtain ⟨p, hpt, hpv⟩ := exists_pass_src hn hvt
    have hpt' : (p.1.1 : ℕ) = t := congrArg Fin.val hpt
    have hg := w.gap_times p
    rw [w.tau_face f hf s, w.vertex_pass hS hpv (not_end_of_not_onRow hvs) hf hvf]
    omega
  · intro hn hvs hvt f hf hvf
    obtain ⟨p, hps, hpv⟩ := exists_pass_src hn hvs
    have hps' : (p.1.1 : ℕ) = s := congrArg Fin.val hps
    have hg := w.gap_times p
    rw [w.tau_face f hf t, w.vertex_pass hS hpv (not_end_of_not_onRow hvt) hf hvf]
    omega

/-- At a constant row all faces have their times on the same side: the vertices are connected. -/
theorem const_same {t : Fin (S.T + 1)} (ht : ¬ S.Nonconst t) {f f' : Tri n}
    (hf : f ∈ N.faces) (hf' : f' ∈ N.faces) : w.tauF f ≤ (t : ℕ) ↔ w.tauF f' ≤ (t : ℕ) := by
  have hv : ∀ v, ∀ q : S.Pass, (q.1.1 : ℕ) = t → q.src ≠ v ∧ q.dst ≠ v :=
    fun v q hq => absurd (Fin.ext hq) (pass_ne_of_const ht q)
  have hP : ∀ u u', N.graph.Adj u u' → (∀ g ∈ N.faces, u ∈ g.verts → w.tauF g ≤ (t : ℕ)) →
      ∀ g ∈ N.faces, u' ∈ g.verts → w.tauF g ≤ (t : ℕ) := by
    intro u u' hadj h g hg hu'g
    obtain ⟨g₀, hg₀, hu, hu'⟩ := N.exists_face_of_adj hadj
    exact (w.vertex_same (hv u') hg₀ hu' hg hu'g).mp (h g₀ hg₀ hu)
  have hall : ∀ u u', (∀ g ∈ N.faces, u ∈ g.verts → w.tauF g ≤ (t : ℕ)) →
      ∀ g ∈ N.faces, u' ∈ g.verts → w.tauF g ≤ (t : ℕ) := fun u u' h =>
    reflTransGen_closed hP ((SimpleGraph.reachable_iff_reflTransGen u u').mp (N.connected.preconnected u u')) h
  have hf1 : f.1 ∈ f.verts := by simp [Tri.verts]
  have hf'1 : f'.1 ∈ f'.verts := by simp [Tri.verts]
  constructor
  · intro h
    exact hall f.1 f'.1 (fun g hg hug => (w.vertex_same (hv f.1) hf hf1 hg hug).mp h) f' hf' hf'1
  · intro h
    exact hall f'.1 f.1 (fun g hg hug => (w.vertex_same (hv f'.1) hf' hf'1 hg hug).mp h) f hf hf1

/-- A nonconstant row has a passage. -/
theorem exists_pass_of_nonconst {t : Fin (S.T + 1)} (hn : S.Nonconst t) : ∃ p : S.Pass, p.1.1 = t := by
  obtain ⟨i, -, -⟩ : ∃ i j, S.row t i ≠ S.row t j := id hn
  obtain ⟨p, hp, -⟩ := exists_pass_src hn ⟨i, rfl⟩
  exact ⟨p, hp⟩

include w in
theorem nc_K (hS : S.ValidFamily) : S.NC_K := by
  intro t ht
  have hnop := pass_ne_of_const ht
  by_cases hex : ∃ f ∈ N.faces, ¬ S.coveredBefore t f
  · left
    obtain ⟨f₀, hf₀, hnc⟩ := hex
    have hnone : ∀ f ∈ N.faces, ¬ S.coveredBefore t f := by
      intro f hf hcf
      apply hnc
      rw [w.tau_face f₀ hf₀ t]
      rw [w.tau_face f hf t] at hcf
      exact (w.const_same ht hf hf₀).mp hcf
    refine ⟨hnone, fun s hst hns => ?_⟩
    obtain ⟨p, hps⟩ := exists_pass_of_nonconst hns
    obtain ⟨f, hf, he⟩ := p.exists_face hS
    exact hnone f hf
      ((w.nc_E s t hst p.edge.1 p.edge.2 p.edge_lt).1 ⟨p, hps, rfl⟩ (fun ⟨q, hq, _⟩ => hnop q hq) f hf he)
  · right
    have hall : ∀ f ∈ N.faces, S.coveredBefore t f := fun f hf => by
      by_contra h
      exact hex ⟨f, hf, h⟩
    refine ⟨hall, fun s hts hns => ?_⟩
    obtain ⟨p, hps⟩ := exists_pass_of_nonconst hns
    obtain ⟨f, hf, he⟩ := p.exists_face hS
    exact (w.nc_E t s hts p.edge.1 p.edge.2 p.edge_lt).2 ⟨p, hps, rfl⟩ (fun ⟨q, hq, _⟩ => hnop q hq) f hf he
      (hall f hf)

include w in
/-- NC from the witness. -/
theorem nc (hS : S.ValidFamily) : S.NC := ⟨w.nc_E, w.nc_V hS, w.nc_K hS⟩

end NRWitness

/-- No retreat implies NC. -/
theorem NoRetreatPoint.nc (h : S.NoRetreatPoint) : S.NC := by
  obtain ⟨σ, hσ, ⟨w⟩⟩ := h
  exact w.nc hσ.1.1.1

theorem NoRetreat.nc (h : S.NoRetreat) : S.NC := h.1.nc

end EdgeSweep

end Chambers
