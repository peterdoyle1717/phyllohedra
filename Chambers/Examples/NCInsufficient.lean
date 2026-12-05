import Chambers.PartyLine
import Mathlib.Data.Fin.VecNotation

/-!
# NC does not suffice

Two fold-free sweepouts of the tetrahedron satisfy NC and have no witness of no retreat, so both sufficiency guesses
of the party line are false (`not_NCSufficesPoint`, `not_NCSuffices`).

Six slots, rows `000000, 020301, 021120, 222222`, every diagonal `A–C`: degree `+1`, step 1 covers every face, so every
face has time 2. Band `03` carries only row 1's passages `0 → 3` and `3 → 0`, and the time conditions put `0 → 3` in
lane 0. Around vertex 0 the bands come in the order `02, 03, 01`, so the chords of row 1's turns `2 → 0 → 3` and
`3 → 0 → 1` interleave, whatever the lanes of bands `02` and `01`.

Eight slots, rows `00000000, 03020100, 00020103, 01020003, 01020300, 01120300, 01122300, 31122333, 33333333`, every
diagonal `A–C`: degree `−1`, each face covered once. No face is covered before row 1, so on band `02` the gap of time 1
beside row 1's passage `0 → 2` is not an outer gap, and the lane on its other side is row 1's passage `2 → 0`, one lane
lower. The chords of row 1's turns `3 → 0 → 2` and `2 → 0 → 1` then interleave. This obstruction uses the signed
reading of rows that `NRWitness` formalizes, each row in its given direction with the region swept so far on its left
for degree `−1`: rows 1 and 2 run against that sign, and reversing exactly those two rows gives a sweepout with the
same covered sets that has a witness (MEASURED, not in Lean). Read without signs, the eight-slot sweepout is not a
counterexample.

Ports at a vertex are compared through their keys; a key depends on the lane map only through the lane of its own
passage (`portKey_const`), so the keys are computed for each value that lane can take.
-/

-- The kernel checks run one at a time: in parallel they hold more memory at once.
set_option Elab.async false

namespace Chambers.Examples

open EdgeSweep

/-- The key of a port depends on the lane map only through the lane of its passage. -/
theorem portKey_const {n c : ℕ} {N : Net n} (S : EdgeSweep N c) (lane : S.Pass → ℕ) (v : Fin n) (p : S.Pass) :
    S.portKey lane v p = S.portKey (fun _ => lane p) v p := rfl

/-! ## Six slots -/

/-- Rows `000000, 020301, 021120, 222222`, every diagonal `A–C`. -/
def sixSlotSweep : EdgeSweep tetra 6 where
  T := 3
  row := ![![0, 0, 0, 0, 0, 0], ![0, 2, 0, 3, 0, 1], ![0, 2, 1, 1, 2, 0], ![2, 2, 2, 2, 2, 2]]
  diag _ _ := false

theorem sixSlotSweep_foldFreeSign : sixSlotSweep.FoldFreeSign 1 := by decide +kernel

theorem sixSlotSweep_nc : sixSlotSweep.NC := by decide +kernel

theorem sixSlotSweep_keepsVertices : sixSlotSweep.KeepsVertices := by decide +kernel

/-- Row 1's passage `2 → 0`, slot 1. -/
def six11 : sixSlotSweep.Pass := ⟨(1, 1), by decide⟩

/-- Row 1's passage `0 → 3`, slot 2. -/
def six12 : sixSlotSweep.Pass := ⟨(1, 2), by decide⟩

/-- Row 1's passage `3 → 0`, slot 3. -/
def six13 : sixSlotSweep.Pass := ⟨(1, 3), by decide⟩

/-- Row 1's passage `0 → 1`, slot 4. -/
def six14 : sixSlotSweep.Pass := ⟨(1, 4), by decide⟩

/-- The sign is `+1`. -/
theorem sixSlotSweep_sign {σ : ℤ} (h : sixSlotSweep.FoldFreeSign σ) : σ = 1 := by
  have h1 : sixSlotSweep.signedCount (0, 2, 3) = σ := h.2 (0, 2, 3) (by decide +kernel)
  have h2 : sixSlotSweep.signedCount (0, 2, 3) = 1 := by decide +kernel
  rw [← h1, h2]

/-- Every witness puts row 1's passage `0 → 3` in lane 0 of band `03` and `3 → 0` in lane 1: in lane 1, `0 → 3` would
give gap 2 the time 1 (`tau_lane`), gap 2 lies beside the face `023` (`tau_right`), and `023` is not covered before
row 1 (`tau_face`). -/
theorem sixSlotSweep_lanes_03 (w : sixSlotSweep.NRWitness 1) : w.lane six12 = 0 ∧ w.lane six13 = 1 := by
  have hpe : six12.edge = (0, 3) := by decide +kernel
  have hqe : six13.edge = (0, 3) := by decide +kernel
  have hn : sixSlotSweep.passCount 0 3 = 2 := by decide +kernel
  have hpq : six12 ≠ six13 := by decide +kernel
  have hql : w.lane six13 < 2 := by simpa only [hqe, hn] using w.lane_lt six13
  have hpl : w.lane six12 < 2 := by simpa only [hpe, hn] using w.lane_lt six12
  have hne : w.lane six12 ≠ w.lane six13 := fun h => hpq (w.lane_inj _ _ (hpe.trans hqe.symm) h)
  by_cases h0 : w.lane six12 = 0
  · exact ⟨h0, by omega⟩
  · exfalso
    have hp1 : w.lane six12 = 1 := by omega
    have hpd : (six12.src < six12.dst ↔ (1 : ℤ) = 1) := by decide +kernel
    have hrow : ((six12.1.1 : Fin (sixSlotSweep.T + 1)) : ℕ) = 1 := by decide +kernel
    have ht := (w.tau_lane six12).1
    rw [inGap, if_pos hpd, hp1, hpe, hrow] at ht
    have h2 : w.tauG 0 3 2 = 1 := ht
    have hf : ((0, 2, 3) : Tri 4) ∈ tetra.faces := by decide +kernel
    have hr := w.tau_right (0, 2, 3) hf 0 3 (by decide) (by decide +kernel)
    rw [hn, h2] at hr
    have h1 : w.tauF (0, 2, 3) ≤ 1 := by omega
    have hc := (w.tau_face (0, 2, 3) hf ⟨1, by decide⟩).mpr h1
    exact (by decide +kernel : ¬ sixSlotSweep.coveredBefore 1 (0, 2, 3)) hc

/-- The keys at vertex 0 (`M = 25`; bands `02, 03, 01` at positions 0, 1, 2): `(1,1)` has `3 − ℓ` in lane `ℓ` of band
`02`, `(1,2)` in lane 0 and `(1,3)` in lane 1 of band `03` have 26 and 25, `(1,4)` has `51 − ℓ` in lane `ℓ` of band
`01`. -/
theorem sixSlotSweep_keys :
    (∀ ℓ < 4, sixSlotSweep.portKey (fun _ => ℓ) 0 six11 = 3 - ℓ) ∧
      sixSlotSweep.portKey (fun _ => 0) 0 six12 = 26 ∧ sixSlotSweep.portKey (fun _ => 1) 0 six13 = 25 ∧
      ∀ ℓ < 2, sixSlotSweep.portKey (fun _ => ℓ) 0 six14 = 51 - ℓ := by
  decide +kernel

/-- The six-slot sweepout has no witness: with `σ = 1` and band `03` forced, the chords of `(1,1) → (1,2)` and
`(1,3) → (1,4)` at vertex 0 interleave for every lane of `(1,1)` and of `(1,4)`. -/
theorem sixSlotSweep_not_noRetreatPoint : ¬ sixSlotSweep.NoRetreatPoint := by
  rintro ⟨σ, hσ, ⟨w⟩⟩
  obtain rfl := sixSlotSweep_sign hσ
  obtain ⟨h12, h13⟩ := sixSlotSweep_lanes_03 w
  have h11 : w.lane six11 < 4 := by
    simpa only [(by decide +kernel : six11.edge = (0, 2)), (by decide +kernel : sixSlotSweep.passCount 0 2 = 4)]
      using w.lane_lt six11
  have h14 : w.lane six14 < 2 := by
    simpa only [(by decide +kernel : six14.edge = (0, 1)), (by decide +kernel : sixSlotSweep.passCount 0 1 = 2)]
      using w.lane_lt six14
  obtain ⟨k11, k12, k13, k14⟩ := sixSlotSweep_keys
  have hI : Interleave (sixSlotSweep.portKey w.lane 0 six11) (sixSlotSweep.portKey w.lane 0 six12)
      (sixSlotSweep.portKey w.lane 0 six13) (sixSlotSweep.portKey w.lane 0 six14) := by
    rw [portKey_const _ w.lane 0 six11, portKey_const _ w.lane 0 six12, portKey_const _ w.lane 0 six13,
      portKey_const _ w.lane 0 six14, h12, h13, k11 _ h11, k12, k13, k14 _ h14]
    simp only [Interleave]
    omega
  have hn11 : sixSlotSweep.nextPass six11 = six12 := by decide +kernel
  have hn13 : sixSlotSweep.nextPass six13 = six14 := by decide +kernel
  exact w.noncross 0 six11 six13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [hn11, hn13]; exact hI)

/-! ## Eight slots -/

/-- Rows `00000000, 03020100, 00020103, 01020003, 01020300, 01120300, 01122300, 31122333, 33333333`, every diagonal
`A–C`. -/
def eightSlotSweep : EdgeSweep tetra 8 where
  T := 8
  row := ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 3, 0, 2, 0, 1, 0, 0], ![0, 0, 0, 2, 0, 1, 0, 3], ![0, 1, 0, 2, 0, 0, 0, 3],
    ![0, 1, 0, 2, 0, 3, 0, 0], ![0, 1, 1, 2, 0, 3, 0, 0], ![0, 1, 1, 2, 2, 3, 0, 0], ![3, 1, 1, 2, 2, 3, 3, 3],
    ![3, 3, 3, 3, 3, 3, 3, 3]]
  diag _ _ := false

theorem eightSlotSweep_foldFreeSign : eightSlotSweep.FoldFreeSign (-1) := by decide +kernel

theorem eightSlotSweep_nc : eightSlotSweep.NC := by decide +kernel

theorem eightSlotSweep_keepsVertices : eightSlotSweep.KeepsVertices := by decide +kernel

/-- Row 1's passage `3 → 0`, slot 1. -/
def eight11 : eightSlotSweep.Pass := ⟨(1, 1), by decide⟩

/-- Row 1's passage `0 → 2`, slot 2. -/
def eight12 : eightSlotSweep.Pass := ⟨(1, 2), by decide⟩

/-- Row 1's passage `2 → 0`, slot 3. -/
def eight13 : eightSlotSweep.Pass := ⟨(1, 3), by decide⟩

/-- Row 1's passage `0 → 1`, slot 4. -/
def eight14 : eightSlotSweep.Pass := ⟨(1, 4), by decide⟩

/-- The sign is `−1`. -/
theorem eightSlotSweep_sign {σ : ℤ} (h : eightSlotSweep.FoldFreeSign σ) : σ = -1 := by
  have h1 : eightSlotSweep.signedCount (0, 2, 3) = σ := h.2 (0, 2, 3) (by decide +kernel)
  have h2 : eightSlotSweep.signedCount (0, 2, 3) = -1 := by decide +kernel
  rw [← h1, h2]

/-- Every witness puts row 1's passage `2 → 0` one lane below its passage `0 → 2` on band `02`. With `σ = −1` the gap
below `0 → 2` has time 1 (`tau_lane`). It is not gap 0, which lies beside the face `023` (`tau_left`), not covered
before row 1 (`tau_face`). So a lane lies below it (`exists_lane`), of a passage of row 0 or 1 (`gap_times`) on band
`02`: row 0 is constant, and row 1 has only these two passages on `02`. -/
theorem eightSlotSweep_lanes_02 (w : eightSlotSweep.NRWitness (-1)) : w.lane eight13 + 1 = w.lane eight12 := by
  have hpe : eight12.edge = (0, 2) := by decide +kernel
  have hn : eightSlotSweep.passCount 0 2 = 9 := by decide +kernel
  have hpd : ¬ (eight12.src < eight12.dst ↔ (-1 : ℤ) = 1) := by decide +kernel
  have hrow : ((eight12.1.1 : Fin (eightSlotSweep.T + 1)) : ℕ) = 1 := by decide +kernel
  have ht := (w.tau_lane eight12).1
  rw [inGap, if_neg hpd, hpe, hrow] at ht
  have h1 : w.tauG 0 2 (w.lane eight12) = 1 := ht
  have hf : ((0, 2, 3) : Tri 4) ∈ tetra.faces := by decide +kernel
  have hnc : ¬ eightSlotSweep.coveredBefore 1 (0, 2, 3) := by decide +kernel
  have hl0 : w.lane eight12 ≠ 0 := by
    intro h0
    rw [h0] at h1
    have hl := w.tau_left (0, 2, 3) hf 0 2 (by decide) (by decide +kernel)
    rw [h1] at hl
    exact hnc ((w.tau_face (0, 2, 3) hf ⟨1, by decide⟩).mpr (by show w.tauF (0, 2, 3) ≤ 1; omega))
  have hl9 : w.lane eight12 < 9 := by simpa only [hpe, hn] using w.lane_lt eight12
  obtain ⟨q, hqe, hql⟩ := w.exists_lane (a := 0) (b := 2) (k := w.lane eight12 - 1) (by omega)
  have hg : w.tauG 0 2 (w.lane q + 1) = q.1.1 ∨ w.tauG 0 2 (w.lane q + 1) = (q.1.1 : ℕ) + 1 := by
    have := (w.gap_times q).2
    rw [hqe] at this
    exact this
  rw [hql, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hl0), h1] at hg
  have hcase : ∀ p : eightSlotSweep.Pass, p.edge = (0, 2) → (p.1.1 : ℕ) ≤ 1 → p = eight12 ∨ p = eight13 := by
    decide +kernel
  rcases hcase q hqe (by omega) with rfl | rfl
  · omega
  · omega

/-- The keys at vertex 0 (`M = 73`; bands `02, 03, 01` at positions 0, 1, 2): `(1,1)` has `83 − ℓ` in lane `ℓ` of band
`03`, `(1,2)` and `(1,3)` have `8 − ℓ` in lane `ℓ` of band `02`, `(1,4)` has `155 − ℓ` in lane `ℓ` of band `01`. -/
theorem eightSlotSweep_keys :
    (∀ ℓ < 11, eightSlotSweep.portKey (fun _ => ℓ) 0 eight11 = 83 - ℓ) ∧
      (∀ ℓ < 9, eightSlotSweep.portKey (fun _ => ℓ) 0 eight12 = 8 - ℓ) ∧
      (∀ ℓ < 9, eightSlotSweep.portKey (fun _ => ℓ) 0 eight13 = 8 - ℓ) ∧
      ∀ ℓ < 10, eightSlotSweep.portKey (fun _ => ℓ) 0 eight14 = 155 - ℓ := by
  decide +kernel

/-- The eight-slot sweepout has no witness: with `σ = −1`, the chords of `(1,1) → (1,2)` and `(1,3) → (1,4)` at
vertex 0 interleave. This holds under the signed reading of rows only (see the module docstring). -/
theorem eightSlotSweep_not_noRetreatPoint : ¬ eightSlotSweep.NoRetreatPoint := by
  rintro ⟨σ, hσ, ⟨w⟩⟩
  obtain rfl := eightSlotSweep_sign hσ
  have hlt := eightSlotSweep_lanes_02 w
  have h11 : w.lane eight11 < 11 := by
    simpa only [(by decide +kernel : eight11.edge = (0, 3)), (by decide +kernel : eightSlotSweep.passCount 0 3 = 11)]
      using w.lane_lt eight11
  have h12 : w.lane eight12 < 9 := by
    simpa only [(by decide +kernel : eight12.edge = (0, 2)), (by decide +kernel : eightSlotSweep.passCount 0 2 = 9)]
      using w.lane_lt eight12
  have h14 : w.lane eight14 < 10 := by
    simpa only [(by decide +kernel : eight14.edge = (0, 1)), (by decide +kernel : eightSlotSweep.passCount 0 1 = 10)]
      using w.lane_lt eight14
  obtain ⟨k11, k12, k13, k14⟩ := eightSlotSweep_keys
  have hI : Interleave (eightSlotSweep.portKey w.lane 0 eight11) (eightSlotSweep.portKey w.lane 0 eight12)
      (eightSlotSweep.portKey w.lane 0 eight13) (eightSlotSweep.portKey w.lane 0 eight14) := by
    rw [portKey_const _ w.lane 0 eight11, portKey_const _ w.lane 0 eight12, portKey_const _ w.lane 0 eight13,
      portKey_const _ w.lane 0 eight14, k11 _ h11, k12 _ h12, k13 _ (by omega), k14 _ h14]
    simp only [Interleave]
    omega
  have hn11 : eightSlotSweep.nextPass eight11 = eight12 := by decide +kernel
  have hn13 : eightSlotSweep.nextPass eight13 = eight14 := by decide +kernel
  exact w.noncross 0 eight11 eight13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [hn11, hn13]; exact hI)

end Chambers.Examples

namespace Chambers

open Examples

/-- NC does not suffice, constant rows read as points: the six-slot sweepout of the tetrahedron is fold-free and
satisfies NC, and has no witness of no retreat. -/
theorem not_NCSufficesPoint : ¬ NCSufficesPoint := fun h =>
  sixSlotSweep_not_noRetreatPoint (h 4 tetra 6 sixSlotSweep sixSlotSweep_foldFreeSign.1 sixSlotSweep_nc)

/-- NC does not suffice: the six-slot sweepout of the tetrahedron also keeps its constant rows at their vertices. -/
theorem not_NCSuffices : ¬ NCSuffices := fun h =>
  sixSlotSweep_not_noRetreatPoint
    (h 4 tetra 6 sixSlotSweep sixSlotSweep_foldFreeSign.1 sixSlotSweep_nc sixSlotSweep_keepsVertices).1

end Chambers
