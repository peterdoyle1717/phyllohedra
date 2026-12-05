import Chambers.NoRetreat
import Chambers.Examples.Sweeps

/-!
# Sweeps with and without retreat

Witnesses of no retreat for the rubber band (`σ = 1`), the octahedron (`σ = -1`) and check8 (`σ = 1`), so
`cNR tetra = 2`, `cNR octa ≤ 3` and `cNR eight ≤ 4`. A moving constant row: no retreat at a point, but a vertex is not
kept. The tetrahedral tongue and the 15-vertex tongue: fold-free, and NC fails, so they retreat. The rubber band's
lanes are forced.
`Noncross` on rows through an apex of the octagonal bipyramid. NC on the positive examples.

Witness tables list passages as `(row, slot)`, lanes from lane 0, and the gaps of a band from gap 0.
-/

-- The kernel checks run one at a time: in parallel they hold more memory at once.
set_option Elab.async false

namespace Chambers.Examples

open EdgeSweep

/-! ## Tables -/

/-- A lane map from a table of passages `(row, slot)` (`0` off the table). -/
def laneOf {n c : ℕ} {N : Net n} {S : EdgeSweep N c} (tab : List ((ℕ × ℕ) × ℕ)) (p : S.Pass) : ℕ :=
  (tab.lookup (p.1.1.val, p.1.2.val)).getD 0

/-- Face times from a table (`0` off the table). -/
def tauFOf {n : ℕ} (tab : List ((ℕ × ℕ × ℕ) × ℕ)) (f : Tri n) : ℕ :=
  (tab.lookup (f.1.val, f.2.1.val, f.2.2.val)).getD 0

/-- Gap times from a table of bands `(a, b)`, `a < b`, gaps from gap 0 (`0` off the table). -/
def tauGOf {n : ℕ} (tab : List ((ℕ × ℕ) × List ℕ)) (a b : Fin n) (k : ℕ) : ℕ :=
  ((tab.lookup (a.val, b.val)).getD []).getD k 0

/-! ## The rubber band -/

/-- The rubber band's lanes: band 02 `(1,0) (1,1)`, band 13 `(2,1) (2,0)`. -/
def rubberLane : (rubberBand tetra).Pass → ℕ := laneOf [((1, 0), 0), ((1, 1), 1), ((2, 1), 0), ((2, 0), 1)]

/-- Every face of the rubber band has time 2. -/
def rubberTauF : Tri 4 → ℕ := fun _ => 2

/-- The rubber band's gap times: band 02 `2 1 2`, band 13 `2 3 2`, the other bands one gap, time 2. -/
def rubberTauG : Fin 4 → Fin 4 → ℕ → ℕ :=
  tauGOf [((0, 1), [2]), ((0, 2), [2, 1, 2]), ((0, 3), [2]), ((1, 2), [2]), ((1, 3), [2, 3, 2]), ((2, 3), [2])]

theorem rubber_lane_lt : ∀ p, rubberLane p < (rubberBand tetra).passCount p.edge.1 p.edge.2 := by decide +kernel

theorem rubber_lane_inj : ∀ p q : (rubberBand tetra).Pass, p.edge = q.edge → rubberLane p = rubberLane q → p = q := by
  decide +kernel

theorem rubber_noncross : (rubberBand tetra).Noncross rubberLane := by decide +kernel

theorem rubber_tau_face : ∀ f ∈ tetra.faces, ∀ t : Fin ((rubberBand tetra).T + 1),
    ((rubberBand tetra).coveredBefore t f ↔ rubberTauF f ≤ (t : ℕ)) := by decide +kernel

theorem rubber_tau_left : ∀ f ∈ tetra.faces, ∀ a b, a < b → (a, b) ∈ f.dirEdges → rubberTauG a b 0 = rubberTauF f := by
  decide +kernel

theorem rubber_tau_right : ∀ f ∈ tetra.faces, ∀ a b, a < b → (b, a) ∈ f.dirEdges →
    rubberTauG a b ((rubberBand tetra).passCount a b) = rubberTauF f := by decide +kernel

theorem rubber_tau_lane : ∀ p : (rubberBand tetra).Pass,
    rubberTauG p.edge.1 p.edge.2 (inGap 1 p (rubberLane p)) = (p.1.1 : ℕ) ∧
      rubberTauG p.edge.1 p.edge.2 (outGap 1 p (rubberLane p)) = (p.1.1 : ℕ) + 1 := by decide +kernel

/-- The rubber band's witness, `σ = 1`. -/
def rubberWitness : (rubberBand tetra).NRWitness 1 where
  lane := rubberLane
  tauF := rubberTauF
  tauG := rubberTauG
  lane_lt := rubber_lane_lt
  lane_inj := rubber_lane_inj
  noncross := rubber_noncross
  tau_face := rubber_tau_face
  tau_left := rubber_tau_left
  tau_right := rubber_tau_right
  tau_lane := rubber_tau_lane

theorem rubberBand_keepsVertices : (rubberBand tetra).KeepsVertices := by decide +kernel

theorem rubberBand_noRetreat : (rubberBand tetra).NoRetreat :=
  ⟨⟨1, ⟨rubberBand_foldFree, rubberBand_signedCount⟩, ⟨rubberWitness⟩⟩, rubberBand_keepsVertices⟩

theorem rubberBand_nc : (rubberBand tetra).NC := by decide +kernel

theorem cNR_tetra : cNR tetra = 2 := by
  refine le_antisymm ?_ ((two_le_cDisc tetra).trans ((cDisc_le_cFF tetra).trans (cFF_le_cNR tetra)))
  have : cNR tetra ≤ ((2 : ℕ) : ℕ∞) := iInf₂_le 2 ⟨rubberBand tetra, rubberBand_noRetreat⟩
  exact_mod_cast this

/-! ## The rubber band's lanes are forced -/

/-- The passage `(1, 0)` of the rubber band, `0 → 2`. -/
def rubberP : (rubberBand tetra).Pass := ⟨(1, 0), by decide⟩

/-- The passage `(1, 1)` of the rubber band, `2 → 0`. -/
def rubberQ : (rubberBand tetra).Pass := ⟨(1, 1), by decide⟩

/-- Every witness for the rubber band puts `(1,0)` in lane 0 and `(1,1)` in lane 1: with the lanes swapped,
`tau_lane` gives gap 2 of band 02 the time 1, `tau_right` gives it to the face `201`, and `tau_face` says `201` is
not covered before row 1. -/
theorem rubberBand_lanes_forced :
    ∀ w : (rubberBand tetra).NRWitness 1, w.lane ⟨(1, 0), by decide⟩ = 0 ∧ w.lane ⟨(1, 1), by decide⟩ = 1 := by
  intro w
  show w.lane rubberP = 0 ∧ w.lane rubberQ = 1
  have hpe : rubberP.edge = (0, 2) := by decide +kernel
  have hqe : rubberQ.edge = (0, 2) := by decide +kernel
  have hn : (rubberBand tetra).passCount 0 2 = 2 := by decide +kernel
  have hpq : rubberP ≠ rubberQ := by decide +kernel
  have hql : w.lane rubberQ < 2 := by simpa only [hqe, hn] using w.lane_lt rubberQ
  have hne : w.lane rubberP ≠ w.lane rubberQ := fun h => hpq (w.lane_inj _ _ (hpe.trans hqe.symm) h)
  by_cases h0 : w.lane rubberP = 0
  · exact ⟨h0, by omega⟩
  · exfalso
    have hpl : w.lane rubberP < 2 := by simpa only [hpe, hn] using w.lane_lt rubberP
    have hp1 : w.lane rubberP = 1 := by omega
    have hpd : (rubberP.src < rubberP.dst ↔ (1 : ℤ) = 1) := by decide +kernel
    have hrow : ((rubberP.1.1 : Fin ((rubberBand tetra).T + 1)) : ℕ) = 1 := by decide +kernel
    have ht := (w.tau_lane rubberP).1
    rw [inGap, if_pos hpd, hp1, hpe, hrow] at ht
    have h2 : w.tauG 0 2 2 = 1 := ht
    have hf : ((2, 0, 1) : Tri 4) ∈ tetra.faces := by decide +kernel
    have hr := w.tau_right (2, 0, 1) hf 0 2 (by decide) (by decide +kernel)
    rw [hn, h2] at hr
    have h1 : w.tauF (2, 0, 1) ≤ 1 := by omega
    have hc := (w.tau_face (2, 0, 1) hf ⟨1, by decide⟩).mpr h1
    exact (by decide +kernel : ¬ (rubberBand tetra).coveredBefore 1 (2, 0, 1)) hc

/-! ## The octahedron -/

/-- A sweep of the octahedron by loops of length 3: rows `000, 011, 014, 523, 535, 555`, diagonals `000, 000, 111,
010, 000` (`1` for `B–D'`). -/
def octaSweep : EdgeSweep octa 3 where
  T := 5
  row := ![![0, 0, 0], ![0, 1, 1], ![0, 1, 4], ![5, 2, 3], ![5, 3, 5], ![5, 5, 5]]
  diag := ![![false, false, false], ![false, false, false], ![true, true, true], ![false, true, false],
    ![false, false, false]]

/-- The octahedron's lanes: band 01 `(1,2) (1,0) (2,0)`, band 35 `(3,2) (4,1) (4,0)`, the other passages alone on
their edges. -/
def octaLane : octaSweep.Pass → ℕ :=
  laneOf [((1, 2), 0), ((1, 0), 1), ((2, 0), 2), ((2, 2), 0), ((2, 1), 0), ((3, 1), 0), ((3, 0), 0),
    ((3, 2), 0), ((4, 1), 1), ((4, 0), 2)]

/-- The octahedron's face times: `401:2 412:3 423:3 430:3 510:3 521:3 532:4 503:3`. -/
def octaTauF : Tri 6 → ℕ :=
  tauFOf [((4, 0, 1), 2), ((4, 1, 2), 3), ((4, 2, 3), 3), ((4, 3, 0), 3), ((5, 1, 0), 3), ((5, 2, 1), 3),
    ((5, 3, 2), 4), ((5, 0, 3), 3)]

/-- The octahedron's gap times: band 01 `2 1 2 3`, 04 `3 2`, 14 `2 3`, 23 `3 4`, 25 `4 3`, 35 `3 4 5 4`, the other
bands one gap, time 3. -/
def octaTauG : Fin 6 → Fin 6 → ℕ → ℕ :=
  tauGOf [((0, 1), [2, 1, 2, 3]), ((0, 3), [3]), ((0, 4), [3, 2]), ((0, 5), [3]), ((1, 2), [3]), ((1, 4), [2, 3]),
    ((1, 5), [3]), ((2, 3), [3, 4]), ((2, 4), [3]), ((2, 5), [4, 3]), ((3, 4), [3]), ((3, 5), [3, 4, 5, 4])]

theorem octaSweep_foldFreeSign : octaSweep.FoldFreeSign (-1) := by decide +kernel

theorem octa_lane_lt : ∀ p, octaLane p < octaSweep.passCount p.edge.1 p.edge.2 := by decide +kernel

theorem octa_lane_inj : ∀ p q : octaSweep.Pass, p.edge = q.edge → octaLane p = octaLane q → p = q := by decide +kernel

theorem octa_noncross : octaSweep.Noncross octaLane := by decide +kernel

theorem octa_tau_face : ∀ f ∈ octa.faces, ∀ t : Fin (octaSweep.T + 1),
    (octaSweep.coveredBefore t f ↔ octaTauF f ≤ (t : ℕ)) := by decide +kernel

theorem octa_tau_left : ∀ f ∈ octa.faces, ∀ a b, a < b → (a, b) ∈ f.dirEdges → octaTauG a b 0 = octaTauF f := by
  decide +kernel

theorem octa_tau_right : ∀ f ∈ octa.faces, ∀ a b, a < b → (b, a) ∈ f.dirEdges →
    octaTauG a b (octaSweep.passCount a b) = octaTauF f := by decide +kernel

theorem octa_tau_lane : ∀ p : octaSweep.Pass,
    octaTauG p.edge.1 p.edge.2 (inGap (-1) p (octaLane p)) = (p.1.1 : ℕ) ∧
      octaTauG p.edge.1 p.edge.2 (outGap (-1) p (octaLane p)) = (p.1.1 : ℕ) + 1 := by decide +kernel

/-- The octahedron's witness, `σ = -1`. -/
def octaWitness : octaSweep.NRWitness (-1) where
  lane := octaLane
  tauF := octaTauF
  tauG := octaTauG
  lane_lt := octa_lane_lt
  lane_inj := octa_lane_inj
  noncross := octa_noncross
  tau_face := octa_tau_face
  tau_left := octa_tau_left
  tau_right := octa_tau_right
  tau_lane := octa_tau_lane

theorem octaSweep_keepsVertices : octaSweep.KeepsVertices := by decide +kernel

theorem octaSweep_noRetreat : octaSweep.NoRetreat :=
  ⟨⟨-1, octaSweep_foldFreeSign, ⟨octaWitness⟩⟩, octaSweep_keepsVertices⟩

theorem octaSweep_nc : octaSweep.NC := by decide +kernel

theorem cNR_octa_le : cNR octa ≤ 3 := by
  have : cNR octa ≤ ((3 : ℕ) : ℕ∞) := iInf₂_le 3 ⟨octaSweep, octaSweep_noRetreat⟩
  exact_mod_cast this

/-- The passage after `(4, 1)` skips the pause at slot 2. -/
theorem octaSweep_nextPass : octaSweep.nextPass ⟨(4, 1), by decide⟩ = ⟨(4, 0), by decide⟩ := by decide +kernel

/-- The neighbours of the pole `4` in order; the value at `5`, not a neighbour, is the fallback 4. -/
theorem octa_nbrPos : ∀ w : Fin 6, w.val < 4 → octa.nbrPos 4 w = w.val := by decide +kernel

/-! ## check8 -/

/-- check8's lanes. -/
def check8Lane : check8Sweep.Pass → ℕ :=
  laneOf [((5, 0), 0), ((4, 0), 1), ((3, 0), 2), ((2, 0), 3), ((1, 0), 4), ((1, 3), 0), ((2, 3), 1), ((3, 3), 2),
    ((5, 3), 0), ((4, 2), 0), ((2, 1), 0), ((1, 1), 0), ((6, 0), 0), ((6, 2), 0), ((5, 1), 0), ((4, 1), 1),
    ((3, 1), 2), ((2, 2), 0), ((3, 2), 0), ((6, 3), 0), ((5, 2), 0)]

/-- check8's face times. -/
def check8TauF : Tri 8 → ℕ :=
  tauFOf [((3, 2, 1), 2), ((3, 4, 0), 1), ((3, 1, 4), 1), ((6, 0, 5), 6), ((1, 6, 5), 7), ((7, 0, 6), 5),
    ((1, 7, 6), 6), ((1, 2, 7), 3), ((7, 3, 0), 4), ((2, 3, 7), 3), ((4, 1, 0), 1), ((0, 1, 5), 6)]

/-- check8's gap times. -/
def check8TauG : Fin 8 → Fin 8 → ℕ → ℕ :=
  tauGOf [((0, 1), [6, 5, 4, 3, 2, 1]), ((0, 3), [1, 2, 3, 4]), ((0, 4), [1]), ((0, 5), [6]), ((0, 6), [5, 6]),
    ((0, 7), [4, 5]), ((1, 2), [3, 2]), ((1, 3), [2, 1]), ((1, 4), [1]), ((1, 5), [6, 7]), ((1, 6), [7, 6]),
    ((1, 7), [6, 5, 4, 3]), ((2, 3), [3, 2]), ((2, 7), [3]), ((3, 4), [1]), ((3, 7), [3, 4]), ((5, 6), [6, 7]),
    ((6, 7), [5, 6])]

theorem check8Sweep_foldFreeSign : check8Sweep.FoldFreeSign 1 := ⟨check8Sweep_foldFree, by decide +kernel⟩

theorem check8_lane_lt : ∀ p, check8Lane p < check8Sweep.passCount p.edge.1 p.edge.2 := by decide +kernel

theorem check8_lane_inj : ∀ p q : check8Sweep.Pass, p.edge = q.edge → check8Lane p = check8Lane q → p = q := by
  decide +kernel

theorem check8_noncross : check8Sweep.Noncross check8Lane := by decide +kernel

theorem check8_tau_face : ∀ f ∈ eight.faces, ∀ t : Fin (check8Sweep.T + 1),
    (check8Sweep.coveredBefore t f ↔ check8TauF f ≤ (t : ℕ)) := by decide +kernel

theorem check8_tau_left : ∀ f ∈ eight.faces, ∀ a b, a < b → (a, b) ∈ f.dirEdges → check8TauG a b 0 = check8TauF f := by
  decide +kernel

theorem check8_tau_right : ∀ f ∈ eight.faces, ∀ a b, a < b → (b, a) ∈ f.dirEdges →
    check8TauG a b (check8Sweep.passCount a b) = check8TauF f := by decide +kernel

theorem check8_tau_lane : ∀ p : check8Sweep.Pass,
    check8TauG p.edge.1 p.edge.2 (inGap 1 p (check8Lane p)) = (p.1.1 : ℕ) ∧
      check8TauG p.edge.1 p.edge.2 (outGap 1 p (check8Lane p)) = (p.1.1 : ℕ) + 1 := by decide +kernel

/-- check8's witness, `σ = 1`. -/
def check8Witness : check8Sweep.NRWitness 1 where
  lane := check8Lane
  tauF := check8TauF
  tauG := check8TauG
  lane_lt := check8_lane_lt
  lane_inj := check8_lane_inj
  noncross := check8_noncross
  tau_face := check8_tau_face
  tau_left := check8_tau_left
  tau_right := check8_tau_right
  tau_lane := check8_tau_lane

theorem check8Sweep_keepsVertices : check8Sweep.KeepsVertices := by decide +kernel

theorem check8Sweep_noRetreat : check8Sweep.NoRetreat :=
  ⟨⟨1, check8Sweep_foldFreeSign, ⟨check8Witness⟩⟩, check8Sweep_keepsVertices⟩

/-- NC on check8, from the witness. -/
theorem check8Sweep_nc : check8Sweep.NC := check8Sweep_noRetreat.nc

theorem cNR_eight_le : cNR eight ≤ 4 := by
  have : cNR eight ≤ ((4 : ℕ) : ℕ∞) := iInf₂_le 4 ⟨check8Sweep, check8Sweep_noRetreat⟩
  exact_mod_cast this

/-! ## A moving constant row -/

/-- A constant row that moves, then the rubber band: rows `11, 00, 02, 13, 11`, every diagonal `A–C`. -/
def movingConstant : EdgeSweep tetra 2 where
  T := 4
  row := ![![1, 1], ![0, 0], ![0, 2], ![1, 3], ![1, 1]]
  diag _ _ := false

/-- The moving constant's lanes: band 02 `(2,0) (2,1)`, band 13 `(3,1) (3,0)`. -/
def movingLane : movingConstant.Pass → ℕ := laneOf [((2, 0), 0), ((2, 1), 1), ((3, 1), 0), ((3, 0), 1)]

/-- Every face of the moving constant has time 3. -/
def movingTauF : Tri 4 → ℕ := fun _ => 3

/-- The moving constant's gap times: band 02 `3 2 3`, band 13 `3 4 3`, the other bands one gap, time 3. -/
def movingTauG : Fin 4 → Fin 4 → ℕ → ℕ :=
  tauGOf [((0, 1), [3]), ((0, 2), [3, 2, 3]), ((0, 3), [3]), ((1, 2), [3]), ((1, 3), [3, 4, 3]), ((2, 3), [3])]

theorem movingConstant_foldFreeSign : movingConstant.FoldFreeSign 1 := by decide +kernel

theorem moving_lane_lt : ∀ p, movingLane p < movingConstant.passCount p.edge.1 p.edge.2 := by decide +kernel

theorem moving_lane_inj : ∀ p q : movingConstant.Pass, p.edge = q.edge → movingLane p = movingLane q → p = q := by
  decide +kernel

theorem moving_noncross : movingConstant.Noncross movingLane := by decide +kernel

theorem moving_tau_face : ∀ f ∈ tetra.faces, ∀ t : Fin (movingConstant.T + 1),
    (movingConstant.coveredBefore t f ↔ movingTauF f ≤ (t : ℕ)) := by decide +kernel

theorem moving_tau_left : ∀ f ∈ tetra.faces, ∀ a b, a < b → (a, b) ∈ f.dirEdges → movingTauG a b 0 = movingTauF f := by
  decide +kernel

theorem moving_tau_right : ∀ f ∈ tetra.faces, ∀ a b, a < b → (b, a) ∈ f.dirEdges →
    movingTauG a b (movingConstant.passCount a b) = movingTauF f := by decide +kernel

theorem moving_tau_lane : ∀ p : movingConstant.Pass,
    movingTauG p.edge.1 p.edge.2 (inGap 1 p (movingLane p)) = (p.1.1 : ℕ) ∧
      movingTauG p.edge.1 p.edge.2 (outGap 1 p (movingLane p)) = (p.1.1 : ℕ) + 1 := by decide +kernel

/-- The moving constant's witness, `σ = 1`. -/
def movingWitness : movingConstant.NRWitness 1 where
  lane := movingLane
  tauF := movingTauF
  tauG := movingTauG
  lane_lt := moving_lane_lt
  lane_inj := moving_lane_inj
  noncross := moving_noncross
  tau_face := moving_tau_face
  tau_left := moving_tau_left
  tau_right := moving_tau_right
  tau_lane := moving_tau_lane

theorem movingConstant_noRetreatPoint : movingConstant.NoRetreatPoint :=
  ⟨1, movingConstant_foldFreeSign, ⟨movingWitness⟩⟩

/-- The vertex `1` leaves after row 0 before any face at it is covered. -/
theorem movingConstant_not_keepsVertices : ¬ movingConstant.KeepsVertices := by decide +kernel

theorem movingConstant_not_noRetreat : ¬ movingConstant.NoRetreat :=
  fun h => movingConstant_not_keepsVertices h.2

theorem movingConstant_nc : movingConstant.NC := by decide +kernel

/-! ## The tetrahedral tongue -/

/-- The row runs out along the edge `02` and back, then the rubber band: rows `00, 02, 00, 02, 13, 11`, every
diagonal `A–C`. -/
def tetraTongue : EdgeSweep tetra 2 where
  T := 5
  row := ![![0, 0], ![0, 2], ![0, 0], ![0, 2], ![1, 3], ![1, 1]]
  diag _ _ := false

theorem tetraTongue_foldFree : tetraTongue.FoldFree := by decide +kernel

theorem tetraTongue_not_nc : ¬ tetraTongue.NC := by decide +kernel

theorem tetraTongue_not_noRetreatPoint : ¬ tetraTongue.NoRetreatPoint := fun h => tetraTongue_not_nc h.nc

theorem tetraTongue_not_noRetreat : ¬ tetraTongue.NoRetreat := fun h => tetraTongue_not_nc h.nc

/-! ## The 15-vertex tongue

Decided as stated, `∀ f ∈ N.faces` and `∀ x ∈ S.triangles` run through every triple of `Fin 15` (the `Fintype`
instance), so these checks go along the lists with `List.all`. -/

/-- `∀ x ∈ l, p x` from its check along the list. -/
theorem forall_mem_of_all {α : Type*} {l : List α} {p : α → Prop} [DecidablePred p]
    (h : l.all (fun x => decide (p x)) = true) : ∀ x ∈ l, p x := by
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

/-- The faces of the 15-vertex net of the tongue. -/
def tongue15Faces : List (Tri 15) :=
  [(3, 2, 1), (3, 1, 4), (12, 0, 4), (12, 4, 13), (5, 12, 13), (14, 6, 0), (14, 0, 12), (5, 14, 12), (6, 7, 0),
    (6, 1, 7), (7, 1, 8), (1, 9, 8), (9, 10, 0), (1, 10, 9), (1, 11, 10), (1, 2, 11), (2, 3, 11), (11, 3, 4),
    (4, 1, 6), (13, 4, 6), (13, 6, 14), (5, 13, 14), (8, 9, 7), (9, 0, 7), (11, 4, 10), (10, 4, 0)]

theorem tongue15_linkCheck : linkCheck tongue15Faces = true := by decide +kernel

/-- Two passes along the directed edges from `0` reach every vertex. -/
theorem tongue15_reach : ∀ v : Fin 15, v ∈ reachWithin (dirEdges tongue15Faces) 0 2 := by decide +kernel

/-- The 15-vertex net, field by field: the kernel does not get through the 15 passes of `connectedCheck` (recursion
depth), so connectivity comes from two passes. -/
def tongue15 : Net 15 where
  faces := tongue15Faces
  distinct := forall_mem_of_all (by decide +kernel)
  dirEdges_nodup := by decide +kernel
  dirEdges_symm := forall_mem_of_all (by decide +kernel)
  link := link_of_linkCheck tongue15_linkCheck
  connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨0, fun v => edgeGraph_reachable_of_reflTransGen (reachWithin_sound (tongue15_reach v))⟩
  euler := by decide +kernel

/-- The 15-vertex tongue: rows `77777, 11767, 23171, [11,4,1,1,10], [4,1,8,9,0], [13,6,7,0,12], [5,14,0,0,14],
14…`, diagonals `00000, 00011, 10010, 11010, 00111, 00000, 00000` (`1` for `B–D'`). -/
def tongue15Sweep : EdgeSweep tongue15 5 where
  T := 7
  row := ![![7, 7, 7, 7, 7], ![1, 1, 7, 6, 7], ![2, 3, 1, 7, 1], ![11, 4, 1, 1, 10], ![4, 1, 8, 9, 0],
    ![13, 6, 7, 0, 12], ![5, 14, 0, 0, 14], ![14, 14, 14, 14, 14]]
  diag := ![![false, false, false, false, false], ![false, false, false, true, true],
    ![true, false, false, true, false], ![true, true, false, true, false], ![false, false, true, true, true],
    ![false, false, false, false, false], ![false, false, false, false, false]]

/-- Fold-free, with signed count `1` on every face. -/
theorem tongue15Sweep_foldFree : tongue15Sweep.FoldFree :=
  ⟨⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, forall_mem_of_all (by decide +kernel)⟩,
    Or.inl (forall_mem_of_all (by decide +kernel))⟩, forall_mem_of_all (by decide +kernel)⟩

/-- NC's (E) fails: row 1 passes the edge `67`, row 2 does not, and the face `670` is not covered before row 2. -/
theorem tongue15Sweep_not_nc : ¬ tongue15Sweep.NC := by
  intro h
  have hc := (h.1 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) 6 7 (by decide)).1 (by decide +kernel)
    (by decide +kernel) (6, 7, 0) (by decide +kernel) (by decide +kernel)
  exact (by decide +kernel : ¬ tongue15Sweep.coveredBefore 2 (6, 7, 0)) hc

theorem tongue15Sweep_not_noRetreatPoint : ¬ tongue15Sweep.NoRetreatPoint := fun h => tongue15Sweep_not_nc h.nc

theorem tongue15Sweep_not_noRetreat : ¬ tongue15Sweep.NoRetreat := fun h => tongue15Sweep_not_nc h.nc

/-! ## Noncross on the octagonal bipyramid

Rows through the apex `0` using each edge once, so each lane is 0; the ports at `0` are its neighbours in order. These
`EdgeSweep`s are data for `Noncross`, not sweepouts. -/

/-- The neighbours of the apex `0` in order. -/
theorem bipyr8_nbrPos : ∀ w : Fin 10, 1 ≤ w.val → w.val ≤ 8 → bipyr8.nbrPos 0 w = w.val - 1 := by decide +kernel

/-- Row `1 0 4 5 0 2 3 0 6 7 8`: chords `(0,3), (4,1), (2,5)` at `0`, mutually crossing. -/
def cross1 : EdgeSweep bipyr8 11 where
  T := 0
  row := ![![1, 0, 4, 5, 0, 2, 3, 0, 6, 7, 8]]
  diag _ _ := false

/-- Row `1 0 2 3 0 4 5 0 6 7 8`: chords `(0,1), (2,3), (4,5)` at `0`. -/
def nest1 : EdgeSweep bipyr8 11 where
  T := 0
  row := ![![1, 0, 2, 3, 0, 4, 5, 0, 6, 7, 8]]
  diag _ _ := false

/-- Rows `3 0 8 7 0 4` and `2 0 5 6 0 1`: chords `(2,7), (6,3)` and `(1,4), (5,0)` at `0`, each row nested, the rows
crossing. -/
def cross2 : EdgeSweep bipyr8 6 where
  T := 1
  row := ![![3, 0, 8, 7, 0, 4], ![2, 0, 5, 6, 0, 1]]
  diag _ _ := false

/-- Rows `3 0 8 7 0 4 4 4` and `5 0 6 9 1 0 2 9`: chords `(2,7), (6,3)` and `(4,5), (0,1)` at `0`, nested, and nested
at `9`. -/
def nest2 : EdgeSweep bipyr8 8 where
  T := 1
  row := ![![3, 0, 8, 7, 0, 4, 4, 4], ![5, 0, 6, 9, 1, 0, 2, 9]]
  diag _ _ := false

theorem cross1_not_noncross : ¬ cross1.Noncross (fun _ => 0) := by decide +kernel

theorem nest1_noncross : nest1.Noncross (fun _ => 0) := by decide +kernel

theorem cross2_not_noncross : ¬ cross2.Noncross (fun _ => 0) := by decide +kernel

theorem nest2_noncross : nest2.Noncross (fun _ => 0) := by decide +kernel

theorem interleave_0213 : Interleave 0 2 1 3 := by decide

theorem not_interleave_0312 : ¬ Interleave 0 3 1 2 := by decide

end Chambers.Examples
