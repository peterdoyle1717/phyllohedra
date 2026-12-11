import Chambers.Hex.Lower.ChangeSlotsSol243
import Chambers.Hex.Lower.WalkValiditySol243
set_option maxHeartbeats 4000000
noncomputable section
open scoped ENNReal
namespace Chambers.R243Sol
open Lat R237 R238 R239 R240Sol R241Sol R242Sol
variable {n : ℕ} {N : Net n}

/-- Universal SLOTS for the actual JStep constructors, with the two-triangle count. -/
theorem slotsJ {c : ℕ} : SlotsJ N c := by
  intro E E' D h hL r hr hcarr
  cases h with
  | rot E k =>
    have hc : Carries (E.rotate k) r := (red_rotate_many E k).symm.trans hcarr
    exact ⟨idleStrip r hr,rfl,hc,fun _ _ => by simp [idleStrip,EdgeSweep.signedCount,EdgeSweep.triangles]⟩
  | unpause A C a =>
    have hc : Carries (A++a::C) r := by
      obtain ⟨k,hk⟩ := hcarr
      exact ⟨k,by rw [← red_unpause A C a]; exact hk⟩
    exact ⟨idleStrip r hr,rfl,hc,fun _ _ => by simp [idleStrip,EdgeSweep.signedCount,EdgeSweep.triangles]⟩
  | pause A C a =>
    have hc : Carries (A++a::a::C) r := by
      obtain ⟨k,hk⟩ := hcarr
      exact ⟨k,by rw [red_unpause A C a]; exact hk⟩
    exact ⟨idleStrip r hr,rfl,hc,fun _ _ => by simp [idleStrip,EdgeSweep.signedCount,EdgeSweep.triangles]⟩
  | change p a b q C hp hq hnew =>
    exact change_slots p a b q C hp hq (environment_near_of_carried p a q C r hr hcarr)
      hL hnew r hr hcarr

/-- JSteps and screws can now be realized without a slot-lifting hypothesis. -/
theorem slots_path {c : ℕ} {E E' D} (h : LoopPath N c E E' D) (r : Fin c → Fin n)
    (hr : N.IsRow r) (hc : Carries E r) :
    ∃ P : Strip N c, P.sweep.row 0 = r ∧ Carries E' (P.sweep.row (Fin.last P.sweep.T)) ∧
      ∀ f ∈ N.faces, P.sweep.signedCount f = D f :=
  realize_path sameSlots slotsJ h r hr hc

/-- A counted loop chain from constants, with total count ±1, is a discrete sweep. -/
theorem sweep_of_chain {c : ℕ} (hc : 0 < c)
    (a b : Fin n) (D : Tri n → ℤ) (hpath : LoopPath N c [a] [b] D)
    (sgn : ℤ) (hs : sgn=1 ∨ sgn= -1) (hD : ∀ f ∈ N.faces, D f = sgn) :
    ∃ S : EdgeSweep N c, S.IsSweep :=
  sweep_of_loopPath hc sameSlots slotsJ a b D hpath sgn hs hD

/-- Explicit conditional input from the loop construction and the geometric count argument. -/
theorem edgeLoop_of_counted_chains
    (hchain : ∀ (S : HexSweepout N) (c : ℕ), S.maxLen < c+1 →
      0<c ∧ ∃ a b D, LoopPath N c [a] [b] D ∧
        ∃ sgn : ℤ, (sgn=1 ∨ sgn= -1) ∧ ∀ f ∈ N.faces, D f = sgn) :
    EdgeLoopTheorem N := by
  apply edgeLoop_of_extraction
  intro S c hm
  obtain ⟨hc,a,b,D,hpath,sgn,hs,hD⟩ := hchain S c hm
  exact sweep_of_chain hc a b D hpath sgn hs hD

/-- The same conditional chain input gives the requested lower inequality. -/
theorem cDisc_le_hexC_of_counted_chains
    (hchain : ∀ (S : HexSweepout N) (c : ℕ), S.maxLen < c+1 →
      0<c ∧ ∃ a b D, LoopPath N c [a] [b] D ∧
        ∃ sgn : ℤ, (sgn=1 ∨ sgn= -1) ∧ ∀ f ∈ N.faces, D f = sgn) :
    ((cDisc N : ℕ∞) : ℝ≥0∞) ≤ hexC N := by
  apply cDisc_le_hexC_of_extraction
  intro S c hm
  obtain ⟨hc,a,b,D,hpath,sgn,hs,hD⟩ := hchain S c hm
  exact sweep_of_chain hc a b D hpath sgn hs hD

end Chambers.R243Sol
