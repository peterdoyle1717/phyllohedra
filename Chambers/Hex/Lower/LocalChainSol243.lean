import Chambers.Hex.Lower.GeometryCountSol243
set_option maxHeartbeats 4000000
noncomputable section
open scoped ENNReal
namespace Chambers.R243Sol
open Lat R237 R238 R239 R240Sol R241Sol R242Sol
variable {n : ℕ} {N : Net n}

theorem LoopPath.trans {c : ℕ} {E E' E'' D D'}
    (h : LoopPath N c E E' D) (h' : LoopPath N c E' E'' D') :
    LoopPath N c E E'' (fun f => D f + D' f) := by
  induction h with
  | nil E => simpa using h'
  | cons hs h ih =>
    simpa only [add_assoc] using LoopPath.cons hs (ih h')

theorem loopPath_of_fin {c T : ℕ} (E : Fin (T+1) → List (Fin n))
    (D : Fin T → Tri n → ℤ)
    (hstep : ∀ t, LoopLink N c (E t.castSucc) (E t.succ) (D t)) :
    LoopPath N c (E 0) (E (Fin.last T)) (fun f => ∑ t, D t f) := by
  induction T with
  | zero => simpa using LoopPath.nil (N := N) (c := c) (E 0)
  | succ T ih =>
    have hp := ih (fun t => E t.castSucc) (fun t => D t.castSucc) (fun t => hstep t.castSucc)
    have hq : LoopPath N c (E (Fin.last T).castSucc) (E (Fin.last (T+1))) (D (Fin.last T)) := by
      simpa only [add_zero] using LoopPath.cons (hstep (Fin.last T)) (LoopPath.nil (E (Fin.last (T+1))))
    have hh := hp.trans hq
    simpa only [Fin.sum_univ_castSucc] using hh

/-- A finite loop chain needs only one-face calibration at each step, including screws. -/
theorem sweep_of_local_chain {c T : ℕ} (hc : 0<c)
    (E : Fin (T+1) → List (Fin n)) (W : Fin (T+1) → Tri n → ℤ)
    (D : Fin T → Tri n → ℤ)
    (hstep : ∀ t, LoopLink N c (E t.castSucc) (E t.succ) (D t))
    (hwind : ∀ t, Track.NegativeWinding (N := N) (E t) (W t))
    (hone : ∀ t, ∃ f ∈ N.faces, W t.castSucc f + D t f = W t.succ f)
    (a b : Fin n) (hstart : E 0 = [a]) (hstop : E (Fin.last T) = [b])
    (sgn : ℤ) (hs : sgn=1 ∨ sgn= -1)
    (hW0 : ∀ f ∈ N.faces, W 0 f=0) (hWT : ∀ f ∈ N.faces, W (Fin.last T) f=sgn) :
    ∃ S : EdgeSweep N c, S.IsSweep := by
  have hp := loopPath_of_fin E D hstep
  rw [hstart,hstop] at hp
  apply sweep_of_chain hc a b _ hp sgn hs
  intro f hf
  have hd (t : Fin T) : D t f = W t.succ f-W t.castSucc f := by
    obtain ⟨g,hg,heq⟩ := hone t
    exact (hstep t).identify (hwind t.castSucc) (hwind t.succ) hg heq f hf
  simp_rw [hd]
  have hh := fin_telescope (fun t => W t f)
  have he : (∑ t : Fin T, (W t.succ f-W t.castSucc f)) = W (Fin.last T) f-W 0 f := by
    have hh' := congrArg Neg.neg hh
    simpa only [← Finset.sum_neg_distrib,neg_sub] using hh'
  rw [he,hW0 f hf,hWT f hf,sub_zero]

/-- Conditional chain hypothesis, stated using only local winding/count checks. -/
def LocalChainInput (N : Net n) : Prop :=
  ∀ (S : HexSweepout N) (c : ℕ), S.maxLen < c+1 →
    ∃ (T : ℕ) (E : Fin (T+1) → List (Fin n)) (W : Fin (T+1) → Tri n → ℤ)
      (D : Fin T → Tri n → ℤ),
      0<c ∧
      (∀ t, LoopLink N c (E t.castSucc) (E t.succ) (D t)) ∧
      (∀ t, Track.NegativeWinding (N := N) (E t) (W t)) ∧
      (∀ t, ∃ f ∈ N.faces, W t.castSucc f+D t f=W t.succ f) ∧
      (∃ a, E 0=[a]) ∧ (∃ b, E (Fin.last T)=[b]) ∧
      (∀ f∈N.faces, W 0 f=0) ∧
      ∃ sgn : ℤ, (sgn=1 ∨ sgn= -1) ∧ ∀ f∈N.faces, W (Fin.last T) f=sgn

/-- No assertion of LocalChainInput is made here; this is the conditional conclusion. -/
theorem extraction_of_local_chains (h : LocalChainInput N) (S : HexSweepout N) (c : ℕ)
    (hm : S.maxLen < c+1) : ∃ W : EdgeSweep N c, W.IsSweep := by
  obtain ⟨T,E,W,D,hc,hstep,hwind,hone,⟨a,h0⟩,⟨b,hT⟩,hW0,sgn,hs,hWT⟩ := h S c hm
  exact sweep_of_local_chain hc E W D hstep hwind hone a b h0 hT sgn hs hW0 hWT

theorem cDisc_le_hexC_of_local_chains (h : LocalChainInput N) :
    ((cDisc N : ℕ∞) : ℝ≥0∞) ≤ hexC N :=
  cDisc_le_hexC_of_extraction (extraction_of_local_chains h)

theorem edgeLoop_of_local_chains (h : LocalChainInput N) : EdgeLoopTheorem N :=
  edgeLoop_of_extraction (extraction_of_local_chains h)

end Chambers.R243Sol
