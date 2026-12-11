import Chambers.Hex.Lower.LocalChainSol243
import Chambers.Hex.Lower.LocalSupportSol243
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R243Sol
open Lat R237 R238 R239 R240Sol R241Sol R242Sol
variable {n : ℕ} {N : Net n}

theorem jStep_length {c : ℕ} {E E' : List (Fin n)} (h : R242O.JStep N c E E')
    (hl : loopLen E ≤ c) : loopLen E' ≤ c := by
  cases h with
  | rot E k => simpa only [R242O.loopLen_rotate'] using hl
  | unpause A C a => simpa only [R242O.loopLen_unpause] using hl
  | pause A C a => simpa only [R242O.loopLen_unpause] using hl
  | change _ _ _ _ _ _ _ hnew => exact hnew

theorem jSteps_counted {c : ℕ} {E E' : List (Fin n)}
    (h : Relation.ReflTransGen (R242O.JStep N c) E E') (hl : loopLen E ≤ c) :
    ∃ D, LoopPath N c E E' D ∧ loopLen E' ≤ c := by
  induction h with
  | refl => exact ⟨_,.nil _,hl⟩
  | tail h hs ih =>
    obtain ⟨D,hpath,hL⟩ := ih
    obtain ⟨D',hcount⟩ := JStep.hasCount hs
    have hlast := LoopPath.cons (LoopLink.elementary hcount hL) (LoopPath.nil _)
    exact ⟨_,hpath.trans hlast,jStep_length hs hL⟩

/-- Universal SLOTS for unannotated JStep reachability; D is the sum in its counted lift. -/
theorem slots_JSteps {c : ℕ} {E E' : List (Fin n)}
    (h : Relation.ReflTransGen (R242O.JStep N c) E E') (hl : loopLen E ≤ c)
    (r : Fin c → Fin n) (hr : N.IsRow r) (hc : Carries E r) :
    ∃ D, LoopPath N c E E' D ∧ ∃ P : Strip N c,
      P.sweep.row 0 = r ∧ Carries E' (P.sweep.row (Fin.last P.sweep.T)) ∧
      ∀ f∈N.faces, P.sweep.signedCount f=D f := by
  obtain ⟨D,hD,_⟩ := jSteps_counted h hl
  obtain ⟨P,h0,hT,hcount⟩ := slots_path hD r hr hc
  exact ⟨D,hD,P,h0,hT,hcount⟩

/-- The existing Lemma B now gives an actual c-slot strip. -/
theorem lemmaB_slots {c : ℕ} {X X' : List (Cross n)} (h : Red X X') (hne : X' ≠ [])
    (hX : CycAdj N X) {E : List (Fin n)} (hE : R242O.Carried X E) (hl : loopLen E ≤ c)
    (r : Fin c → Fin n) (hr : N.IsRow r) (hc : Carries E r) :
    ∃ E', R242O.Carried X' E' ∧ loopLen E' ≤ loopLen E ∧
      ∃ D, LoopPath N c E E' D ∧ ∃ P : Strip N c,
        P.sweep.row 0 = r ∧ Carries E' (P.sweep.row (Fin.last P.sweep.T)) ∧
        ∀ f∈N.faces, P.sweep.signedCount f=D f := by
  obtain ⟨E',hE',hsteps,hL'⟩ := R242O.lemmaB N c h hne hX hE hl
  exact ⟨E',hE',hL',slots_JSteps hsteps hl r hr hc⟩
end Chambers.R243Sol
