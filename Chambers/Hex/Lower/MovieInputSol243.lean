import Chambers.Hex.Lower.JStepsSol243
set_option maxHeartbeats 4000000
noncomputable section
open scoped ENNReal
namespace Chambers.R243Sol
open Lat R237 R238 R239 R240Sol R241Sol R242Sol
variable {n : ℕ} {N : Net n}

/-- Another form of the input, a chain of loops with the count of each step checked on one face. The proof uses
`R244Sol.OpusInput` instead. -/
def MovieChainInput (N : Net n) : Prop :=
  ∀ (k ρ : ℕ) (M : Lat.LMovie N k ρ) (c : ℕ),
    1 ≤ ρ → 2*ρ < k →
    (∀ t ≤ M.T, lenP ((M.w t).2.1.map Prod.fst) <
      2*((k-2*ρ : ℕ) : ℤ)*(c+1)) →
    ∃ (T : ℕ) (E : Fin (T+1) → List (Fin n)) (W : Fin (T+1) → Tri n → ℤ)
      (D : Fin T → Tri n → ℤ),
      0<c ∧
      (∀ t, LoopLink N c (E t.castSucc) (E t.succ) (D t)) ∧
      (∀ t, Track.NegativeWinding (N := N) (E t) (W t)) ∧
      (∀ t, ∃ f ∈ N.faces, W t.castSucc f+D t f=W t.succ f) ∧
      (∃ a, E 0=[a]) ∧ (∃ b, E (Fin.last T)=[b]) ∧
      (∀ f∈N.faces, W 0 f=0) ∧
      ∀ f∈N.faces, W (Fin.last T) f= -M.sgn

/-- The movie-existence part is discharged for every net by round 242's stmtQ. -/
theorem localChainInput_of_movie (h : MovieChainInput N) : LocalChainInput N := by
  intro S c hm
  obtain ⟨k,ρ,hρ,hρk,M,hlen⟩ := R242Sol.stmtQ N S (c+1) (by simpa using hm)
  obtain ⟨T,E,W,D,hc,hstep,hwind,hone,h0,hT,hW0,hWT⟩ := h k ρ M c hρ hρk hlen
  refine ⟨T,E,W,D,hc,hstep,hwind,hone,h0,hT,hW0,-M.sgn,?_,hWT⟩
  rcases M.sgn_eq with hs|hs <;> simp [hs]

theorem cDisc_le_hexC_of_movie_chains (h : MovieChainInput N) :
    ((cDisc N : ℕ∞) : ℝ≥0∞) ≤ hexC N :=
  cDisc_le_hexC_of_local_chains (localChainInput_of_movie h)

theorem edgeLoop_of_movie_chains (h : MovieChainInput N) : EdgeLoopTheorem N :=
  edgeLoop_of_local_chains (localChainInput_of_movie h)
end Chambers.R243Sol
