import Chambers.OrderTheorem
import Chambers.Existence
import Chambers.Seq.Within

/-!
# The order-model target

`OrderTarget N : cAlpha N ≤ cDisc N + 1`. With the committed order theorem (`Net.orderTheorem`) it gives
`cNR N ≤ cDisc N + 1` with no use of `SequentialSphereNormalization`; with the edge-loop theorem it gives
`WithinOneStep N`.
-/

namespace Chambers

variable {n : ℕ}

/-- The order-model target: `cAlpha N ≤ cDisc N + 1`. -/
def OrderTarget (N : Net n) : Prop := cAlpha N ≤ cDisc N + 1

/-- Every order good at `c` gives a sweepout with no retreat of length `c`, so `cNR ≤ cAlpha`. -/
theorem cNR_le_cAlpha (N : Net n) : cNR N ≤ cAlpha N :=
  le_iInf₂ fun c ⟨σ, hσ⟩ => iInf₂_le c (N.orderTheorem c σ hσ)

/-- `cAlpha` is finite on every Net. -/
theorem cAlpha_ne_top (N : Net n) : cAlpha N ≠ ⊤ := by
  obtain ⟨σ, hσ⟩ := N.exists_goodAt
  exact ne_top_of_le_ne_top (ENat.coe_ne_top N.faces.length) (iInf₂_le _ ⟨σ, hσ⟩)

/-- The discrete circumference is at most the order circumference: `cDisc N ≤ cAlpha N`. -/
theorem cDisc_le_cAlpha (N : Net n) : cDisc N ≤ cAlpha N := by
  exact ((cDisc_le_cFF N).trans (cNR_eq_cFF N).symm.le).trans (cNR_le_cAlpha N)

/-- The order target gives `cNR ≤ cDisc + 1`, without sequential sphere normalization. -/
theorem cNR_le_cDisc_add_one_of_orderTarget (N : Net n) (h : OrderTarget N) : cNR N ≤ cDisc N + 1 :=
  (cNR_le_cAlpha N).trans h

/-- From `cNR ≤ cDisc + 1` and the edge-loop theorem, some sweepout with no retreat is at most one step longer than
the hex circumference. -/
theorem withinOneStep_of_cNR_le (N : Net n) (hE : EdgeLoopTheorem N) (hle : cNR N ≤ cDisc N + 1) :
    WithinOneStep N := by
  have hfin := cDisc_ne_top N
  have hlt : cNR N < ⊤ := lt_of_le_of_lt hle (by
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hfin
    rw [← hd]; exact WithTop.coe_lt_top (d + 1))
  classical
  have hex : ∃ c : ℕ, ∃ S : EdgeSweep N c, S.NoRetreat := by
    by_contra hcon
    push Not at hcon
    apply (ne_of_lt hlt)
    unfold cNR
    exact le_antisymm le_top (le_iInf₂ fun c ⟨S, hS⟩ => (hcon c S hS).elim)
  let c0 := Nat.find hex
  have hc0 : cNR N = (c0 : ℕ∞) := by
    apply le_antisymm
    · exact iInf₂_le c0 (Nat.find_spec hex)
    · exact le_iInf₂ fun c hc => by exact_mod_cast Nat.find_min' hex hc
  refine ⟨c0, ?_, Nat.find_spec hex⟩
  have h1 : ((c0 : ℕ∞) : ENNReal) ≤ ((cDisc N + 1 : ℕ∞) : ENNReal) := by
    exact_mod_cast (hc0 ▸ hle)
  unfold EdgeLoopTheorem at hE
  rw [hE]
  simpa [ENat.toENNReal_add] using h1

/-- The order target and the edge-loop theorem give `WithinOneStep`, without sequential sphere normalization. -/
theorem withinOneStep_of_orderTarget (N : Net n) (hE : EdgeLoopTheorem N) (h : OrderTarget N) :
    WithinOneStep N :=
  withinOneStep_of_cNR_le N hE (cNR_le_cDisc_add_one_of_orderTarget N h)

end Chambers
