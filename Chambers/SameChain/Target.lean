import Chambers.SameChain.Noncross

namespace Chambers

variable {n : ℕ}

namespace EdgeSweep

variable {N : Net n} {c : ℕ} (S : EdgeSweep N c)

open Matrix

/-- The same-chain repair of a fold-free sweepout `S` is fold-free with the sign of `S`, has no retreat with its
constant rows read as points, has the same faces covered before each time as `S`, and where its row changes label from
slot `i` to `next i`, agrees with the row of `S` at both slots. -/
theorem sameChainRepair_spec (hS : S.FoldFree) :
    S.sameChainRepair.FoldFreeSign S.sigma ∧ S.sameChainRepair.NoRetreatPoint ∧
      (∀ (t : ℕ), ∀ f ∈ N.faces, S.sameChainRepair.coveredBefore t f ↔ S.coveredBefore t f) ∧
      (∀ (t : Fin (S.T + 1)) (i : Fin c), S.sameChainRepair.row t i ≠ S.sameChainRepair.row t (next i) →
        S.sameChainRepair.row t i = S.row t i ∧ S.sameChainRepair.row t (next i) = S.row t (next i)) :=
  ⟨S.repair_foldFreeSign hS,
    ⟨S.sigma, S.repair_foldFreeSign hS, ⟨(S.repBand hS).toNRWitness (S.repair_noncross hS)⟩⟩,
    fun t f hf => S.repair_coveredBefore hS t hf,
    fun t i h => by
      have hk := (S.pass_iff hS t i).mp h
      have := (S.newLab_ends hS (.H t i)).2 hk
      simpa [row_eq, ends] using this⟩

/-- A fold-free sweepout of length `c` gives a sweepout of length `c` with no retreat (the repair, trimmed). -/
theorem foldFree_exists_noRetreat (hS : S.FoldFree) : ∃ Q : EdgeSweep N c, Q.NoRetreat :=
  (S.sameChainRepair_spec hS).2.1.trim

end EdgeSweep

/-- The least length of a sweepout with no retreat equals the least length of a fold-free sweepout. -/
theorem cNR_eq_cFF (N : Net n) : cNR N = cFF N :=
  le_antisymm (le_iInf₂ fun c ⟨S, hS⟩ => iInf₂_le c (S.foldFree_exists_noRetreat hS)) (cFF_le_cNR N)

end Chambers
