import Chambers.SixNet.Upper.Fan231s

namespace Chambers.R231s
open Classical R205 R206 R229s R230s
variable {n c : ℕ} {N : Net n}

/-- 386(b)(4)'s stronger target. No piece-deficit bound is an input. -/
def NoShortestPairRow (N : Net n) : Prop :=
  N.SixNet → R229o.NoSuccess N → ∀ {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)),
    R229o.PairRow N r F → N.Balanced r → (Net.rowLen r : ℕ∞) ≠ N.balLen

/-- An indicator pair is balanced if its two possible off-row buckets are light. -/
theorem pair_balanced_of_open (r : Fin c → Fin n) (F : Finset (Tri n))
    (hr : R229o.PairRow N r F)
    (hX : ∑ v ∈ N.levelSet r (fun f => if f ∈ F then 1 else 0) 0, N.deficit v ≤ 6)
    (hF : R230o.openMass N r F ≤ 6) : N.Balanced r := by
  apply (R180.balanced_iff_given_winding hr.2.2.2.1).mpr
  refine ⟨hr.1,?_⟩
  intro l
  by_cases h0 : l=0
  · subst l; exact hX
  by_cases h1 : l=1
  · subst l; exact hF
  have hempty : N.levelSet r (fun f => if f ∈ F then 1 else 0) l = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨f,hf,hvf⟩ := N.exists_face_of_vertex v
    have hh := (Finset.mem_filter.mp hv).2.2 f hf hvf
    by_cases hfF : f ∈ F <;> simp [hfF] at hh <;> omega
  rw [hempty]
  simp

/-- LowF follows from the stronger target, using only the existing cost upper
bound and the definition of the least balanced length. -/
theorem lowF_of_noShortestPairRow (h : NoShortestPairRow N) : R229o.LowF N := by
  intro h6 hns c r F hg
  by_contra hn
  have hlow : R230o.openMass N r F ≤ 6 := by
    change ¬ 7 ≤ R230o.openMass N r F at hn
    omega
  have hb := pair_balanced_of_open r F hg.1 hg.2.2.1 hlow
  have hlen : (Net.rowLen r : ℕ∞) = N.balLen :=
    le_antisymm hg.2.2.2 (R180.balLen_le_rowLen hb)
  exact h h6 hns r F hg.1 hb hlen

/-- The single strict-descent step needed for BridgeNormal. This proposition
records the strict-descent construction. -/
def BridgeDescent (N : Net n) : Prop :=
  N.SixNet → R229o.NoSuccess N → ∀ {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)),
    R229o.GoodPair N r F → ¬ R229o.NoFBridge N r F →
    ∃ (d : ℕ) (s : Fin d → Fin n) (F' : Finset (Tri n)), R229o.GoodPair N s F' ∧
      F'.card < F.card ∧ (∀ v, (∃ i, r i = v) → ∃ i, s i = v) ∧
      R230o.openMass N s F' ≤ R230o.openMass N r F

/-- Finite face descent supplies the existing normalization statement. -/
theorem bridgeNormal_of_descent (h : BridgeDescent N) : R229o.BridgeNormal N := by
  intro h6 hns
  have go : ∀ m, ∀ {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)), F.card = m →
      R229o.GoodPair N r F →
      ∃ (d : ℕ) (s : Fin d → Fin n) (F' : Finset (Tri n)), R229o.GoodPair N s F' ∧
        R229o.NoFBridge N s F' ∧ (∀ v, (∃ i, r i = v) → ∃ i, s i = v) ∧
        R230o.openMass N s F' ≤ R230o.openMass N r F := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro c r F hcard hg
      by_cases hn : R229o.NoFBridge N r F
      · exact ⟨c,r,F,hg,hn,fun _ hv => hv,le_rfl⟩
      obtain ⟨d,s,F',hs,hlt,hkeep,hopen⟩ := h h6 hns r F hg hn
      obtain ⟨e,t,F'',ht,hn',hkeep',hopen'⟩ := ih F'.card (by omega) s F' rfl hs
      exact ⟨e,t,F'',ht,hn',fun v hv => hkeep' v (hkeep v hv),le_trans hopen' hopen⟩
  intro c r F hg
  exact go F.card r F rfl hg

end Chambers.R231s
