import Chambers.Hex.Lower.MoveQ241

/-!
# The run of the sampled movie (round 241, Opus seat)

A family of cyclic point sequences `P σ` (`σ ≤ S`, period `M = m + 3`) in which `P (σ + 1)` differs from `P σ` only at
the slot after the head `σ + m + 2`, with every state a polygon with positive labels and short, every move an `LStep`
whose four labels lie in one face, and constant first and last sequences: then there is an `LMovie` through the
states, rotated one segment after each move, whose count at the end is the sum of the move chains. PROVED.
-/

namespace Chambers.Q241

open Chambers.Lat Chambers.Ch240 Chambers.Net

variable {n : ℕ} {N : Net n}

/-- The count after `σ` moves. -/
noncomputable def Qs (K : Kit n) (m : ℕ) (P : ℕ → ℕ → Fin n → ℝ) (σ : ℕ) : Tri n → ℤ :=
  fun f => ∑ τ ∈ Finset.range σ, K.mc (P τ) (P (τ + 1)) (τ + m + 2) f

/-- The canonical state after `σ` moves: head `σ + m + 2`. -/
noncomputable def St (K : Kit n) (m : ℕ) (P : ℕ → ℕ → Fin n → ℝ) (σ : ℕ) : LState n :=
  K.state (m + 3) (P σ) (σ + m + 2) (Qs K m P σ)

theorem good_of_run {k ρ : ℕ} {Good : LState n → Prop} {a b : LState n} (ha : Good a)
    (h : Relation.ReflTransGen (GStep N k ρ Good) a b) : Good b := by
  cases h with
  | refl => exact ha
  | tail _ hbc => obtain ⟨_, _, hc⟩ := hbc; exact hc

/-- **The run.** -/
theorem run_movie (K : Kit n) (m : ℕ) (P : ℕ → ℕ → Fin n → ℝ) (S ρ : ℕ) (Lb : ℤ)
    (hper : ∀ σ i, P σ (i + (m + 3)) = P σ i)
    (hsame : ∀ σ < S, ∀ i, σ + m + 2 + 2 ≤ i → i ≤ σ + m + 2 + m + 3 → P (σ + 1) i = P σ i)
    (hh : ∀ σ < S, P (σ + 1) (σ + m + 2) = P σ (σ + m + 2))
    (hshape : ∀ σ ≤ S, ∀ h, IsPoly N K.k (K.Ff (P σ h)) ((K.lst (m + 3) (P σ) h).map Prod.fst) ∧
      (∀ e ∈ K.lst (m + 3) (P σ) h, 0 < e.1.1 e.2) ∧ lenP ((K.lst (m + 3) (P σ) h).map Prod.fst) < Lb)
    (hstep : ∀ σ < S, ∀ Q : Tri n → ℤ, ∃ κ, LStep N K.k ρ κ (K.state (m + 3) (P σ) (σ + m + 2) Q)
      (K.state (m + 3) (P (σ + 1)) (σ + m + 2) (fun f => Q f + K.mc (P σ) (P (σ + 1)) (σ + m + 2) f)))
    (hface : ∀ σ < S, ∃ g ∈ N.faces, top K.hn (P σ (σ + m + 2)) ∈ g.verts ∧
      top K.hn (P σ (σ + m + 2 + 1)) ∈ g.verts ∧ top K.hn (P (σ + 1) (σ + m + 2 + 1)) ∈ g.verts ∧
      top K.hn (P σ (σ + m + 2 + 2)) ∈ g.verts)
    (x0 x1 : Fin n → ℝ) (h0 : ∀ i, P 0 i = x0) (h1 : ∀ i, P S i = x1)
    (hc0 : K.ch x0 x0 = [(x0, K.Ff x0)]) (hc1 : K.ch x1 x1 = [(x1, K.Ff x1)])
    (s : ℤ) (hs : s = 1 ∨ s = -1) (hend : ∀ f ∈ N.faces, Qs K m P S f = s) :
    ∃ Mv : LMovie N K.k ρ, ∀ t ≤ Mv.T, lenP ((Mv.w t).2.1.map Prod.fst) < Lb := by
  let Good := GoodLen N K.k Lb
  have good : ∀ σ ≤ S, ∀ h Q, N.IsWinding (labRow (K.lst (m + 3) (P σ) h)) Q →
      Good (K.state (m + 3) (P σ) h Q) := by
    intro σ hσ h Q hw
    obtain ⟨h1, h2, h3⟩ := hshape σ hσ h
    exact ⟨⟨h1, h2, hw⟩, h3⟩
  have key : ∀ σ ≤ S, Good (St K m P σ) ∧ Relation.ReflTransGen (GStep N K.k ρ Good) (St K m P 0) (St K m P σ) := by
    intro σ
    induction σ with
    | zero =>
      intro _
      refine ⟨good 0 (Nat.zero_le _) _ _ ?_, Relation.ReflTransGen.refl⟩
      have : Qs K m P 0 = 0 := by funext f; simp [Qs]
      rw [this]
      exact K.winding_const (N := N) h0 hc0
    | succ σ ih =>
      intro hσ
      obtain ⟨hg, hr⟩ := ih (by omega)
      have hσS : σ < S := by omega
      obtain ⟨κ, hst⟩ := hstep σ hσS (Qs K m P σ)
      obtain ⟨g, hg', hy, hr1, hr2, hy'⟩ := hface σ hσS
      have hw' := Kit.winding_move_state (K := K) (m := m) (p := P σ) (p' := P (σ + 1)) (h := σ + m + 2)
        (hsame σ hσS) (hh σ hσS) hg' hy hr1 hr2 hy' hg.1.winding
      have hg2 := good (σ + 1) hσ _ _ hw'
      have hrot := K.rot_state (N := N) (k := K.k) (ρ := ρ) (Good := Good)
        (fun F e P Q h => goodLen_rot F e P Q h) (M := m + 2) (p := P (σ + 1)) (h := σ + m + 2)
        (by rw [show σ + m + 2 + 1 + (m + 2) = (σ + m + 2) + (m + 3) by omega, hper])
        (by rw [show σ + m + 2 + 1 + (m + 2) + 1 = (σ + m + 2 + 1) + (m + 3) by omega, hper]) _ hg2
      have hQ : Qs K m P (σ + 1) = fun f => Qs K m P σ f + K.mc (P σ) (P (σ + 1)) (σ + m + 2) f := by
        funext f; simp [Qs, Finset.sum_range_succ]
      have hSt : St K m P (σ + 1) = K.state (m + 2 + 1) (P (σ + 1)) (σ + m + 2 + 1)
          (fun f => Qs K m P σ f + K.mc (P σ) (P (σ + 1)) (σ + m + 2) f) := by
        rw [St, hQ, show σ + 1 + m + 2 = σ + m + 2 + 1 by omega]
      have hfin : Relation.ReflTransGen (GStep N K.k ρ Good) (St K m P σ) (St K m P (σ + 1)) := by
        rw [hSt]
        exact Relation.ReflTransGen.head ⟨κ, hst, hg2⟩ hrot
      refine ⟨?_, hr.trans hfin⟩
      exact hSt ▸ good_of_run hg2 hrot
  obtain ⟨-, hrS⟩ := key S le_rfl
  obtain ⟨hg0, -⟩ := key 0 (Nat.zero_le _)
  obtain ⟨Mv, hMv⟩ := exists_lmovie_of_run (N := N) (k := K.k) (ρ := ρ) (Good := Good) (fun a h => h.1) hg0 hrS
    (K.word_const h0 hc0) (K.constLab_const h0 hc0) (fun f _ => by simp [St, Kit.state, Qs]) s hs
    (K.word_const h1 hc1) (K.constLab_const h1 hc1) (fun f hf => hend f hf)
  exact ⟨Mv, fun t ht => (hMv t ht).2⟩

end Chambers.Q241
