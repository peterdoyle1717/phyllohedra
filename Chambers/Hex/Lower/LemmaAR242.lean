import Chambers.EdgeSweep
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# 397(b) part 4, LEMMA A as a statement about `σ, σ'` and `n` (round 242, Opus seat)

The edges of the second kind are `Fin K`, read cyclically by `next`; `σ j = true` is `R` (the end `z_j` shared with
the next edge), `false` is `L`. `n (next j)` is the number of passages about the vertex between edge `j` and edge
`next j`. A TOKEN is a pair `(j, next j)` with `n (next j) = 1`, `σ j = L`, `σ (next j) = R`. The length formula
(the loop has `K − tok` moves) is in `LenR242`.

Proved here: one flip changes `tok` by at most one (`tok_flip_ge`); the exceptional case (`both_lose`); and the
induction (`lemmaA`): two `σ, σ'` with at least `s` tokens are joined by flips through states with at least `s`
tokens, to one state or to an alternating pair with every `n = 1` (`Alt`, the screw's case).
-/

namespace Chambers.R242O

variable {K : ℕ}

def prevIx (j : Fin K) : Fin K := ⟨(j.val + K - 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

theorem next_val (i : Fin K) : (next i).val = (i.val + 1) % K := rfl

theorem next_prevIx (j : Fin K) : next (prevIx j) = j := by
  apply Fin.ext
  simp only [next_val, prevIx]
  rw [Nat.mod_add_mod, show j.val + K - 1 + 1 = j.val + K by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt j.isLt]

theorem prevIx_next (i : Fin K) : prevIx (next i) = i := by
  apply Fin.ext
  simp only [next_val, prevIx]
  have hi := i.isLt
  rcases Nat.lt_or_ge (i.val + 1) K with h | h
  · rw [Nat.mod_eq_of_lt h, show i.val + 1 + K - 1 = i.val + K by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  · have h' : i.val + 1 = K := by omega
    rw [h', Nat.mod_self, show 0 + K - 1 = i.val by omega, Nat.mod_eq_of_lt hi]

theorem next_injective : Function.Injective (next (c := K)) := by
  intro a b h
  rw [← prevIx_next a, ← prevIx_next b, h]

theorem iterate_next_val (j : Fin K) (t : ℕ) : (next^[t] j).val = (j.val + t) % K := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ t ih =>
    rw [Function.iterate_succ_apply', next_val, ih, Nat.mod_add_mod, Nat.add_assoc]

theorem exists_iterate_next (j i : Fin K) : ∃ t, next^[t] j = i := by
  refine ⟨i.val + K - j.val, Fin.ext ?_⟩
  rw [iterate_next_val, show j.val + (i.val + K - j.val) = i.val + K by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt i.isLt]

/-- The token indicator of a value `m = n (next j)` and the pair `a = σ j`, `b = σ (next j)`. -/
def tk (m : ℕ) (a b : Bool) : ℕ := if m = 1 ∧ a = false ∧ b = true then 1 else 0

def tokAt (n : Fin K → ℕ) (σ : Fin K → Bool) (i : Fin K) : ℕ := tk (n (next i)) (σ i) (σ (next i))

/-- The number of tokens. -/
def tok (n : Fin K → ℕ) (σ : Fin K → Bool) : ℕ := ∑ i, tokAt n σ i

/-- Flipping (or setting) entry `j` changes only the pairs at `j` and at `prevIx j`. -/
theorem tok_update (n : Fin K → ℕ) (σ : Fin K → Bool) (j : Fin K) (b : Bool) :
    (tok n (Function.update σ j b) : ℤ) = tok n σ +
      ((tokAt n (Function.update σ j b) j : ℤ) - tokAt n σ j) +
      (if prevIx j = j then 0 else (tokAt n (Function.update σ j b) (prevIx j) : ℤ) - tokAt n σ (prevIx j)) := by
  have key : (tok n (Function.update σ j b) : ℤ) - tok n σ =
      ∑ i ∈ ({j, prevIx j} : Finset (Fin K)),
        ((tokAt n (Function.update σ j b) i : ℤ) - tokAt n σ i) := by
    unfold tok; rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have h2 : next i ≠ j := fun h => hi.2 (by rw [← h, prevIx_next])
    simp [tokAt, Function.update_of_ne hi.1, Function.update_of_ne h2]
  by_cases hp : prevIx j = j
  · rw [hp] at key; simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.sum_singleton] at key
    rw [if_pos hp]; omega
  · rw [Finset.sum_pair (Ne.symm hp)] at key
    rw [if_neg hp]; omega

theorem prevIx_eq_iff (j : Fin K) : prevIx j = j ↔ next j = j := by
  constructor
  · intro h; conv_lhs => rw [← h]; rw [next_prevIx]
  · intro h; conv_lhs => rw [← h]; rw [prevIx_next]

/-- The values a flip at `j` sees. -/
theorem tokAt_update_self (n : Fin K → ℕ) (σ : Fin K → Bool) (j : Fin K) (b : Bool) :
    tokAt n (Function.update σ j b) j = tk (n (next j)) b (if next j = j then b else σ (next j)) := by
  unfold tokAt
  split_ifs with h
  · rw [h]; simp
  · simp [Function.update_of_ne h]

theorem tokAt_update_prev (n : Fin K → ℕ) (σ : Fin K → Bool) (j : Fin K) (b : Bool) (hp : prevIx j ≠ j) :
    tokAt n (Function.update σ j b) (prevIx j) = tk (n j) (σ (prevIx j)) b := by
  unfold tokAt
  rw [next_prevIx, Function.update_of_ne hp]; simp

theorem tokAt_prev (n : Fin K → ℕ) (σ : Fin K → Bool) (j : Fin K) :
    tokAt n σ (prevIx j) = tk (n j) (σ (prevIx j)) (σ j) := by
  unfold tokAt; rw [next_prevIx]

theorem tk_le (m : ℕ) (a b : Bool) : tk m a b ≤ 1 := by unfold tk; split_ifs <;> omega

/-- **One flip changes the number of tokens by at most one** (it can lose at most one). -/
theorem tok_flip_ge (n : Fin K → ℕ) (σ : Fin K → Bool) (j : Fin K) :
    tok n σ ≤ tok n (Function.update σ j (!σ j)) + 1 := by
  have h := tok_update n σ j (!σ j)
  rw [tokAt_update_self] at h
  have e1 : tokAt n σ j = tk (n (next j)) (σ j) (σ (next j)) := rfl
  rw [e1] at h
  by_cases hp : prevIx j = j
  · rw [if_pos hp] at h
    have hn : next j = j := (prevIx_eq_iff j).1 hp
    rw [if_pos hn, hn] at h
    have : tk (n j) (σ j) (σ j) = 0 := by unfold tk; cases σ j <;> simp
    have := tk_le (n j) (!σ j) (!σ j)
    rw [hn] at *
    omega
  · rw [if_neg hp, tokAt_update_prev n σ j _ hp, tokAt_prev] at h
    have hn : next j ≠ j := fun h' => hp ((prevIx_eq_iff j).2 h')
    rw [if_neg hn] at h
    have := tk_le (n (next j)) (!σ j) (σ (next j))
    have := tk_le (n j) (σ (prevIx j)) (!σ j)
    have h1 := tk_le (n (next j)) (σ j) (σ (next j))
    have h2 := tk_le (n j) (σ (prevIx j)) (σ j)
    -- only one of the two old pairs can hold a token
    have : tk (n (next j)) (σ j) (σ (next j)) + tk (n j) (σ (prevIx j)) (σ j) ≤ 1 := by
      unfold tk; cases σ j <;> simp <;> split_ifs <;> omega
    omega

/-- **The exceptional case, one step.** At `j` with `σ j = R`, `σ' j = L`, if the flip of each towards the other
loses a token, then `n (next j) = 1`, `σ (next j) = L`, `σ' (next j) = R`. -/
theorem both_lose (n : Fin K → ℕ) {σ σ' : Fin K → Bool} {j : Fin K} (hσ : σ j = true) (hσ' : σ' j = false)
    (h1 : tok n (Function.update σ j false) < tok n σ) (h2 : tok n (Function.update σ' j true) < tok n σ') :
    n (next j) = 1 ∧ σ (next j) = false ∧ σ' (next j) = true := by
  have e1 := tok_update n σ j false
  have e2 := tok_update n σ' j true
  rw [tokAt_update_self] at e1 e2
  have f1 : tokAt n σ j = tk (n (next j)) (σ j) (σ (next j)) := rfl
  have f2 : tokAt n σ' j = tk (n (next j)) (σ' j) (σ' (next j)) := rfl
  rw [f1] at e1; rw [f2] at e2
  by_cases hp : prevIx j = j
  · exfalso
    have hn : next j = j := (prevIx_eq_iff j).1 hp
    rw [if_pos hp, if_pos hn, hn, hσ] at e1
    simp [tk] at e1
    omega
  · have hn : next j ≠ j := fun h' => hp ((prevIx_eq_iff j).2 h')
    rw [if_neg hp, if_neg hn, tokAt_update_prev n σ j _ hp, tokAt_prev] at e1
    rw [if_neg hp, if_neg hn, tokAt_update_prev n σ' j _ hp, tokAt_prev] at e2
    rw [hσ] at e1; rw [hσ'] at e2
    have hA : n (next j) = 1 ∧ σ' (next j) = true := by
      by_contra hc
      have : tk (n (next j)) false (σ' (next j)) = 0 := by
        unfold tk; rw [if_neg]; tauto
      have : tk (n j) (σ' (prevIx j)) false = 0 := by unfold tk; simp
      have := tk_le (n j) (σ' (prevIx j)) true
      have : tk (n (next j)) true (σ' (next j)) = 0 := by unfold tk; simp
      omega
    refine ⟨hA.1, ?_, hA.2⟩
    by_contra hc
    have hc' : σ (next j) = true := by simpa using hc
    have : tk (n (next j)) false (σ (next j)) = 1 := by unfold tk; rw [if_pos]; exact ⟨hA.1, rfl, hc'⟩
    have := tk_le (n j) (σ (prevIx j)) true
    have : tk (n (next j)) true (σ (next j)) = 0 := by unfold tk; simp
    have : tk (n j) (σ (prevIx j)) false = 0 := by unfold tk; simp
    omega

/-- A flip through states with at least `s` tokens. -/
def Step (n : Fin K → ℕ) (s : ℕ) (σ τ : Fin K → Bool) : Prop :=
  s ≤ tok n σ ∧ s ≤ tok n τ ∧ ∃ j, τ = Function.update σ j (!σ j)

/-- The screw's case: every `n = 1`, `σ` alternates, `σ'` is its opposite. -/
def Alt (n : Fin K → ℕ) (σ σ' : Fin K → Bool) : Prop :=
  (∀ j, n j = 1) ∧ (∀ j, σ (next j) = !σ j) ∧ ∀ j, σ' j = !σ j

theorem Step.symm {n : Fin K → ℕ} {s : ℕ} {σ τ : Fin K → Bool} (h : Step n s σ τ) : Step n s τ σ := by
  obtain ⟨h1, h2, j, rfl⟩ := h
  refine ⟨h2, h1, j, ?_⟩
  funext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [Function.update_of_ne hi]

theorem card_diff_update {σ σ' : Fin K → Bool} {j : Fin K} (hj : σ j ≠ σ' j) :
    (Finset.univ.filter fun i => Function.update σ j (!σ j) i ≠ σ' i).card + 1 =
      (Finset.univ.filter fun i => σ i ≠ σ' i).card := by
  have : (Finset.univ.filter fun i => Function.update σ j (!σ j) i ≠ σ' i) =
      (Finset.univ.filter fun i => σ i ≠ σ' i).erase j := by
    ext i
    by_cases hi : i = j
    · subst hi
      have : σ' i = !σ i := by cases h : σ i <;> cases h' : σ' i <;> simp_all
      simp [this]
    · simp [hi]
  rw [this, Finset.card_erase_add_one]
  simpa using hj

/-- The exceptional case: if no flip of either towards the other keeps `s` tokens, the pair alternates. -/
theorem alt_of_stuck (n : Fin K → ℕ) (s : ℕ) {σ σ' : Fin K → Bool} (hs : s ≤ tok n σ) (hs' : s ≤ tok n σ')
    (j0 : Fin K) (hj0 : σ j0 ≠ σ' j0)
    (hbad : ∀ j, σ j ≠ σ' j → tok n (Function.update σ j (!σ j)) < s)
    (hbad' : ∀ j, σ j ≠ σ' j → tok n (Function.update σ' j (!σ' j)) < s) : Alt n σ σ' := by
  -- each differing index passes to the next
  have fwd : ∀ j, σ j ≠ σ' j → n (next j) = 1 ∧ σ (next j) = !σ j ∧ σ' (next j) = !σ' j := by
    intro j hj
    cases h : σ j <;> cases h' : σ' j
    · simp_all
    · have l1 := hbad j hj; have l2 := hbad' j hj
      rw [h] at l1; rw [h'] at l2
      have := both_lose n (σ := σ') (σ' := σ) h' h (by simp at l2 ⊢; omega) (by simp at l1 ⊢; omega)
      exact ⟨this.1, by simp [this.2.2], by simp [this.2.1]⟩
    · have l1 := hbad j hj; have l2 := hbad' j hj
      rw [h] at l1; rw [h'] at l2
      have := both_lose n (σ := σ) (σ' := σ') h h' (by simp at l1 ⊢; omega) (by simp at l2 ⊢; omega)
      exact ⟨this.1, by simp [this.2.1], by simp [this.2.2]⟩
    · simp_all
  have all : ∀ i, σ i ≠ σ' i := by
    intro i
    obtain ⟨t, rfl⟩ := exists_iterate_next j0 i
    induction t with
    | zero => exact hj0
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      have := fwd _ ih
      rw [this.2.1, this.2.2]; simpa using ih
  refine ⟨fun j => ?_, fun j => (fwd j (all j)).2.1, fun j => ?_⟩
  · have := (fwd (prevIx j) (all _)).1; rwa [next_prevIx] at this
  · have := all j; revert this; cases σ j <;> cases σ' j <;> simp

/-- **Lemma A, the induction.** Two states with at least `s` tokens are joined by flips through states with at
least `s` tokens to one state, or to an alternating pair with every `n = 1` (the screw's case). -/
theorem lemmaA (n : Fin K → ℕ) (s : ℕ) : ∀ σ σ' : Fin K → Bool, s ≤ tok n σ → s ≤ tok n σ' →
    ∃ τ τ', Relation.ReflTransGen (Step n s) σ τ ∧ Relation.ReflTransGen (Step n s) σ' τ' ∧
      (τ = τ' ∨ Alt n τ τ') := by
  intro σ σ'
  induction h : (Finset.univ.filter fun i => σ i ≠ σ' i).card using Nat.strong_induction_on
    generalizing σ σ' with
  | _ D ih =>
    intro hs hs'
    by_cases hall : ∀ j, σ j = σ' j
    · exact ⟨σ, σ', .refl, .refl, Or.inl (funext hall)⟩
    push Not at hall
    obtain ⟨j0, hj0⟩ := hall
    by_cases hgood : ∃ j, σ j ≠ σ' j ∧ s ≤ tok n (Function.update σ j (!σ j))
    · obtain ⟨j, hj, hsj⟩ := hgood
      have hc := card_diff_update hj
      obtain ⟨τ, τ', h1, h2, h3⟩ := ih _ (by omega) _ σ' rfl hsj hs'
      exact ⟨τ, τ', .head ⟨hs, hsj, j, rfl⟩ h1, h2, h3⟩
    by_cases hgood' : ∃ j, σ j ≠ σ' j ∧ s ≤ tok n (Function.update σ' j (!σ' j))
    · obtain ⟨j, hj, hsj⟩ := hgood'
      have hc := card_diff_update (σ := σ') (σ' := σ) (Ne.symm hj)
      have hsym : (Finset.univ.filter fun i => σ' i ≠ σ i) = (Finset.univ.filter fun i => σ i ≠ σ' i) := by
        ext i; simp [ne_comm]
      have hsym2 : (Finset.univ.filter fun i => σ i ≠ Function.update σ' j (!σ' j) i) =
          (Finset.univ.filter fun i => Function.update σ' j (!σ' j) i ≠ σ i) := by
        ext i; simp [ne_comm]
      rw [hsym] at hc
      obtain ⟨τ, τ', h1, h2, h3⟩ := ih _ (by rw [hsym2]; omega) σ _ rfl hs hsj
      exact ⟨τ, τ', h1, .head ⟨hs', hsj, j, rfl⟩ h2, h3⟩
    push Not at hgood hgood'
    exact ⟨σ, σ', .refl, .refl, Or.inr (alt_of_stuck n s hs hs' j0 hj0 hgood hgood')⟩

end Chambers.R242O
