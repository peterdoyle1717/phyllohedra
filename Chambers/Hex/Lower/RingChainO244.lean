import Chambers.Hex.Lower.LinkO243
import Chambers.Hex.Lower.MLinkO244

/-!
# Lemma A for a ring, as `MLink`s (round 244, Opus seat)

Two carried loops on one reduced ring are joined by `flip`s and at most one `screw` (with `rot`s around it when the
alternating pair has the other parity); two rings with the same edges up to rotation by one `rot`, one `letters`,
then that. No pause is put in or taken out: every loop has as many entries as the
ring has crossings.
-/

namespace Chambers.R244O

open Lat R242O R238 R243O

variable {n : ℕ} {N : Net n} {c : ℕ} {V : Fin n → Prop}

theorem CLoop.ext' {u v : CLoop N c} (hX : u.X = v.X) (hE : u.E = v.E) : u = v := by
  cases u; cases v; cases hX; cases hE; rfl

theorem MChain.single {u v : CLoop N c} (h : MLink N c V u v) : MChain N c V u v :=
  Relation.ReflTransGen.single h

theorem MChain.trans {u v w : CLoop N c} (h : MChain N c V u v) (h' : MChain N c V v w) : MChain N c V u w :=
  Relation.ReflTransGen.trans h h'

theorem MChain.of_eq {u v : CLoop N c} (h : u = v) : MChain N c V u v := h ▸ Relation.ReflTransGen.refl

theorem ofFn_update {α : Type*} {m : ℕ} (f : Fin m → α) (i : Fin m) (a : α) :
    List.ofFn (Function.update f i a) = (List.ofFn f).set i a := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_ofFn, List.getElem_set, Function.update_apply]
  by_cases h : (i : ℕ) = j
  · rw [if_pos h, if_pos (Fin.ext h.symm)]
  · rw [if_neg h, if_neg (fun e => h (by rw [← e]))]

theorem carried_ofFn {m : ℕ} {g : Fin m → Cross n} {f : Fin m → Fin n} (h : ∀ i, IsEnd (g i) (f i)) :
    List.Forall₂ (fun x v => v = x.e.1 ∨ v = x.e.2) (List.ofFn g) (List.ofFn f) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp, fun i h1 h2 => ?_⟩
  simpa using h ⟨i, by simpa using h1⟩

theorem sh_one {α : Type*} {m : ℕ} (f : Fin m → α) : sh 1 f = fun j => f (next j) := by
  funext j; simp only [sh]; congr 1

end Chambers.R244O

namespace Chambers.R243O.RingF

open Chambers Lat R242O R238 R243O R244O

variable {n : ℕ} {N : Net n} {c : ℕ} {V : Fin n → Prop} {m : ℕ} (R : RingF N m)

/-- One entry set to an end (possibly the same one), between loops on the ring of length at most `c`. -/
def FStep (c : ℕ) (f f' : Fin m → Fin n) : Prop :=
  (∀ i, IsEnd (R.g i) (f i)) ∧ (∀ i, IsEnd (R.g i) (f' i)) ∧ loopLen (List.ofFn f) ≤ c ∧
    loopLen (List.ofFn f') ≤ c ∧ ∃ i a, f' = Function.update f i a

theorem FStep.symm {f f' : Fin m → Fin n} (h : R.FStep c f f') : R.FStep c f' f := by
  obtain ⟨h1, h2, h3, h4, i, a, rfl⟩ := h
  refine ⟨h2, h1, h4, h3, i, f i, ?_⟩
  funext j; by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

theorem fchain_symm {f f' : Fin m → Fin n} (h : Relation.ReflTransGen (R.FStep c) f f') :
    Relation.ReflTransGen (R.FStep c) f' f := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .head (FStep.symm R hs) ih

theorem fchain_len {f f' : Fin m → Fin n} (h : Relation.ReflTransGen (R.FStep c) f f')
    (hl : loopLen (List.ofFn f) ≤ c) : loopLen (List.ofFn f') ≤ c := by
  induction h with
  | refl => exact hl
  | tail _ hs _ => exact hs.2.2.2.1

/-- A chain of flips is a chain of `MLink.flip`s. -/
theorem fchain_mchain (X : List (Cross n)) (hX : X = List.ofFn R.g) {f f' : Fin m → Fin n}
    (h : Relation.ReflTransGen (R.FStep c) f f') :
    ∀ u v : CLoop N c, u.X = X → v.X = X → u.E = List.ofFn f → v.E = List.ofFn f' → MChain N c V u v := by
  induction h with
  | refl => intro u v hu hv he he'; exact MChain.of_eq (CLoop.ext' (hu.trans hv.symm) (he.trans he'.symm))
  | @tail b b' _ hs ih =>
    intro u v hu hv he he'
    let w : CLoop N c := ⟨X, List.ofFn b, hu ▸ u.adj, hX ▸ carried_ofFn hs.1, hs.2.2.1⟩
    refine (ih u w hu rfl he rfl).trans (MChain.single ?_)
    obtain ⟨i, a, rfl⟩ := hs.2.2.2.2
    exact .flip w v hv i a (by rw [he', ofFn_update])

/-! ## Normalization and Lemma A with flips -/

theorem normalize' (c : ℕ) (hm : 0 < m) : ∀ (f : Fin m → Fin n), (∀ i, IsEnd (R.g i) (f i)) →
    ∃ σ, Relation.ReflTransGen (R.FStep c) f (R.r σ) ∧
      loopLen (List.ofFn (R.r σ)) ≤ loopLen (List.ofFn f) ∨ c < loopLen (List.ofFn f) := by
  have hm2 := R.two_le hm
  intro f
  induction hB : (Finset.univ.filter fun i => f i ≠ R.z i ∧ f i ≠ R.pz i).card using Nat.strong_induction_on
    generalizing f with
  | _ B ih =>
  intro hf
  by_cases hc : c < loopLen (List.ofFn f)
  · exact ⟨fun _ => true, Or.inr hc⟩
  push Not at hc
  by_cases h0 : B = 0
  · subst h0
    refine ⟨fun i => decide (f i = R.z i), Or.inl ?_⟩
    have : R.r (fun i => decide (f i = R.z i)) = f := by
      funext i
      have hi : ¬ (f i ≠ R.z i ∧ f i ≠ R.pz i) := by
        intro h
        have : i ∈ Finset.univ.filter fun i => f i ≠ R.z i ∧ f i ≠ R.pz i := by simp [h]
        rw [Finset.card_eq_zero] at hB; rw [hB] at this; simp at this
      unfold r
      by_cases h : f i = R.z i
      · simp [h]
      · simp only [h, decide_false]; push Not at hi; exact (hi h).symm
    rw [this]; exact ⟨.refl, le_rfl⟩
  · obtain ⟨i, hi⟩ : ∃ i, f i ≠ R.z i ∧ f i ≠ R.pz i := by
      by_contra hno; push Not at hno
      apply h0; rw [← hB, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ h; exact h.2 (hno i h.1)
    let f' := Function.update f i (R.z i)
    have hf' : ∀ j, IsEnd (R.g j) (f' j) := by
      intro j; by_cases hj : j = i
      · subst hj; simp only [f', Function.update_self]; exact R.z_end j
      · simp only [f', Function.update_of_ne hj]; exact hf j
    have hlt : (Finset.univ.filter fun j => f' j ≠ R.z j ∧ f' j ≠ R.pz j).card < B := by
      rw [← hB]
      apply Finset.card_lt_card
      refine ⟨?_, ?_⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_cases hji : j = i
        · subst hji; simp [f'] at hj
        · simpa [f', Function.update_of_ne hji] using hj
      · intro hsub
        have : i ∈ Finset.univ.filter fun j => f' j ≠ R.z j ∧ f' j ≠ R.pz j := hsub (by simp [hi])
        simp [f'] at this
    have hne1 : f (prevIx i) ≠ f i := by
      intro h
      have := R.z_uniq (prevIx i) (v := f i) (h ▸ hf (prevIx i)) (by rw [next_prevIx]; exact hf i)
      exact hi.2 this
    have hne2 : f (next i) ≠ f i := by
      intro h
      exact hi.1 (R.z_uniq i (hf i) (h ▸ hf (next i)))
    have hle : loopLen (List.ofFn f') ≤ loopLen (List.ofFn f) := by
      have e := len_update hm2 f i (R.z i)
      have a1 : ind (f (prevIx i)) (f i) = 1 := by simp [ind, hne1]
      have a2 : ind (f i) (f (next i)) = 1 := by simp [ind, Ne.symm hne2]
      have a3 : ind (f (prevIx i)) (R.z i) ≤ 1 := by unfold ind; split <;> norm_num
      have a4 : ind (R.z i) (f (next i)) ≤ 1 := by unfold ind; split <;> norm_num
      have : (loopLen (List.ofFn f') : ℤ) ≤ loopLen (List.ofFn f) := by
        simp only [f']; linarith
      exact_mod_cast this
    have step : R.FStep c f f' := ⟨hf, hf', hc, le_trans hle hc, i, R.z i, rfl⟩
    obtain ⟨σ, hσ | hσ⟩ := ih _ hlt f' rfl hf'
    · exact ⟨σ, Or.inl ⟨.head step hσ.1, le_trans hσ.2 hle⟩⟩
    · exact absurd (lt_of_lt_of_le hσ (le_trans hle hc)) (lt_irrefl _)

theorem lift_steps' (c : ℕ) (σ : Fin m → Bool) (hl0 : loopLen (List.ofFn (R.r σ)) ≤ c)
    {τ : Fin R.S.card → Bool}
    (h : Relation.ReflTransGen (Step R.nK (R.S.card - c)) (σ ∘ R.head) τ) :
    ∃ σ1, σ1 ∘ R.head = τ ∧ Relation.ReflTransGen (R.FStep c) (R.r σ) (R.r σ1) ∧
      loopLen (List.ofFn (R.r σ1)) ≤ c := by
  induction h with
  | refl => exact ⟨σ, rfl, .refl, hl0⟩
  | @tail τ1 τ2 _ hs ih =>
    obtain ⟨σ1, e1, h1, hl1⟩ := ih
    obtain ⟨-, hs2, j, rfl⟩ := hs
    let σ2 := Function.update σ1 (R.head j) (!σ1 (R.head j))
    have e2 : σ2 ∘ R.head = Function.update τ1 j (!τ1 j) := by
      rw [← e1]
      simp only [σ2]
      rw [Function.update_comp_eq_of_injective _ R.head_inj]; rfl
    have hl : loopLen (List.ofFn (R.r σ2)) ≤ c := by
      have := R.len_r σ2
      have ht := R.tok_eq σ2
      rw [e2] at ht
      have : (loopLen (List.ofFn (R.r σ2)) : ℤ) ≤ c := by omega
      exact_mod_cast this
    refine ⟨σ2, e2, h1.tail ⟨R.r_end σ1, R.r_end σ2, hl1, hl, R.head j, R.r σ2 (R.head j), R.r_update σ1 _ _⟩, hl⟩

theorem lemmaA_ring' (c : ℕ) (σ σ' : Fin m → Bool) (hl : loopLen (List.ofFn (R.r σ)) ≤ c)
    (hl' : loopLen (List.ofFn (R.r σ')) ≤ c) :
    ∃ ρ ρ', Relation.ReflTransGen (R.FStep c) (R.r σ) (R.r ρ) ∧
      Relation.ReflTransGen (R.FStep c) (R.r σ') (R.r ρ') ∧
      (R.r ρ = R.r ρ' ∨ R.AltP ρ ρ') := by
  have hs : R.S.card - c ≤ tok R.nK (σ ∘ R.head) := by
    have := R.len_r σ; have := R.tok_eq σ; omega
  have hs' : R.S.card - c ≤ tok R.nK (σ' ∘ R.head) := by
    have := R.len_r σ'; have := R.tok_eq σ'; omega
  obtain ⟨τ, τ', h1, h2, h3⟩ := lemmaA R.nK (R.S.card - c) _ _ hs hs'
  obtain ⟨ρ, e1, j1, -⟩ := R.lift_steps' c σ hl h1
  obtain ⟨ρ', e2, j2, -⟩ := R.lift_steps' c σ' hl' h2
  refine ⟨ρ, ρ', j1, j2, ?_⟩
  rcases h3 with h3 | ⟨hn, halt, hopp⟩
  · exact Or.inl (R.r_eq_of_head (e1.trans (h3.trans e2.symm)))
  rcases Nat.eq_zero_or_pos R.S.card with hK | hK
  · left; funext i
    have : i ∉ R.S := by intro h; rw [Finset.card_eq_zero] at hK; rw [hK] at h; simp at h
    rw [R.r_off ρ this, R.r_off ρ' this]
  right
  have hh : ∀ j, R.head (next j) = next (R.head j) := by
    intro j; have := hn (next j); simp only [nK, prevIx_next] at this; split at this
    · assumption
    · omega
  have hall : ∀ i, i ∈ R.S := by
    intro i
    obtain ⟨t, ht⟩ := exists_iterate_next (R.head ⟨0, hK⟩) i
    rw [← ht]
    clear ht
    induction t with
    | zero => exact R.head_mem _
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨j, hj⟩ := R.head_surj ih
      rw [← hj, ← hh]; exact R.head_mem _
  refine ⟨hall, ?_, ?_⟩
  · intro i
    obtain ⟨j, rfl⟩ := R.head_surj (hall i)
    rw [← hh]
    have := halt j
    rw [← e1] at this; exact this
  · intro i
    obtain ⟨j, rfl⟩ := R.head_surj (hall i)
    have := hopp j
    rw [← e1, ← e2] at this; exact this

/-! ## The screw -/

/-- The ring read from its second crossing. -/
def shift1 : RingF N m where
  g i := R.g (next i)
  adj i := R.adj (next i)
  nret i := R.nret (next i)

theorem row_shift1 (x : Fin m → Bool) (i : Fin m) :
    (R.shift1).cw.row (fun j => x (next j)) i = R.cw.row x (next i) := rfl

/-- **The screw as `MLink`s**: one `screw`, or `rot 1`, `screw`, `rot (m - 1)` when the pair has the other
parity. -/
theorem screw_chain (hm : 0 < m) {ρ ρ' : Fin m → Bool} (h : R.AltP ρ ρ') (X : List (Cross n))
    (hX : X = List.ofFn R.g) (u v : CLoop N c) (hu : u.X = X) (hv : v.X = X)
    (hE : u.E = List.ofFn (R.r ρ)) (hE' : v.E = List.ofFn (R.r ρ')) : MChain N c V u v := by
  obtain ⟨hall, halt, hopp⟩ := h
  have hev := even_of_alt halt hm
  obtain ⟨d, rfl⟩ : ∃ d, m = 2 * d := ⟨m / 2, by omega⟩
  have hd : 0 < d := by omega
  have hρ' : ∀ i, ρ' (next i) = !ρ' i := by intro i; rw [hopp, hopp, halt]
  have ev : ∀ (σ : Fin (2 * d) → Bool) (hσ : ∀ i, σ (next i) = !σ i) (i : Fin d),
      σ (evenIx i) = σ ⟨0, hm⟩ ∧ σ (oddIx i) = !σ ⟨0, hm⟩ := by
    intro σ hσ i
    have a := alt_val hσ hm (2 * i.val) (by have := i.isLt; omega)
    have b := alt_val hσ hm (2 * i.val + 1) (by have := i.isLt; omega)
    have e1 : (2 * i.val) % 2 = 0 := by omega
    have e2 : (2 * i.val + 1) % 2 = 1 := by omega
    simp only [e1, e2] at a b
    exact ⟨by simpa using a, by simpa using b⟩
  have patX : ∀ σ : Fin (2 * d) → Bool, (∀ i, σ (next i) = !σ i) → σ ⟨0, hm⟩ = true →
      ∀ i : Fin d, R.r σ (evenIx i) = R.r σ (oddIx i) := by
    intro σ hσ h0 i
    obtain ⟨a, b⟩ := ev σ hσ i
    unfold r; rw [a, b, h0]; simp only [if_true, Bool.not_true]
    rw [← next_evenIx, R.pz_next]; simp
  have patY : ∀ σ : Fin (2 * d) → Bool, (∀ i, σ (next i) = !σ i) → σ ⟨0, hm⟩ = false →
      ∀ i : Fin d, R.r σ (oddIx i) = R.r σ (evenIx (next i)) := by
    intro σ hσ h0 i
    obtain ⟨a, b⟩ := ev σ hσ i
    obtain ⟨a', -⟩ := ev σ hσ (next i)
    unfold r; rw [b, a', h0]; simp only [Bool.not_false, if_true]
    rw [← next_oddIx, R.pz_next]; simp
  have hdc : d ≤ c := by
    have := R.len_alt hall halt
    have h2 := u.len
    rw [hE] at h2
    have : (d : ℤ) ≤ c := by rw [← this]; exact_mod_cast h2
    exact_mod_cast this
  cases h0 : ρ ⟨0, hm⟩
  · -- the other parity: read the ring from its second crossing
    have h0' : ρ' ⟨0, hm⟩ = true := by rw [hopp, h0]; rfl
    have hy0 := patY ρ halt h0
    have hx0 := patX ρ' hρ' h0'
    have hlen : u.X.length = 2 * d := by rw [hu, hX, List.length_ofFn]
    have hlenE : u.E.length = 2 * d := by rw [hE, List.length_ofFn]
    have hlenE' : v.E.length = 2 * d := by rw [hE', List.length_ofFn]
    have cv : List.Forall₂ (fun x v => v = x.e.1 ∨ v = x.e.2) u.X v.E := by
      have := v.carried; rwa [hv, ← hu] at this
    let w : CLoop N c := ⟨u.X.rotate 1, u.E.rotate 1, fun p hp => u.adj p (mem_cyc_rotate.1 hp),
      forall₂_rotate u.carried 1, by rw [loopLen_rotate']; exact u.len⟩
    let w' : CLoop N c := ⟨u.X.rotate 1, v.E.rotate 1, fun p hp => u.adj p (mem_cyc_rotate.1 hp),
      forall₂_rotate cv 1, by rw [loopLen_rotate']; exact v.len⟩
    have l1 : MLink N c V u w := .rot u w 1 rfl rfl
    have l2 : MLink N c V w w' := by
      refine .screw w w' hd hdc R.shift1.cw (fun j => R.xOf ρ (next j)) (fun j => R.xOf ρ' (next j))
        ?_ ?_ ?_ rfl ?_ ?_
      · intro i; rw [row_shift1, row_shift1, R.row_xOf, next_evenIx, next_oddIx]; exact hy0 i
      · intro i; rw [row_shift1, row_shift1, R.row_xOf, next_oddIx, next_evenIx]; exact (hx0 (next i))
      · show (u.X.rotate 1).map Cross.e = _
        rw [hu, hX, rotate_ofFn, List.map_ofFn, sh_one]; rfl
      · show u.E.rotate 1 = _
        rw [hE, rotate_ofFn, sh_one]
        congr 1; funext j; rw [row_shift1, R.row_xOf]
      · show v.E.rotate 1 = _
        rw [hE', rotate_ofFn, sh_one]
        congr 1; funext j; rw [row_shift1, R.row_xOf]
    have l3 : MLink N c V w' v := by
      refine .rot w' v (2 * d - 1) ?_ ?_
      · show v.X = (u.X.rotate 1).rotate (2 * d - 1)
        rw [List.rotate_rotate, show 1 + (2 * d - 1) = u.X.length by omega, List.rotate_length, hv, hu]
      · show v.E = (v.E.rotate 1).rotate (2 * d - 1)
        rw [List.rotate_rotate, show 1 + (2 * d - 1) = v.E.length by omega, List.rotate_length]
    exact (MChain.single l1).trans ((MChain.single l2).trans (MChain.single l3))
  · have h0' : ρ' ⟨0, hm⟩ = false := by rw [hopp, h0]; rfl
    have hx := patX ρ halt h0
    have hy := patY ρ' hρ' h0'
    rw [← R.row_xOf ρ] at hx; rw [← R.row_xOf ρ'] at hy
    refine MChain.single (.screw u v hd hdc R.cw (R.xOf ρ) (R.xOf ρ') hx hy ?_ (hv.trans hu.symm) ?_ ?_)
    · rw [hu, hX, List.map_ofFn]; rfl
    · rw [hE, R.row_xOf]
    · rw [hE', R.row_xOf]

end Chambers.R243O.RingF

namespace Chambers.R244O

open Lat R242O R238 R243O

variable {n : ℕ} {N : Net n} {c : ℕ} {V : Fin n → Prop}

/-- **Lemma A for a ring, as `MLink`s.** Two carried loops on one nonempty reduced ring are joined by `flip`s, and
`rot`s and one `screw` (no `vertex`, no `cancel`). -/
theorem ring_chain {R : List (Cross n)} (hred : Reduced R) (hne : R ≠ []) (u v : CLoop N c) (hu : u.X = R)
    (hv : v.X = R) : MChain N c V u v := by
  have hA : CycAdj N R := hu ▸ u.adj
  let Q := ofList N R hred hA
  have hQ : R = List.ofFn Q.g := (List.ofFn_get R).symm
  have hm : 0 < R.length := List.length_pos_of_ne_nil hne
  obtain ⟨f, hf1, hf⟩ := carried_iff.1 (show Carried R u.E from hu ▸ u.carried)
  obtain ⟨f', hf1', hf'⟩ := carried_iff.1 (show Carried R v.E from hv ▸ v.carried)
  have hl : loopLen (List.ofFn f) ≤ c := hf1 ▸ u.len
  have hl' : loopLen (List.ofFn f') ≤ c := hf1' ▸ v.len
  obtain ⟨σ, hσ | hσ⟩ := Q.normalize' c hm f hf
  swap; · exact absurd hl (not_le.2 hσ)
  obtain ⟨σ', hσ' | hσ'⟩ := Q.normalize' c hm f' hf'
  swap; · exact absurd hl' (not_le.2 hσ')
  have l1 : loopLen (List.ofFn (Q.r σ)) ≤ c := le_trans hσ.2 hl
  have l2 : loopLen (List.ofFn (Q.r σ')) ≤ c := le_trans hσ'.2 hl'
  obtain ⟨ρ, ρ', j1, j2, hend⟩ := Q.lemmaA_ring' c σ σ' l1 l2
  have a1 := hσ.1.trans j1
  have a2 := hσ'.1.trans j2
  rcases hend with h | h
  · rw [h] at a1
    exact Q.fchain_mchain R hQ (a1.trans (Q.fchain_symm a2)) u v hu hv hf1 hf1'
  · let a : CLoop N c := ⟨R, List.ofFn (Q.r ρ), hA, by have hc := carried_ofFn (Q.r_end ρ); rw [← hQ] at hc; exact hc, Q.fchain_len a1 hl⟩
    let b : CLoop N c := ⟨R, List.ofFn (Q.r ρ'), hA, by have hc := carried_ofFn (Q.r_end ρ'); rw [← hQ] at hc; exact hc, Q.fchain_len a2 hl'⟩
    exact (Q.fchain_mchain R hQ a1 u a hu rfl hf1 rfl).trans
      ((Q.screw_chain hm h R hQ a b rfl rfl rfl rfl).trans
        (Q.fchain_mchain R hQ (Q.fchain_symm a2) b v rfl hv rfl hf1'))

/-- **Two rings with the same edges up to rotation**: `rot`, `letters`, then `ring_chain`. -/
theorem rings_chain {R R' : List (Cross n)} (hred' : Reduced R') {j : ℕ}
    (hj : R'.map Cross.e = (R.map Cross.e).rotate j) (u v : CLoop N c) (hu : u.X = R) (hv : v.X = R') :
    MChain N c V u v := by
  by_cases h0 : R = []
  · subst h0
    have h1 : R' = [] := by simpa using hj
    subst h1
    have e1 : u.E = [] := by have := u.carried; rw [hu] at this; exact List.forall₂_nil_left_iff.1 this
    have e2 : v.E = [] := by have := v.carried; rw [hv] at this; exact List.forall₂_nil_left_iff.1 this
    exact MChain.of_eq (CLoop.ext' (hu.trans hv.symm) (e1.trans e2.symm))
  have hne' : R' ≠ [] := by
    intro h; subst h; apply h0; simpa using hj.symm
  have cw : List.Forall₂ (fun x v => v = x.e.1 ∨ v = x.e.2) R' (u.E.rotate j) := by
    have := forall₂_rotate (carried_e.1 (show Carried R u.E from hu ▸ u.carried)) j
    rw [← hj] at this
    exact carried_e.2 this
  let w : CLoop N c := ⟨u.X.rotate j, u.E.rotate j, fun p hp => u.adj p (mem_cyc_rotate.1 hp),
    forall₂_rotate u.carried j, by rw [loopLen_rotate']; exact u.len⟩
  let w' : CLoop N c := ⟨R', u.E.rotate j, hv ▸ v.adj, cw, by rw [loopLen_rotate']; exact u.len⟩
  have l1 : MLink N c V u w := .rot u w j rfl rfl
  have l2 : MLink N c V w w' := .letters w w' (by show R'.map _ = (u.X.rotate j).map _; rw [hj, hu, List.map_rotate]) rfl
  exact (MChain.single l1).trans ((MChain.single l2).trans (ring_chain hred' hne' w' v rfl hv))

end Chambers.R244O
