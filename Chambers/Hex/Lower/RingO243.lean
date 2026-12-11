import Chambers.Hex.Lower.ShiftO243

/-!
# The bridge from a ring of crossings to Lemma A's data (round 243, Opus seat)

A ring is read as a function `g : Fin m → Cross n`, cyclically dual adjacent with no return. Consecutive crossings
share exactly one end, `z i` (between `g i` and `g (next i)`); `pz i = z (prevIx i)`. The crossing `i` is of the
second kind when `pz i ≠ z i` (the set `S`). A NORMAL loop is `r σ i = if σ i then z i else pz i`.
-/

namespace Chambers.R243O

open Lat R242O

variable {n : ℕ}

/-- `v` is an end of the crossing `c`. -/
def IsEnd (c : Cross n) (v : Fin n) : Prop := v = c.e.1 ∨ v = c.e.2

/-- The shape of two consecutive crossings of a ring, in the face between them. -/
theorem adj_shape (N : Net n) {c c' : Cross n} (hA : Adj N c c') (hr : ¬ IsRet c c') :
    ∃ f ∈ N.faces, (∀ v, IsEnd c v → IsCorner f v) ∧ (∀ v, IsEnd c' v → IsCorner f v) ∧
      c.e.1 ≠ c.e.2 ∧ c'.e.1 ≠ c'.e.2 ∧
      ((c'.e.1 = c.e.1 ∧ c'.e.2 ≠ c.e.2 ∧ c'.e.2 ≠ c.e.1) ∨
        (c'.e.2 = c.e.2 ∧ c'.e.1 ≠ c.e.1 ∧ c'.e.1 ≠ c.e.2)) := by
  obtain ⟨f, hf, h1, h2⟩ := hA
  have hd := N.distinct f hf
  refine ⟨f, hf, ?_⟩
  obtain ⟨⟨x, y⟩, X⟩ := c
  obtain ⟨⟨u, v⟩, Y⟩ := c'
  obtain ⟨a, b, d⟩ := f
  unfold IsRet at hr
  simp only [Tri.dirEdges, Prod.swap, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1 h2 hr hd
  simp only [IsEnd, IsCorner]
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all <;> grind

/-- The common end of two consecutive crossings that do not form a return (see `zc_spec`). -/
def zc (c c' : Cross n) : Fin n := if c'.e.1 = c.e.1 then c.e.1 else c.e.2

theorem zc_spec (N : Net n) {c c' : Cross n} (hA : Adj N c c') (hr : ¬ IsRet c c') :
    IsEnd c (zc c c') ∧ IsEnd c' (zc c c') ∧ ∀ v, IsEnd c v → IsEnd c' v → v = zc c c' := by
  obtain ⟨-, -, -, -, h1, h2, h3⟩ := adj_shape N hA hr
  unfold IsEnd zc
  rcases h3 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · rw [if_pos e1]
    refine ⟨Or.inl rfl, Or.inl e1.symm, ?_⟩
    intro v hv hv'
    rcases hv with hv | hv <;> rcases hv' with hv' | hv' <;> grind
  · rw [if_neg e2]
    refine ⟨Or.inr rfl, Or.inr e1.symm, ?_⟩
    intro v hv hv'
    rcases hv with hv | hv <;> rcases hv' with hv' | hv' <;> grind

/-- A ring as a function on `Fin m`: cyclically dual adjacent, with no return. -/
structure RingF (N : Net n) (m : ℕ) where
  g : Fin m → Cross n
  adj : ∀ i, Adj N (g i) (g (next i))
  nret : ∀ i, ¬ IsRet (g i) (g (next i))

namespace RingF

variable {N : Net n} {m : ℕ} (R : RingF N m)

/-- The end shared by `g i` and `g (next i)`. -/
def z (i : Fin m) : Fin n := zc (R.g i) (R.g (next i))

/-- The end shared by `g (prevIx i)` and `g i`. -/
def pz (i : Fin m) : Fin n := R.z (prevIx i)

theorem z_end (i : Fin m) : IsEnd (R.g i) (R.z i) := (zc_spec N (R.adj i) (R.nret i)).1
theorem z_end' (i : Fin m) : IsEnd (R.g (next i)) (R.z i) := (zc_spec N (R.adj i) (R.nret i)).2.1
theorem z_uniq (i : Fin m) {v : Fin n} (h : IsEnd (R.g i) v) (h' : IsEnd (R.g (next i)) v) : v = R.z i :=
  (zc_spec N (R.adj i) (R.nret i)).2.2 v h h'

theorem pz_end (i : Fin m) : IsEnd (R.g i) (R.pz i) := by
  have := R.z_end' (prevIx i); rwa [next_prevIx] at this

theorem pz_next (i : Fin m) : R.pz (next i) = R.z i := by
  unfold pz; rw [prevIx_next]

theorem ends_ne (i : Fin m) : (R.g i).e.1 ≠ (R.g i).e.2 := by
  obtain ⟨_, _, _, _, h, _⟩ := adj_shape N (R.adj i) (R.nret i); exact h

theorem face (i : Fin m) : ∃ f ∈ N.faces, ∀ v, (IsEnd (R.g i) v ∨ IsEnd (R.g (next i)) v) → IsCorner f v := by
  obtain ⟨f, hf, h1, h2, -⟩ := adj_shape N (R.adj i) (R.nret i)
  exact ⟨f, hf, fun v hv => hv.elim (h1 v) (h2 v)⟩

theorem inface_prev {f : Fin m → Fin n} (hf : ∀ i, IsEnd (R.g i) (f i)) (i : Fin m) {a' : Fin n}
    (ha : IsEnd (R.g i) a') : R242O.InFace N (f (prevIx i)) (f i) a' := by
  obtain ⟨F, hF, h⟩ := R.face (prevIx i)
  rw [next_prevIx] at h
  exact ⟨F, hF, h _ (Or.inl (hf _)), h _ (Or.inr (hf i)), h _ (Or.inr ha)⟩

theorem inface_next {f : Fin m → Fin n} (hf : ∀ i, IsEnd (R.g i) (f i)) (i : Fin m) {a' : Fin n}
    (ha : IsEnd (R.g i) a') : R242O.InFace N (f i) (f (next i)) a' := by
  obtain ⟨F, hF, h⟩ := R.face i
  exact ⟨F, hF, h _ (Or.inl (hf i)), h _ (Or.inr (hf _)), h _ (Or.inl ha)⟩

theorem end_two (i : Fin m) (hne : R.pz i ≠ R.z i) {v : Fin n} (hv : IsEnd (R.g i) v) :
    v = R.pz i ∨ v = R.z i := by
  have h1 := R.pz_end i; have h2 := R.z_end i; have h3 := R.ends_ne i
  unfold IsEnd at *
  rcases hv with rfl | rfl <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> grind

theorem pz_ne_znext (i : Fin m) (h : R.pz i ≠ R.z i) : R.pz i ≠ R.z (next i) := by
  intro he
  have h1 : IsEnd (R.g (next i)) (R.pz i) := he ▸ R.z_end (next i)
  exact h (R.z_uniq i (R.pz_end i) h1)

include R in
theorem two_le (hm : 0 < m) : 2 ≤ m := by
  by_contra h
  have hm1 : m = 1 := by omega
  let i : Fin m := ⟨0, hm⟩
  have hn : next i = i := Fin.ext (by rw [next_val]; simp [i, hm1])
  have e1 := R.z_uniq i (v := (R.g i).e.1) (Or.inl rfl) (by rw [hn]; exact Or.inl rfl)
  have e2 := R.z_uniq i (v := (R.g i).e.2) (Or.inr rfl) (by rw [hn]; exact Or.inr rfl)
  exact R.ends_ne i (e1.trans e2.symm)

/-- The crossings of the second kind. -/
def S : Finset (Fin m) := Finset.univ.filter fun i => R.pz i ≠ R.z i

theorem mem_S {i : Fin m} : i ∈ R.S ↔ R.pz i ≠ R.z i := by simp [S]

/-- The normal loop of `σ`: the end `z i` (R) or `pz i` (L). -/
def r (σ : Fin m → Bool) (i : Fin m) : Fin n := if σ i then R.z i else R.pz i

theorem r_end (σ : Fin m → Bool) (i : Fin m) : IsEnd (R.g i) (R.r σ i) := by
  unfold r; split
  · exact R.z_end i
  · exact R.pz_end i

theorem r_off (σ : Fin m → Bool) {i : Fin m} (h : i ∉ R.S) : R.r σ i = R.z i := by
  rw [mem_S, not_not] at h; unfold r; split <;> simp [h]

/-- The tokens, per crossing. -/
def tokP (σ : Fin m → Bool) : ℕ :=
  ∑ i, if i ∈ R.S ∧ next i ∈ R.S ∧ σ i = false ∧ σ (next i) = true then 1 else 0

theorem ind_r (σ : Fin m → Bool) (i : Fin m) :
    ind (R.r σ i) (R.r σ (next i)) =
      (if i ∈ R.S ∧ σ i = false then 1 else 0) + (if next i ∈ R.S ∧ σ (next i) = true then 1 else 0) -
        (if i ∈ R.S ∧ next i ∈ R.S ∧ σ i = false ∧ σ (next i) = true then 1 else 0 : ℤ) := by
  have k1 := R.pz_ne_znext i
  have k2 := R.pz_next i
  simp only [mem_S, k2, r]
  by_cases h1 : R.pz i = R.z i <;> by_cases h2 : R.z i = R.z (next i) <;>
    cases hs : σ i <;> cases ht : σ (next i) <;> simp_all [ind]

theorem len_r (σ : Fin m → Bool) : (loopLen (List.ofFn (R.r σ)) : ℤ) = R.S.card - R.tokP σ := by
  rw [loopLen_ofFn]
  simp only [ind_r, Finset.sum_sub_distrib, Finset.sum_add_distrib, tokP]
  rw [sum_comp_next (fun i => if i ∈ R.S ∧ σ i = true then (1 : ℤ) else 0), ← Finset.sum_add_distrib]
  have : ∀ i, ((if i ∈ R.S ∧ σ i = false then 1 else 0) + (if i ∈ R.S ∧ σ i = true then 1 else 0) : ℤ) =
      if i ∈ R.S then 1 else 0 := by
    intro i; cases σ i <;> by_cases h : i ∈ R.S <;> simp [h]
  simp only [this, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  push_cast; ring

/-! ## The second-kind crossings, enumerated in cyclic order -/

/-- The second-kind crossings in increasing order. -/
def head : Fin R.S.card → Fin m := R.S.orderEmbOfFin rfl

theorem head_mem (j : Fin R.S.card) : R.head j ∈ R.S := Finset.orderEmbOfFin_mem _ _ _

theorem head_inj : Function.Injective R.head := (R.S.orderEmbOfFin rfl).injective

theorem head_lt {j j' : Fin R.S.card} : R.head j < R.head j' ↔ j < j' := (R.S.orderEmbOfFin rfl).lt_iff_lt

theorem head_surj {i : Fin m} (h : i ∈ R.S) : ∃ j, R.head j = i := by
  have : i ∈ Set.range (R.S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact h
  exact this

theorem head_next (j : Fin R.S.card) (h : next (R.head j) ∈ R.S) : R.head (next j) = next (R.head j) := by
  obtain ⟨j', hj'⟩ := R.head_surj h
  rw [← hj']
  congr 1
  apply Fin.ext
  have hK := j.isLt
  have hm := (R.head j).isLt
  rcases Nat.lt_or_ge ((R.head j).val + 1) m with h1 | h1
  · have hv : (R.head j').val = (R.head j).val + 1 := by
      rw [hj', next_val, Nat.mod_eq_of_lt h1]
    have hlt : j < j' := R.head_lt.1 (by rw [Fin.lt_def]; omega)
    have hj1 : j.val + 1 < R.S.card := by have := j'.isLt; rw [Fin.lt_def] at hlt; omega
    have heq : j'.val = j.val + 1 := by
      by_contra hne
      have h2 : j.val + 1 < j'.val := by rw [Fin.lt_def] at hlt; omega
      have a1 := R.head_lt.2 (show j < ⟨j.val + 1, hj1⟩ by rw [Fin.lt_def]; simp)
      have a2 := R.head_lt.2 (show (⟨j.val + 1, hj1⟩ : Fin R.S.card) < j' by rw [Fin.lt_def]; simpa using h2)
      rw [Fin.lt_def] at a1 a2; omega
    rw [heq, next_val, Nat.mod_eq_of_lt hj1]
  · have hv : (R.head j').val = 0 := by
      rw [hj', next_val, show (R.head j).val + 1 = m by omega, Nat.mod_self]
    have hj0 : j'.val = 0 := by
      by_contra hne
      have := R.head_lt.2 (show (⟨0, by omega⟩ : Fin R.S.card) < j' by rw [Fin.lt_def]; simp; omega)
      rw [Fin.lt_def] at this; omega
    have hjK : j.val + 1 = R.S.card := by
      by_contra hne
      have hj1 : j.val + 1 < R.S.card := by omega
      have := R.head_lt.2 (show j < ⟨j.val + 1, hj1⟩ by rw [Fin.lt_def]; simp)
      rw [Fin.lt_def] at this
      have := (R.head ⟨j.val + 1, hj1⟩).isLt; omega
    rw [hj0, next_val, hjK, Nat.mod_self]

/-- The passages: `1` exactly when two second-kind crossings are consecutive. -/
def nK (j : Fin R.S.card) : ℕ := if R.head j = next (R.head (prevIx j)) then 1 else 2

theorem tok_eq (σ : Fin m → Bool) : tok R.nK (σ ∘ R.head) = R.tokP σ := by
  let F : Fin m → ℕ := fun i => if i ∈ R.S ∧ next i ∈ R.S ∧ σ i = false ∧ σ (next i) = true then 1 else 0
  have h1 : ∀ j, tokAt R.nK (σ ∘ R.head) j = F (R.head j) := by
    intro j
    simp only [tokAt, tk, nK, prevIx_next, Function.comp, F]
    by_cases h : R.head (next j) = next (R.head j)
    · rw [if_pos h, h]; simp [R.head_mem j, ← h, R.head_mem (next j)]
    · rw [if_neg h]
      have : ¬ next (R.head j) ∈ R.S := fun h' => h (R.head_next j h')
      simp [this]
  unfold tok tokP
  simp only [h1]
  rw [← Finset.sum_image (f := F) (g := R.head) (fun a _ b _ h => R.head_inj h)]
  have hi : Finset.image R.head Finset.univ = R.S := Finset.image_orderEmbOfFin_univ _ _
  rw [hi]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  simp [F, hi]

/-! ## Flips -/

theorem r_update (σ : Fin m → Bool) (i : Fin m) (b : Bool) :
    R.r (Function.update σ i b) = Function.update (R.r σ) i (R.r (Function.update σ i b) i) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · rw [Function.update_of_ne h]; unfold r; rw [Function.update_of_ne h]

theorem r_eq_of_head {σ σ' : Fin m → Bool} (h : σ ∘ R.head = σ' ∘ R.head) : R.r σ = R.r σ' := by
  funext i
  by_cases hi : i ∈ R.S
  · obtain ⟨j, rfl⟩ := R.head_surj hi
    have := congrFun h j
    simp only [Function.comp] at this
    unfold r; rw [this]
  · rw [R.r_off σ hi, R.r_off σ' hi]

/-- The alternating pair: every crossing of the second kind, `ρ` alternating, `ρ'` its opposite. -/
def AltP (ρ ρ' : Fin m → Bool) : Prop := (∀ i, i ∈ R.S) ∧ (∀ i, ρ (next i) = !ρ i) ∧ ∀ i, ρ' i = !ρ i

theorem lift_steps (c : ℕ) (hm : 0 < m) (σ : Fin m → Bool) {τ : Fin R.S.card → Bool}
    (h : Relation.ReflTransGen (Step R.nK (R.S.card - c)) (σ ∘ R.head) τ) :
    ∃ σ1, σ1 ∘ R.head = τ ∧ Relation.ReflTransGen (JStep N c) (List.ofFn (R.r σ)) (List.ofFn (R.r σ1)) := by
  induction h with
  | refl => exact ⟨σ, rfl, .refl⟩
  | @tail τ1 τ2 _ hs ih =>
    obtain ⟨σ1, e1, h1⟩ := ih
    obtain ⟨-, hs2, j, rfl⟩ := hs
    let σ2 := Function.update σ1 (R.head j) (!σ1 (R.head j))
    have e2 : σ2 ∘ R.head = Function.update τ1 j (!τ1 j) := by
      rw [← e1]
      simp only [σ2]
      rw [Function.update_comp_eq_of_injective _ R.head_inj]; rfl
    refine ⟨σ2, e2, h1.trans ?_⟩
    have hl : loopLen (List.ofFn (R.r σ2)) ≤ c := by
      have := R.len_r σ2
      have ht := R.tok_eq σ2
      rw [e2] at ht
      have : (loopLen (List.ofFn (R.r σ2)) : ℤ) ≤ c := by omega
      exact_mod_cast this
    have := change_at N c (R.two_le hm) (R.r σ1) (R.head j) (R.r σ2 (R.head j))
      (R.inface_prev (R.r_end σ1) _ (R.r_end σ2 _)) (R.inface_next (R.r_end σ1) _ (R.r_end σ2 _))
      (by rw [← R.r_update]; exact hl)
    rwa [← R.r_update] at this

/-- **LEMMA A for a ring.** Two normal loops of a ring, of length at most `c`, are joined by `JStep`s to one loop,
or to an alternating pair (the screw's case). -/
theorem lemmaA_ring (c : ℕ) (hm : 0 < m) (σ σ' : Fin m → Bool) (hl : loopLen (List.ofFn (R.r σ)) ≤ c)
    (hl' : loopLen (List.ofFn (R.r σ')) ≤ c) :
    ∃ ρ ρ', Relation.ReflTransGen (JStep N c) (List.ofFn (R.r σ)) (List.ofFn (R.r ρ)) ∧
      Relation.ReflTransGen (JStep N c) (List.ofFn (R.r σ')) (List.ofFn (R.r ρ')) ∧
      (R.r ρ = R.r ρ' ∨ R.AltP ρ ρ') := by
  have hs : R.S.card - c ≤ tok R.nK (σ ∘ R.head) := by
    have := R.len_r σ; have := R.tok_eq σ; omega
  have hs' : R.S.card - c ≤ tok R.nK (σ' ∘ R.head) := by
    have := R.len_r σ'; have := R.tok_eq σ'; omega
  obtain ⟨τ, τ', h1, h2, h3⟩ := lemmaA R.nK (R.S.card - c) _ _ hs hs'
  obtain ⟨ρ, e1, j1⟩ := R.lift_steps c hm σ h1
  obtain ⟨ρ', e2, j2⟩ := R.lift_steps c hm σ' h2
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

/-! ## Normalization: the first-kind entries -/

theorem prevIx_ne (hm : 2 ≤ m) (i : Fin m) : prevIx i ≠ i := by
  intro h; have := congrArg Fin.val h; simp only [prevIx_val] at this
  have hi := i.isLt
  rcases Nat.eq_zero_or_pos i.val with h0 | h0
  · rw [h0, show 0 + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)] at this; omega
  · rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at this
    omega

theorem next_ne (hm : 2 ≤ m) (i : Fin m) : next i ≠ i := by
  intro h; apply prevIx_ne hm (next i); rw [prevIx_next]; exact h.symm

theorem len_update (hm : 2 ≤ m) (f : Fin m → Fin n) (i : Fin m) (a : Fin n) :
    (loopLen (List.ofFn (Function.update f i a)) : ℤ) = loopLen (List.ofFn f) - ind (f (prevIx i)) (f i) -
      ind (f i) (f (next i)) + ind (f (prevIx i)) a + ind a (f (next i)) := by
  rw [loopLen_ofFn, loopLen_ofFn]
  have hp := prevIx_ne hm i
  have hn := next_ne hm i
  have key : ∑ j, (ind (Function.update f i a j) (Function.update f i a (next j)) - ind (f j) (f (next j))) =
      (ind a (f (next i)) - ind (f i) (f (next i))) +
        (ind (f (prevIx i)) a - ind (f (prevIx i)) (f i)) := by
    rw [Fintype.sum_eq_add i (prevIx i) hp.symm]
    · rw [Function.update_self, Function.update_of_ne hn, Function.update_of_ne hp, next_prevIx,
        Function.update_self]
    · rintro j ⟨h1, h2⟩
      have h3 : next j ≠ i := fun h => h2 (by rw [← h, prevIx_next])
      rw [Function.update_of_ne h1, Function.update_of_ne h3, sub_self]
  rw [Finset.sum_sub_distrib] at key
  linarith

theorem normalize (c : ℕ) (hm : 0 < m) : ∀ (f : Fin m → Fin n), (∀ i, IsEnd (R.g i) (f i)) →
    ∃ σ, Relation.ReflTransGen (JStep N c) (List.ofFn f) (List.ofFn (R.r σ)) ∧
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
    have hpz : R.pz i = R.z i := by
      by_contra hne
      rcases R.end_two i hne (hf i) with h | h
      · exact hi.2 h
      · exact hi.1 h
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
    -- the change does not lengthen the loop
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
    have step := change_at N c hm2 f i (R.z i) (R.inface_prev hf i (R.z_end i)) (R.inface_next hf i (R.z_end i))
      (le_trans hle hc)
    obtain ⟨σ, hσ | hσ⟩ := ih _ hlt f' rfl hf'
    · exact ⟨σ, Or.inl ⟨step.trans hσ.1, le_trans hσ.2 hle⟩⟩
    · exact absurd (lt_of_lt_of_le hσ (le_trans hle hc)) (lt_irrefl _)

end RingF

end Chambers.R243O
