import Chambers.Hex.Lower.RingO243
import Chambers.Hex.Lower.Screw238

/-!
# Links between loops, the screw, and LEMMA A for any two carried loops of a ring (round 243, Opus seat)

`Link N c r r'`: one joining step between loops: a bounded `JStep` (both loops of length at most `c`), the screw
(Sol's `Screw.sharp_step` data, either direction), or a change of constant loop between near vertices.
`Joined N c` is its reflexive transitive closure; it is symmetric.
-/

namespace Chambers.R243O

open Lat R242O R238

variable {n : ℕ}

/-- One joining step between loops. -/
inductive Link (N : Net n) (c : ℕ) : List (Fin n) → List (Fin n) → Prop
  | step {r r' : List (Fin n)} (h : JStep N c r r') (hl : loopLen r ≤ c) (hl' : loopLen r' ≤ c) : Link N c r r'
  | screw {d : ℕ} (W : R237.CrossingWord N (2 * d)) (x y : Fin (2 * d) → Bool)
      (hx : ∀ i : Fin d, W.row x (evenIx i) = W.row x (oddIx i))
      (hy : ∀ i : Fin d, W.row y (oddIx i) = W.row y (evenIx (next i))) (hd : d ≤ c) :
      Link N c (List.ofFn (W.row x)) (List.ofFn (W.row y))
  | screwRev {d : ℕ} (W : R237.CrossingWord N (2 * d)) (x y : Fin (2 * d) → Bool)
      (hx : ∀ i : Fin d, W.row x (evenIx i) = W.row x (oddIx i))
      (hy : ∀ i : Fin d, W.row y (oddIx i) = W.row y (evenIx (next i))) (hd : d ≤ c) :
      Link N c (List.ofFn (W.row y)) (List.ofFn (W.row x))
  | const (a b : Fin n) (k k' : ℕ) (h : N.Near a b) :
      Link N c (List.replicate (k + 1) a) (List.replicate (k' + 1) b)

/-- Joined loops. -/
def Joined (N : Net n) (c : ℕ) : List (Fin n) → List (Fin n) → Prop := Relation.ReflTransGen (Link N c)

theorem near_symm (N : Net n) {a b : Fin n} (h : N.Near a b) : N.Near b a := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (N.dirEdges_symm _ h)

theorem Link.symm {N : Net n} {c : ℕ} {r r' : List (Fin n)} (h : Link N c r r') : Link N c r' r := by
  cases h with
  | step h hl hl' => exact .step (h.symm hl) hl' hl
  | screw W x y hx hy hd => exact .screwRev W x y hx hy hd
  | screwRev W x y hx hy hd => exact .screw W x y hx hy hd
  | const a b k k' h => exact .const b a k' k (near_symm N h)

theorem Joined.symm {N : Net n} {c : ℕ} {r r' : List (Fin n)} (h : Joined N c r r') : Joined N c r' r := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .head hs.symm ih

theorem joined_of_jb {N : Net n} {c : ℕ} {r r' : List (Fin n)} (h : Relation.ReflTransGen (JB N c) r r') :
    Joined N c r r' := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (.step hs.1 hs.2.1 hs.2.2)

theorem joined_of_rtc {N : Net n} {c : ℕ} {r r' : List (Fin n)} (h : Relation.ReflTransGen (JStep N c) r r')
    (hl : loopLen r ≤ c) : Joined N c r r' := joined_of_jb (jb_of_rtc h hl)

/-! ## A list ring as a function ring -/

theorem get_mem_cyc {α : Type*} (l : List α) (i : Fin l.length) : (l.get i, l.get (next i)) ∈ cyc l := by
  rw [cyc_eq_zip]
  refine List.mem_iff_getElem.2 ⟨i.val, by simp, ?_⟩
  simp [List.getElem_zip, List.getElem_rotate, next_val]

/-- A reduced, cyclically dual adjacent list of crossings as a ring on `Fin R.length`. -/
def ofList (N : Net n) (R : List (Cross n)) (hred : Reduced R) (hA : CycAdj N R) : RingF N R.length where
  g i := R.get i
  adj i := hA _ (get_mem_cyc R i)
  nret i := hred _ (get_mem_cyc R i)

theorem carried_iff {X : List (Cross n)} {r : List (Fin n)} :
    Carried X r ↔ ∃ f : Fin X.length → Fin n, r = List.ofFn f ∧ ∀ i, IsEnd (X.get i) (f i) := by
  unfold Carried
  rw [List.forall₂_iff_get]
  constructor
  · rintro ⟨hlen, h⟩
    refine ⟨fun i => r.get ⟨i.val, hlen ▸ i.isLt⟩, ?_, fun i => h i.val i.isLt _⟩
    apply List.ext_get (by simp [hlen])
    intro k h1 h2; simp
  · rintro ⟨f, rfl, h⟩
    refine ⟨by simp, fun i h1 h2 => ?_⟩
    have := h ⟨i, h1⟩
    simpa using this

/-! ## The screw from an alternating pair -/

namespace RingF

variable {N : Net n} {m : ℕ}

/-- The crossing word of Sol's screw, read from a ring. -/
noncomputable def cw (R : RingF N m) : R237.CrossingWord N m where
  left i := (R.g i).e.2
  right i := (R.g i).e.1
  face i := Classical.choose (R.adj i)
  face_mem i := (Classical.choose_spec (R.adj i)).1
  enter i := (Classical.choose_spec (R.adj i)).2.1
  leave i := (Classical.choose_spec (R.adj i)).2.2

/-- The crossing choice of a normal loop. -/
def xOf (R : RingF N m) (ρ : Fin m → Bool) (i : Fin m) : Bool := decide (R.r ρ i = (R.g i).e.1)

theorem row_xOf (R : RingF N m) (ρ : Fin m → Bool) : R.cw.row (R.xOf ρ) = R.r ρ := by
  funext i
  simp only [R237.CrossingWord.row, cw, xOf]
  by_cases h : R.r ρ i = (R.g i).e.1
  · simp [h]
  · simp only [h, decide_false]
    rcases R.r_end ρ i with h' | h'
    · exact absurd h' h
    · exact h'.symm

theorem alt_val {ρ : Fin m → Bool} (hρ : ∀ i, ρ (next i) = !ρ i) (hm : 0 < m) :
    ∀ k (hk : k < m), ρ ⟨k, hk⟩ = xor (ρ ⟨0, hm⟩) (decide (k % 2 = 1)) := by
  intro k
  induction k with
  | zero => intro hk; simp
  | succ k ih =>
    intro hk
    have e : (⟨k + 1, hk⟩ : Fin m) = next ⟨k, by omega⟩ := Fin.ext (by rw [next_val]; simp [Nat.mod_eq_of_lt hk])
    rw [e, hρ, ih (by omega)]
    have : (k + 1) % 2 = 1 ↔ ¬ k % 2 = 1 := by omega
    cases ρ ⟨0, hm⟩ <;> by_cases h : k % 2 = 1 <;> simp [h, this]

theorem even_of_alt {ρ : Fin m → Bool} (hρ : ∀ i, ρ (next i) = !ρ i) (hm : 0 < m) : m % 2 = 0 := by
  have e : next (⟨m - 1, by omega⟩ : Fin m) = ⟨0, hm⟩ :=
    Fin.ext (by rw [next_val]; simp [show m - 1 + 1 = m by omega])
  have h1 := hρ ⟨m - 1, by omega⟩
  rw [e, alt_val hρ hm (m - 1) (by omega)] at h1
  by_contra h
  have : (m - 1) % 2 = 0 := by omega
  cases hb : ρ ⟨0, hm⟩ <;> simp [hb, this] at h1

theorem next_evenIx {d : ℕ} (i : Fin d) : next (evenIx i) = oddIx i := R238.next_even i
theorem next_oddIx {d : ℕ} (i : Fin d) : next (oddIx i) = evenIx (next i) := R238.next_odd i

theorem len_alt {d : ℕ} (R : RingF N (2 * d)) {ρ : Fin (2 * d) → Bool} (hall : ∀ i, i ∈ R.S)
    (halt : ∀ i, ρ (next i) = !ρ i) : (loopLen (List.ofFn (R.r ρ)) : ℤ) = d := by
  have per : ∀ i, ind (R.r ρ i) (R.r ρ (next i)) = if ρ i then 0 else 1 := by
    intro i
    have k := R.pz_ne_znext i ((R.mem_S).1 (hall i))
    unfold r; rw [halt i, R.pz_next]
    cases ρ i <;> simp [ind, k]
  rw [loopLen_ofFn, R238.sum_pairs]
  have : ∀ i : Fin d, ind (R.r ρ (evenIx i)) (R.r ρ (next (evenIx i))) +
      ind (R.r ρ (oddIx i)) (R.r ρ (next (oddIx i))) = 1 := by
    intro i
    rw [per, per, ← next_evenIx, halt]
    cases ρ (evenIx i) <;> simp
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **The screw** for an alternating pair of normal loops. -/
theorem screw_link (c : ℕ) (R : RingF N m) (hm : 0 < m) {ρ ρ' : Fin m → Bool} (h : R.AltP ρ ρ')
    (hl : loopLen (List.ofFn (R.r ρ)) ≤ c) : Link N c (List.ofFn (R.r ρ)) (List.ofFn (R.r ρ')) := by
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
  -- the pattern of a loop starting with `R` at even crossings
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
    have : (d : ℤ) ≤ c := by rw [← this]; exact_mod_cast hl
    exact_mod_cast this
  rw [← R.row_xOf ρ, ← R.row_xOf ρ']
  cases h0 : ρ ⟨0, hm⟩
  · -- `ρ'` starts with `R`
    have h0' : ρ' ⟨0, hm⟩ = true := by rw [hopp, h0]; rfl
    have hx := patX ρ' hρ' h0'
    have hy := patY ρ halt h0
    rw [← R.row_xOf ρ'] at hx; rw [← R.row_xOf ρ] at hy
    exact .screwRev R.cw (R.xOf ρ') (R.xOf ρ) hx hy hdc
  · have h0' : ρ' ⟨0, hm⟩ = false := by rw [hopp, h0]; rfl
    have hx := patX ρ halt h0
    have hy := patY ρ' hρ' h0'
    rw [← R.row_xOf ρ] at hx; rw [← R.row_xOf ρ'] at hy
    exact .screw R.cw (R.xOf ρ) (R.xOf ρ') hx hy hdc

end RingF

/-! ## LEMMA A for any two carried loops of a ring -/

theorem joined_jstep {N : Net n} {c : ℕ} {r r' : List (Fin n)} (h : JStep N c r r') (hl : loopLen r ≤ c) :
    Joined N c r r' := .single (.step h hl (h.len_le hl))

/-- **Lemma A, for a ring.** Two loops carried by one nonempty ring, of length at most `c`, are joined. -/
theorem ring_join (N : Net n) (c : ℕ) {R : List (Cross n)} (hred : Reduced R) (hA : CycAdj N R) (hne : R ≠ [])
    {r r' : List (Fin n)} (hr : Carried R r) (hr' : Carried R r') (hl : loopLen r ≤ c) (hl' : loopLen r' ≤ c) :
    Joined N c r r' := by
  let Q := ofList N R hred hA
  have hm : 0 < R.length := List.length_pos_of_ne_nil hne
  obtain ⟨f, rfl, hf⟩ := carried_iff.1 hr
  obtain ⟨f', rfl, hf'⟩ := carried_iff.1 hr'
  obtain ⟨σ, hσ | hσ⟩ := Q.normalize c hm f hf
  swap; · exact absurd hl (not_le.2 hσ)
  obtain ⟨σ', hσ' | hσ'⟩ := Q.normalize c hm f' hf'
  swap; · exact absurd hl' (not_le.2 hσ')
  have l1 : loopLen (List.ofFn (Q.r σ)) ≤ c := le_trans hσ.2 hl
  have l2 : loopLen (List.ofFn (Q.r σ')) ≤ c := le_trans hσ'.2 hl'
  obtain ⟨ρ, ρ', j1, j2, hend⟩ := Q.lemmaA_ring c hm σ σ' l1 l2
  have a1 : Joined N c (List.ofFn f) (List.ofFn (Q.r ρ)) :=
    (joined_of_rtc hσ.1 hl).trans (joined_of_rtc j1 l1)
  have a2 : Joined N c (List.ofFn f') (List.ofFn (Q.r ρ')) :=
    (joined_of_rtc hσ'.1 hl').trans (joined_of_rtc j2 l2)
  refine a1.trans (Relation.ReflTransGen.trans ?_ a2.symm)
  rcases hend with h | h
  · rw [h]
  · exact .single (Q.screw_link c hm h (rtc_len_le j1 l1))

theorem forall₂_rotate {α β : Type*} {P : α → β → Prop} {X : List α} {r : List β} (h : List.Forall₂ P X r)
    (k : ℕ) : List.Forall₂ P (X.rotate k) (r.rotate k) := by
  have hl := h.length_eq
  rw [List.rotate_eq_drop_append_take_mod, List.rotate_eq_drop_append_take_mod, hl]
  exact List.rel_append (List.forall₂_drop _ h) (List.forall₂_take _ h)

theorem carried_e {X : List (Cross n)} {r : List (Fin n)} :
    Carried X r ↔ List.Forall₂ (fun d (v : Fin n) => v = d.1 ∨ v = d.2) (X.map Cross.e) r := by
  unfold Carried; rw [List.forall₂_map_left_iff]

/-- **Lemma A, for two rings with the same edges up to rotation.** -/
theorem ring_join_e (N : Net n) (c : ℕ) {R R' : List (Cross n)} (hred : Reduced R) (hA : CycAdj N R)
    (hne : R ≠ []) {j : ℕ} (hRR : R'.map Cross.e = (R.map Cross.e).rotate j)
    {r r' : List (Fin n)} (hr : Carried R r) (hr' : Carried R' r') (hl : loopLen r ≤ c) (hl' : loopLen r' ≤ c) :
    Joined N c r r' := by
  set k := (R.map Cross.e).length - j % (R.map Cross.e).length
  have h1 : Carried R (r'.rotate k) := by
    rw [carried_e]
    have := forall₂_rotate (carried_e.1 hr') k
    rwa [hRR, rotate_back] at this
  have h2 : loopLen (r'.rotate k) ≤ c := by rwa [loopLen_rotate']
  have h3 := ring_join N c hred hA hne hr h1 hl h2
  refine h3.trans (joined_jstep ?_ h2)
  have := JStep.rot (N := N) (c := c) (r'.rotate k) (r'.length - k % r'.length)
  rwa [rotate_back] at this

end Chambers.R243O
