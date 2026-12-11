import Chambers.Hex.Lower.Ring237

/-!
# 397(b) part 3, UNIQUENESS (round 242, Opus seat)

Cyclic cancellation of adjacent inverse letters is terminating and locally confluent up to rotation; so two
cyclically reduced words that one word reduces to are rotations of one another. Stated abstractly for a type with an
involution `inv` (letters with `inv a ≠ a`), then for the stack's `Red`/`IsRing` on crossings, as words of directed
edges (`R.map Cross.e`).
-/

namespace Chambers.R242O

open Lat

section Abstract

variable {α : Type*} (inv : α → α)

/-- One step: a rotation, or a cancellation `a, inv a` at the front. -/
inductive AStep : List α → List α → Prop
  | rot (l : List α) (k : ℕ) : AStep l (l.rotate k)
  | cancel (a : α) (B : List α) : AStep (a :: inv a :: B) B

def ARed : List α → List α → Prop := Relation.ReflTransGen (AStep inv)

/-- Cyclically reduced: no cyclically consecutive `a, inv a`. -/
def ACyc (l : List α) : Prop := ∀ p ∈ cyc l, p.2 ≠ inv p.1

variable {inv}

theorem exists_rotate_rotate (l : List α) (k k' : ℕ) : ∃ j, l.rotate k' = (l.rotate k).rotate j := by
  refine ⟨(l.length - k % l.length) + k', ?_⟩
  rw [List.rotate_rotate]
  rcases Nat.eq_zero_or_pos l.length with h0 | hpos
  · simp [List.eq_nil_of_length_eq_zero h0]
  · have hk := Nat.mod_add_div k l.length
    have hlt := Nat.mod_lt k hpos
    have : k + (l.length - k % l.length + k') = l.length * (k / l.length + 1) + k' := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [this, ← List.rotate_rotate, List.rotate_length_mul]

theorem AStep.mem {l l' : List α} (h : AStep inv l l') : ∀ x ∈ l', x ∈ l := by
  cases h with
  | rot l k => intro x hx; exact List.mem_rotate.1 hx
  | cancel a B => intro x hx; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)

theorem ARed.mem {l l' : List α} (h : ARed inv l l') : ∀ x ∈ l', x ∈ l := by
  induction h with
  | refl => exact fun _ h => h
  | tail _ h2 ih => exact fun x hx => ih x (h2.mem x hx)

theorem ACyc.rotate {l : List α} (h : ACyc inv l) (k : ℕ) : ACyc inv (l.rotate k) :=
  fun p hp => h p (mem_cyc_rotate.1 hp)

theorem ACyc.of_rotate {l : List α} {k : ℕ} (h : ACyc inv (l.rotate k)) : ACyc inv l := by
  obtain ⟨j, hj⟩ := exists_rotate_rotate l k 0
  rw [List.rotate_zero] at hj
  rw [hj]; exact h.rotate j

theorem ACyc.no_cancel {l B : List α} {a : α} {k : ℕ} (h : ACyc inv l)
    (hk : l.rotate k = a :: inv a :: B) : False := by
  have hm : (a, inv a) ∈ cyc (l.rotate k) := by rw [hk, cyc_cons]; simp
  exact h _ (mem_cyc_rotate.1 hm) rfl

/-- The first cancellation of a reduction, if any. -/
theorem ARed.first {l R : List α} (h : ARed inv l R) :
    (∃ k, R = l.rotate k) ∨ ∃ k a B, l.rotate k = a :: inv a :: B ∧ ARed inv B R := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl ⟨0, by simp⟩
  | head hs hrest ih =>
    cases hs with
    | rot l j =>
      rcases ih with ⟨k, hk⟩ | ⟨k, a, B, hk, hB⟩
      · exact Or.inl ⟨j + k, by rw [hk, List.rotate_rotate]⟩
      · exact Or.inr ⟨j + k, a, B, by rw [← List.rotate_rotate, hk], hB⟩
    | cancel a B => exact Or.inr ⟨0, a, _, by simp, hrest⟩

theorem ARed.rot_head {l R : List α} (k : ℕ) (h : ARed inv (l.rotate k) R) : ARed inv l R :=
  Relation.ReflTransGen.head (AStep.rot l k) h

/-- Local confluence, with the first cancellation at the front. -/
theorem front_confluence (hinv : ∀ a, inv (inv a) = a) {a b : α} {B B' : List α} {k : ℕ}
    (hk : k < (a :: inv a :: B).length) (h : (a :: inv a :: B).rotate k = b :: inv b :: B') :
    (∃ j, B' = B.rotate j) ∨ ∃ E, ARed inv B E ∧ ARed inv B' E := by
  rcases k with _ | _ | k
  · simp only [List.rotate_zero, List.cons.injEq] at h
    exact Or.inl ⟨0, by rw [h.2.2, List.rotate_zero]⟩
  · simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append] at h
    cases B with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact Or.inl ⟨0, by rw [← h.2.2]; rfl⟩
    | cons x B0 =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨hb, hx, hB'⟩ := h
      have : x = a := by rw [hx, ← hb, hinv]
      subst this
      exact Or.inl ⟨1, by rw [← hB']; simp⟩
  · have hle : k + 2 ≤ (a :: inv a :: B).length := hk.le
    rw [List.rotate_eq_drop_append_take hle] at h
    simp only [List.drop_succ_cons, List.take_succ_cons] at h
    have hT := List.take_append_drop k B
    have hlen : k < B.length := by simp at hk; omega
    rcases hD : B.drop k with _ | ⟨y, _ | ⟨z, D⟩⟩
    · have := congrArg List.length hD; simp at this; omega
    · rw [hD] at h hT
      simp only [List.singleton_append, List.cons.injEq] at h
      obtain ⟨hy, hab, hB'⟩ := h
      have hy' : y = inv a := by rw [hy, hab, hinv]
      generalize B.take k = T at hT hB'
      subst hT
      refine Or.inl ⟨T.length, ?_⟩
      rw [List.rotate_append_length_eq, ← hB', hy']; rfl
    · rw [hD] at h hT
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨hy, hz, hB'⟩ := h
      subst hy; subst hz
      set T := B.take k
      refine Or.inr ⟨D ++ T, ?_, ?_⟩
      · refine ARed.rot_head T.length ?_
        rw [← hT, List.rotate_append_length_eq]
        exact Relation.ReflTransGen.single (by simpa using AStep.cancel (inv := inv) y (D ++ T))
      · refine ARed.rot_head D.length ?_
        rw [← hB', List.rotate_append_length_eq]
        refine Relation.ReflTransGen.head (by simpa using AStep.cancel (inv := inv) a (T ++ D)) ?_
        refine ARed.rot_head T.length ?_
        rw [List.rotate_append_length_eq]
        exact Relation.ReflTransGen.refl

/-- Local confluence. -/
theorem confluence (hinv : ∀ a, inv (inv a) = a) {l B B' : List α} {a b : α} {k1 k2 : ℕ}
    (h1 : l.rotate k1 = a :: inv a :: B) (h2 : l.rotate k2 = b :: inv b :: B') :
    (∃ j, B' = B.rotate j) ∨ ∃ E, ARed inv B E ∧ ARed inv B' E := by
  obtain ⟨k, hk⟩ := exists_rotate_rotate l k1 k2
  rw [h1] at hk
  rw [hk, ← List.rotate_mod] at h2
  exact front_confluence hinv (Nat.mod_lt _ (by simp)) h2

/-- Termination: every word without fixed letters reduces to a cyclically reduced one. -/
theorem exists_acyc : ∀ (l : List α), (∀ x ∈ l, inv x ≠ x) → ∃ R, ARed inv l R ∧ ACyc inv R := by
  intro l
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    intro hl
    by_cases hR : ACyc inv l
    · exact ⟨l, Relation.ReflTransGen.refl, hR⟩
    · simp only [ACyc, not_forall, not_not] at hR
      obtain ⟨p, hp, hret⟩ := hR
      rcases exists_rotate_of_mem_cyc hp with ⟨k, r, hk⟩ | ⟨rfl, h2⟩
      · have hlen : r.length < m := by
          have := congrArg List.length hk; simp at this; omega
        have hr : ∀ x ∈ r, inv x ≠ x := fun x hx =>
          hl x (List.mem_rotate.1 (hk ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
        obtain ⟨R, hRed, hRR⟩ := ih r.length hlen r rfl hr
        refine ⟨R, ARed.rot_head k ?_, hRR⟩
        rw [hk, hret]
        exact Relation.ReflTransGen.head (AStep.cancel _ r) hRed
      · exact absurd (h2.symm.trans hret) (hl p.1 (by simp)).symm

/-- **Part 3 (abstract).** Two cyclically reduced words that one word reduces to are rotations of one another. -/
theorem acyc_unique (hinv : ∀ a, inv (inv a) = a) :
    ∀ (l : List α), (∀ x ∈ l, inv x ≠ x) → ∀ R R', ARed inv l R → ACyc inv R → ARed inv l R' → ACyc inv R' →
      ∃ j, R' = R.rotate j := by
  intro l
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    intro hl R R' h1 hR h2 hR'
    rcases h1.first with ⟨k, rfl⟩ | ⟨k1, a, B, hk1, hB⟩ <;>
      rcases h2.first with ⟨k', rfl⟩ | ⟨k2, b, B', hk2, hB'⟩
    · exact exists_rotate_rotate l k k'
    · exact (hR.of_rotate.no_cancel hk2).elim
    · exact (hR'.of_rotate.no_cancel hk1).elim
    · have hlenB : B.length < m := by
        have := congrArg List.length hk1; simp at this; omega
      have hlenB' : B'.length < m := by
        have := congrArg List.length hk2; simp at this; omega
      have hBl : ∀ x ∈ B, inv x ≠ x := fun x hx =>
        hl x (List.mem_rotate.1 (hk1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
      have hBl' : ∀ x ∈ B', inv x ≠ x := fun x hx =>
        hl x (List.mem_rotate.1 (hk2 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
      rcases confluence hinv hk1 hk2 with ⟨j, hj⟩ | ⟨E, hE, hE'⟩
      · subst hj
        exact ih _ hlenB B rfl hBl R R' hB hR (ARed.rot_head j hB') hR'
      · obtain ⟨R3, h3, hR3⟩ := exists_acyc E (fun x hx => hBl x (hE.mem x hx))
        obtain ⟨j1, hj1⟩ := ih _ hlenB B rfl hBl R R3 hB hR (hE.trans h3) hR3
        obtain ⟨j2, hj2⟩ := ih _ hlenB' B' rfl hBl' R3 R' (hE'.trans h3) hR3 hB' hR'
        exact ⟨j1 + j2, by rw [hj2, hj1, List.rotate_rotate]⟩

end Abstract

/-! ## The stack's reduction of crossing words -/

variable {n : ℕ}

theorem red_map_e {l l' : List (Cross n)} (h : Red l l') :
    ARed Prod.swap (l.map Cross.e) (l'.map Cross.e) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    refine ih.tail ?_
    cases hs with
    | rot l k => rw [List.map_rotate]; exact AStep.rot _ k
    | cancel c c' B hr =>
      simp only [List.map_cons]
      rw [show c'.e = c.e.swap from hr]
      exact AStep.cancel _ _

theorem acyc_map_e {R : List (Cross n)} (h : Reduced R) : ACyc Prod.swap (R.map Cross.e) := by
  intro p hp
  rw [cyc_map, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact h q hq

/-- **Part 3.** Two rings of one crossing word are, as words of directed edges, rotations of one another. -/
theorem ring_unique {l R R' : List (Cross n)} (hl : ∀ c ∈ l, c.e.1 ≠ c.e.2) (h : IsRing l R)
    (h' : IsRing l R') : ∃ j, R'.map Cross.e = (R.map Cross.e).rotate j := by
  refine acyc_unique (fun a => Prod.swap_swap a) (l.map Cross.e) ?_ _ _ (red_map_e h.1) (acyc_map_e h.2)
    (red_map_e h'.1) (acyc_map_e h'.2)
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  intro heq
  exact hl c hc (congrArg Prod.fst heq).symm

/-- **Part 3, as used in part 5.** Words with a common reduct have rings that agree up to rotation. -/
theorem rings_agree {l l' E R R' : List (Cross n)} (hl : ∀ c ∈ l, c.e.1 ≠ c.e.2)
    (hl' : ∀ c ∈ l', c.e.1 ≠ c.e.2) (hE : Red l E) (hE' : Red l' E) (h : IsRing l R) (h' : IsRing l' R') :
    ∃ j, R'.map Cross.e = (R.map Cross.e).rotate j := by
  obtain ⟨R3, h3⟩ := exists_ring E (fun c hc => hl c (hE.mem c hc))
  obtain ⟨j1, hj1⟩ := ring_unique hl h ⟨hE.trans h3.1, h3.2⟩
  obtain ⟨j2, hj2⟩ := ring_unique hl' ⟨hE'.trans h3.1, h3.2⟩ h'
  exact ⟨j1 + j2, by rw [hj2, hj1, List.rotate_rotate]⟩

end Chambers.R242O
