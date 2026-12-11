import Chambers.Hex.Lower.UniqR242
import Chambers.Hex.Lower.Word238

/-!
# 397(b) parts 1–2: the joining steps on loops, and LEMMA B (round 242, Opus seat)

A loop is a list of vertices read cyclically (repeats are pauses). `JStep N c` are the steps of part 1 on the loop
a row of `c` slots carries: rotation, deleting or inserting a pause, and the change of one entry `a` to `a'` between
neighbours `p, q`, with `p, a, a'` in one face and `a, q, a'` in one face (one triangle in each, possibly two faces),
the new loop of length at most `c`. A loop is `Carried` by a crossing word if it is a choice of an end of each crossing.

LEMMA B (`lemmaB`): a carried loop of a cyclically adjacent word, of length at most `c`, is joined by `JStep N c` to a
carried loop, no longer, of any nonempty word the word reduces to.
-/

namespace Chambers.R242O

open Lat

variable {n : ℕ}

/-- Three vertices in one face. -/
def InFace (N : Net n) (x y z : Fin n) : Prop :=
  ∃ f ∈ N.faces, IsCorner f x ∧ IsCorner f y ∧ IsCorner f z

/-- The joining steps on loops. A change of an entry asks that the new loop have length at most `c`; the other bounds,
and that the loops are rows, are supplied where the steps are used. -/
inductive JStep (N : Net n) (c : ℕ) : List (Fin n) → List (Fin n) → Prop
  | rot (E : List (Fin n)) (k : ℕ) : JStep N c E (E.rotate k)
  | unpause (A C : List (Fin n)) (a : Fin n) : JStep N c (A ++ a :: a :: C) (A ++ a :: C)
  | pause (A C : List (Fin n)) (a : Fin n) : JStep N c (A ++ a :: C) (A ++ a :: a :: C)
  | change (p a a' q : Fin n) (C : List (Fin n)) (h1 : InFace N p a a') (h2 : InFace N a q a')
      (hl : loopLen (p :: a' :: q :: C) ≤ c) : JStep N c (p :: a :: q :: C) (p :: a' :: q :: C)

/-- A loop carried by a crossing word: an end of each crossing. -/
def Carried (X : List (Cross n)) (r : List (Fin n)) : Prop :=
  List.Forall₂ (fun x v => v = x.e.1 ∨ v = x.e.2) X r

theorem loopLen_rotate' {α : Type*} [DecidableEq α] (E : List α) (k : ℕ) : loopLen (E.rotate k) = loopLen E := by
  have := cycSum_rotate ind E k
  rw [← loopLen_eq, ← loopLen_eq] at this; exact_mod_cast this

theorem loopLen_unpause {α : Type*} [DecidableEq α] (A C : List α) (a : α) :
    loopLen (A ++ a :: a :: C) = loopLen (A ++ a :: C) := by
  rw [← loopLen_rotate' (A ++ a :: a :: C) A.length, ← loopLen_rotate' (A ++ a :: C) A.length,
    List.rotate_append_length_eq, List.rotate_append_length_eq]
  have h : (loopLen (a :: a :: (C ++ A)) : ℤ) = loopLen (a :: (C ++ A)) := by
    rw [loopLen_eq, loopLen_eq, cycSum_cons, cycSum_cons, ps]; simp [ind]
  simpa using h

theorem loopLen_change_prev {α : Type*} [DecidableEq α] (p a q : α) (C : List α) :
    loopLen (p :: p :: q :: C) ≤ loopLen (p :: a :: q :: C) := by
  have h : (loopLen (p :: p :: q :: C) : ℤ) ≤ loopLen (p :: a :: q :: C) := by
    rw [loopLen_eq, loopLen_eq, cycSum_cons, cycSum_cons, ps, ps, ps, ps]
    have := ind_tri p a q
    simp only [ind, if_true] at this ⊢
    linarith
  exact_mod_cast h

theorem Carried.rotate {X : List (Cross n)} {r : List (Fin n)} (h : Carried X r) (k : ℕ) :
    Carried (X.rotate k) (r.rotate k) := by
  have hl := h.length_eq
  unfold Carried
  rw [List.rotate_eq_drop_append_take_mod, List.rotate_eq_drop_append_take_mod, hl]
  exact List.rel_append (List.forall₂_drop _ h) (List.forall₂_take _ h)

theorem red_nil {l : List (Cross n)} (h : Red [] l) : l = [] := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    subst ih
    cases hs with
    | rot l k => simp

theorem forall₂_concat {α β : Type*} {R : α → β → Prop} {B : List α} {d : α} {r : List β}
    (h : List.Forall₂ R (B ++ [d]) r) : ∃ r' v, r = r' ++ [v] ∧ List.Forall₂ R B r' ∧ R d v := by
  induction B generalizing r with
  | nil =>
    cases h with
    | cons h1 h2 => cases h2; exact ⟨[], _, rfl, .nil, h1⟩
  | cons b B ih =>
    cases h with
    | cons h1 h2 =>
      obtain ⟨r', v, rfl, h3, h4⟩ := ih h2
      exact ⟨_ :: r', v, rfl, .cons h1 h3, h4⟩

theorem mem_cyc_front {α : Type*} (a b : α) (t : List α) : (a, b) ∈ cyc (a :: b :: t) := by
  rw [cyc_cons]; simp

/-- **Lemma B, one return.** -/
theorem lemmaB_step (N : Net n) (c : ℕ) {x x' : Cross n} {B : List (Cross n)} (hr : IsRet x x')
    (hB : B ≠ []) (hA : CycAdj N (x :: x' :: B)) {r : List (Fin n)} (hc : Carried (x :: x' :: B) r)
    (hl : loopLen r ≤ c) :
    ∃ r', Carried B r' ∧ Relation.ReflTransGen (JStep N c) r r' ∧ loopLen r' ≤ loopLen r := by
  obtain ⟨ra, rb, rB, rfl, hra, hrb, hcB⟩ : ∃ ra rb rB, r = ra :: rb :: rB ∧ (ra = x.e.1 ∨ ra = x.e.2) ∧
      (rb = x'.e.1 ∨ rb = x'.e.2) ∧ Carried B rB := by
    cases hc with
    | cons h1 h2 => cases h2 with
      | cons h3 h4 => exact ⟨_, _, _, rfl, h1, h3, h4⟩
  obtain ⟨d1, Bt, rfl⟩ := List.exists_cons_of_ne_nil hB
  obtain ⟨q, C', rfl, hq, -⟩ : ∃ q C', rB = q :: C' ∧ (q = d1.e.1 ∨ q = d1.e.2) ∧ Carried Bt C' := by
    cases hcB with
    | cons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
  -- the last crossing and its end
  obtain ⟨B', d0, hB'⟩ : ∃ B' d0, d1 :: Bt = B' ++ [d0] := by
    rcases List.eq_nil_or_concat (d1 :: Bt) with h | ⟨B', d0, h⟩
    · simp at h
    · exact ⟨B', d0, by simpa using h⟩
  obtain ⟨rB', r0, hrB', -, hr0⟩ := forall₂_concat (hB' ▸ hcB : Carried (B' ++ [d0]) (q :: C'))
  -- the face of `x.e`
  have hAd0 : Adj N d0 x := by
    refine hA (d0, x) ?_
    have : (x :: x' :: (d1 :: Bt)).rotate (B'.length + 2) = d0 :: x :: x' :: B' := by
      rw [hB', show x :: x' :: (B' ++ [d0]) = (x :: x' :: B') ++ [d0] by simp,
        show B'.length + 2 = (x :: x' :: B').length by simp, List.rotate_append_length_eq]; rfl
    exact mem_cyc_rotate.1 (this ▸ mem_cyc_front d0 x _)
  have hAd1 : Adj N x' d1 := by
    refine hA (x', d1) ?_
    have : (x :: x' :: d1 :: Bt).rotate 1 = x' :: d1 :: (Bt ++ [x]) := by simp
    exact mem_cyc_rotate.1 (this ▸ mem_cyc_front x' d1 _)
  obtain ⟨f, hf, hf1, hf2⟩ := hAd0
  obtain ⟨g, hg, hg1, hg2⟩ := hAd1
  rw [hr, Prod.swap_swap] at hg1
  have hfg : f = g := N.face_unique hf hg hf2 hg1
  subst hfg
  have cx := corner_of_mem_dirEdges hf2
  have c0 := corner_of_mem_dirEdges hf1
  have c1 := corner_of_mem_dirEdges hg2
  have hx'1 : x'.e.1 = x.e.2 := by rw [hr]; rfl
  have hx'2 : x'.e.2 = x.e.1 := by rw [hr]; rfl
  have kra : IsCorner f ra := by rcases hra with rfl | rfl; exacts [cx.1, cx.2]
  have krb : IsCorner f rb := by rcases hrb with rfl | rfl; exacts [hx'1 ▸ cx.2, hx'2 ▸ cx.1]
  have kr0 : IsCorner f r0 := by rcases hr0 with rfl | rfl; exacts [c0.2, c0.1]
  have kq : IsCorner f q := by rcases hq with rfl | rfl; exacts [c1.1, c1.2]
  -- the lengths
  have e1 : (ra :: rb :: q :: C').rotate (rB'.length + 2) = r0 :: ra :: rb :: rB' := by
    rw [show ra :: rb :: q :: C' = (ra :: rb :: rB') ++ [r0] by rw [hrB']; simp,
      show rB'.length + 2 = (ra :: rb :: rB').length by simp, List.rotate_append_length_eq]; rfl
  have L1 : loopLen (r0 :: ra :: rb :: rB') = loopLen (ra :: rb :: q :: C') := by
    rw [← e1, loopLen_rotate']
  have L2 := loopLen_change_prev r0 ra rb rB'
  have e2 : (r0 :: r0 :: rb :: rB').rotate 1 = r0 :: rb :: q :: C' := by
    rw [List.rotate_cons_succ, List.rotate_zero]; simp [hrB']
  have L3 : loopLen (r0 :: rb :: q :: C') = loopLen (r0 :: r0 :: rb :: rB') := by
    rw [← e2, loopLen_rotate']
  have L4 := loopLen_change_prev r0 rb q C'
  have e3 : (r0 :: r0 :: q :: C').rotate 2 = rB' ++ r0 :: r0 :: [r0] := by
    rw [show r0 :: r0 :: q :: C' = [r0, r0] ++ (q :: C') from rfl, show 2 = [r0, r0].length from rfl,
      List.rotate_append_length_eq, hrB']; simp
  have L5 : loopLen (rB' ++ r0 :: r0 :: [r0]) = loopLen (r0 :: r0 :: q :: C') := by
    rw [← e3, loopLen_rotate']
  have L6 := loopLen_unpause rB' [r0] r0
  have L7 := loopLen_unpause rB' [] r0
  refine ⟨q :: C', hcB, ?_, ?_⟩
  · refine .head (JStep.rot _ (rB'.length + 2)) ?_
    rw [e1]
    refine .head (JStep.change r0 ra r0 rb rB' ⟨f, hf, kr0, kra, kr0⟩ ⟨f, hf, kra, krb, kr0⟩ (by omega)) ?_
    refine .head (JStep.rot _ 1) ?_
    rw [e2]
    refine .head (JStep.change r0 rb r0 q C' ⟨f, hf, kr0, krb, kr0⟩ ⟨f, hf, krb, kq, kr0⟩ (by omega)) ?_
    refine .head (JStep.rot _ 2) ?_
    rw [e3]
    refine .head (JStep.unpause rB' [r0] r0) ?_
    refine .head (JStep.unpause rB' [] r0) ?_
    rw [hrB']
  · have : loopLen (q :: C') = loopLen (rB' ++ [r0]) := by rw [hrB']
    omega

/-- **Lemma B.** A carried loop of length at most `c` of a cyclically adjacent word is joined by the steps of part 1
to a carried loop, no longer, of any nonempty word it reduces to. -/
theorem lemmaB (N : Net n) (c : ℕ) {X X' : List (Cross n)} (h : Red X X') (hne : X' ≠ []) (hA : CycAdj N X)
    {r : List (Fin n)} (hc : Carried X r) (hl : loopLen r ≤ c) :
    ∃ r', Carried X' r' ∧ Relation.ReflTransGen (JStep N c) r r' ∧ loopLen r' ≤ loopLen r := by
  induction h using Relation.ReflTransGen.head_induction_on generalizing r with
  | refl => exact ⟨r, hc, .refl, le_rfl⟩
  | @head a b hs hrest ih =>
    cases hs with
    | rot _ k =>
      have hA' : CycAdj N (a.rotate k) := Red.cycAdj (Relation.ReflTransGen.single (RedStep.rot a k)) hA
      obtain ⟨r', h1, h2, h3⟩ := ih hA' (hc.rotate k) (by rw [loopLen_rotate']; exact hl)
      exact ⟨r', h1, .head (JStep.rot r k) h2, by rw [loopLen_rotate'] at h3; exact h3⟩
    | cancel x x' _ hr =>
      have hB : b ≠ [] := by rintro rfl; exact hne (red_nil hrest)
      obtain ⟨r1, h1, h2, h3⟩ := lemmaB_step N c hr hB hA hc hl
      obtain ⟨r', h1', h2', h3'⟩ := ih (cycAdj_cancel hr hA) h1 (by omega)
      exact ⟨r', h1', h2.trans h2', by omega⟩

/-- **Lemma B, to a ring.** -/
theorem lemmaB_ring (N : Net n) (c : ℕ) {X R : List (Cross n)} (h : IsRing X R) (hne : R ≠ [])
    (hA : CycAdj N X) {r : List (Fin n)} (hc : Carried X r) (hl : loopLen r ≤ c) :
    ∃ r', Carried R r' ∧ Relation.ReflTransGen (JStep N c) r r' ∧ loopLen r' ≤ loopLen r :=
  lemmaB N c h.1 hne hA hc hl

end Chambers.R242O
