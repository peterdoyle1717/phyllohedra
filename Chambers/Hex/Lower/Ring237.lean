import Chambers.Hex.Lower.Cyc237

/-!
# Crossings, rings, Lemma 1, the summed Lemma 2 and Lemma 4, abstractly (round 237, Opus seat)

**Representation.** A *crossing* is a `Cross n`: a directed edge `e = (a, b)` of `N` and a lattice point `x` of
`kN` (a weight `Fin n → ℕ` of sum `k`) on that edge. The pushed curve leaves the face of `N` holding `e` and enters
the face holding `e.swap = (b, a)`. The *left end* is `b = e.2`, the *right end* `a = e.1`, the *position* (lattice
distance from the left end) is `x a`. Threshold `j` sends it to `a` when `j < x a`, to `b` otherwise.

A *crossing word* is a `List (Cross n)`, read cyclically. A *return* is a cyclically consecutive pair `c, c'` with
`c'.e = c.e.swap`. Reduction (`Red`) is any sequence of rotations and cancellations of a return at the front; a
*ring* of a word is a reduced word (`Reduced`: no cyclic return) that it reduces to. For Sol: the ring as a cyclic
word of net edges crossed is `R.map Cross.e`; consecutive entries `e, e'` satisfy `Adj` (the face holding `e.swap`
holds `e'`), and `e' ≠ e.swap`.

Lemma 1 is stated in `ℓ¹` (`l1`, twice the hex distance): reduction does not increase the cyclic `l1` sum of the
points (triangle inequality), so no face needs naming. Lemma 2 is the pairwise identity `2·#{j} = l1` for a
consecutive pair of a ring, and its sum over a ring.
-/

namespace Chambers.Lat

variable {n : ℕ}

/-- The data of a crossing: the directed edge `e` of `N` crossed (out of the face holding `e`), and the lattice point `x`
of `kN` on it where the walk is. `Cross.OK` says that they are these. -/
structure Cross (n : ℕ) where
  e : Fin n × Fin n
  x : Fin n → ℕ
deriving DecidableEq

namespace Cross

/-- The position: the lattice distance from the left end `e.2`. -/
def pos (c : Cross n) : ℕ := c.x c.e.1

/-- Rounding at threshold `j`: the right end `e.1` when `j < pos`, else the left end `e.2`. -/
def round (j : ℕ) (c : Cross n) : Fin n := if j < c.pos then c.e.1 else c.e.2

/-- A crossing of `kN` on an edge of `N`: `e` is a directed edge of `N`, `x` lies on it with sum `k`, and not at
its left end. -/
structure OK (N : Net n) (k : ℕ) (c : Cross n) : Prop where
  edge : c.e ∈ dirEdges N.faces
  supp : ∀ v, 0 < c.x v → v = c.e.1 ∨ v = c.e.2
  sum : c.x c.e.1 + c.x c.e.2 = k
  pos : 1 ≤ c.x c.e.1

end Cross

/-- Dual adjacency: `c'` leaves the face that `c` enters. -/
def Adj (N : Net n) (c c' : Cross n) : Prop :=
  ∃ f ∈ N.faces, c.e.swap ∈ Tri.dirEdges f ∧ c'.e ∈ Tri.dirEdges f

/-- A return: `c'` crosses back over the edge of `c`. -/
def IsRet (c c' : Cross n) : Prop := c'.e = c.e.swap

/-- Every cyclically consecutive pair is dual adjacent. -/
def CycAdj (N : Net n) (l : List (Cross n)) : Prop := ∀ p ∈ cyc l, Adj N p.1 p.2

/-- No return, cyclically. -/
def Reduced (l : List (Cross n)) : Prop := ∀ p ∈ cyc l, ¬ IsRet p.1 p.2

/-- One reduction step: a rotation, or the cancellation of a return at the front. -/
inductive RedStep : List (Cross n) → List (Cross n) → Prop
  | rot (l : List (Cross n)) (k : ℕ) : RedStep l (l.rotate k)
  | cancel (c c' : Cross n) (B : List (Cross n)) (h : IsRet c c') : RedStep (c :: c' :: B) B

/-- Reduction. -/
def Red : List (Cross n) → List (Cross n) → Prop := Relation.ReflTransGen RedStep

/-- A ring of a crossing word. -/
def IsRing (l R : List (Cross n)) : Prop := Red l R ∧ Reduced R

/-! ## Reduction: existence, and what it keeps -/

theorem exists_ring : ∀ (l : List (Cross n)), (∀ c ∈ l, c.e.1 ≠ c.e.2) → ∃ R, IsRing l R := by
  intro l
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    intro hl
    by_cases hR : Reduced l
    · exact ⟨l, Relation.ReflTransGen.refl, hR⟩
    · simp only [Reduced, not_forall, not_not] at hR
      obtain ⟨p, hp, hret⟩ := hR
      rcases exists_rotate_of_mem_cyc hp with ⟨k, r, hk⟩ | ⟨rfl, h2⟩
      · have hlen : r.length < m := by
          have := congrArg List.length hk; simp at this; omega
        have hr : ∀ c ∈ r, c.e.1 ≠ c.e.2 := fun c hc =>
          hl c (List.mem_rotate.1 (hk ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)))
        obtain ⟨R, hRed, hRR⟩ := ih r.length hlen r rfl hr
        refine ⟨R, ?_, hRR⟩
        refine Relation.ReflTransGen.head (RedStep.rot l k) ?_
        rw [hk]
        exact Relation.ReflTransGen.head (RedStep.cancel _ _ r hret) hRed
      · exfalso
        have h3 := hl p.1 (List.mem_singleton_self _)
        unfold IsRet at hret
        rw [h2] at hret
        have := congrArg Prod.fst hret
        exact h3 (by simpa using this)

theorem RedStep.mem {l l' : List (Cross n)} (h : RedStep l l') : ∀ c ∈ l', c ∈ l := by
  cases h with
  | rot l k => intro c hc; exact List.mem_rotate.1 hc
  | cancel c c' B _ => intro x hx; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)

theorem Red.mem {l l' : List (Cross n)} (h : Red l l') : ∀ c ∈ l', c ∈ l := by
  induction h with
  | refl => exact fun _ h => h
  | tail _ h2 ih => exact fun c hc => ih c (h2.mem c hc)

/-- **Lemma 1, the reduction step:** for `d` with the triangle inequality, reduction does not increase the cyclic
`d`-sum of any function of the crossings (for `d = l1`, the points). -/
theorem Red.cycSum_le {α : Type*} {d : α → α → ℤ} (htri : ∀ x y z, d x z ≤ d x y + d y z) (h0 : ∀ x, d x x = 0)
    (P : Cross n → α) {l l' : List (Cross n)} (h : Red l l') : cycSum d (l'.map P) ≤ cycSum d (l.map P) := by
  induction h with
  | refl => exact le_rfl
  | tail _ h2 ih =>
    refine le_trans ?_ ih
    cases h2 with
    | rot l k => rw [List.map_rotate, cycSum_rotate]
    | cancel c c' B _ =>
      apply cycSum_sublist htri h0
      exact (((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _))).map P

theorem adj_merge {N : Net n} {x c c' y : Cross n} (h1 : Adj N x c) (hr : IsRet c c') (h2 : Adj N c' y) :
    Adj N x y := by
  obtain ⟨f, hf, hf1, hf2⟩ := h1
  obtain ⟨g, hg, hg1, hg2⟩ := h2
  rw [hr, Prod.swap_swap] at hg1
  have := face_unique N hf hg hf2 hg1
  subst this
  exact ⟨f, hf, hf1, hg2⟩

theorem cycAdj_cancel {N : Net n} {c c' : Cross n} {B : List (Cross n)} (hr : IsRet c c')
    (h : CycAdj N (c :: c' :: B)) : CycAdj N B := by
  cases B with
  | nil => intro p hp; simp at hp
  | cons b B' =>
    obtain ⟨I, z, hIz⟩ : ∃ I z, b :: B' = I ++ [z] := by
      rcases List.eq_nil_or_concat (b :: B') with h0 | ⟨I, z, h0⟩
      · simp at h0
      · exact ⟨I, z, by rw [h0]; simp⟩
    have hlen : I.length = B'.length := by
      have := congrArg List.length hIz; simp at this; omega
    have hbig : cyc (c :: c' :: b :: B') = (c, c') :: (c', b) :: (I.zip B' ++ [(z, c)]) := by
      rw [cyc_cons]
      simp only [List.cons_append, List.zip_cons_cons]
      rw [hIz, zip_snoc_eq hlen]
    have hsmall : cyc (b :: B') = I.zip B' ++ [(z, b)] := by
      rw [cyc_cons]
      conv_lhs => rw [hIz]
      exact zip_snoc_eq hlen
    unfold CycAdj at h ⊢
    rw [hbig] at h
    rw [hsmall]
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact h p (by simp [hp])
    · simp only [List.mem_singleton] at hp
      subst hp
      exact adj_merge (h (z, c) (by simp)) hr (h (c', b) (by simp))

theorem Red.cycAdj {N : Net n} {l l' : List (Cross n)} (h : Red l l') (hl : CycAdj N l) : CycAdj N l' := by
  induction h with
  | refl => exact hl
  | tail _ h2 ih =>
    cases h2 with
    | rot l k => exact fun p hp => ih p (mem_cyc_rotate.1 hp)
    | cancel c c' B hr => exact cycAdj_cancel hr ih

theorem fst_mem_of_mem_cyc {α : Type*} {l : List α} {p : α × α} (h : p ∈ cyc l) : p.1 ∈ l := by
  rw [← map_fst_cyc l]; exact List.mem_map_of_mem h

theorem snd_mem_of_mem_cyc {α : Type*} {l : List α} {p : α × α} (h : p ∈ cyc l) : p.2 ∈ l := by
  rw [← List.mem_rotate (n := 1), ← map_snd_cyc l]; exact List.mem_map_of_mem h

/-! ## `l1` on two or three vertices -/

theorem l1_self (X : Fin n → ℕ) : l1 X X = 0 := by simp [l1]

theorem l1_comm (X Y : Fin n → ℕ) : l1 X Y = l1 Y X := by
  unfold l1; exact Finset.sum_congr rfl fun v _ => abs_sub_comm _ _

theorem l1_three {X Y : Fin n → ℕ} {a b z : Fin n} (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (hX : ∀ v, 0 < X v → v = a ∨ v = b ∨ v = z) (hY : ∀ v, 0 < Y v → v = a ∨ v = b ∨ v = z) :
    l1 X Y = |(X a : ℤ) - Y a| + |(X b : ℤ) - Y b| + |(X z : ℤ) - Y z| := by
  unfold l1
  rw [← Finset.sum_subset (Finset.subset_univ {a, b, z})]
  · rw [Finset.sum_insert (by simp [hab, haz]), Finset.sum_pair hbz, add_assoc]
  · intro v _ hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    have h1 : X v = 0 := by
      by_contra h; rcases hX v (Nat.pos_of_ne_zero h) with h | h | h <;> simp_all
    have h2 : Y v = 0 := by
      by_contra h; rcases hY v (Nat.pos_of_ne_zero h) with h | h | h <;> simp_all
    simp [h1, h2]

theorem sum_two {X : Fin n → ℕ} {a b : Fin n} (hab : a ≠ b) (hX : ∀ v, 0 < X v → v = a ∨ v = b) :
    ∑ v, X v = X a + X b := by
  rw [← Finset.sum_subset (Finset.subset_univ {a, b}), Finset.sum_pair hab]
  intro v _ hv
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  by_contra h; rcases hX v (Nat.pos_of_ne_zero h) with h | h <;> simp_all

/-- With equal sums, `l1 X Y ≥ 2 (Y v - X v)`. -/
theorem l1_ge_coord {X Y : Fin n → ℕ} (hs : ∑ u, X u = ∑ u, Y u) (v : Fin n) :
    2 * ((Y v : ℤ) - X v) ≤ l1 X Y := by
  unfold l1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  have h1 : ∑ u ∈ Finset.univ.erase v, ((X u : ℤ) - Y u) ≤ ∑ u ∈ Finset.univ.erase v, |(X u : ℤ) - Y u| :=
    Finset.sum_le_sum fun u _ => le_abs_self _
  have h2 : ∑ u ∈ Finset.univ.erase v, ((X u : ℤ) - Y u) = ((∑ u, X u : ℕ) : ℤ) - X v - ((∑ u, Y u : ℕ) - Y v) := by
    rw [Finset.sum_sub_distrib]
    push_cast
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), ← Finset.add_sum_erase _ (fun u => (Y u : ℤ))
      (Finset.mem_univ v)]
    ring
  have h3 := neg_abs_le ((X v : ℤ) - Y v)
  rw [hs] at h2
  linarith

theorem Cross.OK.ne {N : Net n} {k : ℕ} {c : Cross n} (hc : c.OK N k) : c.e.1 ≠ c.e.2 := by
  have h := hc.edge
  unfold dirEdges at h
  obtain ⟨f, hf, he⟩ := List.mem_flatMap.1 h
  obtain ⟨i, hi⟩ := (mem_dirEdges_iff f _).1 he
  have := (edgeAt_ne f (N.distinct f hf) i).1
  rwa [hi] at this

theorem Cross.OK.total {N : Net n} {k : ℕ} {c : Cross n} (hc : c.OK N k) : ∑ v, c.x v = k := by
  rw [sum_two hc.ne hc.supp, hc.sum]

/-! ## Lemma 2: one consecutive pair of a ring -/

theorem two_max_eq (x y : ℕ) : (2 * (max x y : ℕ) : ℤ) = |(x : ℤ) - y| + x + y := by
  rw [abs_eq_max_neg]; push_cast; omega

/-- **Lemma 2, one pair.** Consecutive crossings of a ring (dual adjacent, not a return) differ at exactly
`l1 / 2` of the thresholds `0, …, k - 1`. -/
theorem round_pair {N : Net n} {k : ℕ} {c c' : Cross n} (hc : c.OK N k) (hc' : c'.OK N k) (hA : Adj N c c')
    (hr : ¬ IsRet c c') :
    2 * (((Finset.range k).filter fun j => c.round j ≠ c'.round j).card : ℤ) = l1 c.x c'.x := by
  obtain ⟨f, hf, h1, h2⟩ := hA
  obtain ⟨i, hi⟩ := (mem_dirEdges_iff f _).1 h1
  obtain ⟨hba, hzb, hza⟩ := edgeAt_ne f (N.distinct f hf) i
  have hcx := hc.supp
  have hcs := hc.sum
  have hc's := hc'.sum
  have hc'x := hc'.supp
  have h3 := (mem_tri_dirEdges f i c'.e).1 h2
  rcases c with ⟨⟨a, b⟩, X⟩
  rcases c' with ⟨⟨a', b'⟩, Y⟩
  obtain ⟨z, hz⟩ : ∃ z, third f i = z := ⟨_, rfl⟩
  simp only [Prod.swap_prod_mk] at hi
  rw [hi, hz] at h3
  rw [hi] at hba hzb hza
  rw [hz] at hzb hza
  simp only [Cross.round, Cross.pos] at hcx hcs hc's hc'x h3 hba hzb hza ⊢
  rcases h3 with h | h | h
  · exact absurd h hr
  · -- right case: `c'.e = (a, z)`; `a` is the right end of both
    simp only [Prod.mk.injEq] at h
    obtain ⟨h4, h5⟩ := h
    rw [h4, h5] at hc'x hc's ⊢
    have hxz : X z = 0 := by
      by_contra h0; rcases hcx z (Nat.pos_of_ne_zero h0) with h0 | h0 <;> simp_all
    have hyb : Y b = 0 := by
      by_contra h0; rcases hc'x b (Nat.pos_of_ne_zero h0) with h0 | h0 <;> simp_all
    have hfil : ((Finset.range k).filter fun j => (if j < X a then a else b) ≠ if j < Y a then a else z) =
        (Finset.range k).filter fun j => ¬(j < X a ∧ j < Y a) := by
      refine Finset.filter_congr fun j _ => ?_
      split_ifs <;> simp_all [Ne.symm hba, Ne.symm hza, Ne.symm hzb]
    rw [hfil, round_count_right (by omega) (by omega)]
    rw [l1_three (Ne.symm hba) (Ne.symm hza) (Ne.symm hzb) (fun v hv => by rcases hcx v hv with h | h <;> simp [h])
      (fun v hv => by rcases hc'x v hv with h | h <;> simp [h])]
    rw [hxz, hyb, two_max_eq]
    have e1 : k - X a = X b := by omega
    have e2 : k - Y a = Y z := by omega
    rw [e1, e2]
    push_cast
    rw [abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg]
    omega
  · -- left case: `c'.e = (z, b)`; `b` is the left end of both
    simp only [Prod.mk.injEq] at h
    obtain ⟨h4, h5⟩ := h
    rw [h4, h5] at hc'x hc's ⊢
    have hxz : X z = 0 := by
      by_contra h0; rcases hcx z (Nat.pos_of_ne_zero h0) with h0 | h0 <;> simp_all
    have hya : Y a = 0 := by
      by_contra h0; rcases hc'x a (Nat.pos_of_ne_zero h0) with h0 | h0 <;> simp_all
    have hfil : ((Finset.range k).filter fun j => (if j < X a then a else b) ≠ if j < Y z then z else b) =
        (Finset.range k).filter fun j => j < X a ∨ j < Y z := by
      refine Finset.filter_congr fun j _ => ?_
      split_ifs <;> simp_all [Ne.symm hba, Ne.symm hza, Ne.symm hzb]
    rw [hfil, round_count_left (by omega) (by omega)]
    rw [l1_three (Ne.symm hba) (Ne.symm hza) (Ne.symm hzb) (fun v hv => by rcases hcx v hv with h | h <;> simp [h])
      (fun v hv => by rcases hc'x v hv with h | h <;> simp [h])]
    rw [hxz, hya, two_max_eq]
    have e1 : X b = k - X a := by omega
    have e2 : Y b = k - Y z := by omega
    rw [e1, e2]
    push_cast
    rw [abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg]
    omega

/-! ## The rounded loops and their lengths -/

/-- The length of a cyclic vertex list with its pauses removed: the number of cyclically consecutive pairs that
differ. -/
def loopLen {α : Type*} [DecidableEq α] (l : List α) : ℕ := ((cyc l).map fun p => if p.1 = p.2 then 0 else 1).sum

theorem sum_list_finset {β : Type*} (T : Finset ℕ) (g : ℕ → β → ℕ) (L : List β) :
    ∑ j ∈ T, (L.map (g j)).sum = (L.map fun p => ∑ j ∈ T, g j p).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp [Finset.sum_add_distrib, ih]

/-- The rounded loops' total length over thresholds `T` is the sum, over consecutive pairs, of the number of
thresholds at which the pair rounds apart. -/
theorem sum_loopLen (T : Finset ℕ) (P : List (Cross n)) :
    ∑ j ∈ T, loopLen (P.map (Cross.round j)) =
      ((cyc P).map fun p => (T.filter fun j => p.1.round j ≠ p.2.round j).card).sum := by
  unfold loopLen
  simp only [cyc_map, List.map_map]
  rw [sum_list_finset]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp, Prod.map]
  split_ifs <;> simp_all

/-- **The summed form.** If every consecutive pair rounds apart at no more than `l1 / 2` of the thresholds `T`,
the rounded loops' total length is at most half the cyclic `l1` sum. -/
theorem two_sum_loopLen_le (T : Finset ℕ) (P : List (Cross n))
    (h : ∀ p ∈ cyc P, 2 * ((T.filter fun j => p.1.round j ≠ p.2.round j).card : ℤ) ≤ l1 p.1.x p.2.x) :
    2 * ((∑ j ∈ T, loopLen (P.map (Cross.round j)) : ℕ) : ℤ) ≤ cycSum l1 (P.map Cross.x) := by
  rw [sum_loopLen, cycSum_map]
  push_cast
  rw [← List.sum_map_mul_left, List.map_map]
  exact List.sum_le_sum fun p hp => h p hp

/-- **Lemma 2, summed over a ring** (equality, over all thresholds `0, …, k - 1`). -/
theorem two_sum_loopLen_ring {N : Net n} {k : ℕ} {R : List (Cross n)} (hR : Reduced R) (hA : CycAdj N R)
    (hOK : ∀ c ∈ R, c.OK N k) :
    2 * ((∑ j ∈ Finset.range k, loopLen (R.map (Cross.round j)) : ℕ) : ℤ) = cycSum l1 (R.map Cross.x) := by
  rw [sum_loopLen, cycSum_map]
  push_cast
  rw [← List.sum_map_mul_left, List.map_map]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  exact round_pair (hOK _ (fst_mem_of_mem_cyc hp)) (hOK _ (snd_mem_of_mem_cyc hp)) (hA p hp) (hR p hp)

/-- **Lemma 1 + Lemma 2 for a ring.** The rounded loops of a ring of `l` have total length at most half the cyclic
`l1` sum of `l`'s points. -/
theorem two_sum_loopLen_le_of_ring {N : Net n} {k : ℕ} {l R : List (Cross n)} (hR : IsRing l R)
    (hA : CycAdj N l) (hOK : ∀ c ∈ l, c.OK N k) :
    2 * ((∑ j ∈ Finset.range k, loopLen (R.map (Cross.round j)) : ℕ) : ℤ) ≤ cycSum l1 (l.map Cross.x) := by
  rw [two_sum_loopLen_ring hR.2 (hR.1.cycAdj hA) fun c hc => hOK c (hR.1.mem c hc)]
  exact hR.1.cycSum_le l1_triangle l1_self _

/-! ## Lemma 4: events -/

/-- A window crossing at the vertex `v` of `N`: on an edge at `v`, at most one lattice step from it. -/
def Near (k : ℕ) (v : Fin n) (c : Cross n) : Prop := (v = c.e.1 ∨ v = c.e.2) ∧ k - 1 ≤ c.x v

/-- A window crossing rounds to `v` at every threshold of `J = {1, …, k - 2}`. -/
theorem Near.round {N : Net n} {k : ℕ} {v : Fin n} {c : Cross n} (hc : c.OK N k) (hn : Near k v c) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 (k - 2)) : c.round j = v := by
  rw [Finset.mem_Icc] at hj
  have hs := hc.sum
  have hne := hc.ne
  unfold Cross.round Cross.pos
  rcases hn with ⟨rfl | rfl, hv⟩
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega)]

/-- **The junction estimate** (Sol's repair 3, including `y = 0`): against a window crossing `c'` at `v`, any
crossing `c` rounds apart at no more than `l1 / 2` of the thresholds `J`. -/
theorem junction {N : Net n} {k : ℕ} {v : Fin n} {c c' : Cross n} (hc : c.OK N k) (hc' : c'.OK N k)
    (hn : Near k v c') :
    2 * (((Finset.Icc 1 (k - 2)).filter fun j => c.round j ≠ c'.round j).card : ℤ) ≤ l1 c.x c'.x := by
  have hsub : ((Finset.Icc 1 (k - 2)).filter fun j => c.round j ≠ c'.round j) =
      (Finset.Icc 1 (k - 2)).filter fun j => c.round j ≠ v :=
    Finset.filter_congr fun j hj => by rw [hn.round hc' hj]
  rw [hsub]
  have hl := l1_ge_coord (hc.total.trans hc'.total.symm) v
  have hv := hn.2
  have hl0 : 0 ≤ l1 c.x c'.x := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs := hc.sum
  have hne := hc.ne
  have hp := hc.pos
  -- the count is at most `max 0 (k - 1 - c.x v)`
  have key : (((Finset.Icc 1 (k - 2)).filter fun j => c.round j ≠ v).card : ℤ) ≤ max 0 ((k : ℤ) - 1 - c.x v) := by
    by_cases h1 : v = c.e.1
    · subst h1
      have : ((Finset.Icc 1 (k - 2)).filter fun j => c.round j ≠ c.e.1) ⊆ Finset.Icc (max 1 (c.x c.e.1)) (k - 2) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_Icc, Cross.round, Cross.pos] at hj ⊢
        by_cases hjv : j < c.x c.e.1
        · rw [if_pos hjv] at hj; exact absurd rfl hj.2
        · omega
      have := Finset.card_le_card this
      rw [Nat.card_Icc] at this
      refine le_trans (Nat.cast_le.2 this) ?_
      omega
    · by_cases h2 : v = c.e.2
      · subst h2
        have : ((Finset.Icc 1 (k - 2)).filter fun j => c.round j ≠ c.e.2) =
            (Finset.Icc 1 (k - 2)).filter fun j => j < c.x c.e.1 := by
          refine Finset.filter_congr fun j _ => ?_
          simp only [Cross.round, Cross.pos]
          split_ifs with h
          · simp [h, hne]
          · simp [h]
        rw [this]
        refine le_trans (Nat.cast_le.2 window_count) ?_
        omega
      · have h0 : c.x v = 0 := by
          by_contra h0; rcases hc.supp v (Nat.pos_of_ne_zero h0) with h | h <;> simp_all
        have h3 := Finset.card_filter_le (Finset.Icc 1 (k - 2)) fun j => c.round j ≠ v
        rw [Nat.card_Icc] at h3
        refine le_trans (Nat.cast_le.2 h3) ?_
        rw [h0]; omega
  have hv' : (k : ℤ) - 1 ≤ c'.x v := by omega
  rcases le_total ((k : ℤ) - 1 - c.x v) 0 with h | h
  · rw [max_eq_left h] at key; linarith
  · rw [max_eq_right h] at key; push_cast at hl; linarith

/-- **Lemma 4(a).** Let every consecutive pair of `P` be a pair of the reduced outside word (dual adjacent, not a
return) or contain a window crossing at `v`. Then over `J = {1, …, k - 2}` the rounded loops' total length is at
most half the cyclic `l1` sum of `P`. -/
theorem lemma4a {N : Net n} {k : ℕ} {v : Fin n} {P : List (Cross n)} (hOK : ∀ c ∈ P, c.OK N k)
    (hP : ∀ p ∈ cyc P, (Adj N p.1 p.2 ∧ ¬ IsRet p.1 p.2) ∨ Near k v p.1 ∨ Near k v p.2) :
    2 * ((∑ j ∈ Finset.Icc 1 (k - 2), loopLen (P.map (Cross.round j)) : ℕ) : ℤ) ≤ cycSum l1 (P.map Cross.x) := by
  refine two_sum_loopLen_le _ P fun p hp => ?_
  have h1 := hOK _ (fst_mem_of_mem_cyc hp)
  have h2 := hOK _ (snd_mem_of_mem_cyc hp)
  rcases hP p hp with ⟨hA, hr⟩ | hn | hn
  · have hsub : ((Finset.Icc 1 (k - 2)).filter fun j => p.1.round j ≠ p.2.round j) ⊆
        (Finset.range k).filter fun j => p.1.round j ≠ p.2.round j := by
      intro j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]; omega
    rw [← round_pair h1 h2 hA hr]
    have := Finset.card_le_card hsub
    omega
  · rw [l1_comm]
    have := junction h2 h1 hn
    have hfe : ((Finset.Icc 1 (k - 2)).filter fun j => p.2.round j ≠ p.1.round j) =
        (Finset.Icc 1 (k - 2)).filter fun j => p.1.round j ≠ p.2.round j :=
      Finset.filter_congr fun j _ => ne_comm
    rwa [hfe] at this
  · exact junction h1 h2 hn

/-- **Lemma 4(b), the window side.** At every threshold of `J` a window rounds to a run of `v`. -/
theorem window_round {N : Net n} {k : ℕ} {v : Fin n} {X : List (Cross n)} (hOK : ∀ c ∈ X, c.OK N k)
    (hX : ∀ c ∈ X, Near k v c) {j : ℕ} (hj : j ∈ Finset.Icc 1 (k - 2)) :
    X.map (Cross.round j) = List.replicate X.length v := by
  rw [List.eq_replicate_iff]
  simp only [List.length_map, List.mem_map, true_and]
  rintro _ ⟨c, hc, rfl⟩
  exact (hX c hc).round (hOK c hc) hj

theorem ps_append {α : Type*} (d : α → α → ℤ) (s : α) (A : List α) (b : α) (B : List α) (t : α) :
    ps d s (A ++ b :: B) t = ps d s A b + ps d b B t := by
  induction A generalizing s with
  | nil => rfl
  | cons a A ih => simp only [List.cons_append, ps, ih]; ring

/-- The pause metric on vertices. -/
def ind {α : Type*} [DecidableEq α] (u v : α) : ℤ := if u = v then 0 else 1

theorem ind_tri {α : Type*} [DecidableEq α] (x y z : α) : ind x z ≤ ind x y + ind y z := by
  unfold ind; split_ifs <;> simp_all

theorem loopLen_eq {α : Type*} [DecidableEq α] (l : List α) : (loopLen l : ℤ) = cycSum ind l := by
  unfold loopLen cycSum ind
  rw [Nat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> simp

/-- **Lemma 4(b), both windows nonempty:** the rounded loop does not depend on the size of a nonempty window. -/
theorem loopLen_window {α : Type*} [DecidableEq α] (A : List α) (v : α) (m : ℕ) :
    loopLen (A ++ List.replicate (m + 1) v) = loopLen (A ++ [v]) := by
  have h : ∀ l : List α, (loopLen l : ℤ) = cycSum ind l := loopLen_eq
  have : (loopLen (A ++ List.replicate (m + 1) v) : ℤ) = loopLen (A ++ [v]) := by
    rw [h, h]
    cases A with
    | nil =>
      rw [List.nil_append, List.replicate_succ, List.nil_append, cycSum_cons, cycSum_cons]
      rw [show ps ind v (List.replicate m v) v = ps ind v (List.replicate m v ++ []) v by simp,
        ps_stutter (fun x => by simp [ind])]
    | cons a A' =>
      rw [List.cons_append, List.cons_append, cycSum_cons, cycSum_cons, List.replicate_succ,
        ps_append, ps_append]
      rw [show ps ind v (List.replicate m v) a = ps ind v (List.replicate m v ++ []) a by simp,
        ps_stutter (fun x => by simp [ind])]
  exact_mod_cast this

/-- **Lemma 4(b), one window empty:** the side without the window is no longer. -/
theorem loopLen_le_window {α : Type*} [DecidableEq α] (A X : List α) :
    loopLen A ≤ loopLen (A ++ X) := by
  have h : ∀ l : List α, (loopLen l : ℤ) = cycSum ind l := loopLen_eq
  have : (loopLen A : ℤ) ≤ loopLen (A ++ X) := by
    rw [h, h]
    exact cycSum_sublist ind_tri (fun x => by simp [ind]) (List.sublist_append_left A X)
  exact_mod_cast this

/-! ## Choice of threshold (step 5) -/

theorem exists_threshold (T : Finset ℕ) (f : ℕ → ℕ) {c L : ℕ} (hsum : ∑ j ∈ T, f j ≤ L)
    (hL : L < T.card * (c + 1)) : ∃ j ∈ T, f j ≤ c := by
  by_contra h
  push Not at h
  have := Finset.card_nsmul_le_sum T f (c + 1) fun j hj => h j hj
  rw [smul_eq_mul] at this
  change T.card * (c + 1) ≤ ∑ j ∈ T, f j at this
  omega

end Chambers.Lat
