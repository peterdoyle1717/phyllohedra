import Chambers.Hex.Lower.LinkO243
import Chambers.Hex.Lower.EdgeMoveR242
import Chambers.Hex.Lower.LMovie240

/-!
# Good loops of a polygon, and the joining across each step of the LMovie (round 243, Opus seat)

A loop is GOOD for a crossing word `W` (at bound `c`) if it has length at most `c` and, for a ring `R` of `W`,
either `R` is empty and the loop is constant, or the loop is carried by `R`.
-/

namespace Chambers.R243O

open Lat R242O

variable {n : ℕ}

/-- A constant loop: one vertex, repeated. -/
def IsConst (r : List (Fin n)) : Prop := ∃ a k, r = List.replicate (k + 1) a

/-- A good loop of a crossing word. -/
def GoodFor (c : ℕ) (W : List (Cross n)) (r : List (Fin n)) : Prop :=
  loopLen r ≤ c ∧ ∃ R, IsRing W R ∧ ((R = [] ∧ IsConst r) ∨ (R ≠ [] ∧ Carried R r))

theorem near_of_adj (N : Net n) {u v : Fin n} (h : N.graph.Adj u v) : N.Near u v := by
  rw [Net.graph, edgeGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · exact Or.inr h
  · exact Or.inr (N.dirEdges_symm _ h)

/-- Constant loops are joined (the net is connected). -/
theorem const_joined (N : Net n) (c : ℕ) (a b : Fin n) (k k' : ℕ) :
    Joined N c (List.replicate (k + 1) a) (List.replicate (k' + 1) b) := by
  have hr := (SimpleGraph.reachable_iff_reflTransGen a b).1 (N.connected.preconnected a b)
  induction hr generalizing k' with
  | refl => exact .single (.const a a k k' (Or.inl rfl))
  | tail _ hab ih => exact (ih 0).tail (.const _ _ 0 k' (near_of_adj N hab))

theorem isConst_joined (N : Net n) (c : ℕ) {r r' : List (Fin n)} (h : IsConst r) (h' : IsConst r') :
    Joined N c r r' := by
  obtain ⟨a, k, rfl⟩ := h; obtain ⟨b, k', rfl⟩ := h'; exact const_joined N c a b k k'

theorem red_last_pair {X : List (Cross n)} (hne : X ≠ []) :
    ∀ {Y}, Red X Y → Y = [] → ∃ x x', Red X [x, x'] ∧ IsRet x x' := by
  intro Y h
  induction h with
  | refl => intro h; exact absurd h hne
  | @tail Y Z h1 hs ih =>
    intro hZ
    by_cases hY : Y = []
    · exact ih hY
    · cases hs with
      | rot l k => exact absurd (List.rotate_eq_nil_iff.1 hZ) hY
      | cancel x x' B hr => subst hZ; exact ⟨x, x', h1, hr⟩

/-- **Lemma B, to the empty word**: a carried loop of a nonempty word reducing to nothing is joined to a constant
loop. -/
theorem lemmaB_nil (N : Net n) (c : ℕ) {X : List (Cross n)} (hne : X ≠ []) (h : Red X []) (hA : CycAdj N X)
    {r : List (Fin n)} (hc : Carried X r) (hl : loopLen r ≤ c) : ∃ r', IsConst r' ∧ Joined N c r r' := by
  obtain ⟨x, x', h2, hret⟩ := red_last_pair hne h rfl
  obtain ⟨r1, hc1, hj, hl1⟩ := lemmaB N c h2 (by simp) hA hc hl
  have hA2 : CycAdj N [x, x'] := Red.cycAdj h2 hA
  obtain ⟨f, hf, hf1, -⟩ := hA2 (x, x') (mem_cyc_front x x' [])
  have cx := corner_of_mem_dirEdges hf1
  obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, r1 = [a, b] ∧ IsEnd x a ∧ IsEnd x b := by
    cases hc1 with
    | cons h1 h2 => cases h2 with
      | cons h3 h4 =>
        cases h4
        refine ⟨_, _, rfl, h1, ?_⟩
        unfold IsRet at hret
        rw [hret] at h3; rcases h3 with h3 | h3
        · exact Or.inr h3
        · exact Or.inl h3
  have ka : IsCorner f a := by rcases ha with rfl | rfl; exacts [cx.2, cx.1]
  have kb : IsCorner f b := by rcases hb with rfl | rfl; exacts [cx.2, cx.1]
  have j1 := joined_of_rtc hj hl
  have l1 : loopLen [a, b] ≤ c := le_trans hl1 hl
  refine ⟨List.replicate 3 a, ⟨a, 2, rfl⟩, j1.trans ?_⟩
  have l2 : loopLen [a, a, b] ≤ c := by
    have := loopLen_unpause ([] : List (Fin n)) [b] a; simp only [List.nil_append] at this; omega
  have l3 : loopLen [a, b, a] ≤ c := by
    have : loopLen [a, b, a] = loopLen [a, a, b] := loopLen_rotate' [a, a, b] 1
    omega
  refine Relation.ReflTransGen.head (.step (JStep.pause [] [b] a) l1 l2) ?_
  refine Relation.ReflTransGen.head (.step (JStep.rot [a, a, b] 1) l2 l3) ?_
  have l4 : loopLen [a, a, a] ≤ c := by simp [loopLen, cyc]
  exact .single (.step (JStep.change a b a a [] ⟨f, hf, ka, kb, ka⟩ ⟨f, hf, kb, ka, ka⟩ l4) l3 l4)

/-- Good loops of two words whose rings are rotations of one another are joined. -/
theorem good_join (N : Net n) (c : ℕ) {W W' : List (Cross n)} (hA : CycAdj N W)
    (hrel : ∀ R R', IsRing W R → IsRing W' R' → ∃ j, R'.map Cross.e = (R.map Cross.e).rotate j)
    {r r' : List (Fin n)} (h : GoodFor c W r) (h' : GoodFor c W' r') : Joined N c r r' := by
  obtain ⟨hl, R, hR, hr⟩ := h
  obtain ⟨hl', R', hR', hr'⟩ := h'
  obtain ⟨j, hj⟩ := hrel R R' hR hR'
  rcases hr with ⟨rfl, hc⟩ | ⟨hne, hc⟩
  · rcases hr' with ⟨-, hc'⟩ | ⟨hne', -⟩
    · exact isConst_joined N c hc hc'
    · exact absurd (by simpa using hj) hne'
  · rcases hr' with ⟨rfl, -⟩ | ⟨-, hc'⟩
    · exact absurd (by simpa using hj.symm : R = []) hne
    · exact ring_join_e N c hR.2 (Red.cycAdj hR.1 hA) hne hj hc hc' hl hl'

theorem good_join_same (N : Net n) (c : ℕ) {W : List (Cross n)} (hW : ∀ x ∈ W, x.e.1 ≠ x.e.2)
    (hA : CycAdj N W) {r r' : List (Fin n)} (h : GoodFor c W r) (h' : GoodFor c W r') : Joined N c r r' :=
  good_join N c hA (fun _ _ hR hR' => ring_unique hW hR hR') h h'

/-! ## Pieces of the vertex move -/

theorem loopLen_replicate {α : Type*} [DecidableEq α] (a : α) (k : ℕ) : loopLen (List.replicate k a) = 0 := by
  unfold loopLen
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  have h1 := List.eq_of_mem_replicate (fst_mem_of_mem_cyc hp)
  have h2 := List.eq_of_mem_replicate (snd_mem_of_mem_cyc hp)
  simp [h1, h2]

theorem unpause_rep (N : Net n) (c : ℕ) (A : List (Fin n)) (z : Fin n) :
    ∀ p, Relation.ReflTransGen (JStep N c) (A ++ List.replicate (p + 1) z) (A ++ [z])
  | 0 => .refl
  | p + 1 => by
    have := JStep.unpause (N := N) (c := c) A (List.replicate p z) z
    rw [show A ++ z :: z :: List.replicate p z = A ++ List.replicate (p + 1 + 1) z by simp [List.replicate_succ],
      show A ++ z :: List.replicate p z = A ++ List.replicate (p + 1) z by simp [List.replicate_succ]] at this
    exact .head this (unpause_rep N c A z p)

theorem loopLen_rep {α : Type*} [DecidableEq α] (A : List α) (z : α) :
    ∀ p, loopLen (A ++ List.replicate (p + 1) z) = loopLen (A ++ [z])
  | 0 => rfl
  | p + 1 => by
    have := loopLen_unpause A (List.replicate p z) z
    rw [show A ++ z :: z :: List.replicate p z = A ++ List.replicate (p + 1 + 1) z by simp [List.replicate_succ],
      show A ++ z :: List.replicate p z = A ++ List.replicate (p + 1) z by simp [List.replicate_succ]] at this
    rw [this, loopLen_rep A z p]

/-- Pauses at the end of a loop: joined. -/
theorem rep_joined (N : Net n) (c : ℕ) (A : List (Fin n)) (z : Fin n) (p q : ℕ)
    (hl : loopLen (A ++ [z]) ≤ c) :
    Joined N c (A ++ List.replicate (p + 1) z) (A ++ List.replicate (q + 1) z) :=
  (joined_of_rtc (unpause_rep N c A z p) (by rw [loopLen_rep]; exact hl)).trans
    (joined_of_rtc (unpause_rep N c A z q) (by rw [loopLen_rep]; exact hl)).symm

/-- **The vertex move with `S'` empty**: the pause at `z` is dropped inside one face. -/
theorem drop_z (N : Net n) (c : ℕ) {A : List (Fin n)} (hA : A ≠ []) {z : Fin n} {G : Tri n} (hG : G ∈ N.faces)
    (h1 : IsCorner G (A.head hA)) (h2 : IsCorner G (A.getLast hA)) (hz : IsCorner G z)
    (hl : loopLen (A ++ [z]) ≤ c) : Joined N c (A ++ [z]) A := by
  obtain ⟨A', rR, rfl⟩ : ∃ A' rR, A = A' ++ [rR] := by
    rcases List.eq_nil_or_concat A with h | ⟨A', rR, h⟩
    · exact absurd h hA
    · exact ⟨A', rR, by simpa using h⟩
  have hR : IsCorner G rR := by simpa using h2
  refine joined_of_rtc ?_ hl
  rcases A' with _ | ⟨r1, A''⟩
  · simp only [List.nil_append, List.cons_append] at h1 hl ⊢
    have l0 : loopLen [rR, rR, rR] ≤ c := by rw [show [rR, rR, rR] = List.replicate 3 rR from rfl, loopLen_replicate]; omega
    refine .head (JStep.pause [] [z] rR) ?_
    refine .head (JStep.rot _ 1) ?_
    refine .head (JStep.change rR z rR rR [] ⟨G, hG, hR, hz, hR⟩ ⟨G, hG, hz, hR, hR⟩ l0) ?_
    refine .head (JStep.unpause [] [rR] rR) ?_
    exact .single (JStep.unpause [] [] rR)
  · have h1' : IsCorner G r1 := by simpa using h1
    have e1 : ((r1 :: A'') ++ [rR] ++ [z]).rotate (A''.length + 1) = rR :: z :: r1 :: A'' := by
      rw [List.append_assoc, show A''.length + 1 = (r1 :: A'').length from rfl, List.rotate_append_length_eq]; rfl
    have l1 : loopLen (rR :: rR :: r1 :: A'') ≤ c := by
      have := loopLen_change_prev rR z r1 A''
      have e := loopLen_rotate' ((r1 :: A'') ++ [rR] ++ [z]) (A''.length + 1)
      rw [e1] at e; omega
    have e2 : (rR :: rR :: r1 :: A'').rotate 2 = (r1 :: A'') ++ rR :: rR :: [] := by
      rw [show rR :: rR :: r1 :: A'' = [rR, rR] ++ (r1 :: A'') from rfl, show 2 = [rR, rR].length from rfl,
        List.rotate_append_length_eq]
    refine .head (JStep.rot _ (A''.length + 1)) ?_
    rw [e1]
    refine .head (JStep.change rR z rR r1 A'' ⟨G, hG, hR, hz, hR⟩ ⟨G, hG, hz, h1', hR⟩ l1) ?_
    refine .head (JStep.rot _ 2) ?_
    rw [e2]
    exact .single (JStep.unpause (r1 :: A'') [] rR)

/-- A carried loop of a nonempty reduct `Y` of `W` is joined to a good loop of `W`. -/
theorem carried_to_good (N : Net n) (c : ℕ) {W Y : List (Cross n)} (hRed : Red W Y) (hA : CycAdj N W)
    (hW : ∀ x ∈ W, x.e.1 ≠ x.e.2) (hY : Y ≠ []) {r : List (Fin n)} (hc : Carried Y r) (hl : loopLen r ≤ c) :
    ∃ μ, GoodFor c W μ ∧ Joined N c r μ := by
  obtain ⟨R2, hR2⟩ := exists_ring Y (fun x hx => hW x (hRed.mem x hx))
  have hR : IsRing W R2 := ⟨hRed.trans hR2.1, hR2.2⟩
  have hAY := Red.cycAdj hRed hA
  by_cases h0 : R2 = []
  · subst h0
    obtain ⟨μ, hμ, hj⟩ := lemmaB_nil N c hY hR2.1 hAY hc hl
    refine ⟨μ, ⟨?_, [], hR, Or.inl ⟨rfl, hμ⟩⟩, hj⟩
    obtain ⟨a, k, rfl⟩ := hμ; rw [loopLen_replicate]; omega
  · obtain ⟨μ, hμ, hj, hlμ⟩ := lemmaB N c hR2.1 h0 hAY hc hl
    exact ⟨μ, ⟨le_trans hlμ hl, R2, hR, Or.inr ⟨h0, hμ⟩⟩, joined_of_rtc hj hl⟩

theorem exists_path_reduced_chain {N : Net n} (C : List (Cross n)) :
    ∀ {H G : Tri n}, Chain N H C G →
    ∃ C', (∀ X, Red (C ++ X) (C' ++ X)) ∧ (∀ p ∈ C'.zip C'.tail, ¬ IsRet p.1 p.2) ∧ Chain N H C' G := by
  induction C using (measure List.length).wf.induction with
  | _ C ih =>
    intro H G hch
    by_cases h : ∃ p ∈ C.zip C.tail, IsRet p.1 p.2
    · obtain ⟨p, hp, hr⟩ := h
      obtain ⟨A, B, rfl⟩ := mem_zip_tail_iff hp
      obtain ⟨C', h1, h2, h3⟩ := ih (A ++ B) (by show (A ++ B).length < (A ++ p.1 :: p.2 :: B).length; simp)
        (Chain.cancel_mid hr A hch)
      refine ⟨C', fun X => ?_, h2, h3⟩
      have : Red ((A ++ p.1 :: p.2 :: B) ++ X) ((A ++ B) ++ X) := by
        simpa using red_cancel_mid (A := A) (B := B ++ X) hr
      exact this.trans (h1 X)
    · push Not at h
      exact ⟨C, fun X => Relation.ReflTransGen.refl, h, hch⟩

/-- `exists_short_round_splitP`, restated with the path-reduced `C'` given. -/
theorem split_given (N : Net n) {k ρ c : ℕ} (hk : 1 ≤ k) (hρ : 1 ≤ ρ) {F : Tri n}
    {P : List (PEnt n)} (hP : IsPoly N k F P) {v : Fin n} {C' X : List (Cross n)}
    (hP' : Red (wordP N.faces k F P) (C' ++ X)) (h2 : ∀ p ∈ C'.zip C'.tail, ¬ IsRet p.1 p.2)
    (hX : ∀ c ∈ X, NearR k ρ v c) (hXne : X ≠ [])
    (hL : lenP P < 2 * ((k - 2 * ρ : ℕ) : ℤ) * (c + 1)) :
    ∃ j ∈ JR k ρ, loopLen ((C' ++ X).map (Cross.round j)) ≤ c := by
  have hOK : ∀ c ∈ C' ++ X, c.OK N k := fun c hc => wordP_OK N hk hP c (hP'.mem c hc)
  have hadj := Red.cycAdj hP' (cycAdj_wordP N hk hP)
  have hpairs : ∀ p ∈ cyc (C' ++ X), (Adj N p.1 p.2 ∧ ¬ IsRet p.1 p.2) ∨ NearR k ρ v p.1 ∨ NearR k ρ v p.2 := by
    intro p hp
    have hA := hadj p hp
    obtain ⟨a, r, har⟩ : ∃ a r, C' ++ X = a :: r := by
      cases h : C' ++ X with
      | nil => exact absurd (List.append_eq_nil_iff.1 h).2 hXne
      | cons a r => exact ⟨a, r, rfl⟩
    have hp' := hp
    rw [har, cyc_cons] at hp'
    rcases mem_zip_snoc a r a p hp' with hp' | rfl
    · have : p ∈ (C' ++ X).zip (C' ++ X).tail := by rw [har]; simpa using hp'
      rcases mem_zip_tail_append C' X p this with h | h | h
      · exact Or.inl ⟨hA, h2 p h⟩
      · exact Or.inr (Or.inl (hX _ h))
      · exact Or.inr (Or.inr (hX _ h))
    · have hlast : (a :: r).getLast (List.cons_ne_nil a r) ∈ X := by
        have e : (a :: r).getLast (List.cons_ne_nil a r) =
            (C' ++ X).getLast (by rw [har]; exact List.cons_ne_nil a r) := by
          congr 1; rw [har]
        rw [e, List.getLast_append_of_ne_nil _ hXne]
        exact List.getLast_mem hXne
      exact Or.inr (Or.inl (hX _ hlast))
  have h4 := lemma4aR hρ hOK hpairs
  have h5 := hP'.cycSum_le l1_triangle l1_self Cross.x
  have h6 := cycSum_wordP_le N.faces k F P
  obtain ⟨j, hj, hjc⟩ := exists_threshold (JR k ρ) (fun j => loopLen ((C' ++ X).map (Cross.round j)))
    (L := ∑ j ∈ JR k ρ, loopLen ((C' ++ X).map (Cross.round j))) le_rfl (by
      rw [card_JR k ρ hρ]
      have : ((∑ j ∈ JR k ρ, loopLen ((C' ++ X).map (Cross.round j)) : ℕ) : ℤ) < ((k - 2 * ρ : ℕ) : ℤ) * (c + 1) := by
        linarith
      exact_mod_cast this)
  exact ⟨j, hj, hjc⟩

theorem carried_round (j : ℕ) (X : List (Cross n)) : Carried X (X.map (Cross.round j)) := by
  unfold Carried
  rw [List.forall₂_map_right_iff]
  apply List.forall₂_same.2
  intro x _
  unfold Cross.round; split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem chain_nil_eq {N : Net n} {F H : Tri n} (h : Chain N F [] H) : F = H := by
  cases h; rfl

theorem loopLen_le_append {α : Type*} [DecidableEq α] (A B : List α) : loopLen A ≤ loopLen (A ++ B) := by
  have := cycSum_sublist (d := ind) ind_tri (fun x => by simp [ind]) (List.sublist_append_left A B)
  rw [← loopLen_eq, ← loopLen_eq] at this; exact_mod_cast this

/-- **The vertex move, one side.** If the stretch `B` crosses some edge, the rounded loop of the split joins every
good loop before the move to every good loop after it. -/
theorem vertex_half (N : Net n) {k ρ c : ℕ} (hk : 1 ≤ k) (hρ : 1 ≤ ρ) (hρk : 2 * ρ < k) {F : Tri n}
    {A B B' C : List (PEnt n)} (hP : IsPoly N k F (A ++ B ++ C)) (hP' : IsPoly N k F (A ++ B' ++ C))
    (hface : lastF (lastF F A) B = lastF (lastF F A) B') {z : Fin n} (hB : ∀ e ∈ B ++ B', k - ρ ≤ e.1 z)
    (hL : lenP (A ++ B ++ C) < 2 * ((k - 2 * ρ : ℕ) : ℤ) * (c + 1))
    (hX : wordP N.faces k (lastF F A) B ≠ []) :
    ∃ lam, (∀ r, GoodFor c (wordP N.faces k F (A ++ B ++ C)) r → Joined N c r lam) ∧
      (∀ r', GoodFor c (wordP N.faces k F (A ++ B' ++ C)) r' → Joined N c lam r') := by
  have eW : wordP N.faces k F (A ++ B ++ C) =
      wordP N.faces k F A ++ wordP N.faces k (lastF F A) B ++ wordP N.faces k (lastF (lastF F A) B) C :=
    wordP_stretch _ _ _ _ _ _
  have eW' : wordP N.faces k F (A ++ B' ++ C) =
      wordP N.faces k F A ++ wordP N.faces k (lastF F A) B' ++ wordP N.faces k (lastF (lastF F A) B) C := by
    rw [wordP_stretch, ← hface]
  obtain ⟨hGm, chB, okB⟩ := stretch_chain N hk hP
  obtain ⟨-, chB', okB'⟩ := stretch_chain N hk hP'
  rw [← hface] at chB'
  set G := lastF F A with hG
  set H := lastF G B with hH
  set wA := wordP N.faces k F A
  set wB := wordP N.faces k G B
  set wB' := wordP N.faces k G B'
  set wC := wordP N.faces k H C
  have hρk' : ρ < k := by omega
  have nearB : ∀ x ∈ wB, NearR k ρ z x :=
    stretch_near hρk' (fun e he => hB e (List.mem_append_left _ he)) okB
  have nearB' : ∀ x ∈ wB', NearR k ρ z x :=
    stretch_near hρk' (fun e he => hB e (List.mem_append_right _ he)) okB'
  -- the chain `wC ++ wA`, from `H` to `G`
  obtain ⟨fAB, fC⟩ := (fits_append F (A ++ B) C).1 hP.fits
  obtain ⟨fA, -⟩ := (fits_append F A B).1 fAB
  have hHm : H ∈ N.faces := by
    have := lastF_mem (A ++ B) F hP.face fAB; rwa [lastF_append] at this
  rw [lastF_append] at fC
  have hclosed : lastF H C = F := by
    have := hP.closed; rwa [lastF_append, lastF_append] at this
  have chC := (chain_wordP N hk C H hHm fC).1
  rw [hclosed] at chC
  have chA := (chain_wordP N hk A F hP.face fA).1
  obtain ⟨C', hred, hpath, hch⟩ := exists_path_reduced_chain (wC ++ wA) (chC.append chA)
  have rW : Red (wordP N.faces k F (A ++ B ++ C)) (C' ++ wB) := by
    rw [eW]
    have := red_append_swap (wA ++ wB) wC
    rw [show wC ++ (wA ++ wB) = (wC ++ wA) ++ wB by simp] at this
    exact this.trans (hred wB)
  have rW' : Red (wordP N.faces k F (A ++ B' ++ C)) (C' ++ wB') := by
    rw [eW']
    have := red_append_swap (wA ++ wB') wC
    rw [show wC ++ (wA ++ wB') = (wC ++ wA) ++ wB' by simp] at this
    exact this.trans (hred wB')
  have hWok : ∀ x ∈ wordP N.faces k F (A ++ B ++ C), x.e.1 ≠ x.e.2 := fun x hx => (wordP_OK N hk hP x hx).ne
  have hWok' : ∀ x ∈ wordP N.faces k F (A ++ B' ++ C), x.e.1 ≠ x.e.2 :=
    fun x hx => (wordP_OK N hk hP' x hx).ne
  have hAW := cycAdj_wordP N hk hP
  have hAW' := cycAdj_wordP N hk hP'
  obtain ⟨j, hj, hlen⟩ := split_given N hk hρ hP rW hpath nearB hX hL
  set lam := (C' ++ wB).map (Cross.round j) with hlam
  have hYne : C' ++ wB ≠ [] := by simp [hX]
  refine ⟨lam, ?_, ?_⟩
  · intro r hr
    obtain ⟨μ, hμ, hj'⟩ := carried_to_good N c rW hAW hWok hYne (carried_round j _) hlen
    exact (good_join_same N c hWok hAW hr hμ).trans hj'.symm
  · intro r' hr'
    -- the shape of `lam`: `C'` rounded, then pauses at `z`
    obtain ⟨p, hp⟩ : ∃ p, wB.length = p + 1 := ⟨wB.length - 1, by
      have := List.length_pos_of_ne_nil hX; omega⟩
    have hwin : lam = C'.map (Cross.round j) ++ List.replicate (p + 1) z := by
      rw [hlam, List.map_append, window_roundR okB nearB hj, hp]
    have hz1 : loopLen (C'.map (Cross.round j) ++ [z]) ≤ c := by
      rw [← loopLen_rep _ z p, ← hwin]; exact hlen
    by_cases hX' : wB' = []
    · have hGH : G = H := by
        have := chB'; rw [hX'] at this; exact chain_nil_eq this
      have rW'' : Red (wordP N.faces k F (A ++ B' ++ C)) C' := by simpa [hX'] using rW'
      by_cases hC : C' = []
      · -- both sides constant
        have hg : GoodFor c (wordP N.faces k F (A ++ B' ++ C)) lam := by
          refine ⟨by rw [hwin, hC]; simp [loopLen_replicate], [], ⟨by simpa [hC] using rW'', ?_⟩,
            Or.inl ⟨rfl, z, p, by rw [hwin, hC]; simp⟩⟩
          intro q hq; simp [cyc] at hq
        exact good_join_same N c hWok' hAW' hg hr'
      · -- drop the pauses at `z`, inside the face `G`
        have hCm : C'.map (Cross.round j) ≠ [] := by simpa using hC
        rw [← hGH] at hch
        obtain ⟨x1, wB1, hx1⟩ := List.exists_cons_of_ne_nil hX
        have kz : IsCorner G z := by
          have hm := (Chain.head_mem (hx1 ▸ chB)).2
          have cn := corner_of_mem_dirEdges hm
          rcases (nearB x1 (by rw [hx1]; simp)).1 with h | h <;> rw [h]
          exacts [cn.1, cn.2]
        have k1 : IsCorner G ((C'.map (Cross.round j)).head hCm) := by
          obtain ⟨c1, C1, rfl⟩ := List.exists_cons_of_ne_nil hC
          have cn := corner_of_mem_dirEdges (Chain.head_mem hch).2
          simp only [List.map_cons, List.head_cons, Cross.round]
          split; exacts [cn.1, cn.2]
        have k2 : IsCorner G ((C'.map (Cross.round j)).getLast hCm) := by
          rw [List.getLast_map]
          have cn := corner_of_mem_dirEdges (Chain.last_mem hch hC).2
          simp only [Cross.round, Prod.fst_swap, Prod.snd_swap] at cn ⊢
          split; exacts [cn.2, cn.1]
        have jd := drop_z N c hCm hGm k1 k2 kz hz1
        have hl' : loopLen (C'.map (Cross.round j)) ≤ c := le_trans (loopLen_le_append _ _) hz1
        obtain ⟨μ, hμ, hj'⟩ := carried_to_good N c rW'' hAW' hWok' hC (carried_round j _) hl'
        rw [hwin]
        refine ((rep_joined N c _ z p 0 hz1).trans jd).trans (hj'.trans ?_)
        exact good_join_same N c hWok' hAW' hμ hr'
    · obtain ⟨q, hq⟩ : ∃ q, wB'.length = q + 1 := ⟨wB'.length - 1, by
        have := List.length_pos_of_ne_nil hX'; omega⟩
      have hwin' : (C' ++ wB').map (Cross.round j) = C'.map (Cross.round j) ++ List.replicate (q + 1) z := by
        rw [List.map_append, window_roundR okB' nearB' hj, hq]
      have hl' : loopLen ((C' ++ wB').map (Cross.round j)) ≤ c := by rw [hwin', loopLen_rep]; exact hz1
      obtain ⟨μ, hμ, hj'⟩ := carried_to_good N c rW' hAW' hWok' (by simp [hX']) (carried_round j _) hl'
      rw [hwin]
      refine (rep_joined N c _ z p q hz1).trans ?_
      rw [← hwin']
      exact hj'.trans (good_join_same N c hWok' hAW' hμ hr')

end Chambers.R243O
