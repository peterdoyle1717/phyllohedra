import Chambers.Hex.Lower.RingChainO244
import Chambers.Hex.Lower.MovieO243
import Chambers.Hex.Lower.EqualTargetSol242

/-!
# Item 399(a), OPUS: the carried loops of an LMovie, joined by `MLink`s (round 244, Opus seat)

`movie_chain`: for every LMovie with `lenP < 2 (k - 2ρ) (c + 1)` at every time, carried loops `L t` (`t ≤ T`), `(L t).X`
a ring of (so reduced from) the crossing word of `M.w t`, `L t` and `L (t + 1)` joined by a chain of
`MLink N c (fun z => M.kind t = some z)`, so a vertex constructor at `z` only where the step is a vertex move at `z`,
and `(L 0).X = (L 0).E = (L T).X = (L T).E = []`. `sweepout_chain`: the same from a hex sweepout with `maxLen < c + 1`.
-/

namespace Chambers.R244O

open Lat R242O R238 R243O

variable {n : ℕ} {N : Net n} {c : ℕ} {V : Fin n → Prop}

/-- The empty carried loop. -/
def CLoop.nil : CLoop N c := ⟨[], [], by intro p hp; simp [cyc] at hp, .nil, by simp [loopLen, cyc]⟩

theorem loopLen_sublist {α : Type*} [DecidableEq α] {l' l : List α} (h : l'.Sublist l) : loopLen l' ≤ loopLen l := by
  have := cycSum_sublist (d := ind) ind_tri (fun x => by simp [ind]) h
  rw [← loopLen_eq, ← loopLen_eq] at this; exact_mod_cast this

/-- **Lemma B as `MLink`s**: along a reduction `X → Y`, a carried loop on `X` is joined, both ways, to a carried loop
on `Y`, by `rot`s and `cancel`s (`uncancel`s back). `Y` may be empty. -/
theorem lemmaB2 {X Y : List (Cross n)} (h : Red X Y) (u : CLoop N c) (hu : u.X = X) :
    ∃ v : CLoop N c, v.X = Y ∧ MChain N c V u v ∧ MChain N c V v u := by
  induction h with
  | refl => exact ⟨u, hu, .refl, .refl⟩
  | @tail b b' _ hs ih =>
    obtain ⟨v, hv, h1, h2⟩ := ih
    cases hs with
    | rot l k =>
      have hlen : v.E.length = v.X.length := v.carried.length_eq.symm
      let w : CLoop N c := ⟨v.X.rotate k, v.E.rotate k, fun p hp => v.adj p (mem_cyc_rotate.1 hp),
        forall₂_rotate v.carried k, by rw [loopLen_rotate']; exact v.len⟩
      refine ⟨w, by simp [w, hv], h1.tail (.rot v w k rfl rfl),
        Relation.ReflTransGen.head (.rot w v (v.X.length - k % v.X.length) ?_ ?_) h2⟩
      · show v.X = (v.X.rotate k).rotate _; rw [rotate_back]
      · show v.E = (v.E.rotate k).rotate _; rw [← hlen, rotate_back]
    | cancel x x' B hr =>
      have hc := v.carried
      rw [hv] at hc
      obtain ⟨a, E1, -, hc1, hE1⟩ := List.forall₂_cons_left_iff.1 hc
      obtain ⟨b, EB, -, hcB, hE2⟩ := List.forall₂_cons_left_iff.1 hc1
      subst hE2
      have hlB : loopLen EB ≤ c :=
        le_trans (loopLen_sublist ((List.sublist_cons_self b EB).trans (List.sublist_cons_self a _)))
          (hE1 ▸ v.len)
      let w : CLoop N c := ⟨b', EB, cycAdj_cancel hr (hv ▸ v.adj), hcB, hlB⟩
      refine ⟨w, rfl, h1.tail (.cancel v w [] b' x x' hr [] EB a b rfl (by rw [hv]; rfl) (by rw [hE1]; rfl) rfl rfl),
        Relation.ReflTransGen.head
          (.uncancel w v [] b' x x' hr [] EB a b rfl rfl rfl (by rw [hv]; rfl) (by rw [hE1]; rfl)) h2⟩

theorem forall₂_rep {z : Fin n} : ∀ {S : List (Cross n)}, (∀ x ∈ S, z = x.e.1 ∨ z = x.e.2) →
    List.Forall₂ (fun x v => v = x.e.1 ∨ v = x.e.2) S (List.replicate S.length z)
  | [], _ => .nil
  | x :: S, h => .cons (h x (by simp)) (forall₂_rep (fun y hy => h y (by simp [hy])))

theorem loopLen_app_rep {A : List (Fin n)} {z : Fin n} (h : loopLen (A ++ [z]) ≤ c) :
    ∀ q, loopLen (A ++ List.replicate q z) ≤ c
  | 0 => by simpa using le_trans (loopLen_le_append A [z]) h
  | q + 1 => by rw [loopLen_rep]; exact h

/-- **The vertex move as `MLink`s**: ring loop to the loop `C'` rounded, `z` on the stretch (by `rot`s, `letters`,
`flip`s, the `screw` and `uncancel`s), one `vertex` at `z`, then `cancel`s, `rot`s, `letters`, `flip`s and the `screw`
to the ring loop after. -/
theorem vertex_chain (N : Net n) {k ρ c : ℕ} {V : Fin n → Prop} (hk : 1 ≤ k) (hρ : 1 ≤ ρ) (hρk : 2 * ρ < k)
    {F : Tri n} {A B B' C : List (PEnt n)} (hP : IsPoly N k F (A ++ B ++ C)) (hP' : IsPoly N k F (A ++ B' ++ C))
    (hface : lastF (lastF F A) B = lastF (lastF F A) B') {z : Fin n} (hz : V z)
    (hB : ∀ e ∈ B ++ B', k - ρ ≤ e.1 z)
    (hL : lenP (A ++ B ++ C) < 2 * ((k - 2 * ρ : ℕ) : ℤ) * (c + 1))
    (hL' : lenP (A ++ B' ++ C) < 2 * ((k - 2 * ρ : ℕ) : ℤ) * (c + 1))
    (u v : CLoop N c) (hu : IsRing (wordP N.faces k F (A ++ B ++ C)) u.X)
    (hv : IsRing (wordP N.faces k F (A ++ B' ++ C)) v.X) : MChain N c V u v := by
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
  obtain ⟨C', hred, hpath, -⟩ := exists_path_reduced_chain (wC ++ wA) (chC.append chA)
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
  by_cases hXX : wB = [] ∧ wB' = []
  · -- no crossing on either stretch: one word
    have e : wordP N.faces k F (A ++ B ++ C) = wordP N.faces k F (A ++ B' ++ C) := by
      rw [eW, eW', hXX.1, hXX.2]
    obtain ⟨j, hj⟩ := ring_unique hWok hu (by rw [e]; exact hv)
    exact rings_chain hv.2 hj u v rfl rfl
  obtain ⟨j, hjR, hz1⟩ : ∃ j ∈ JR k ρ, loopLen (C'.map (Cross.round j) ++ [z]) ≤ c := by
    by_cases hXb : wB = []
    · have hXb' : wB' ≠ [] := fun h => hXX ⟨hXb, h⟩
      obtain ⟨j, hj, hlen⟩ := split_given N hk hρ hP' rW' hpath nearB' hXb' hL'
      obtain ⟨q, hq⟩ : ∃ q, wB'.length = q + 1 := ⟨wB'.length - 1, by
        have := List.length_pos_of_ne_nil hXb'; omega⟩
      refine ⟨j, hj, ?_⟩
      rw [List.map_append, window_roundR okB' nearB' hj, hq, loopLen_rep] at hlen; exact hlen
    · obtain ⟨j, hj, hlen⟩ := split_given N hk hρ hP rW hpath nearB hXb hL
      obtain ⟨q, hq⟩ : ∃ q, wB.length = q + 1 := ⟨wB.length - 1, by
        have := List.length_pos_of_ne_nil hXb; omega⟩
      refine ⟨j, hj, ?_⟩
      rw [List.map_append, window_roundR okB nearB hj, hq, loopLen_rep] at hlen; exact hlen
  set L := C'.map (Cross.round j)
  let u0 : CLoop N c := ⟨C' ++ wB, L ++ List.replicate wB.length z, Red.cycAdj rW hAW,
    List.rel_append (carried_round j C') (forall₂_rep (fun x hx => (nearB x hx).1)), loopLen_app_rep hz1 _⟩
  let v0 : CLoop N c := ⟨C' ++ wB', L ++ List.replicate wB'.length z, Red.cycAdj rW' hAW',
    List.rel_append (carried_round j C') (forall₂_rep (fun x hx => (nearB' x hx).1)), loopLen_app_rep hz1 _⟩
  have lv : MLink N c V u0 v0 := by
    refine .vertex u0 v0 z hz C' wB wB' L ?_ rfl rfl rfl rfl
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · rcases (nearB x h).1 with h' | h' <;> [exact Or.inl h'.symm; exact Or.inr h'.symm]
    · rcases (nearB' x h).1 with h' | h' <;> [exact Or.inl h'.symm; exact Or.inr h'.symm]
  obtain ⟨R0, hR0⟩ := exists_ring (C' ++ wB) (fun x hx => hWok x (rW.mem x hx))
  obtain ⟨w0, hw0, -, b0⟩ := lemmaB2 (V := V) hR0.1 u0 rfl
  obtain ⟨j0, hj0⟩ := ring_unique hWok hu ⟨rW.trans hR0.1, hR0.2⟩
  have c1 := rings_chain (V := V) hR0.2 hj0 u w0 rfl hw0
  obtain ⟨R1, hR1⟩ := exists_ring (C' ++ wB') (fun x hx => hWok' x (rW'.mem x hx))
  obtain ⟨w1, hw1, f1, -⟩ := lemmaB2 (V := V) hR1.1 v0 rfl
  obtain ⟨j1, hj1⟩ := ring_unique hWok' ⟨rW'.trans hR1.1, hR1.2⟩ hv
  have c2 := rings_chain (V := V) hv.2 hj1 w1 v hw1 rfl
  exact c1.trans (b0.trans ((MChain.single lv).trans (f1.trans c2)))

/-- Carried loops on the rings of the polygons before and after one step of an LMovie are joined; a vertex
constructor only at the step's vertex. -/
theorem step_chain (N : Net n) {k ρ c : ℕ} (hρ : 1 ≤ ρ) (hρk : 2 * ρ < k) {κ : Option (Fin n)}
    {a b : LState n} (hs : LStep N k ρ κ a b) (ha : a.Ok N k) (hb : b.Ok N k)
    (hLa : lenP (a.2.1.map Prod.fst) < 2 * ((k - 2 * ρ : ℕ) : ℤ) * (c + 1))
    (hLb : lenP (b.2.1.map Prod.fst) < 2 * ((k - 2 * ρ : ℕ) : ℤ) * (c + 1))
    (u v : CLoop N c) (hu : IsRing (wordL N k a) u.X) (hv : IsRing (wordL N k b) v.X) :
    MChain N c (fun z => κ = some z) u v := by
  have hk : 1 ≤ k := by omega
  have hPa := ha.poly
  have hPb := hb.poly
  cases hs with
  | rot F e P Q =>
    simp only [wordL, List.map_cons, List.map_append, List.map_nil] at hu hv hPa hPb
    obtain ⟨j, hj⟩ := rot_rings N hk e.1 _ hPa hu hv
    exact rings_chain hv.2 hj u v rfl rfl
  | edge F A B B' C Q Q' u' v' hface huv hB hQ =>
    simp only [wordL, List.map_append] at hu hv hPa hPb hface
    have hB' : ∀ e ∈ B.map Prod.fst ++ B'.map Prod.fst, 0 < e.1 u' ∧ 0 < e.1 v' := by
      intro e he
      rw [← List.map_append] at he
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact hB e' he'
    obtain ⟨j, hj⟩ := edge_move_rings N hk hPa hPb hface huv hB' hu hv
    exact rings_chain hv.2 hj u v rfl rfl
  | vertex F A B B' C Q Q' z hface hB hQ =>
    simp only [wordL, List.map_append] at hu hv hPa hPb hface hLa hLb
    have hB' : ∀ e ∈ B.map Prod.fst ++ B'.map Prod.fst, k - ρ ≤ e.1 z := by
      intro e he
      rw [← List.map_append] at he
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact hB e' he'
    exact vertex_chain (V := fun z' => some z = some z') N hk hρ hρk hPa hPb hface rfl hB' hLa hLb u v hu hv

/-- Every short polygon has a carried loop on a ring of its word. -/
theorem exists_cloop (N : Net n) {k ρ c : ℕ} (hρk : 2 * ρ < k) {a : LState n} (ha : a.Ok N k)
    (hL : lenP (a.2.1.map Prod.fst) < 2 * ((k - 2 * ρ : ℕ) : ℤ) * (c + 1)) :
    ∃ u : CLoop N c, IsRing (wordL N k a) u.X := by
  have hk : 1 ≤ k := by omega
  have hL' : lenP (a.2.1.map Prod.fst) < 2 * k * (c + 1) := by
    have : ((k - 2 * ρ : ℕ) : ℤ) ≤ k := by omega
    nlinarith
  obtain ⟨R, hR, j, -, hj⟩ := exists_short_ringP N hk ha.poly hL'
  exact ⟨⟨R, R.map (Cross.round j), Red.cycAdj hR.1 (cycAdj_wordP N hk ha.poly), carried_round j R, hj⟩, hR⟩

/-- **Item 399(a), OPUS, for an LMovie.** -/
theorem movie_chain (N : Net n) {k ρ c : ℕ} (hρ : 1 ≤ ρ) (hρk : 2 * ρ < k) (M : LMovie N k ρ)
    (hshort : ∀ t ≤ M.T, lenP ((M.w t).2.1.map Prod.fst) < 2 * ((k - 2 * ρ : ℕ) : ℤ) * (c + 1)) :
    ∃ L : ℕ → CLoop N c,
      (∀ t ≤ M.T, IsRing (wordL N k (M.w t)) (L t).X) ∧
      (∀ t < M.T, MChain N c (fun z => M.kind t = some z) (L t) (L (t + 1))) ∧
      (L 0).X = [] ∧ (L 0).E = [] ∧ (L M.T).X = [] ∧ (L M.T).E = [] := by
  classical
  have hex : ∀ t, ∃ u : CLoop N c, t ≤ M.T → IsRing (wordL N k (M.w t)) u.X := by
    intro t
    by_cases ht : t ≤ M.T
    · obtain ⟨u, hu⟩ := exists_cloop N hρk (M.ok t ht) (hshort t ht); exact ⟨u, fun _ => hu⟩
    · exact ⟨CLoop.nil, fun h => absurd h ht⟩
  choose L hL using hex
  have nil_of : ∀ t ≤ M.T, wordL N k (M.w t) = [] → (L t).X = [] ∧ (L t).E = [] := by
    intro t ht h
    have h1 : (L t).X = [] := by have := (hL t ht).1; rw [h] at this; exact red_nil this
    refine ⟨h1, ?_⟩
    have := (L t).carried; rw [h1] at this; exact List.forall₂_nil_left_iff.1 this
  obtain ⟨a1, a2⟩ := nil_of 0 (Nat.zero_le _) M.start
  obtain ⟨b1, b2⟩ := nil_of M.T le_rfl M.stop
  refine ⟨L, hL, ?_, a1, a2, b1, b2⟩
  intro t ht
  exact step_chain N hρ hρk (M.step t ht) (M.ok t ht.le) (M.ok (t + 1) ht) (hshort t ht.le) (hshort (t + 1) ht)
    _ _ (hL t ht.le) (hL (t + 1) ht)

/-- Widening the vertices allowed to the vertex constructor. -/
theorem MLink.mono {V V' : Fin n → Prop} (hV : ∀ z, V z → V' z) {u v : CLoop N c} (h : MLink N c V u v) :
    MLink N c V' u v := by
  cases h with
  | rot k hX hE => exact .rot _ _ k hX hE
  | letters hX hE => exact .letters _ _ hX hE
  | flip hX i a hE => exact .flip _ _ hX i a hE
  | cancel A B p q hr EA EB a b hl hX hE hX' hE' => exact .cancel _ _ A B p q hr EA EB a b hl hX hE hX' hE'
  | uncancel A B p q hr EA EB a b hl hX hE hX' hE' => exact .uncancel _ _ A B p q hr EA EB a b hl hX hE hX' hE'
  | screw hd hdc W x y hx hy hW hX hE hE' => exact .screw _ _ hd hdc W x y hx hy hW hX hE hE'
  | vertex z hz C S S' EC hS hX hX' hE hE' => exact .vertex _ _ z (hV z hz) C S S' EC hS hX hX' hE hE'

theorem MChain.mono {V V' : Fin n → Prop} (hV : ∀ z, V z → V' z) {u v : CLoop N c} (h : MChain N c V u v) :
    MChain N c V' u v := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (hs.mono hV)

/-- Item 399(a)'s OPUS part, as one named statement (the shape of Sol's `MovieChainInput`). -/
def MovieMChains (N : Net n) : Prop :=
  ∀ (k ρ : ℕ) (M : LMovie N k ρ) (c : ℕ), 1 ≤ ρ → 2 * ρ < k →
    (∀ t ≤ M.T, lenP ((M.w t).2.1.map Prod.fst) < 2 * ((k - 2 * ρ : ℕ) : ℤ) * (c + 1)) →
    ∃ L : ℕ → CLoop N c,
      (∀ t ≤ M.T, IsRing (wordL N k (M.w t)) (L t).X) ∧
      (∀ t < M.T, MChain N c (fun z => M.kind t = some z) (L t) (L (t + 1))) ∧
      (L 0).X = [] ∧ (L 0).E = [] ∧ (L M.T).X = [] ∧ (L M.T).E = []

/-- **FINAL, item 399(a) OPUS, for every net.** -/
theorem movieMChains (N : Net n) : MovieMChains N :=
  fun _ _ M _ hρ hρk hshort => movie_chain N hρ hρk M hshort

/-- **FINAL, from a hex sweepout** of `maxLen < c + 1` (Theorem Q', `R242Sol.stmtQ`). -/
theorem sweepout_chain (N : Net n) (S : HexSweepout N) (c : ℕ) (hS : S.maxLen < ((c + 1 : ℕ) : ENNReal)) :
    ∃ k ρ : ℕ, 1 ≤ ρ ∧ 2 * ρ < k ∧ ∃ M : LMovie N k ρ, ∃ L : ℕ → CLoop N c,
      (∀ t ≤ M.T, IsRing (wordL N k (M.w t)) (L t).X) ∧
      (∀ t < M.T, MChain N c (fun z => M.kind t = some z) (L t) (L (t + 1))) ∧
      (L 0).X = [] ∧ (L 0).E = [] ∧ (L M.T).X = [] ∧ (L M.T).E = [] := by
  obtain ⟨k, ρ, hρ, hρk, M, hM⟩ := R242Sol.stmtQ N S (c + 1) hS
  refine ⟨k, ρ, hρ, hρk, M, movie_chain N hρ hρk M (fun t ht => ?_)⟩
  have := hM t ht
  push_cast at this
  exact this

end Chambers.R244O
