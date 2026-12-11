import Chambers.Hex.Lower.MoveO243

/-!
# The loops of an LMovie with short polygons (round 243, Opus seat): part (a) of item 398(c)

`movie_loops`: for an LMovie whose polygons all have `lenP < 2 (k - 2ρ) (c + 1)`, a loop `loop t` at every time
`t ≤ T`, GOOD for the crossing word of the polygon at `t` (length at most `c`; carried by a ring of that word, or
constant when the ring is empty), with `loop t` and `loop (t + 1)` JOINED (`Link` steps: bounded `JStep`s, the
screw, constant-to-constant), and `loop 0`, `loop T` constant.
-/

namespace Chambers.R243O

open Lat R242O

variable {n : ℕ}

/-- The crossing word of a labelled state. -/
def wordL (N : Net n) (k : ℕ) (a : LState n) : List (Cross n) := wordP N.faces k a.1 (a.2.1.map Prod.fst)

theorem vertex_join (N : Net n) {k ρ c : ℕ} (hk : 1 ≤ k) (hρ : 1 ≤ ρ) (hρk : 2 * ρ < k) {F : Tri n}
    {A B B' C : List (PEnt n)} (hP : IsPoly N k F (A ++ B ++ C)) (hP' : IsPoly N k F (A ++ B' ++ C))
    (hface : lastF (lastF F A) B = lastF (lastF F A) B') {z : Fin n} (hB : ∀ e ∈ B ++ B', k - ρ ≤ e.1 z)
    (hL : lenP (A ++ B ++ C) < 2 * ((k - 2 * ρ : ℕ) : ℤ) * (c + 1))
    (hL' : lenP (A ++ B' ++ C) < 2 * ((k - 2 * ρ : ℕ) : ℤ) * (c + 1)) {r r' : List (Fin n)}
    (hr : GoodFor c (wordP N.faces k F (A ++ B ++ C)) r) (hr' : GoodFor c (wordP N.faces k F (A ++ B' ++ C)) r') :
    Joined N c r r' := by
  by_cases hX : wordP N.faces k (lastF F A) B = []
  · by_cases hX' : wordP N.faces k (lastF F A) B' = []
    · have e : wordP N.faces k F (A ++ B ++ C) = wordP N.faces k F (A ++ B' ++ C) := by
        rw [wordP_stretch, wordP_stretch, hX, hX', hface]
      rw [e] at hr
      exact good_join_same N c (fun x hx => (wordP_OK N hk hP' x hx).ne) (cycAdj_wordP N hk hP') hr hr'
    · have hB' : ∀ e ∈ B' ++ B, k - ρ ≤ e.1 z := fun e he => hB e (by
        rcases List.mem_append.1 he with h | h
        · exact List.mem_append_right _ h
        · exact List.mem_append_left _ h)
      obtain ⟨lam, h1, h2⟩ := vertex_half N hk hρ hρk hP' hP hface.symm hB' hL' hX'
      exact (h2 r hr).symm.trans (h1 r' hr').symm
  · obtain ⟨lam, h1, h2⟩ := vertex_half N hk hρ hρk hP hP' hface hB hL hX
    exact (h1 r hr).trans (h2 r' hr')

/-- Good loops of the polygons before and after one step of an LMovie are joined. -/
theorem step_join (N : Net n) {k ρ c : ℕ} (hρ : 1 ≤ ρ) (hρk : 2 * ρ < k) {κ : Option (Fin n)} {a b : LState n}
    (hs : LStep N k ρ κ a b) (ha : a.Ok N k) (hb : b.Ok N k)
    (hLa : lenP (a.2.1.map Prod.fst) < 2 * ((k - 2 * ρ : ℕ) : ℤ) * (c + 1))
    (hLb : lenP (b.2.1.map Prod.fst) < 2 * ((k - 2 * ρ : ℕ) : ℤ) * (c + 1)) {r r' : List (Fin n)}
    (hr : GoodFor c (wordL N k a) r) (hr' : GoodFor c (wordL N k b) r') : Joined N c r r' := by
  have hk : 1 ≤ k := by omega
  have hPa := ha.poly
  have hPb := hb.poly
  have hW : ∀ x ∈ wordL N k a, x.e.1 ≠ x.e.2 := fun x hx => (wordP_OK N hk hPa x hx).ne
  cases hs with
  | rot F e P Q =>
    simp only [wordL, List.map_cons, List.map_append, List.map_nil] at hr hr' hPa hPb
    exact good_join N c (cycAdj_wordP N hk hPa) (fun R R' hR hR' => rot_rings N hk e.1 _ hPa hR hR') hr hr'
  | edge F A B B' C Q Q' u v hface huv hB hQ =>
    simp only [wordL, List.map_append] at hr hr' hPa hPb hface
    have hB' : ∀ e ∈ B.map Prod.fst ++ B'.map Prod.fst, 0 < e.1 u ∧ 0 < e.1 v := by
      intro e he
      rw [← List.map_append] at he
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact hB e' he'
    exact good_join N c (cycAdj_wordP N hk hPa)
      (fun R R' hR hR' => edge_move_rings N hk hPa hPb hface huv hB' hR hR') hr hr'
  | vertex F A B B' C Q Q' z hface hB hQ =>
    simp only [wordL, List.map_append] at hr hr' hPa hPb hface hLa hLb
    have hB' : ∀ e ∈ B.map Prod.fst ++ B'.map Prod.fst, k - ρ ≤ e.1 z := by
      intro e he
      rw [← List.map_append] at he
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact hB e' he'
    exact vertex_join N hk hρ hρk hPa hPb hface hB' hLa hLb hr hr'

/-- Every short polygon has a good loop. -/
theorem exists_good (N : Net n) {k ρ c : ℕ} (hρk : 2 * ρ < k) {a : LState n} (ha : a.Ok N k)
    (hL : lenP (a.2.1.map Prod.fst) < 2 * ((k - 2 * ρ : ℕ) : ℤ) * (c + 1)) : ∃ r, GoodFor c (wordL N k a) r := by
  have hk : 1 ≤ k := by omega
  have hL' : lenP (a.2.1.map Prod.fst) < 2 * k * (c + 1) := by
    have : ((k - 2 * ρ : ℕ) : ℤ) ≤ k := by omega
    nlinarith
  obtain ⟨R, hR, j, -, hj⟩ := exists_short_ringP N hk ha.poly hL'
  by_cases h0 : R = []
  · subst h0
    exact ⟨[a.1.1], by simp [loopLen, cyc], [], hR, Or.inl ⟨rfl, a.1.1, 0, rfl⟩⟩
  · exact ⟨R.map (Cross.round j), hj, R, hR, Or.inr ⟨h0, carried_round j R⟩⟩

theorem good_const {c : ℕ} {W : List (Cross n)} (hW : W = []) {r : List (Fin n)} (h : GoodFor c W r) :
    IsConst r := by
  obtain ⟨-, R, hR, h⟩ := h
  subst hW
  rcases h with ⟨-, h⟩ | ⟨hne, -⟩
  · exact h
  · exact absurd (red_nil hR.1) hne

/-- **Part (a), for an LMovie.** -/
theorem movie_loops (N : Net n) {k ρ c : ℕ} (hρ : 1 ≤ ρ) (hρk : 2 * ρ < k) (M : LMovie N k ρ)
    (hshort : ∀ t ≤ M.T, lenP ((M.w t).2.1.map Prod.fst) < 2 * ((k - 2 * ρ : ℕ) : ℤ) * (c + 1)) :
    ∃ loop : ℕ → List (Fin n),
      (∀ t ≤ M.T, GoodFor c (wordL N k (M.w t)) (loop t)) ∧
      (∀ t < M.T, Joined N c (loop t) (loop (t + 1))) ∧
      IsConst (loop 0) ∧ IsConst (loop M.T) := by
  classical
  have hex : ∀ t, ∃ r, t ≤ M.T → GoodFor c (wordL N k (M.w t)) r := by
    intro t
    by_cases ht : t ≤ M.T
    · obtain ⟨r, hr⟩ := exists_good N hρk (M.ok t ht) (hshort t ht); exact ⟨r, fun _ => hr⟩
    · exact ⟨[], fun h => absurd h ht⟩
  choose loop hloop using hex
  refine ⟨loop, hloop, ?_, ?_, ?_⟩
  · intro t ht
    exact step_join N hρ hρk (M.step t ht) (M.ok t ht.le) (M.ok (t + 1) ht) (hshort t ht.le) (hshort (t + 1) ht)
      (hloop t ht.le) (hloop (t + 1) ht)
  · exact good_const M.start (hloop 0 (Nat.zero_le _))
  · exact good_const M.stop (hloop M.T le_rfl)

end Chambers.R243O
