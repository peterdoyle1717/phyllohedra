import Chambers.Hex.Lower.Move239
import Chambers.SixNet.Lower

/-!
# Theorem P from part 3 (item 394(b) parts 3–4 and (c); round 239, Opus seat)

Part 3 enters as the hypothesis `Part3 N k`, in the form asked of Sol: for every crossing word `X` with `CycAdj`
and `OK` crossings, every potential `λ` of its net crossings and every choice of ends `E` (one end of each crossing),
the loop `E` is a row, with a winding `Q` whose value at every face at a vertex `v` off `E` is `λ v`.

A *polygon movie* (`PMovie`) runs through closed polygons over `k`; consecutive ones differ by a rotation, an edge
move or a vertex move at `z` (every point of either stretch with `z`-weight at least `k - ρ`); the first and last
words are empty (constant polygons with a constant face give the empty word). Part 6 enters as the hypothesis `hend`:
every tracked potential (`Track`: `0` at the start; at each step a potential of the new word, equal to the old one
off the vertex of a vertex move) is at the end a nonzero constant.

**Theorem P** (`theoremP`, PROVED from these two hypotheses): on a 6-net, if every polygon of the movie has `l1`
length below `2 (k - 2ρ) m`, then `¬ (m ≤ balLen N)`.
-/

namespace Chambers.Lat

variable {n : ℕ}

open Chambers.Net

/-- **The levels of the loops of a word**, as a statement; proved for every net and `k` (`R240Sol.part3`). -/
def Part3 (N : Net n) (k : ℕ) : Prop :=
  ∀ X : List (Cross n), CycAdj N X → (∀ c ∈ X, c.OK N k) → ∀ lam : Fin n → ℤ, IsPot N X lam →
    ∀ E : List (Fin n), List.Forall₂ (fun c r => r = c.e.1 ∨ r = c.e.2) X E →
      N.IsRow (fun i : Fin E.length => E.get i) ∧
      ∃ Q : Tri n → ℤ, N.IsWinding (fun i : Fin E.length => E.get i) Q ∧
        ∀ v, v ∉ E → ∀ f ∈ N.faces, v ∈ f.verts → Q f = lam v

theorem cyc_eq_ofFn {α : Type*} (E : List α) :
    cyc E = List.ofFn fun i : Fin E.length => (E.get i, E.get (next i)) := by
  rw [cyc_eq_zip]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_zip, List.getElem_ofFn, List.get_eq_getElem, next, List.getElem_rotate]

theorem rowLen_get {E : List (Fin n)} : Net.rowLen (fun i : Fin E.length => E.get i) = loopLen E := by
  unfold Net.rowLen loopLen
  rw [cyc_eq_ofFn, List.map_ofFn, List.sum_ofFn, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> simp_all

/-- The vertices off `E` at the level `ℓ` of `λ`. -/
def heavy (E : List (Fin n)) (lam : Fin n → ℤ) (ℓ : ℤ) : Finset (Fin n) :=
  Finset.univ.filter fun v => v ∉ E ∧ lam v = ℓ

theorem levelSet_eq (N : Net n) {E : List (Fin n)} {Q : Tri n → ℤ} {lam : Fin n → ℤ}
    (hQ : ∀ v, v ∉ E → ∀ f ∈ N.faces, v ∈ f.verts → Q f = lam v) (ℓ : ℤ) :
    N.levelSet (fun i : Fin E.length => E.get i) Q ℓ = heavy E lam ℓ := by
  ext v
  have hm : (∀ i : Fin E.length, E.get i ≠ v) ↔ v ∉ E := by
    rw [List.mem_iff_get]; push Not; rfl
  simp only [Net.levelSet, heavy, Finset.mem_filter, Finset.mem_univ, true_and, hm]
  constructor
  · rintro ⟨hv, hf⟩
    obtain ⟨f, hf1, hf2⟩ := N.exists_face_of_vertex v
    exact ⟨hv, (hQ v hv f hf1 hf2).symm.trans (hf f hf1 hf2)⟩
  · rintro ⟨hv, rfl⟩
    exact ⟨hv, fun f hf1 hf2 => hQ v hv f hf1 hf2⟩

theorem balLen_le {N : Net n} {c : ℕ} {r : Fin c → Fin n} (hb : N.Balanced r) :
    N.balLen ≤ (Net.rowLen r : ℕ∞) :=
  iInf₂_le (Net.rowLen r) ⟨c, r, hb, rfl⟩

/-- A short loop of the word `W`: a rounding of a word that `W` reduces to, of fewer than `m` moves. -/
def Short (W : List (Cross n)) (m : ℕ) (E : List (Fin n)) : Prop :=
  ∃ X j, Red W X ∧ E = X.map (Cross.round j) ∧ loopLen E < m

/-- **Part 3 ⇒ every short loop has a heavy level** (when `m ≤ balLen`). -/
theorem short_heavy {N : Net n} {k m : ℕ} (h3 : Part3 N k) (hm : (m : ℕ∞) ≤ N.balLen) {W : List (Cross n)}
    (hA : CycAdj N W) (hOK : ∀ c ∈ W, c.OK N k) {lam : Fin n → ℤ} (hpot : IsPot N W lam) {E : List (Fin n)}
    (hS : Short W m E) : ∃ ℓ, 7 ≤ ∑ v ∈ heavy E lam ℓ, N.deficit v := by
  obtain ⟨X, j, hX, rfl, hlen⟩ := hS
  have hF : List.Forall₂ (fun c r => r = c.e.1 ∨ r = c.e.2) X (X.map (Cross.round j)) := by
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    intro c _
    unfold Cross.round; split_ifs <;> simp
  obtain ⟨hrow, Q, hQ, hlev⟩ :=
    h3 X (hX.cycAdj hA) (fun c hc => hOK c (hX.mem c hc)) lam (isPot_red hX hpot) _ hF
  by_contra hno
  push Not at hno
  have hb : N.Balanced (fun i : Fin (X.map (Cross.round j)).length => (X.map (Cross.round j)).get i) :=
    ⟨hrow, Q, hQ, fun ℓ => by rw [levelSet_eq N hlev]; have := hno ℓ; omega⟩
  have h1 := hm.trans (balLen_le hb)
  rw [rowLen_get] at h1
  have h2 : m ≤ loopLen (X.map (Cross.round j)) := by exact_mod_cast h1
  omega

theorem heavy_nonempty {N : Net n} {E : List (Fin n)} {lam : Fin n → ℤ} {ℓ : ℤ}
    (h : 7 ≤ ∑ v ∈ heavy E lam ℓ, N.deficit v) : ∃ v, v ∉ E ∧ lam v = ℓ := by
  by_contra hne
  push Not at hne
  have : heavy E lam ℓ = ∅ := by
    ext v; simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun ⟨h1, h2⟩ => hne v h1 h2
  rw [this, Finset.sum_empty] at h
  omega

theorem heavy_meet {N : Net n} (h6 : N.SixNet) {E E' : List (Fin n)} {lam lam' : Fin n → ℤ} {ℓ ℓ' : ℤ}
    (h : 7 ≤ ∑ v ∈ heavy E lam ℓ, N.deficit v) (h' : 7 ≤ ∑ v ∈ heavy E' lam' ℓ', N.deficit v) :
    ∃ u, u ∉ E ∧ lam u = ℓ ∧ u ∉ E' ∧ lam' u = ℓ' := by
  obtain ⟨u, hu⟩ := N.inter_nonempty h6 h h'
  simp only [heavy, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  exact ⟨u, hu.1.1, hu.1.2, hu.2.1, hu.2.2⟩

/-- Every short loop's heavy level is `0`. -/
def HeavyZero (N : Net n) (W : List (Cross n)) (m : ℕ) (lam : Fin n → ℤ) : Prop :=
  ∀ E, Short W m E → ∀ ℓ, 7 ≤ ∑ v ∈ heavy E lam ℓ, N.deficit v → ℓ = 0

/-! ## Polygon movies -/

/-- A step of a polygon movie: a rotation, an edge move (kind `none`), or a vertex move at `z` (kind `some z`). -/
inductive PStep (k ρ : ℕ) : Option (Fin n) → (Tri n × List (PEnt n)) → (Tri n × List (PEnt n)) → Prop
  | rot (F : Tri n) (e : PEnt n) (P : List (PEnt n)) : PStep k ρ none (F, e :: P) (e.2, P ++ [e])
  | edge (F : Tri n) (A B B' C : List (PEnt n)) (u v : Fin n)
      (hface : lastF (lastF F A) B = lastF (lastF F A) B') (huv : u ≠ v)
      (hB : ∀ e ∈ B ++ B', 0 < e.1 u ∧ 0 < e.1 v) : PStep k ρ none (F, A ++ B ++ C) (F, A ++ B' ++ C)
  | vertex (F : Tri n) (A B B' C : List (PEnt n)) (z : Fin n)
      (hface : lastF (lastF F A) B = lastF (lastF F A) B')
      (hB : ∀ e ∈ B ++ B', k - ρ ≤ e.1 z) : PStep k ρ (some z) (F, A ++ B ++ C) (F, A ++ B' ++ C)

/-- A polygon movie over `k`, from an empty word to an empty word. -/
structure PMovie (N : Net n) (k ρ : ℕ) where
  T : ℕ
  w : ℕ → Tri n × List (PEnt n)
  kind : ℕ → Option (Fin n)
  poly : ∀ t ≤ T, IsPoly N k (w t).1 (w t).2
  step : ∀ t < T, PStep k ρ (kind t) (w t) (w (t + 1))
  start : wordP N.faces k (w 0).1 (w 0).2 = []
  stop : wordP N.faces k (w T).1 (w T).2 = []

/-- The word of a polygon (face, entries). -/
abbrev wordOf (N : Net n) (k : ℕ) (a : Tri n × List (PEnt n)) : List (Cross n) := wordP N.faces k a.1 a.2

/-- The tracked potentials of a movie. -/
def PMovie.Track {N : Net n} {k ρ : ℕ} (M : PMovie N k ρ) (lam : ℕ → Fin n → ℤ) : Prop :=
  lam 0 = 0 ∧ ∀ t < M.T, IsPot N (wordOf N k (M.w (t + 1))) (lam (t + 1)) ∧
    ∀ u, M.kind t ≠ some u → lam (t + 1) u = lam t u

section Core

variable {N : Net n} {k ρ m : ℕ}

theorem lenP_nonneg (P : List (PEnt n)) : 0 ≤ lenP P := by
  unfold lenP cycSum
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- 2(i) in the form used: a polygon of `l1` length below `2 k m` has a short loop. -/
theorem exists_short (hk : 1 ≤ k) {a : Tri n × List (PEnt n)} (ha : IsPoly N k a.1 a.2)
    (hl : lenP a.2 < 2 * (k : ℤ) * m) : ∃ E, Short (wordOf N k a) m E := by
  have hm : 1 ≤ m := by
    by_contra h
    have : m = 0 := by omega
    subst this
    have := lenP_nonneg a.2
    simp at hl; linarith
  obtain ⟨R, hR, j, -, hj⟩ := exists_short_ringP N (c := m - 1) hk ha (by
    have : ((m - 1 : ℕ) : ℤ) + 1 = m := by push_cast [Nat.cast_sub hm]; ring
    rw [this]; exact hl)
  exact ⟨_, R, j, hR.1, rfl, by omega⟩

/-- The heavy level survives a step that keeps the potential. -/
theorem heavyZero_same (h6 : N.SixNet) (h3 : Part3 N k) (hm : (m : ℕ∞) ≤ N.balLen) {W W' : List (Cross n)}
    (hA : CycAdj N W) (hOK : ∀ c ∈ W, c.OK N k) {lam : Fin n → ℤ} (hpot : IsPot N W lam)
    (hE : ∃ E, Short W m E)
    (hz : HeavyZero N W m lam) : HeavyZero N W' m lam := by
  intro E' hS' ℓ' hℓ'
  obtain ⟨E, hS⟩ := hE
  obtain ⟨ℓ, hℓ⟩ := short_heavy h3 hm hA hOK hpot hS
  obtain ⟨u, -, h1, -, h2⟩ := heavy_meet h6 hℓ hℓ'
  rw [← h2, h1]; exact hz E hS ℓ hℓ

/-- One step of the movie keeps the heavy level `0`. -/
theorem step_core (h6 : N.SixNet) (h3 : Part3 N k) (hm : (m : ℕ∞) ≤ N.balLen) (hk : 1 ≤ k) (hρ : 1 ≤ ρ)
    (hρk : 2 * ρ < k) {κ : Option (Fin n)} {a b : Tri n × List (PEnt n)} (hs : PStep k ρ κ a b)
    (ha : IsPoly N k a.1 a.2) (hb : IsPoly N k b.1 b.2)
    (hla : lenP a.2 < 2 * ((k - 2 * ρ : ℕ) : ℤ) * m) (hlb : lenP b.2 < 2 * ((k - 2 * ρ : ℕ) : ℤ) * m)
    {lam : Fin n → ℤ} (hpot : IsPot N (wordOf N k a) lam) (hz : HeavyZero N (wordOf N k a) m lam) :
    ∃ lam' : Fin n → ℤ, IsPot N (wordOf N k b) lam' ∧ (∀ u, κ ≠ some u → lam' u = lam u) ∧
      HeavyZero N (wordOf N k b) m lam' := by
  have hkm : ∀ P : List (PEnt n), lenP P < 2 * ((k - 2 * ρ : ℕ) : ℤ) * m → lenP P < 2 * (k : ℤ) * m := by
    intro P h
    have : ((k - 2 * ρ : ℕ) : ℤ) ≤ k := by exact_mod_cast Nat.sub_le k (2 * ρ)
    have hm0 : (0 : ℤ) ≤ m := by positivity
    nlinarith
  have hA := cycAdj_wordP N hk ha
  have hA' := cycAdj_wordP N hk hb
  have hO := wordP_OK N hk ha
  have hO' := wordP_OK N hk hb
  have hEa := exists_short hk ha (hkm _ hla)
  have hEb := exists_short hk hb (hkm _ hlb)
  have hm1 : 1 ≤ m := by
    by_contra h
    have : m = 0 := by omega
    subst this
    have := lenP_nonneg a.2
    simp at hla; linarith
  have hcm : (((m - 1 : ℕ) : ℤ) + 1) = m := by
    push_cast [Nat.cast_sub hm1]; ring
  cases hs with
  | rot F e P =>
    have hred := red_wordP_rot N.faces k F e P (by have := ha.closed; simpa [lastF] using this)
    have hp' := isPot_red hred hpot
    exact ⟨lam, hp', fun _ _ => rfl, heavyZero_same (W' := wordOf N k _) h6 h3 hm hA hO hpot hEa hz⟩
  | edge F A B B' C u v hface huv hB =>
    have he := edge_move N hk ha hb hface huv hB
    have hp' : IsPot N (wordOf N k (F, A ++ B' ++ C)) lam := by
      intro d hd; rw [hpot d hd]; exact congrFun he d
    exact ⟨lam, hp', fun _ _ => rfl, heavyZero_same (W' := wordOf N k _) h6 h3 hm hA hO hpot hEa hz⟩
  | vertex F A B B' C z hface hB =>
    have hρk' : ρ < k := by omega
    obtain ⟨-, -, hok⟩ := stretch_chain N hk ha
    obtain ⟨-, -, hok'⟩ := stretch_chain N hk hb
    have nL := stretch_near hρk' (fun e he => hB e (List.mem_append_left _ he)) hok
    have nL' := stretch_near hρk' (fun e he => hB e (List.mem_append_right _ he)) hok'
    set G := lastF F A
    set WA := wordP N.faces k F A
    set WC := wordP N.faces k (lastF G B) C
    set L := wordP N.faces k G B
    set L' := wordP N.faces k G B'
    have hw : wordOf N k (F, A ++ B ++ C) = WA ++ L ++ WC := wordP_stretch N.faces k F A B C
    have hw' : wordOf N k (F, A ++ B' ++ C) = WA ++ L' ++ WC := by
      rw [wordOf, wordP_stretch, ← hface]
    have hsplit : ∀ X : List (Cross n), Red (WA ++ X ++ WC) ((WC ++ WA) ++ X) := by
      intro X
      have := red_append_swap (WA ++ X) WC
      simpa [List.append_assoc] using this
    by_cases hL : L = []
    · by_cases hL' : L' = []
      · -- both stretches carry no crossing: the words agree
        have heq : wordOf N k (F, A ++ B' ++ C) = wordOf N k (F, A ++ B ++ C) := by rw [hw, hw', hL, hL']
        rw [heq]
        exact ⟨lam, hpot, fun _ _ => rfl, hz⟩
      · -- a short loop of the new polygon through `z`
        obtain ⟨lam', hp', hoff⟩ := vertex_move N hk hρk' ha hb hface hB hpot
        refine ⟨lam', hp', fun u hu => hoff u (fun h => hu (h ▸ rfl)), ?_⟩
        obtain ⟨C', hC', -, j, -, hj, hzj⟩ := exists_short_round_splitP N (c := m - 1) hk hρ hb
          (C := WC ++ WA) (X := L') (v := z) (by have := hsplit L'; rw [← hw'] at this; exact this) nL' hL' (by rw [hcm]; exact hlb)
        have hS0 : Short (wordOf N k (F, A ++ B' ++ C)) m ((C' ++ L').map (Cross.round j)) :=
          ⟨_, j, hC', rfl, by omega⟩
        obtain ⟨ℓ0, hℓ0⟩ := short_heavy h3 hm hA' hO' hp' hS0
        obtain ⟨E, hE⟩ := hEa
        obtain ⟨ℓ, hℓ⟩ := short_heavy h3 hm hA hO hpot hE
        have hℓ00 : ℓ0 = 0 := by
          obtain ⟨u, -, h1, hu, h2⟩ := heavy_meet h6 hℓ hℓ0
          have huz : u ≠ z := fun h => hu (h ▸ hzj)
          rw [← h2, hoff u huz, h1]; exact hz E hE ℓ hℓ
        intro E' hS' ℓ' hℓ'
        obtain ⟨u, -, h1, -, h2⟩ := heavy_meet h6 hℓ0 hℓ'
        rw [← h2, h1, hℓ00]
    · -- a short loop of the old polygon through `z`
      obtain ⟨lam', hp', hoff⟩ := vertex_move N hk hρk' ha hb hface hB hpot
      refine ⟨lam', hp', fun u hu => hoff u (fun h => hu (h ▸ rfl)), ?_⟩
      obtain ⟨C', hC', -, j, -, hj, hzj⟩ := exists_short_round_splitP N (c := m - 1) hk hρ ha
        (C := WC ++ WA) (X := L) (v := z) (by have := hsplit L; rw [← hw] at this; exact this) nL hL (by rw [hcm]; exact hla)
      have hS0 : Short (wordOf N k (F, A ++ B ++ C)) m ((C' ++ L).map (Cross.round j)) :=
        ⟨_, j, hC', rfl, by omega⟩
      obtain ⟨ℓ0, hℓ0⟩ := short_heavy h3 hm hA hO hpot hS0
      intro E' hS' ℓ' hℓ'
      obtain ⟨u, hu, h1, -, h2⟩ := heavy_meet h6 hℓ0 hℓ'
      have huz : u ≠ z := fun h => hu (h ▸ hzj)
      rw [← h2, hoff u huz, h1]; exact hz _ hS0 ℓ0 hℓ0

end Core

/-- **THEOREM P (levels)**, from part 3 (`h3`) and part 6's end value (`hend`). -/
theorem theoremP (N : Net n) (h6 : N.SixNet) {k ρ m : ℕ} (hk : 1 ≤ k) (hρ : 1 ≤ ρ) (hρk : 2 * ρ < k)
    (h3 : Part3 N k) (M : PMovie N k ρ) (hlen : ∀ t ≤ M.T, lenP (M.w t).2 < 2 * ((k - 2 * ρ : ℕ) : ℤ) * m)
    (hend : ∀ lam, M.Track lam → ∃ s : ℤ, s ≠ 0 ∧ ∀ u, lam M.T u = s) : ¬ ((m : ℕ∞) ≤ N.balLen) := by
  intro hm
  have hkm : ∀ t ≤ M.T, lenP (M.w t).2 < 2 * (k : ℤ) * m := by
    intro t ht
    have h := hlen t ht
    have : ((k - 2 * ρ : ℕ) : ℤ) ≤ k := by exact_mod_cast Nat.sub_le k (2 * ρ)
    have hm0 : (0 : ℤ) ≤ m := by positivity
    nlinarith
  -- the tracked potentials, step by step, with heavy level `0`
  have key : ∀ t ≤ M.T, ∃ lam : ℕ → Fin n → ℤ, lam 0 = 0 ∧
      (∀ s < t, IsPot N (wordOf N k (M.w (s + 1))) (lam (s + 1)) ∧
        ∀ u, M.kind s ≠ some u → lam (s + 1) u = lam s u) ∧
      IsPot N (wordOf N k (M.w t)) (lam t) ∧ HeavyZero N (wordOf N k (M.w t)) m (lam t) := by
    intro t
    induction t with
    | zero =>
      intro h0
      refine ⟨fun _ => 0, rfl, fun s hs => absurd hs (Nat.not_lt_zero s), ?_, ?_⟩
      · intro d _; rw [wordOf, M.start]; simp
      · intro E hS ℓ hℓ
        obtain ⟨v, -, hv⟩ := heavy_nonempty hℓ
        exact hv.symm
    | succ t ih =>
      intro ht
      obtain ⟨lam, h0, htr, hp, hz⟩ := ih (by omega)
      obtain ⟨lam', hp', hoff, hz'⟩ := step_core h6 h3 hm hk hρ hρk (M.step t (by omega))
        (M.poly t (by omega)) (M.poly (t + 1) ht) (hlen t (by omega)) (hlen (t + 1) ht) hp hz
      refine ⟨Function.update lam (t + 1) lam', by simp [h0], fun s hs => ?_, by simpa using hp',
        by simpa using hz'⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
      · have h1 : s + 1 ≠ t + 1 := by omega
        have h2 : s ≠ t + 1 := by omega
        simp only [Function.update_of_ne h1, Function.update_of_ne h2]
        exact htr s hs
      · simp only [Function.update_self, Function.update_of_ne (Nat.succ_ne_self s).symm]
        exact ⟨hp', hoff⟩
  obtain ⟨lam, h0, htr, hp, hz⟩ := key M.T le_rfl
  obtain ⟨s, hs0, hs⟩ := hend lam ⟨h0, htr⟩
  obtain ⟨E, hE⟩ := exists_short hk (M.poly M.T le_rfl) (hkm M.T le_rfl)
  obtain ⟨ℓ, hℓ⟩ := short_heavy h3 hm (cycAdj_wordP N hk (M.poly M.T le_rfl)) (wordP_OK N hk (M.poly M.T le_rfl))
    hp hE
  obtain ⟨v, -, hv⟩ := heavy_nonempty hℓ
  have := hz E hE ℓ hℓ
  rw [hs v] at hv
  exact hs0 (hv.trans this)

end Chambers.Lat
