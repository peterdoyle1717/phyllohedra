import Chambers.Hex.Lower.Word238

/-!
# Polygons, their words, and short loops (item 394(b), parts 1 and 2; round 239, Opus seat)

A *polygon* over `k` is a face `F` (the face before the first point) and a list of entries `(x, f)`: a point
`x : Fin n → ℕ` of sum `k` and a face `f` of `N` holding `x` and the next point. `Fits N k F P` says that each `x`
lies in the face before it and in its own face; `IsPoly` adds `F ∈ N.faces` and that the last face is `F` (closed).
The word reads, at the visit to `x` from the face before to the face of `x`, Word238's `crossV`: nothing if they are
equal, one crossing at a point inside an edge, the turn about `v` at the vertex `v`. Its `l1` length is the cyclic
`l1` sum of the points (`lenP`, twice the hex length in lattice units).

PROVED here: the word is dually adjacent (`cycAdj_wordP`), its crossings are `OK` (`wordP_OK`), the cyclic `l1` sum
of its crossing points is at most `lenP` (`cycSum_wordP_le`); 2(i): every ring rounds, at some threshold, to a loop
of at most `c` moves when `lenP < 2 k (c + 1)` (`exists_short_ringP`); 2(ii) with any `ρ ≥ 1`: if the word reduces to
`C ++ X`, `X` nonempty and every crossing of `X` within `ρ` of `v`, then some threshold of `[ρ, k - ρ - 1]` rounds
`C' ++ X` (`C` reduced in place) to a loop through `v` of at most `c` moves when `lenP < 2 (k - 2ρ)(c + 1)`
(`exists_short_round_splitP`).
-/

namespace Chambers.Lat

variable {n : ℕ}

/-- An entry of a polygon: a point and the face holding it and the next point. -/
abbrev PEnt (n : ℕ) := (Fin n → ℕ) × Tri n

/-- Each entry with the face before it. -/
def prevs : Tri n → List (PEnt n) → List (Tri n × PEnt n)
  | _, [] => []
  | F, e :: P => (F, e) :: prevs e.2 P

/-- The face after the last entry. -/
def lastF : Tri n → List (PEnt n) → Tri n
  | F, [] => F
  | _, e :: P => lastF e.2 P

/-- The crossings at one visit: at the point `v.2.1`, from the face before `v.1` to the face `v.2.2`. -/
def visitP (fs : List (Tri n)) (k : ℕ) (v : Tri n × PEnt n) : List (Cross n) := crossV fs k v.2.1 v.1 v.2.2

/-- **The word of a polygon** (394(b) part 1). -/
def wordP (fs : List (Tri n)) (k : ℕ) (F : Tri n) (P : List (PEnt n)) : List (Cross n) :=
  (prevs F P).flatMap (visitP fs k)

/-- Each point has sum `k` and lies in the face before it and in its own face, which is a face of `N`. -/
def Fits (N : Net n) (k : ℕ) : Tri n → List (PEnt n) → Prop
  | _, [] => True
  | F, e :: P => e.2 ∈ N.faces ∧ ∑ v, e.1 v = k ∧ (∀ v, 0 < e.1 v → IsCorner F v ∧ IsCorner e.2 v) ∧ Fits N k e.2 P

/-- A closed polygon. -/
structure IsPoly (N : Net n) (k : ℕ) (F : Tri n) (P : List (PEnt n)) : Prop where
  face : F ∈ N.faces
  fits : Fits N k F P
  closed : lastF F P = F

/-- The `l1` length of a polygon: the cyclic `l1` sum of its points (twice its hex length, in lattice units). -/
def lenP (P : List (PEnt n)) : ℤ := cycSum l1 (P.map Prod.fst)

theorem prevs_append (F : Tri n) (A B : List (PEnt n)) :
    prevs F (A ++ B) = prevs F A ++ prevs (lastF F A) B := by
  induction A generalizing F with
  | nil => rfl
  | cons e A ih => simp [prevs, lastF, ih]

theorem lastF_append (F : Tri n) (A B : List (PEnt n)) : lastF F (A ++ B) = lastF (lastF F A) B := by
  induction A generalizing F with
  | nil => rfl
  | cons e A ih => simp [lastF, ih]

theorem wordP_append (fs : List (Tri n)) (k : ℕ) (F : Tri n) (A B : List (PEnt n)) :
    wordP fs k F (A ++ B) = wordP fs k F A ++ wordP fs k (lastF F A) B := by
  simp [wordP, prevs_append]

theorem wordP_cons (fs : List (Tri n)) (k : ℕ) (F : Tri n) (e : PEnt n) (P : List (PEnt n)) :
    wordP fs k F (e :: P) = crossV fs k e.1 F e.2 ++ wordP fs k e.2 P := by
  simp [wordP, prevs, visitP]

theorem map_prevs (F : Tri n) (P : List (PEnt n)) : (prevs F P).map (fun v => v.2.1) = P.map Prod.fst := by
  induction P generalizing F with
  | nil => rfl
  | cons e P ih => simp [prevs, ih]

theorem fits_append {N : Net n} {k : ℕ} (F : Tri n) (A B : List (PEnt n)) :
    Fits N k F (A ++ B) ↔ Fits N k F A ∧ Fits N k (lastF F A) B := by
  induction A generalizing F with
  | nil => simp [Fits, lastF]
  | cons e A ih => simp only [List.cons_append, Fits, lastF, ih, and_assoc]

theorem chain_wordP (N : Net n) {k : ℕ} (hk : 1 ≤ k) :
    ∀ (P : List (PEnt n)) (F : Tri n), F ∈ N.faces → Fits N k F P →
      Chain N F (wordP N.faces k F P) (lastF F P) ∧ ∀ c ∈ wordP N.faces k F P, c.OK N k
  | [], F, _, _ => ⟨by simpa [wordP, prevs, lastF] using Chain.nil F, by simp [wordP, prevs]⟩
  | e :: P, F, hF, ⟨he, hs, hsupp, hP⟩ => by
    obtain ⟨h1, h2⟩ := crossV_spec N hk hF he hsupp hs
    obtain ⟨h3, h4⟩ := chain_wordP N hk P e.2 he hP
    rw [wordP_cons]
    refine ⟨h1.append h3, fun c hc => ?_⟩
    rcases List.mem_append.1 hc with hc | hc
    · exact h2 c hc
    · exact h4 c hc

/-- **The word of a polygon is dually adjacent.** -/
theorem cycAdj_wordP (N : Net n) {k : ℕ} (hk : 1 ≤ k) {F : Tri n} {P : List (PEnt n)} (hP : IsPoly N k F P) :
    CycAdj N (wordP N.faces k F P) := by
  have h := (chain_wordP N hk P F hP.face hP.fits).1
  rw [hP.closed] at h
  exact h.cycAdj

theorem wordP_OK (N : Net n) {k : ℕ} (hk : 1 ≤ k) {F : Tri n} {P : List (PEnt n)} (hP : IsPoly N k F P) :
    ∀ c ∈ wordP N.faces k F P, c.OK N k :=
  (chain_wordP N hk P F hP.face hP.fits).2

theorem mem_wordP_x {fs : List (Tri n)} {k : ℕ} {F : Tri n} {P : List (PEnt n)} {c : Cross n}
    (hc : c ∈ wordP fs k F P) : ∃ e ∈ P, c.x = e.1 := by
  induction P generalizing F with
  | nil => simp [wordP, prevs] at hc
  | cons e P ih =>
    rw [wordP_cons] at hc
    rcases List.mem_append.1 hc with hc | hc
    · exact ⟨e, List.mem_cons_self, mem_crossV_x c hc⟩
    · obtain ⟨e', he', h⟩ := ih hc
      exact ⟨e', List.mem_cons_of_mem _ he', h⟩

/-- **Lemma 1 for polygons:** the cyclic `l1` sum of the crossing points is at most the polygon's `l1` length. -/
theorem cycSum_wordP_le (fs : List (Tri n)) (k : ℕ) (F : Tri n) (P : List (PEnt n)) :
    cycSum l1 ((wordP fs k F P).map Cross.x) ≤ lenP P := by
  unfold wordP lenP
  refine (cycSum_flatMap l1_triangle l1_self Cross.x (fun v => v.2.1) (visitP fs k)
    (fun v c hc => @mem_crossV_x n fs k v.2.1 v.1 v.2.2 c hc) (prevs F P)).trans ?_
  rw [map_prevs]

/-- **Lemmas 1 and 2 for polygons.** -/
theorem two_sum_len_ringP_le (N : Net n) {k : ℕ} (hk : 1 ≤ k) {F : Tri n} {P : List (PEnt n)} (hP : IsPoly N k F P)
    {R : List (Cross n)} (hR : IsRing (wordP N.faces k F P) R) :
    2 * ((∑ j ∈ Finset.range k, loopLen (R.map (Cross.round j)) : ℕ) : ℤ) ≤ lenP P :=
  (two_sum_loopLen_le_of_ring hR (cycAdj_wordP N hk hP) (wordP_OK N hk hP)).trans (cycSum_wordP_le _ _ _ _)

/-- **394(b) 2(i).** If `lenP P < 2 k (c + 1)`, the polygon's word has a ring, and every ring rounds at some
threshold to a loop of at most `c` moves. -/
theorem exists_short_ringP (N : Net n) {k c : ℕ} (hk : 1 ≤ k) {F : Tri n} {P : List (PEnt n)}
    (hP : IsPoly N k F P) (hL : lenP P < 2 * k * (c + 1)) :
    ∃ R, IsRing (wordP N.faces k F P) R ∧ ∃ j ∈ Finset.range k, loopLen (R.map (Cross.round j)) ≤ c := by
  obtain ⟨R, hR⟩ := exists_ring _ fun c hc => (wordP_OK N hk hP c hc).ne
  refine ⟨R, hR, ?_⟩
  have h := two_sum_len_ringP_le N hk hP hR
  refine exists_threshold _ _ (L := ∑ j ∈ Finset.range k, loopLen (R.map (Cross.round j))) le_rfl ?_
  rw [Finset.card_range]
  have : ((∑ j ∈ Finset.range k, loopLen (R.map (Cross.round j)) : ℕ) : ℤ) < k * (c + 1) := by
    push_cast at hL h ⊢; linarith
  exact_mod_cast this

/-! ## 2(ii): crossings within `ρ` of a vertex -/

/-- A crossing within `ρ` of the vertex `v`: on an edge at `v`, with `v`-weight at least `k - ρ`. -/
def NearR (k ρ : ℕ) (v : Fin n) (c : Cross n) : Prop := (v = c.e.1 ∨ v = c.e.2) ∧ k - ρ ≤ c.x v

/-- The thresholds `[ρ, k - ρ - 1]` (natural subtraction): for `2 ρ < k`, those with `ρ ≤ j < k - ρ`. -/
def JR (k ρ : ℕ) : Finset ℕ := Finset.Icc ρ (k - ρ - 1)

theorem card_JR (k ρ : ℕ) (hρ : 1 ≤ ρ) : (JR k ρ).card = k - 2 * ρ := by
  unfold JR; rw [Nat.card_Icc]; omega

theorem NearR.round {N : Net n} {k ρ : ℕ} {v : Fin n} {c : Cross n} (hc : c.OK N k) (hn : NearR k ρ v c) {j : ℕ}
    (hj : j ∈ JR k ρ) : c.round j = v := by
  unfold JR at hj
  rw [Finset.mem_Icc] at hj
  have hs := hc.sum
  have hne := hc.ne
  have hp := hc.pos
  unfold Cross.round Cross.pos
  rcases hn with ⟨rfl | rfl, hv⟩
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega)]

theorem nearR_of_OK {N : Net n} {k ρ : ℕ} (hρk : ρ < k) {c : Cross n} (hc : c.OK N k) {v : Fin n}
    (hv : k - ρ ≤ c.x v) : NearR k ρ v c :=
  ⟨hc.supp v (by omega), hv⟩

/-- **The junction estimate with `ρ`.** -/
theorem junctionR {N : Net n} {k ρ : ℕ} {v : Fin n} {c c' : Cross n} (hc : c.OK N k) (hc' : c'.OK N k)
    (hn : NearR k ρ v c') :
    2 * (((JR k ρ).filter fun j => c.round j ≠ c'.round j).card : ℤ) ≤ l1 c.x c'.x := by
  have hsub : ((JR k ρ).filter fun j => c.round j ≠ c'.round j) = (JR k ρ).filter fun j => c.round j ≠ v :=
    Finset.filter_congr fun j hj => by rw [hn.round hc' hj]
  rw [hsub]
  have hl := l1_ge_coord (hc.total.trans hc'.total.symm) v
  have hv := hn.2
  have hs := hc.sum
  have hne := hc.ne
  have hp := hc.pos
  have key : ((JR k ρ).filter fun j => c.round j ≠ v).card ≤ k - ρ - c.x v := by
    by_cases h1 : v = c.e.1
    · subst h1
      have : ((JR k ρ).filter fun j => c.round j ≠ c.e.1) ⊆ Finset.Ico (c.x c.e.1) (k - ρ) := by
        intro j hj
        simp only [JR, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, Cross.round, Cross.pos] at hj ⊢
        by_cases hjv : j < c.x c.e.1
        · rw [if_pos hjv] at hj; exact absurd rfl hj.2
        · omega
      exact (Finset.card_le_card this).trans (by simp)
    · by_cases h2 : v = c.e.2
      · subst h2
        have : ((JR k ρ).filter fun j => c.round j ≠ c.e.2) ⊆ Finset.Ico ρ (k - c.x c.e.2) := by
          intro j hj
          simp only [JR, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, Cross.round, Cross.pos] at hj ⊢
          by_cases hjv : j < c.x c.e.1
          · omega
          · rw [if_neg hjv] at hj; exact absurd rfl hj.2
        refine (Finset.card_le_card this).trans ?_
        simp only [Nat.card_Ico]; omega
      · have h0 : c.x v = 0 := by
          by_contra h0; rcases hc.supp v (Nat.pos_of_ne_zero h0) with h | h <;> simp_all
        have : ((JR k ρ).filter fun j => c.round j ≠ v) ⊆ Finset.Ico ρ (k - ρ) := by
          intro j hj
          simp only [JR, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
          omega
        refine (Finset.card_le_card this).trans ?_
        simp only [Nat.card_Ico]; omega
  have key' : (((JR k ρ).filter fun j => c.round j ≠ v).card : ℤ) ≤ max 0 ((k : ℤ) - ρ - c.x v) := by
    have := Nat.cast_le (α := ℤ) |>.2 key
    refine this.trans ?_
    rcases le_total (c.x v + ρ) k with h | h
    · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; exact le_max_right _ _
    · rw [show k - ρ - c.x v = 0 by omega]; simp
  have hv' : ((k : ℤ) - ρ) ≤ c'.x v := by
    rcases le_total ρ k with h | h
    · have := Nat.cast_le (α := ℤ) |>.2 hv; push_cast [Nat.cast_sub h] at this; linarith
    · have : (0 : ℤ) ≤ c'.x v := by positivity
      have : ((k : ℤ) - ρ) ≤ 0 := by have := Nat.cast_le (α := ℤ) |>.2 h; linarith
      linarith
  rcases le_total ((k : ℤ) - ρ - c.x v) 0 with h | h
  · rw [max_eq_left h] at key'
    have : (0 : ℤ) ≤ l1 c.x c'.x := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · rw [max_eq_right h] at key'; linarith

/-- **Lemma 4(a) with `ρ`.** -/
theorem lemma4aR {N : Net n} {k ρ : ℕ} (hρ : 1 ≤ ρ) {v : Fin n} {P : List (Cross n)} (hOK : ∀ c ∈ P, c.OK N k)
    (hP : ∀ p ∈ cyc P, (Adj N p.1 p.2 ∧ ¬ IsRet p.1 p.2) ∨ NearR k ρ v p.1 ∨ NearR k ρ v p.2) :
    2 * ((∑ j ∈ JR k ρ, loopLen (P.map (Cross.round j)) : ℕ) : ℤ) ≤ cycSum l1 (P.map Cross.x) := by
  refine two_sum_loopLen_le _ P fun p hp => ?_
  have h1 := hOK _ (fst_mem_of_mem_cyc hp)
  have h2 := hOK _ (snd_mem_of_mem_cyc hp)
  rcases hP p hp with ⟨hA, hr⟩ | hn | hn
  · have hsub : ((JR k ρ).filter fun j => p.1.round j ≠ p.2.round j) ⊆
        (Finset.range k).filter fun j => p.1.round j ≠ p.2.round j := by
      intro j; simp only [JR, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]; omega
    rw [← round_pair h1 h2 hA hr]
    have := Finset.card_le_card hsub
    omega
  · rw [l1_comm]
    have := junctionR h2 h1 hn
    have hfe : ((JR k ρ).filter fun j => p.2.round j ≠ p.1.round j) =
        (JR k ρ).filter fun j => p.1.round j ≠ p.2.round j :=
      Finset.filter_congr fun j _ => ne_comm
    rwa [hfe] at this
  · exact junctionR h1 h2 hn

theorem window_roundR {N : Net n} {k ρ : ℕ} {v : Fin n} {X : List (Cross n)} (hOK : ∀ c ∈ X, c.OK N k)
    (hX : ∀ c ∈ X, NearR k ρ v c) {j : ℕ} (hj : j ∈ JR k ρ) :
    X.map (Cross.round j) = List.replicate X.length v := by
  rw [List.eq_replicate_iff]
  simp only [List.length_map, List.mem_map, true_and]
  rintro _ ⟨c, hc, rfl⟩
  exact (hX c hc).round (hOK c hc) hj

/-- **394(b) 2(ii)** (as Word238's `exists_short_round_split`, with `ρ` and polygons). -/
theorem exists_short_round_splitP (N : Net n) {k ρ c : ℕ} (hk : 1 ≤ k) (hρ : 1 ≤ ρ) {F : Tri n}
    {P : List (PEnt n)} (hP : IsPoly N k F P) {v : Fin n} {C X : List (Cross n)}
    (hCX : Red (wordP N.faces k F P) (C ++ X)) (hX : ∀ c ∈ X, NearR k ρ v c) (hXne : X ≠ [])
    (hL : lenP P < 2 * ((k - 2 * ρ : ℕ) : ℤ) * (c + 1)) :
    ∃ C', Red (wordP N.faces k F P) (C' ++ X) ∧ (∀ p ∈ C'.zip C'.tail, ¬ IsRet p.1 p.2) ∧
      ∃ j ∈ JR k ρ, loopLen ((C' ++ X).map (Cross.round j)) ≤ c ∧ v ∈ (C' ++ X).map (Cross.round j) := by
  obtain ⟨C', h1, h2⟩ := exists_path_reduced C
  replace h1 := h1 X
  have hP' : Red (wordP N.faces k F P) (C' ++ X) := hCX.trans h1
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
  refine ⟨C', hP', h2, j, hj, hjc, ?_⟩
  rw [List.map_append, window_roundR (fun c hc => hOK c (List.mem_append_right _ hc)) hX hj]
  obtain ⟨x, X', rfl⟩ := List.exists_cons_of_ne_nil hXne
  simp

end Chambers.Lat
