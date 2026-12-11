import Chambers.Hex.Lower.Ring237

/-!
# The crossing word `S(w)` of a walk of `kN` (round 237, Opus seat)

At a visit `p → x → q` of a walk of `kN`, the pushed curve turns clockwise around `x` from the edge `x p` to the edge
`x q`, through the small faces `φ_i = (x, r_{i+1}, r_i)` (oriented counterclockwise), with `r_0 = p`, `r_s = q`:
`φ_i` is the face holding the directed edge `(r_i, x)`, and `r_{i+1}` follows `x` in it (`nxt`). The spokes are
`r_1, …, r_{s-1}`; a spoke `x → y` along an edge of `N` (`y = x - e_a + e_b`, both on the edge `{a, b}`) is the
crossing `⟨(a, b), x⟩`. `S(w)` lists them visit by visit; a point walk has none.

Proved here: every crossing of `S(w)` is `OK` (for `1 ≤ k`), and **Lemma 1** in summed form,
`cycSum l1 (S(w) points) ≤ 2 · len w`; with `Ring237` this gives `Σ_j len R_j(w) ≤ len w` for any ring of `S(w)`,
given that `S(w)` is dually adjacent (`CycAdj`, the hypothesis `hA`; not proved here).
-/

namespace Chambers.Lat

variable {n : ℕ}

/-- The vertex following `u → v` in the triangle `g`. -/
def after {V : Type*} [DecidableEq V] (g : GTri V) (u v : V) : Option V :=
  match g with
  | (p, q, r) =>
    if (p, q) = (u, v) then some r else if (q, r) = (u, v) then some p else if (r, p) = (u, v) then some q else none

theorem after_spec {V : Type*} [DecidableEq V] {g : GTri V} {u v s : V} (h : after g u v = some s) :
    (v, s) ∈ triEdges g := by
  rcases g with ⟨p, q, r⟩
  unfold after at h
  simp only [Prod.mk.injEq] at h
  split_ifs at h with h1 h2 h3 <;> simp only [Option.some.injEq] at h <;> subst h <;>
    simp_all [triEdges]

/-- The next spoke clockwise: the vertex following `x` in the face holding `(r, x)`. -/
def nxt {V : Type*} [DecidableEq V] (fs : List (GTri V)) (x r : V) : Option V :=
  (fs.find? fun g => decide ((r, x) ∈ triEdges g)).bind fun g => after g r x

theorem nxt_spec {V : Type*} [DecidableEq V] {fs : List (GTri V)} {x r y : V} (h : nxt fs x r = some y) :
    (x, y) ∈ gDirEdges fs := by
  unfold nxt at h
  obtain ⟨g, hg, hy⟩ := Option.bind_eq_some_iff.1 h
  exact List.mem_flatMap.2 ⟨g, List.mem_of_find?_eq_some hg, after_spec hy⟩

/-- The spokes after `r`, clockwise, up to (not including) `q`, with fuel. -/
def spokesAux {V : Type*} [DecidableEq V] (fs : List (GTri V)) (x q : V) : ℕ → V → List V
  | 0, _ => []
  | f + 1, r =>
    match nxt fs x r with
    | none => []
    | some r' => if r' = q then [] else r' :: spokesAux fs x q f r'

/-- The spokes strictly inside the left sector of `p → x → q`, clockwise from `p`. -/
def spokes {V : Type*} [DecidableEq V] (fs : List (GTri V)) (p x q : V) : List V :=
  spokesAux fs x q (gDirEdges fs).length p

theorem spokesAux_spec {V : Type*} [DecidableEq V] {fs : List (GTri V)} {x q : V} :
    ∀ (f : ℕ) (r y : V), y ∈ spokesAux fs x q f r → (x, y) ∈ gDirEdges fs := by
  intro f
  induction f with
  | zero => intro r y h; simp [spokesAux] at h
  | succ f ih =>
    intro r y h
    unfold spokesAux at h
    split at h
    · simp at h
    · rename_i r' hr'
      split_ifs at h
      · simp at h
      · rcases List.mem_cons.1 h with rfl | h
        · exact nxt_spec hr'
        · exact ih r' y h

theorem spokes_spec {V : Type*} [DecidableEq V] {fs : List (GTri V)} {p x q y : V} (h : y ∈ spokes fs p x q) :
    (x, y) ∈ gDirEdges fs :=
  spokesAux_spec _ _ _ h

/-- The edge `(a, b)` of `N` along which the spoke `x → y` runs: `y = x - e_a + e_b`, both on `{a, b}`.
That `(a, b)` is an edge of `N` is proved where it is used. -/
def crossOf (x y : Fin n → ℕ) : Option (Fin n × Fin n) :=
  ((List.finRange n).product (List.finRange n)).find? fun ab =>
    decide (ab.1 ≠ ab.2 ∧ x ab.1 = y ab.1 + 1 ∧ y ab.2 = x ab.2 + 1 ∧
      ∀ v, v ≠ ab.1 → v ≠ ab.2 → x v = 0 ∧ y v = 0)

theorem crossOf_spec {x y : Fin n → ℕ} {a b : Fin n} (h : crossOf x y = some (a, b)) :
    a ≠ b ∧ x a = y a + 1 ∧ y b = x b + 1 ∧ ∀ v, v ≠ a → v ≠ b → x v = 0 ∧ y v = 0 := by
  have := List.find?_some h
  simpa using this

/-- The crossings at the visit `p → x → q`. -/
def crossAt (fs : List (GTri (Fin n → ℕ))) (v : (Fin n → ℕ) × (Fin n → ℕ) × (Fin n → ℕ)) : List (Cross n) :=
  (spokes fs v.1 v.2.1 v.2.2).filterMap fun y => (crossOf v.2.1 y).map fun e => ⟨e, v.2.1⟩

/-- The visits `(w_{i-1}, w_i, w_{i+1})`. -/
def visits {V : Type*} (w : List V) : List (V × V × V) := (cyc (cyc w)).map fun pp => (pp.1.1, pp.1.2, pp.2.2)

/-- **The crossing word** `S(w)` of a walk `w` of `kN` (`fs = latFaces N.faces k`): empty for a point. -/
def crossWord (fs : List (GTri (Fin n → ℕ))) (w : List (Fin n → ℕ)) : List (Cross n) :=
  if w.length = 1 then [] else (visits w).flatMap (crossAt fs)

theorem mem_crossAt {fs : List (GTri (Fin n → ℕ))} {v : (Fin n → ℕ) × (Fin n → ℕ) × (Fin n → ℕ)} {c : Cross n}
    (h : c ∈ crossAt fs v) : c.x = v.2.1 ∧ ∃ y ∈ spokes fs v.1 v.2.1 v.2.2, crossOf v.2.1 y = some c.e := by
  unfold crossAt at h
  obtain ⟨y, hy, hc⟩ := List.mem_filterMap.1 h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hc
  exact ⟨rfl, y, hy, he⟩

theorem visits_mid {V : Type*} (w : List V) : (visits w).map (fun v => v.2.1) = w.rotate 1 := by
  unfold visits
  rw [List.map_map]
  have : ((fun v : V × V × V => v.2.1) ∘ fun pp : (V × V) × (V × V) => (pp.1.1, pp.1.2, pp.2.2)) =
      Prod.snd ∘ Prod.fst := rfl
  rw [this, ← List.map_map, map_fst_cyc, map_snd_cyc]

/-! ## Every lattice edge is a unit shift along an edge of `N` -/

theorem sum_three {X : Fin n → ℕ} {a b z : Fin n} (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (hX : ∀ v, 0 < X v → v = a ∨ v = b ∨ v = z) : ∑ v, X v = X a + X b + X z := by
  rw [← Finset.sum_subset (Finset.subset_univ {a, b, z})]
  · rw [Finset.sum_insert (by simp [hab, haz]), Finset.sum_pair hbz, add_assoc]
  · intro v _ hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    by_contra h; rcases hX v (Nat.pos_of_ne_zero h) with h | h | h <;> simp_all

theorem latEdge_form (N : Net n) (k : ℕ) {x y : Fin n → ℕ} (hE : (x, y) ∈ gDirEdges (latFaces N.faces k)) :
    ∃ U P Q, (P, Q) ∈ dirEdges N.faces ∧ P ≠ Q ∧ x = U + ee P ∧ y = U + ee Q ∧ ∑ v, U v = k - 1 := by
  rw [latDirEdges_eq, List.mem_map] at hE
  obtain ⟨X, hX, hXE⟩ := hE
  have hf := (mem_idx.1 hX).1
  obtain ⟨h1, h2, h3⟩ := N.distinct _ hf
  have hsum : ∑ v, keyW k X v = k - 1 := by
    rw [sum_three h1 (Ne.symm h3) h2 (keyW_support k X), keyW_sum (net_good N) hX]
  have hmem : edgeAt X.1 (keyE X) ∈ dirEdges N.faces :=
    List.mem_flatMap.2 ⟨X.1, hf, edgeAt_mem _ _⟩
  obtain ⟨hne, -, -⟩ := edgeAt_ne X.1 (N.distinct _ hf) (keyE X)
  rw [dec_eq_decF] at hXE
  unfold decF at hXE
  split_ifs at hXE
  · refine ⟨keyW k X, (edgeAt X.1 (keyE X)).2, (edgeAt X.1 (keyE X)).1, N.dirEdges_symm _ hmem, Ne.symm hne,
      ?_, ?_, hsum⟩
    · exact (congrArg Prod.fst hXE).symm
    · exact (congrArg Prod.snd hXE).symm
  · refine ⟨keyW k X, (edgeAt X.1 (keyE X)).1, (edgeAt X.1 (keyE X)).2, hmem, hne, ?_, ?_, hsum⟩
    · exact (congrArg Prod.fst hXE).symm
    · exact (congrArg Prod.snd hXE).symm

theorem sum_ee (P : Fin n) : ∑ v, ee P v = 1 := by
  simp [ee_apply]

/-- **Every crossing of `S(w)` is a crossing of `kN` on an edge of `N`** (for `1 ≤ k`). -/
theorem crossWord_OK (N : Net n) {k : ℕ} (hk : 1 ≤ k) (w : List (Fin n → ℕ)) :
    ∀ c ∈ crossWord (latFaces N.faces k) w, c.OK N k := by
  intro c hc
  unfold crossWord at hc
  split_ifs at hc
  · simp at hc
  obtain ⟨⟨p, x, q⟩, -, hv⟩ := List.mem_flatMap.1 hc
  obtain ⟨hx, y, hy, he⟩ := mem_crossAt hv
  rcases c with ⟨⟨a, b⟩, x'⟩
  simp only at hx he hy
  subst hx
  obtain ⟨hab, hxa, hyb, hoff⟩ := crossOf_spec he
  obtain ⟨U, P, Q, hPQ, hne, rfl, rfl, hU⟩ := latEdge_form N k (spokes_spec hy)
  simp only [Pi.add_apply, ee_apply] at hxa hyb hoff
  have haP : a = P := by
    by_contra h; rw [if_neg h] at hxa; split_ifs at hxa <;> omega
  have hbQ : b = Q := by
    by_contra h; rw [if_neg h] at hyb; split_ifs at hyb <;> omega
  subst haP hbQ
  have hsupp : ∀ v, 0 < (U + ee a) v → v = a ∨ v = b := by
    intro v hv
    by_contra h
    push Not at h
    have := (hoff v h.1 h.2).1
    simp only [Pi.add_apply, ee_apply] at hv
    omega
  refine ⟨hPQ, hsupp, ?_, ?_⟩
  · have h1 := sum_two hab hsupp
    simp only [Pi.add_apply] at h1
    rw [Finset.sum_add_distrib, hU, sum_ee] at h1
    simp only [Pi.add_apply] at h1 ⊢
    omega
  · simp [ee_apply]

/-! ## Lemma 1, summed: the crossing word is no longer than the walk in `ℓ¹` -/

theorem mem_cyc_get {α : Type*} {l : List α} {p : α × α} (h : p ∈ cyc l) :
    ∃ i : Fin l.length, p = (l.get i, l.get ⟨(i.val + 1) % l.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
  cases l with
  | nil => simp at h
  | cons a r =>
    rw [cyc_cons] at h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    have hi' : i < r.length + 1 := by simpa using hi
    refine ⟨⟨i, by simpa using hi'⟩, ?_⟩
    rw [List.getElem_zip]
    simp only [List.get_eq_getElem, Prod.mk.injEq, true_and, List.length_cons]
    rcases Nat.lt_or_ge i r.length with h1 | h1
    · have h3 : (i + 1) % (r.length + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
      rw [List.getElem_append_left h1]
      simp [h3]
    · have h2 : i = r.length := by omega
      subst h2
      rw [List.getElem_append_right (le_refl _)]
      simp

/-- A walk of `kN` with `m ≥ 2` vertices has cyclic `l1` sum `2 m`. -/
theorem cycSum_walk (N : Net n) (k : ℕ) {w : List (Fin n → ℕ)} (hw : IsWalk (latFaces N.faces k) w)
    (h2 : 2 ≤ w.length) : cycSum l1 w = 2 * w.length := by
  rcases hw with h1 | ⟨-, hw⟩
  · omega
  unfold cycSum
  rw [List.map_congr_left (g := fun _ => (2 : ℤ)), List.map_const', List.sum_replicate, length_cyc, nsmul_eq_mul,
    mul_comm]
  intro p hp
  obtain ⟨i, rfl⟩ := mem_cyc_get hp
  exact l1_edge (net_good N) k (hw i)

/-- **Lemma 1, summed form, for `S(w)`.** The crossing word's points have cyclic `l1` sum at most `2 · len w`. -/
theorem cycSum_crossWord_le (N : Net n) (k : ℕ) {w : List (Fin n → ℕ)} (hw : IsWalk (latFaces N.faces k) w) :
    cycSum l1 ((crossWord (latFaces N.faces k) w).map Cross.x) ≤ 2 * gWalkLen w := by
  unfold crossWord gWalkLen
  split_ifs with h1
  · simp [cycSum]
  · have h2 : 2 ≤ w.length := by
      rcases hw with h | ⟨h, -⟩
      · exact absurd h h1
      · exact h
    refine (cycSum_flatMap l1_triangle l1_self Cross.x (fun v => v.2.1) (crossAt (latFaces N.faces k))
      (fun v c hc => (mem_crossAt hc).1) (visits w)).trans ?_
    rw [visits_mid, cycSum_rotate, cycSum_walk N k hw h2]

/-- **Lemma 1 + summed Lemma 2 for a walk.** For any ring `R` of `S(w)`, the rounded loops at thresholds
`0, …, k - 1` have total length at most `len w`, given that `S(w)` is dually adjacent. -/
theorem sum_len_ring_le (N : Net n) {k : ℕ} (hk : 1 ≤ k) {w : List (Fin n → ℕ)}
    (hw : IsWalk (latFaces N.faces k) w) (hA : CycAdj N (crossWord (latFaces N.faces k) w))
    {R : List (Cross n)} (hR : IsRing (crossWord (latFaces N.faces k) w) R) :
    ∑ j ∈ Finset.range k, loopLen (R.map (Cross.round j)) ≤ gWalkLen w := by
  have h1 := two_sum_loopLen_le_of_ring hR hA (crossWord_OK N hk w)
  have h2 := cycSum_crossWord_le N k hw
  have : (2 * ((∑ j ∈ Finset.range k, loopLen (R.map (Cross.round j)) : ℕ) : ℤ)) ≤ 2 * (gWalkLen w : ℤ) := by
    linarith
  exact_mod_cast (by linarith : ((∑ j ∈ Finset.range k, loopLen (R.map (Cross.round j)) : ℕ) : ℤ) ≤ gWalkLen w)

/-- **Lemma 4(a) + step 5 for a walk.** Let `P` be obtained from `S(w)` by reduction (any rotations and
cancellations), and let every consecutive pair of `P` be dually adjacent and not a return, or contain a window
crossing at `v`. If `len w < (k - 2)(c + 1)`, some threshold `j ∈ {1, …, k - 2}` rounds `P` to a loop of at most
`c` steps. -/
theorem exists_short_round (N : Net n) {k c : ℕ} (hk : 1 ≤ k) {w : List (Fin n → ℕ)}
    (hw : IsWalk (latFaces N.faces k) w) {v : Fin n} {P : List (Cross n)}
    (hP : Red (crossWord (latFaces N.faces k) w) P)
    (hpairs : ∀ p ∈ cyc P, (Adj N p.1 p.2 ∧ ¬ IsRet p.1 p.2) ∨ Near k v p.1 ∨ Near k v p.2)
    (hL : gWalkLen w < (k - 2) * (c + 1)) :
    ∃ j ∈ Finset.Icc 1 (k - 2), loopLen (P.map (Cross.round j)) ≤ c := by
  have hOK : ∀ c ∈ P, c.OK N k := fun c hc => crossWord_OK N hk w c (hP.mem c hc)
  have h1 := lemma4a hOK hpairs
  have h2 := hP.cycSum_le l1_triangle l1_self Cross.x
  have h3 := cycSum_crossWord_le N k hw
  have : ((∑ j ∈ Finset.Icc 1 (k - 2), loopLen (P.map (Cross.round j)) : ℕ) : ℤ) ≤ gWalkLen w := by linarith
  refine exists_threshold _ _ (L := gWalkLen w) (by exact_mod_cast this) ?_
  rw [Nat.card_Icc]
  convert hL using 2

end Chambers.Lat
