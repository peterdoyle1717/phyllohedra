import Chambers.Hex.Lower.Cross237

/-!
# The crossing word of item 393(a), read from left faces alone (round 238, Opus seat)

For a step `p → x` of a walk of `kN`, `cell (p, x)` is the face of `N` holding the small face to its left. At the
visit `p → x → q`, with `A = cell (p, x)` and `A' = cell (x, q)`: nothing if `A = A'`; if `x` is a vertex `v` of
`N`, the edges `(v, a)` met turning about `v` from `A` to `A'` (the link of `v` in `N`, walked backwards); otherwise
the one edge of `A` whose reverse lies in `A'`. Only `N`'s own link is used.

Proved here, for every walk of `kN` and no other hypothesis: the word is dually adjacent (`cycAdj_wordA`), every
crossing is OK (`wordA_OK`), its cyclic `ℓ¹` sum is at most `2 len w`, and so (Lemmas 1 and 2) every ring of it has
rounded loops of total length at most `len w` (`sum_len_ringA_le`). For Lemma 4: the word of each move splits, by
rotation alone, into a common part and windows at the corners (`split_ins`, `split_spike`, `split_spikePt`, each
read both ways), and from such a split with corners within one step of a vertex `v` of `N`, `lemma4_event` gives
one reduced common part, window crossings near `v`, Lemma 4(a) with step 5, and Lemma 4(b).
-/

namespace Chambers.Lat

variable {n : ℕ}

/-! ## Definitions -/

/-- The face of `N` holding the small face to the left of the dart `d` of `kN`. -/
def cell (fs : List (Tri n)) (k : ℕ) (d : (Fin n → ℕ) × (Fin n → ℕ)) : Option (Tri n) :=
  fs.find? fun f => decide (d ∈ gDirEdges (smallFaces k f))

/-- One step backwards round the link of `v`: the `b` with `(b, a)` a pair of the link (the face holding
`(a, v)`), or `a` if there is none. -/
def predV (fs : List (Tri n)) (v a : Fin n) : Fin n :=
  match fs.find? (fun g => decide ((a, v) ∈ Tri.dirEdges g)) with
  | some g =>
    match Tri.linkAt v g with
    | some p => p.1
    | none => a
  | none => a

/-- The turn about the vertex `v`: crossings `(v, a)`, `(v, predV a)`, … until `a'` is reached (fuel `f`). -/
def turnV (fs : List (Tri n)) (v : Fin n) (x : Fin n → ℕ) (a' : Fin n) : ℕ → Fin n → List (Cross n)
  | 0, _ => []
  | f + 1, a => if a = a' then [] else ⟨(v, a), x⟩ :: turnV fs v x a' f (predV fs v a)

/-- The crossings at a visit to `x` between left faces `A` and `A'`. -/
def crossV (fs : List (Tri n)) (k : ℕ) (x : Fin n → ℕ) (A A' : Tri n) : List (Cross n) :=
  if A = A' then [] else
    match (List.finRange n).find? (fun v => decide (x v = k)) with
    | some v =>
      match Tri.linkAt v A, Tri.linkAt v A' with
      | some p, some p' => turnV fs v x p'.1 n p.1
      | _, _ => []
    | none =>
      match (Tri.dirEdges A).find? (fun d => decide (d.swap ∈ Tri.dirEdges A')) with
      | some d => [⟨d, x⟩]
      | none => []

/-- The crossings at the visit between the darts `pp.1 = (p, x)` and `pp.2 = (x, q)`. -/
def crossA (fs : List (Tri n)) (k : ℕ)
    (pp : ((Fin n → ℕ) × (Fin n → ℕ)) × ((Fin n → ℕ) × (Fin n → ℕ))) : List (Cross n) :=
  match cell fs k pp.1, cell fs k pp.2 with
  | some A, some A' => crossV fs k pp.1.2 A A'
  | _, _ => []

/-- **The crossing word of item 393(a).** Empty for a point. -/
def wordA (fs : List (Tri n)) (k : ℕ) (w : List (Fin n → ℕ)) : List (Cross n) :=
  if w.length = 1 then [] else (cyc (cyc w)).flatMap (crossA fs k)

/-! ## Chains of crossings in the dual of `N` -/

/-- `Chain N F L H`: the crossings `L` lead from the face `F` to the face `H`, each leaving the face it is in. -/
inductive Chain (N : Net n) : Tri n → List (Cross n) → Tri n → Prop
  | nil (F : Tri n) : Chain N F [] F
  | cons (F G H : Tri n) (c : Cross n) (L : List (Cross n)) (hF : F ∈ N.faces) (hc : c.e ∈ Tri.dirEdges F)
      (hG : G ∈ N.faces) (hc' : c.e.swap ∈ Tri.dirEdges G) (h : Chain N G L H) : Chain N F (c :: L) H

namespace Chain

variable {N : Net n}

theorem append {F G H : Tri n} {L L' : List (Cross n)} (h : Chain N F L G) (h' : Chain N G L' H) :
    Chain N F (L ++ L') H := by
  induction h with
  | nil => simpa using h'
  | cons F G' H' c L hF hc hG hc' _ ih => exact .cons F G' H c _ hF hc hG hc' (ih h')

theorem head_mem {F H : Tri n} {c : Cross n} {L : List (Cross n)} (h : Chain N F (c :: L) H) :
    F ∈ N.faces ∧ c.e ∈ Tri.dirEdges F := by
  cases h with
  | cons _ G _ _ _ hF hc _ _ _ => exact ⟨hF, hc⟩

theorem edge_mem {F H : Tri n} {L : List (Cross n)} (h : Chain N F L H) :
    ∀ c ∈ L, c.e ∈ dirEdges N.faces := by
  induction h with
  | nil => simp
  | cons F G H c L hF hc hG hc' _ ih =>
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact List.mem_flatMap.2 ⟨F, hF, hc⟩
    · exact ih d hd

theorem zip_adj {F H : Tri n} {L : List (Cross n)} (h : Chain N F L H) :
    ∀ p ∈ L.zip L.tail, Adj N p.1 p.2 := by
  induction h with
  | nil => simp
  | cons F G H c L hF hc hG hc' h ih =>
    intro p hp
    cases L with
    | nil => simp at hp
    | cons d L =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨G, hG, hc', (head_mem h).2⟩
      · exact ih p (by simpa using hp)

theorem last_mem {F H : Tri n} {L : List (Cross n)} (h : Chain N F L H) (hne : L ≠ []) :
    H ∈ N.faces ∧ (L.getLast hne).e.swap ∈ Tri.dirEdges H := by
  induction h with
  | nil => exact absurd rfl hne
  | cons F G H c L hF hc hG hc' h ih =>
    cases L with
    | nil => cases h; exact ⟨hG, by simpa using hc'⟩
    | cons d L =>
      rw [List.getLast_cons (List.cons_ne_nil d L)]
      exact ih (List.cons_ne_nil d L)

end Chain

theorem mem_zip_snoc {α : Type*} :
    ∀ (a : α) (r : List α) (t : α) (p : α × α), p ∈ (a :: r).zip (r ++ [t]) →
      p ∈ (a :: r).zip r ∨ p = ((a :: r).getLast (List.cons_ne_nil a r), t)
  | a, [], t, p, h => by simp at h; simp [h]
  | a, b :: r, t, p, h => by
    simp only [List.cons_append, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · left; simp
    · rcases mem_zip_snoc b r t p h with h | h
      · left; simp only [List.zip_cons_cons, List.mem_cons]; exact Or.inr h
      · right; rw [h, List.getLast_cons (List.cons_ne_nil b r)]

/-- A chain from a face back to itself is cyclically dually adjacent. -/
theorem Chain.cycAdj {N : Net n} {F : Tri n} {L : List (Cross n)} (h : Chain N F L F) : CycAdj N L := by
  intro p hp
  cases L with
  | nil => simp at hp
  | cons a r =>
    rw [cyc_cons] at hp
    rcases mem_zip_snoc a r a p hp with hp | rfl
    · exact h.zip_adj p (by simpa using hp)
    · exact ⟨F, (h.last_mem (List.cons_ne_nil a r)).1, (h.last_mem _).2, (h.head_mem).2⟩

/-- Chains along consecutive pairs compose. -/
theorem chain_flatMap {α : Type*} {N : Net n} (g : α → Tri n) (ch : α × α → List (Cross n)) :
    ∀ (s : α) (r : List α) (t : α), (∀ p ∈ (s :: r).zip (r ++ [t]), Chain N (g p.1) (ch p) (g p.2)) →
      Chain N (g s) (((s :: r).zip (r ++ [t])).flatMap ch) (g t)
  | s, [], t, h => by simpa using h (s, t) (by simp)
  | s, b :: r, t, h => by
    simp only [List.cons_append, List.zip_cons_cons, List.flatMap_cons]
    refine (h (s, b) (by simp)).append (chain_flatMap g ch b r t fun p hp => h p ?_)
    simp only [List.cons_append, List.zip_cons_cons, List.mem_cons]
    exact Or.inr (by simpa using hp)

/-! ## The link of a vertex of `N`, walked backwards -/

theorem find?_of_mem {α : Type*} {l : List α} {p : α → Bool} {a : α} (ha : a ∈ l) (hp : p a = true) :
    ∃ b, l.find? p = some b := by
  have : (l.find? p).isSome := List.find?_isSome.2 ⟨a, ha, hp⟩
  exact Option.isSome_iff_exists.1 this

theorem linkAt_spec3 {v x y : Fin n} {h : Tri n} (hl : Tri.linkAt v h = some (x, y)) :
    (v, x) ∈ Tri.dirEdges h ∧ (x, y) ∈ Tri.dirEdges h ∧ (y, v) ∈ Tri.dirEdges h := by
  rcases h with ⟨a, b, c⟩
  simp only [Tri.linkAt] at hl
  split_ifs at hl with h1 h2 h3
  · simp only [Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl; subst h1; simp [Tri.dirEdges]
  · simp only [Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl; subst h2; simp [Tri.dirEdges]
  · simp only [Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl; subst h3; simp [Tri.dirEdges]

/-- A corner of a face. -/
def IsCorner (f : Tri n) (v : Fin n) : Prop := v = f.1 ∨ v = f.2.1 ∨ v = f.2.2

theorem linkAt_of_corner {f : Tri n} {v : Fin n} (h : IsCorner f v) : ∃ p, Tri.linkAt v f = some p := by
  rcases f with ⟨a, b, c⟩
  simp only [IsCorner] at h
  simp only [Tri.linkAt]
  rcases h with rfl | rfl | rfl <;> split_ifs <;> simp_all

theorem corner_of_mem_dirEdges {f : Tri n} {d : Fin n × Fin n} (h : d ∈ Tri.dirEdges f) :
    IsCorner f d.1 ∧ IsCorner f d.2 := by
  rcases f with ⟨a, b, c⟩
  simp only [Tri.dirEdges, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp [IsCorner]

/-- If `(v, a)` lies in the face `G` of `N` and `G` holds `(a, v)`… : `predV` reads the face holding `(a, v)`. -/
theorem predV_spec (N : Net n) {v a : Fin n} {G : Tri n} (hG : G ∈ N.faces) (hav : (a, v) ∈ Tri.dirEdges G) :
    (v, predV N.faces v a) ∈ Tri.dirEdges G := by
  obtain ⟨g, hg⟩ := find?_of_mem (p := fun g => decide ((a, v) ∈ Tri.dirEdges g)) hG (by simpa using hav)
  have hg1 := List.mem_of_find?_eq_some hg
  have hg2 : (a, v) ∈ Tri.dirEdges g := by simpa using List.find?_some hg
  have hgG : g = G := face_unique N hg1 hG hg2 hav
  subst hgG
  obtain ⟨p, hp⟩ := linkAt_of_corner (corner_of_mem_dirEdges hg2).2
  unfold predV
  rw [hg]
  dsimp only
  rw [hp]
  exact (linkAt_spec3 (by rw [hp])).1

theorem predV_of_link (N : Net n) {v x y : Fin n} (h : LinkRel N.faces v x y) : predV N.faces v y = x := by
  obtain ⟨g, hg, hl⟩ := List.mem_filterMap.1 h
  have h3 := linkAt_spec3 hl
  obtain ⟨g', hg'⟩ := find?_of_mem (p := fun g => decide ((y, v) ∈ Tri.dirEdges g)) hg (by simpa using h3.2.2)
  have hg'1 := List.mem_of_find?_eq_some hg'
  have hg'2 : (y, v) ∈ Tri.dirEdges g' := by simpa using List.find?_some hg'
  have : g' = g := face_unique N hg'1 hg hg'2 h3.2.2
  subst this
  unfold predV
  rw [hg']
  dsimp only
  rw [hl]

theorem iterate_of_reach (N : Net n) {v x y : Fin n} (h : Relation.ReflTransGen (LinkRel N.faces v) x y) :
    ∃ m, (predV N.faces v)^[m] y = x := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨m + 1, by rw [Function.iterate_succ_apply, predV_of_link N hbc, hm]⟩

/-- Pigeonhole: a point reached by iterating a self-map of a finite type is reached within `card` steps. -/
theorem iterate_short {α : Type*} [Fintype α] (f : α → α) (x y : α) :
    ∀ m, f^[m] x = y → ∃ m' ≤ Fintype.card α, f^[m'] x = y := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hle : m ≤ Fintype.card α
    · exact ⟨m, hle, hm⟩
    obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card α + 1) => f^[i.val] x) (by simp)
    have key : ∀ a b : Fin (Fintype.card α + 1), a.val < b.val → f^[a.val] x = f^[b.val] x →
        ∃ m' ≤ Fintype.card α, f^[m'] x = y := by
      intro a b hab hab'
      have hb : b.val ≤ Fintype.card α := Nat.lt_succ_iff.1 b.isLt
      refine ih (m - b.val + a.val) (by omega) ?_
      rw [← hm, Function.iterate_add_apply, hab', ← Function.iterate_add_apply]
      congr 1; omega
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact key i j h he
    · exact key j i h he.symm

/-- **The turn reaches its target.** Walking backwards round the link of `v` from the face holding `(v, a)`,
the crossings `turnV` lead to the face holding `(v, a')`, provided `a'` is reached within the fuel. -/
theorem turnV_chain (N : Net n) (v : Fin n) (x : Fin n → ℕ) (a' : Fin n) :
    ∀ (f : ℕ) (a : Fin n), (∃ m ≤ f, (predV N.faces v)^[m] a = a') →
      ∀ F ∈ N.faces, (v, a) ∈ Tri.dirEdges F → ∀ H ∈ N.faces, (v, a') ∈ Tri.dirEdges H →
        Chain N F (turnV N.faces v x a' f a) H := by
  intro f
  induction f with
  | zero =>
    intro a ⟨m, hm, hma⟩ F hF haF H hH haH
    have : m = 0 := by omega
    subst this
    simp only [Function.iterate_zero, id] at hma
    subst hma
    rw [face_unique N hF hH haF haH]
    exact .nil H
  | succ f ih =>
    intro a ⟨m, hm, hma⟩ F hF haF H hH haH
    simp only [turnV]
    split_ifs with haa
    · subst haa
      rw [face_unique N hF hH haF haH]
      exact .nil H
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := by
        rcases m with _ | m'
        · simp at hma; exact absurd hma haa
        · exact ⟨m', rfl⟩
      rw [Function.iterate_succ_apply] at hma
      have hd : (a, v) ∈ dirEdges N.faces := N.dirEdges_symm _ (List.mem_flatMap.2 ⟨F, hF, haF⟩)
      obtain ⟨G, hG, haG⟩ := List.mem_flatMap.1 hd
      exact .cons F G H _ _ hF haF hG haG
        (ih _ ⟨m', by omega, hma⟩ G hG (predV_spec N hG haG) H hH haH)

theorem mem_turnV {fs : List (Tri n)} {v : Fin n} {x : Fin n → ℕ} {a' : Fin n} :
    ∀ (f : ℕ) (a : Fin n), ∀ c ∈ turnV fs v x a' f a, c.x = x ∧ c.e.1 = v := by
  intro f
  induction f with
  | zero => intro a c hc; simp [turnV] at hc
  | succ f ih =>
    intro a c hc
    simp only [turnV] at hc
    split_ifs at hc
    · simp at hc
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨rfl, rfl⟩
      · exact ih _ c hc

/-! ## Small faces, cells and the crossings at one visit -/

theorem tri_support (k : ℕ) (f : Tri n) (t : Bool) (p : ℕ × ℕ) :
    ∀ y ∈ [(tri k f t p).1, (tri k f t p).2.1, (tri k f t p).2.2], ∀ v, 0 < y v → IsCorner f v := by
  rcases f with ⟨a, b, c⟩
  intro y hy v hv
  simp only [IsCorner]
  by_contra h
  push Not at h
  obtain ⟨ha, hb, hc⟩ := h
  cases t <;> simp only [tri, List.mem_cons, List.not_mem_nil, or_false] at hy <;>
    rcases hy with rfl | rfl | rfl <;> simp [wt_apply, ee_apply, ha, hb, hc] at hv

theorem dart_support {k : ℕ} {f : Tri n} {d : (Fin n → ℕ) × (Fin n → ℕ)} (h : d ∈ gDirEdges (smallFaces k f)) :
    (∀ v, 0 < d.1 v → IsCorner f v) ∧ (∀ v, 0 < d.2 v → IsCorner f v) := by
  obtain ⟨t, ht, hd⟩ := List.mem_flatMap.1 h
  have key : ∃ b p, t = tri k f b p := by
    simp only [smallFaces, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨p, -, rfl⟩ | ht
    · exact ⟨false, p, rfl⟩
    · split_ifs at ht
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 ht; exact ⟨true, p, rfl⟩
      · simp at ht
  obtain ⟨b, p, rfl⟩ := key
  have hs := tri_support k f b p
  rcases htri : tri k f b p with ⟨y1, y2, y3⟩
  rw [htri] at hs hd
  simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> exact ⟨hs _ (by simp), hs _ (by simp)⟩

theorem cell_spec (N : Net n) (k : ℕ) {d : (Fin n → ℕ) × (Fin n → ℕ)} (hd : d ∈ gDirEdges (latFaces N.faces k)) :
    ∃ A, cell N.faces k d = some A ∧ A ∈ N.faces ∧ d ∈ gDirEdges (smallFaces k A) := by
  obtain ⟨t, ht, hdt⟩ := List.mem_flatMap.1 hd
  obtain ⟨f, hf, htf⟩ := List.mem_flatMap.1 ht
  have hfd : d ∈ gDirEdges (smallFaces k f) := List.mem_flatMap.2 ⟨t, htf, hdt⟩
  obtain ⟨A, hA⟩ := find?_of_mem (p := fun f => decide (d ∈ gDirEdges (smallFaces k f))) hf (by simpa using hfd)
  exact ⟨A, hA, List.mem_of_find?_eq_some hA, by simpa using List.find?_some hA⟩

theorem sum_snd (N : Net n) {k : ℕ} (hk : 1 ≤ k) {d : (Fin n → ℕ) × (Fin n → ℕ)}
    (hd : d ∈ gDirEdges (latFaces N.faces k)) : ∑ v, d.2 v = k := by
  obtain ⟨U, P, Q, -, -, -, h2, hU⟩ := latEdge_form N k (x := d.1) (y := d.2) hd
  rw [h2]
  simp only [Pi.add_apply]
  rw [Finset.sum_add_distrib, hU, sum_ee]
  omega

theorem dart_ne {f : Tri n} (hf : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) {d : Fin n × Fin n}
    (h : d ∈ Tri.dirEdges f) : d.1 ≠ d.2 := by
  rcases f with ⟨a, b, c⟩
  obtain ⟨h1, h2, h3⟩ := hf
  simp only [Tri.dirEdges, List.mem_cons, List.not_mem_nil, or_false] at h
  simp only at h1 h2 h3
  rcases h with rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3

theorem dart_of_corners {f : Tri n} (hf : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) {a b : Fin n}
    (ha : IsCorner f a) (hb : IsCorner f b) (hab : a ≠ b) :
    (a, b) ∈ Tri.dirEdges f ∨ (b, a) ∈ Tri.dirEdges f := by
  rcases f with ⟨p, q, r⟩
  simp only [IsCorner] at ha hb
  simp only [Tri.dirEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all

theorem zero_off (x : Fin n → ℕ) {k : ℕ} (hs : ∑ v, x v = k) {v u : Fin n} (hv : x v = k) (hu : u ≠ v) :
    x u = 0 := by
  have : x u + x v ≤ ∑ w, x w := by
    rw [← Finset.sum_pair hu]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

theorem mem_crossV_x {fs : List (Tri n)} {k : ℕ} {x : Fin n → ℕ} {A A' : Tri n} :
    ∀ c ∈ crossV fs k x A A', c.x = x := by
  intro c hc
  unfold crossV at hc
  split_ifs at hc
  · simp at hc
  · split at hc
    · split at hc
      · exact (mem_turnV _ _ c hc).1
      · simp at hc
    · split at hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rw [hc]
      · simp at hc

/-- **The crossings at one visit.** If `x` is a lattice point of total `k` lying in the closed faces `A` and `A'`,
the crossings lead from `A` to `A'` and each is OK. -/
theorem crossV_spec (N : Net n) {k : ℕ} (hk : 1 ≤ k) {x : Fin n → ℕ} {A A' : Tri n} (hA : A ∈ N.faces)
    (hA' : A' ∈ N.faces) (hsupp : ∀ v, 0 < x v → IsCorner A v ∧ IsCorner A' v) (hsum : ∑ v, x v = k) :
    Chain N A (crossV N.faces k x A A') A' ∧ ∀ c ∈ crossV N.faces k x A A', c.OK N k := by
  unfold crossV
  split_ifs with hAA
  · subst hAA; exact ⟨.nil A, by simp⟩
  cases hv : (List.finRange n).find? (fun v => decide (x v = k)) with
  | some v =>
    have hxv : x v = k := by simpa using List.find?_some hv
    have hcA := hsupp v (by omega)
    obtain ⟨p, hp⟩ := linkAt_of_corner hcA.1
    obtain ⟨p', hp'⟩ := linkAt_of_corner hcA.2
    simp only [hp, hp']
    have h3 := linkAt_spec3 (x := p.1) (y := p.2) (by rw [hp])
    have h3' := linkAt_spec3 (x := p'.1) (y := p'.2) (by rw [hp'])
    have hs : p.1 ∈ linkSupport N.faces v :=
      List.mem_map.2 ⟨p, List.mem_filterMap.2 ⟨A, hA, hp⟩, rfl⟩
    have hs' : p'.1 ∈ linkSupport N.faces v :=
      List.mem_map.2 ⟨p', List.mem_filterMap.2 ⟨A', hA', hp'⟩, rfl⟩
    obtain ⟨m, hm⟩ := iterate_of_reach N ((N.link v).2 _ hs' _ hs)
    obtain ⟨m', hm'1, hm'2⟩ := iterate_short _ _ _ m hm
    have hch := turnV_chain N v x p'.1 n p.1 ⟨m', by simpa using hm'1, hm'2⟩ A hA h3.1 A' hA' h3'.1
    refine ⟨hch, fun c hc => ?_⟩
    obtain ⟨hcx, hce⟩ := mem_turnV _ _ c hc
    have hed := hch.edge_mem c hc
    obtain ⟨f, hf, hef⟩ := List.mem_flatMap.1 hed
    have hne := dart_ne (N.distinct f hf) hef
    rw [hce] at hne
    refine ⟨hed, fun u hu => ?_, ?_, ?_⟩
    · left; rw [hce]; by_contra h; rw [hcx, zero_off x hsum hxv h] at hu; omega
    · rw [hcx, hce, hxv, zero_off x hsum hxv (Ne.symm hne)]; rfl
    · rw [hcx, hce, hxv]; exact hk
  | none =>
    have hnov : ∀ v, x v ≠ k := by
      intro v hv'
      have := (List.find?_eq_none.1 hv) v (List.mem_finRange v)
      simp [hv'] at this
    obtain ⟨a, ha⟩ : ∃ a, 0 < x a := by
      by_contra h; push Not at h
      have : ∑ v, x v = 0 := Finset.sum_eq_zero fun v _ => Nat.le_zero.1 (h v)
      omega
    obtain ⟨b, hba, hb⟩ : ∃ b, b ≠ a ∧ 0 < x b := by
      by_contra h; push Not at h
      have : ∑ v, x v = x a := Finset.sum_eq_single a (fun b _ hb => Nat.le_zero.1 (h b hb)) (by simp)
      exact hnov a (by omega)
    obtain ⟨haA, haA'⟩ := hsupp a ha
    obtain ⟨hbA, hbA'⟩ := hsupp b hb
    have hex : ∃ d ∈ Tri.dirEdges A, d.swap ∈ Tri.dirEdges A' := by
      rcases dart_of_corners (N.distinct A hA) haA hbA (Ne.symm hba) with h1 | h1 <;>
        rcases dart_of_corners (N.distinct A' hA') haA' hbA' (Ne.symm hba) with h2 | h2
      · exact absurd (face_unique N hA hA' h1 h2) hAA
      · exact ⟨_, h1, h2⟩
      · exact ⟨_, h1, h2⟩
      · exact absurd (face_unique N hA hA' h1 h2) hAA
    obtain ⟨d0, hd0, hd0'⟩ := hex
    obtain ⟨d, hd⟩ := find?_of_mem (p := fun d => decide (d.swap ∈ Tri.dirEdges A')) hd0 (by simpa using hd0')
    simp only [hd]
    have hdA := List.mem_of_find?_eq_some hd
    have hdA' : d.swap ∈ Tri.dirEdges A' := by simpa using List.find?_some hd
    refine ⟨.cons A A' A' _ [] hA hdA hA' hdA' (.nil A'), fun c hc => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    obtain ⟨i, hi⟩ := (mem_dirEdges_iff A d).1 hdA
    obtain ⟨j, hj⟩ := (mem_dirEdges_iff A' d.swap).1 hdA'
    have hsupp2 : ∀ u, 0 < x u → u = d.1 ∨ u = d.2 := by
      intro u hu
      obtain ⟨huA, huA'⟩ := hsupp u hu
      have h1 := (corners A i u).1 huA
      have h2 := (corners A' j u).1 huA'
      rw [hi] at h1; rw [hj] at h2
      simp only [Prod.fst_swap, Prod.snd_swap] at h2
      rcases h1 with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1
      rcases h2 with h2 | h2 | h2
      · exact Or.inr h2
      · exact Or.inl h2
      exact absurd (h2.symm.trans h1) (net_noFold N A hA A' hA' i j (by rw [hi, hj]))
    have hne := dart_ne (N.distinct A hA) hdA
    have hs2 := sum_two hne hsupp2
    refine ⟨List.mem_flatMap.2 ⟨A, hA, hdA⟩, hsupp2, by simp only; omega, ?_⟩
    simp only
    by_contra h
    exact hnov d.2 (by omega)

theorem mem_crossA_x {fs : List (Tri n)} {k : ℕ}
    (pp : ((Fin n → ℕ) × (Fin n → ℕ)) × ((Fin n → ℕ) × (Fin n → ℕ))) :
    ∀ c ∈ crossA fs k pp, c.x = pp.1.2 := by
  intro c hc
  unfold crossA at hc
  split at hc
  · exact mem_crossV_x c hc
  · simp at hc

/-! ## The whole word -/

theorem cyc_eq_zip {α : Type*} (l : List α) : cyc l = l.zip (l.rotate 1) := by
  cases l with
  | nil => rfl
  | cons a r => rw [cyc_cons]; simp

theorem zip_link {α : Type*} :
    ∀ (A B : List (α × α)), A.map Prod.snd = B.map Prod.fst → ∀ p ∈ A.zip B, p.1.2 = p.2.1
  | [], _, _, p, hp => by simp at hp
  | _ :: _, [], _, p, hp => by simp at hp
  | a :: A, b :: B, h, p, hp => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h.1
    · exact zip_link A B h.2 p hp

theorem mem_cyc_cyc {α : Type*} {w : List α} {p : (α × α) × (α × α)} (hp : p ∈ cyc (cyc w)) :
    p.1 ∈ cyc w ∧ p.2 ∈ cyc w ∧ p.1.2 = p.2.1 := by
  refine ⟨fst_mem_of_mem_cyc hp, snd_mem_of_mem_cyc hp, ?_⟩
  rw [cyc_eq_zip (cyc w)] at hp
  refine zip_link _ _ ?_ p hp
  rw [map_snd_cyc, List.map_rotate, map_fst_cyc]

theorem walk_dart (N : Net n) (k : ℕ) {w : List (Fin n → ℕ)} (hw : IsWalk (latFaces N.faces k) w)
    (h2 : 2 ≤ w.length) {d : (Fin n → ℕ) × (Fin n → ℕ)} (hd : d ∈ cyc w) : d ∈ gDirEdges (latFaces N.faces k) := by
  rcases hw with h1 | ⟨-, hw⟩
  · omega
  obtain ⟨i, rfl⟩ := mem_cyc_get hd
  exact hw i

/-- **(a)'s word is a closed chain of crossings, each OK**, for every walk of `kN` with at least two vertices. -/
theorem wordA_chain (N : Net n) {k : ℕ} (hk : 1 ≤ k) {w : List (Fin n → ℕ)}
    (hw : IsWalk (latFaces N.faces k) w) (h2 : 2 ≤ w.length) :
    ∃ F, Chain N F (wordA N.faces k w) F ∧ ∀ c ∈ wordA N.faces k w, c.OK N k := by
  have hw1 : w.length ≠ 1 := by omega
  unfold wordA
  rw [if_neg hw1]
  obtain ⟨s, r, hsr⟩ : ∃ s r, cyc w = s :: r := by
    cases h : cyc w with
    | nil => have := length_cyc w; rw [h] at this; simp at this; omega
    | cons s r => exact ⟨s, r, rfl⟩
  have hs : s ∈ cyc w := by rw [hsr]; exact List.mem_cons_self
  obtain ⟨F0, -, -, -⟩ := cell_spec N k (walk_dart N k hw h2 hs)
  let g : (Fin n → ℕ) × (Fin n → ℕ) → Tri n := fun d => (cell N.faces k d).getD F0
  have hvisit : ∀ p ∈ cyc (cyc w), Chain N (g p.1) (crossA N.faces k p) (g p.2) ∧
      ∀ c ∈ crossA N.faces k p, c.OK N k := by
    intro p hp
    obtain ⟨h1, h2', h12⟩ := mem_cyc_cyc hp
    obtain ⟨A, hcA, hA, hdA⟩ := cell_spec N k (walk_dart N k hw h2 h1)
    obtain ⟨A', hcA', hA', hdA'⟩ := cell_spec N k (walk_dart N k hw h2 h2')
    have hg1 : g p.1 = A := by simp only [g, hcA, Option.getD_some]
    have hg2 : g p.2 = A' := by simp only [g, hcA', Option.getD_some]
    have hcr : crossA N.faces k p = crossV N.faces k p.1.2 A A' := by
      unfold crossA; rw [hcA, hcA']
    rw [hg1, hg2, hcr]
    refine crossV_spec N hk hA hA' (fun v hv => ⟨(dart_support hdA).2 v hv, ?_⟩)
      (sum_snd N hk (walk_dart N k hw h2 h1))
    rw [h12] at hv
    exact (dart_support hdA').1 v hv
  refine ⟨g s, ?_, ?_⟩
  · rw [hsr, cyc_cons]
    refine chain_flatMap g _ s r s fun p hp => (hvisit p ?_).1
    rw [hsr, cyc_cons]; exact hp
  · intro c hc
    obtain ⟨p, hp, hcp⟩ := List.mem_flatMap.1 hc
    exact (hvisit p hp).2 c hcp

/-- **Item 393(a)'s word is dually adjacent**, for every walk of `kN`: no hypothesis. -/
theorem cycAdj_wordA (N : Net n) {k : ℕ} (hk : 1 ≤ k) {w : List (Fin n → ℕ)}
    (hw : IsWalk (latFaces N.faces k) w) : CycAdj N (wordA N.faces k w) := by
  by_cases h1 : w.length = 1
  · unfold wordA; rw [if_pos h1]; intro p hp; simp at hp
  have h2 : 2 ≤ w.length := by
    rcases hw with h | ⟨h, -⟩
    · exact absurd h h1
    · exact h
  obtain ⟨F, hF, -⟩ := wordA_chain N hk hw h2
  exact hF.cycAdj

/-- Every crossing of (a)'s word is a crossing of `kN` on an edge of `N`. -/
theorem wordA_OK (N : Net n) {k : ℕ} (hk : 1 ≤ k) {w : List (Fin n → ℕ)}
    (hw : IsWalk (latFaces N.faces k) w) : ∀ c ∈ wordA N.faces k w, c.OK N k := by
  by_cases h1 : w.length = 1
  · unfold wordA; rw [if_pos h1]; intro c hc; simp at hc
  have h2 : 2 ≤ w.length := by
    rcases hw with h | ⟨h, -⟩
    · exact absurd h h1
    · exact h
  exact (wordA_chain N hk hw h2).choose_spec.2

theorem map_mid_cyc_cyc {α : Type*} (w : List α) :
    (cyc (cyc w)).map (fun pp => pp.1.2) = w.rotate 1 := by
  have : (fun pp : (α × α) × (α × α) => pp.1.2) = Prod.snd ∘ Prod.fst := rfl
  rw [this, ← List.map_map, map_fst_cyc, map_snd_cyc]

/-- **Lemma 1, summed form, for (a)'s word.** -/
theorem cycSum_wordA_le (N : Net n) (k : ℕ) {w : List (Fin n → ℕ)} (hw : IsWalk (latFaces N.faces k) w) :
    cycSum l1 ((wordA N.faces k w).map Cross.x) ≤ 2 * gWalkLen w := by
  unfold wordA gWalkLen
  split_ifs with h1
  · simp [cycSum]
  · have h2 : 2 ≤ w.length := by
      rcases hw with h | ⟨h, -⟩
      · exact absurd h h1
      · exact h
    refine (cycSum_flatMap l1_triangle l1_self Cross.x (fun pp => pp.1.2) (crossA N.faces k)
      (fun pp c hc => mem_crossA_x pp c hc) (cyc (cyc w))).trans ?_
    rw [map_mid_cyc_cyc, cycSum_rotate, cycSum_walk N k hw h2]

/-- **Lemmas 1 and 2 for a walk, with no hypothesis left.** For any ring `R` of (a)'s word, the rounded loops at
thresholds `0, …, k - 1` have total length at most `len w`. -/
theorem sum_len_ringA_le (N : Net n) {k : ℕ} (hk : 1 ≤ k) {w : List (Fin n → ℕ)}
    (hw : IsWalk (latFaces N.faces k) w) {R : List (Cross n)} (hR : IsRing (wordA N.faces k w) R) :
    ∑ j ∈ Finset.range k, loopLen (R.map (Cross.round j)) ≤ gWalkLen w := by
  have h1 := two_sum_loopLen_le_of_ring hR (cycAdj_wordA N hk hw) (wordA_OK N hk hw)
  have h2 := cycSum_wordA_le N k hw
  exact_mod_cast (by linarith : ((∑ j ∈ Finset.range k, loopLen (R.map (Cross.round j)) : ℕ) : ℤ) ≤ gWalkLen w)

/-- **Lemma 4(a) + step 5 for (a)'s word.** As `exists_short_round`, with `S(w)` replaced by (a)'s word; the
hypothesis `hpairs` (Lemma 4's geometric part) remains. -/
theorem exists_short_roundA (N : Net n) {k c : ℕ} (hk : 1 ≤ k) {w : List (Fin n → ℕ)}
    (hw : IsWalk (latFaces N.faces k) w) {v : Fin n} {P : List (Cross n)}
    (hP : Red (wordA N.faces k w) P)
    (hpairs : ∀ p ∈ cyc P, (Adj N p.1 p.2 ∧ ¬ IsRet p.1 p.2) ∨ Near k v p.1 ∨ Near k v p.2)
    (hL : gWalkLen w < (k - 2) * (c + 1)) :
    ∃ j ∈ Finset.Icc 1 (k - 2), loopLen (P.map (Cross.round j)) ≤ c := by
  have hOK : ∀ c ∈ P, c.OK N k := fun c hc => wordA_OK N hk hw c (hP.mem c hc)
  have h1 := lemma4a hOK hpairs
  have h2 := hP.cycSum_le l1_triangle l1_self Cross.x
  have h3 := cycSum_wordA_le N k hw
  have : ((∑ j ∈ Finset.Icc 1 (k - 2), loopLen (P.map (Cross.round j)) : ℕ) : ℤ) ≤ gWalkLen w := by linarith
  refine exists_threshold _ _ (L := gWalkLen w) (by exact_mod_cast this) ?_
  rw [Nat.card_Icc]
  convert hL using 2

/-! ## Lemma 4's geometric part: window crossings, and a word split into a common part and a window -/

/-- A crossing at a lattice point within one step of the vertex `v` is `Near k v`. -/
theorem near_of_OK {N : Net n} {k : ℕ} (hk : 2 ≤ k) {c : Cross n} (hc : c.OK N k) {v : Fin n}
    (hv : k - 1 ≤ c.x v) : Near k v c :=
  ⟨hc.supp v (by omega), hv⟩

/-- A lattice neighbour of a vertex `v` of `N` (in `kN`) has `v`-coordinate at least `k - 1`. -/
theorem nbr_coord (N : Net n) (k : ℕ) {x y : Fin n → ℕ} (hE : (x, y) ∈ gDirEdges (latFaces N.faces k))
    {v : Fin n} : (x v = k → k - 1 ≤ y v) ∧ (y v = k → k - 1 ≤ x v) := by
  obtain ⟨U, P, Q, -, -, rfl, rfl, -⟩ := latEdge_form N k hE
  simp only [Pi.add_apply, ee_apply]
  constructor <;> intro h <;> split_ifs at * <;> omega

/-- **Window crossings are near `v`.** Every crossing of (a)'s word at a visit to a point within one step of `v`
is `Near k v`. -/
theorem crossA_near (N : Net n) {k : ℕ} (hk : 2 ≤ k) {w : List (Fin n → ℕ)} (hw : IsWalk (latFaces N.faces k) w)
    (h1 : w.length ≠ 1) {p : ((Fin n → ℕ) × (Fin n → ℕ)) × ((Fin n → ℕ) × (Fin n → ℕ))} (hp : p ∈ cyc (cyc w)) {v : Fin n}
    (hv : k - 1 ≤ p.1.2 v) : ∀ c ∈ crossA N.faces k p, Near k v c := by
  intro c hc
  have hcw : c ∈ wordA N.faces k w := by
    unfold wordA; rw [if_neg h1]; exact List.mem_flatMap.2 ⟨p, hp, hc⟩
  refine near_of_OK hk (wordA_OK N (by omega) hw c hcw) ?_
  rw [mem_crossA_x p c hc]; exact hv

theorem Chain.cancel_mid {N : Net n} {c c' : Cross n} (hr : IsRet c c') {B : List (Cross n)} :
    ∀ (A : List (Cross n)) {F H : Tri n}, Chain N F (A ++ c :: c' :: B) H → Chain N F (A ++ B) H
  | [], F, H, h => by
    cases h with
    | cons _ G _ _ _ hF hc hG hc' h2 =>
      cases h2 with
      | cons _ G2 _ _ _ _ hcG hG2 hc'' h3 =>
        unfold IsRet at hr
        rw [hr, Prod.swap_swap] at hc''
        rw [face_unique N hG2 hF hc'' hc] at h3
        exact h3
  | a :: A, F, H, h => by
    cases h with
    | cons _ G _ _ _ hF hc hG hc' h2 => exact .cons F G H a _ hF hc hG hc' (Chain.cancel_mid hr A h2)

theorem red_cancel_mid {A B : List (Cross n)} {c c' : Cross n} (hr : IsRet c c') :
    Red (A ++ c :: c' :: B) (A ++ B) := by
  have e1 : (A ++ c :: c' :: B).rotate A.length = c :: c' :: (B ++ A) := by
    rw [List.rotate_append_length_eq]; simp
  have e2 : (B ++ A).rotate B.length = A ++ B := List.rotate_append_length_eq B A
  refine Relation.ReflTransGen.head (RedStep.rot _ A.length) ?_
  rw [e1]
  refine Relation.ReflTransGen.head (RedStep.cancel c c' _ hr) ?_
  refine Relation.ReflTransGen.single ?_
  rw [← e2]
  exact RedStep.rot _ _

/-- Every list of crossings has a path reduction (no return between consecutive members), reached by cancelling
returns in place; cancelling in place, with any tail, is a reduction of the whole word. -/
theorem exists_path_reduced (C : List (Cross n)) :
    ∃ C', (∀ X, Red (C ++ X) (C' ++ X)) ∧ ∀ p ∈ C'.zip C'.tail, ¬ IsRet p.1 p.2 := by
  induction C using (measure List.length).wf.induction with
  | _ C ih =>
    by_cases h : ∃ p ∈ C.zip C.tail, IsRet p.1 p.2
    · obtain ⟨p, hp, hr⟩ := h
      obtain ⟨A, B, rfl⟩ := mem_zip_tail_iff hp
      obtain ⟨C', h1, h2⟩ := ih (A ++ B) (by show (A ++ B).length < (A ++ p.1 :: p.2 :: B).length; simp)
      refine ⟨C', fun X => ?_, h2⟩
      have : Red ((A ++ p.1 :: p.2 :: B) ++ X) ((A ++ B) ++ X) := by
        simpa using red_cancel_mid (A := A) (B := B ++ X) hr
      exact this.trans (h1 X)
    · push Not at h
      exact ⟨C, fun X => Relation.ReflTransGen.refl, h⟩

theorem mem_zip_tail_append {α : Type*} :
    ∀ (A B : List α) (p : α × α), p ∈ (A ++ B).zip (A ++ B).tail → p ∈ A.zip A.tail ∨ p.1 ∈ B ∨ p.2 ∈ B
  | [], B, p, h => Or.inr (Or.inl (List.of_mem_zip h).1)
  | [a], B, p, h => by
    cases B with
    | nil => simp at h
    | cons b B =>
      simp only [List.cons_append, List.nil_append, List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inr (Or.inr (by simp))
      · exact Or.inr (Or.inl (List.of_mem_zip h).1)
  | a :: b :: A, B, p, h => by
    simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · left; simp
    · rcases mem_zip_tail_append (b :: A) B p (by simpa using h) with h | h
      · left; simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]; exact Or.inr (by simpa using h)
      · exact Or.inr h

/-- **Lemma 4(a) and step 5 at an event, from the split.** Let (a)'s word reduce (by any rotations and
cancellations) to `C ++ X`, where every crossing of the window `X` is near `v` and `X` is nonempty. Reduce `C` in
place; then some threshold `j ∈ {1, …, k - 2}` rounds the result to a loop of at most `c` steps, when
`len w < (k - 2)(c + 1)`. No adjacency hypothesis is left. -/
theorem exists_short_round_split (N : Net n) {k c : ℕ} (hk : 2 ≤ k) {w : List (Fin n → ℕ)}
    (hw : IsWalk (latFaces N.faces k) w) {v : Fin n} {C X : List (Cross n)}
    (hCX : Red (wordA N.faces k w) (C ++ X)) (hX : ∀ c ∈ X, Near k v c) (hXne : X ≠ [])
    (hL : gWalkLen w < (k - 2) * (c + 1)) :
    ∃ C', Red (wordA N.faces k w) (C' ++ X) ∧ (∀ p ∈ C'.zip C'.tail, ¬ IsRet p.1 p.2) ∧
      ∃ j ∈ Finset.Icc 1 (k - 2), loopLen ((C' ++ X).map (Cross.round j)) ≤ c := by
  obtain ⟨C', h1, h2⟩ := exists_path_reduced C
  replace h1 := h1 X
  have hP : Red (wordA N.faces k w) (C' ++ X) := hCX.trans h1
  refine ⟨C', hP, h2, exists_short_roundA N (v := v) (by omega) hw hP ?_ hL⟩
  have hadj := Red.cycAdj hP (cycAdj_wordA N (by omega) hw)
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
  · -- the closing pair starts at the last crossing, which lies in `X`
    have hlast : (a :: r).getLast (List.cons_ne_nil a r) ∈ X := by
      have e : (a :: r).getLast (List.cons_ne_nil a r) = (C' ++ X).getLast (by rw [har]; exact List.cons_ne_nil a r) := by
        congr 1; rw [har]
      rw [e, List.getLast_append_of_ne_nil _ hXne]
      exact List.getLast_mem hXne
    exact Or.inr (Or.inl (hX _ hlast))

/-- **Lemma 4(b) from the split.** With the common part `C` reduced the same way on both sides, and windows `X`, `X'`
of crossings near `v`, every threshold `j ∈ {1, …, k - 2}` rounds the two sides to `C_j` followed by pauses at `v`:
equal lengths when both windows are nonempty, and the side with an empty window no longer than the other. -/
theorem lemma4b_split {N : Net n} {k : ℕ} {v : Fin n} {C X X' : List (Cross n)}
    (hOK : ∀ c ∈ X, c.OK N k) (hOK' : ∀ c ∈ X', c.OK N k) (hX : ∀ c ∈ X, Near k v c)
    (hX' : ∀ c ∈ X', Near k v c) {j : ℕ} (hj : j ∈ Finset.Icc 1 (k - 2)) :
    (C ++ X).map (Cross.round j) = C.map (Cross.round j) ++ List.replicate X.length v ∧
    (C ++ X').map (Cross.round j) = C.map (Cross.round j) ++ List.replicate X'.length v ∧
    (X ≠ [] → X' ≠ [] →
      loopLen ((C ++ X).map (Cross.round j)) = loopLen ((C ++ X').map (Cross.round j))) ∧
    loopLen (C.map (Cross.round j)) ≤ loopLen ((C ++ X).map (Cross.round j)) := by
  have e1 : (C ++ X).map (Cross.round j) = C.map (Cross.round j) ++ List.replicate X.length v := by
    rw [List.map_append, window_round hOK hX hj]
  have e2 : (C ++ X').map (Cross.round j) = C.map (Cross.round j) ++ List.replicate X'.length v := by
    rw [List.map_append, window_round hOK' hX' hj]
  refine ⟨e1, e2, fun hne hne' => ?_, ?_⟩
  · rw [e1, e2]
    obtain ⟨m, hm⟩ : ∃ m, X.length = m + 1 := ⟨X.length - 1, by have := List.length_pos_of_ne_nil hne; omega⟩
    obtain ⟨m', hm'⟩ : ∃ m, X'.length = m + 1 :=
      ⟨X'.length - 1, by have := List.length_pos_of_ne_nil hne'; omega⟩
    rw [hm, hm', loopLen_window, loopLen_window]
  · rw [e1]; exact loopLen_le_window _ _

/-! ## The split of (a)'s word at a move -/

section Split

variable {V : Type*}

/-- The consecutive triples of a path, as pairs of darts. -/
def pv : List V → List ((V × V) × (V × V))
  | a :: b :: c :: t => ((a, b), (b, c)) :: pv (b :: c :: t)
  | _ => []

/-- Consecutive pairs of a path. -/
def pp (L : List V) : List (V × V) := L.zip L.tail

@[simp] theorem pp_cons2 (a b : V) (t : List V) : pp (a :: b :: t) = (a, b) :: pp (b :: t) := rfl
@[simp] theorem pp_single (a : V) : pp [a] = [] := rfl

theorem pp_snoc_zip : ∀ (a : V) (r : List V) (x : V), pp (a :: r ++ [x]) = (a :: r).zip (r ++ [x])
  | a, [], x => rfl
  | a, b :: r, x => by
    simp only [List.cons_append] at *
    rw [pp_cons2, ← List.cons_append, pp_snoc_zip b r x]
    rfl

theorem pp_snoc : ∀ (a : V) (L : List V) (x : V),
    pp (a :: L ++ [x]) = pp (a :: L) ++ [((a :: L).getLast (List.cons_ne_nil a L), x)]
  | a, [], x => rfl
  | a, b :: L, x => by
    simp only [List.cons_append] at *
    rw [pp_cons2, ← List.cons_append, pp_snoc b L x, pp_cons2, List.getLast_cons (List.cons_ne_nil b L)]
    rfl

theorem cyc_eq_pp (a : V) (r : List V) : cyc (a :: r) = pp (a :: r ++ [a]) := by
  rw [cyc_cons, pp_snoc_zip]

theorem pv_eq_pp : ∀ (L : List V), pv L = pp (pp L)
  | [] => rfl
  | [a] => rfl
  | [a, b] => rfl
  | a :: b :: c :: t => by
    rw [pv, pv_eq_pp (b :: c :: t), pp_cons2, pp_cons2, pp_cons2]
    rfl

theorem cyc_cyc_eq_pv (a b : V) (t : List V) : cyc (cyc (a :: b :: t)) = pv (a :: b :: t ++ [a, b]) := by
  rw [pv_eq_pp]
  have h1 : pp (a :: b :: t ++ [a, b]) = cyc (a :: b :: t) ++ [(a, b)] := by
    rw [show a :: b :: t ++ [a, b] = a :: (b :: t ++ [a]) ++ [b] by simp, pp_snoc, cyc_eq_pp]
    congr 2
    rw [List.getLast_cons (by simp)]; simp
  rw [h1]
  have h2 : cyc (a :: b :: t) = (a, b) :: (b :: t).zip (t ++ [a]) := by rw [cyc_cons]; rfl
  rw [h2, cyc_eq_pp]

theorem pv_append : ∀ (L0 : List V) (x y : V) (M : List V),
    pv (L0 ++ x :: y :: M) = pv (L0 ++ [x, y]) ++ pv (x :: y :: M)
  | [], x, y, M => by simp [pv]
  | [a], x, y, M => by simp [pv]
  | a :: b :: L0, x, y, M => by
    have ih := pv_append (b :: L0) x y M
    cases L0 with
    | nil => simp only [List.cons_append, List.nil_append, pv] at ih ⊢
    | cons c L0 => simp only [List.cons_append, pv] at ih ⊢; rw [ih]

end Split

theorem red_flatMap_rotate {α : Type*} (f : α → List (Cross n)) (L : List α) :
    Red (L.flatMap f) ((L.rotate 1).flatMap f) := by
  cases L with
  | nil => exact Relation.ReflTransGen.refl
  | cons a r =>
    rw [List.rotate_cons_succ, List.rotate_zero, List.flatMap_cons, List.flatMap_append, List.flatMap_singleton]
    have := RedStep.rot (f a ++ r.flatMap f) (f a).length
    rw [List.rotate_append_length_eq] at this
    exact Relation.ReflTransGen.single this

theorem red_append_swap (A B : List (Cross n)) : Red (A ++ B) (B ++ A) := by
  have := RedStep.rot (A ++ B) A.length
  rw [List.rotate_append_length_eq] at this
  exact Relation.ReflTransGen.single this

/-- Rotating the walk rotates (a)'s word. -/
theorem red_wordA_rotate (fs : List (Tri n)) (k : ℕ) {w : List (Fin n → ℕ)} (h2 : 2 ≤ w.length) :
    Red (wordA fs k w) (wordA fs k (w.rotate 1)) := by
  unfold wordA
  rw [if_neg (by omega), if_neg (by rw [List.length_rotate]; omega), cyc_rotate_one, cyc_rotate_one]
  exact red_flatMap_rotate _ _

theorem wordA_eq (fs : List (Tri n)) (k : ℕ) (a b : Fin n → ℕ) (t : List (Fin n → ℕ)) :
    wordA fs k (a :: b :: t) = (pv (a :: b :: t ++ [a, b])).flatMap (crossA fs k) := by
  unfold wordA; rw [if_neg (by simp), cyc_cyc_eq_pv]

theorem mem_window {fs : List (Tri n)} {k : ℕ} {W : List (((Fin n → ℕ) × (Fin n → ℕ)) × ((Fin n → ℕ) × (Fin n → ℕ)))}
    {S : Set (Fin n → ℕ)} (hW : ∀ p ∈ W, p.1.2 ∈ S) : ∀ c ∈ W.flatMap (crossA fs k), c.x ∈ S := by
  intro c hc
  obtain ⟨p, hp, hcp⟩ := List.mem_flatMap.1 hc
  rw [mem_crossA_x p c hcp]; exact hW p hp

/-- **The split at an insertion** `u w p ↦ u z w p` (and so, read backwards, at a deletion): (a)'s words of the two
walks reduce, by rotation alone, to one common part followed by windows whose crossings sit at the corners. -/
theorem split_ins (fs : List (Tri n)) (k : ℕ) (u z w1 : Fin n → ℕ) (p : List (Fin n → ℕ)) :
    ∃ C Xo Xn, Red (wordA fs k (u :: w1 :: p)) (C ++ Xo) ∧ Red (wordA fs k (u :: z :: w1 :: p)) (C ++ Xn) ∧
      (∀ c ∈ Xo, c.x ∈ ({u, w1} : Set (Fin n → ℕ))) ∧ (∀ c ∈ Xn, c.x ∈ ({u, z, w1} : Set (Fin n → ℕ))) := by
  obtain ⟨q, rest, hq⟩ : ∃ q rest, p ++ [u] = q :: rest := by
    cases p with
    | nil => exact ⟨u, [], rfl⟩
    | cons a p => exact ⟨a, p ++ [u], rfl⟩
  set L0 := (w1 :: p).dropLast
  set x := (w1 :: p).getLast (List.cons_ne_nil _ _)
  have hL : w1 :: p = L0 ++ [x] := (List.dropLast_append_getLast _).symm
  have ro : (u :: w1 :: p).rotate 1 = L0 ++ [x, u] := by
    rw [List.rotate_cons_succ, List.rotate_zero, hL]; simp
  have rn : ((u :: z :: w1 :: p).rotate 1).rotate 1 = L0 ++ [x, u, z] := by
    rw [List.rotate_rotate, show (u :: z :: w1 :: p) = [u, z] ++ (w1 :: p) from rfl,
      show 1 + 1 = [u, z].length from rfl, List.rotate_append_length_eq, hL]; simp
  have hL2 : L0 ++ [x, u] = w1 :: q :: rest := by
    rw [← ro, List.rotate_cons_succ, List.rotate_zero, List.cons_append, hq]
  have hL3 : L0 ++ [x, u, z] = w1 :: q :: (rest ++ [z]) := by
    rw [show L0 ++ [x, u, z] = (L0 ++ [x, u]) ++ [z] by simp, hL2]; simp
  have wo : wordA fs k (L0 ++ [x, u]) = (pv (L0 ++ [x, u])).flatMap (crossA fs k) ++
      [((x, u), (u, w1)), ((u, w1), (w1, q))].flatMap (crossA fs k) := by
    rw [hL2, wordA_eq, ← hL2, show L0 ++ [x, u] ++ [w1, q] = L0 ++ x :: u :: [w1, q] by simp, pv_append]
    simp [pv, List.flatMap_append]
  have wn : wordA fs k (L0 ++ [x, u, z]) = (pv (L0 ++ [x, u])).flatMap (crossA fs k) ++
      [((x, u), (u, z)), ((u, z), (z, w1)), ((z, w1), (w1, q))].flatMap (crossA fs k) := by
    rw [hL3, wordA_eq, ← hL3, show L0 ++ [x, u, z] ++ [w1, q] = L0 ++ x :: u :: [z, w1, q] by simp, pv_append]
    simp [pv, List.flatMap_append]
  refine ⟨(pv (L0 ++ [x, u])).flatMap (crossA fs k), [((x, u), (u, w1)), ((u, w1), (w1, q))].flatMap (crossA fs k),
    [((x, u), (u, z)), ((u, z), (z, w1)), ((z, w1), (w1, q))].flatMap (crossA fs k), ?_, ?_, mem_window ?_,
    mem_window ?_⟩
  · rw [← wo, ← ro]; exact red_wordA_rotate fs k (by simp)
  · rw [← wn, ← rn]
    exact (red_wordA_rotate fs k (by simp)).trans (red_wordA_rotate fs k (by simp))
  · intro p hp; simp at hp; rcases hp with rfl | rfl <;> simp
  · intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> simp

theorem two_head {α : Type*} (L : List α) (x u : α) : ∃ q q2 rest, L ++ [x, u] = q :: q2 :: rest := by
  rcases L with _ | ⟨a, _ | ⟨b, L⟩⟩
  · exact ⟨x, u, [], rfl⟩
  · exact ⟨a, x, [u], rfl⟩
  · exact ⟨a, b, L ++ [x, u], rfl⟩

/-- **The split at a spike** `u p ↦ u v u p` (and so, read backwards, at an unspike). -/
theorem split_spike (fs : List (Tri n)) (k : ℕ) (u v : Fin n → ℕ) (p : List (Fin n → ℕ)) (hp : p ≠ []) :
    ∃ C Xo Xn, Red (wordA fs k (u :: p)) (C ++ Xo) ∧ Red (wordA fs k (u :: v :: u :: p)) (C ++ Xn) ∧
      (∀ c ∈ Xo, c.x ∈ ({u} : Set (Fin n → ℕ))) ∧ (∀ c ∈ Xn, c.x ∈ ({u, v} : Set (Fin n → ℕ))) := by
  set L0 := p.dropLast
  set x := p.getLast hp
  have hL : p = L0 ++ [x] := (List.dropLast_append_getLast hp).symm
  obtain ⟨q, q2, rest, hq⟩ : ∃ q q2 rest, L0 ++ [x, u] = q :: q2 :: rest := two_head L0 x u
  have ro : (u :: p).rotate 1 = L0 ++ [x, u] := by
    rw [List.rotate_cons_succ, List.rotate_zero, hL]; simp
  have rn : (((u :: v :: u :: p).rotate 1).rotate 1).rotate 1 = L0 ++ [x, u, v, u] := by
    rw [List.rotate_rotate, List.rotate_rotate, show (u :: v :: u :: p) = [u, v, u] ++ p from rfl,
      show 1 + 1 + 1 = [u, v, u].length from rfl, List.rotate_append_length_eq, hL]; simp
  have hq' : L0 ++ [x, u, v, u] = q :: q2 :: (rest ++ [v, u]) := by
    rw [show L0 ++ [x, u, v, u] = (L0 ++ [x, u]) ++ [v, u] by simp, hq]; simp
  have wo : wordA fs k (L0 ++ [x, u]) = (pv (L0 ++ [x, u])).flatMap (crossA fs k) ++
      [((x, u), (u, q))].flatMap (crossA fs k) ++ crossA fs k ((u, q), (q, q2)) := by
    rw [hq, wordA_eq, ← hq, show L0 ++ [x, u] ++ [q, q2] = L0 ++ x :: u :: [q, q2] by simp, pv_append]
    simp [pv, List.flatMap_append]
  have wn : wordA fs k (L0 ++ [x, u, v, u]) = (pv (L0 ++ [x, u])).flatMap (crossA fs k) ++
      [((x, u), (u, v)), ((u, v), (v, u)), ((v, u), (u, q))].flatMap (crossA fs k) ++
        crossA fs k ((u, q), (q, q2)) := by
    rw [hq', wordA_eq, ← hq', show L0 ++ [x, u, v, u] ++ [q, q2] = L0 ++ x :: u :: [v, u, q, q2] by simp,
      pv_append]
    simp [pv, List.flatMap_append]
  refine ⟨crossA fs k ((u, q), (q, q2)) ++ (pv (L0 ++ [x, u])).flatMap (crossA fs k),
    [((x, u), (u, q))].flatMap (crossA fs k),
    [((x, u), (u, v)), ((u, v), (v, u)), ((v, u), (u, q))].flatMap (crossA fs k), ?_, ?_, mem_window ?_,
    mem_window ?_⟩
  · have h1 := red_wordA_rotate fs k (w := u :: p) (by have := List.length_pos_of_ne_nil hp; simp; omega)
    rw [ro, wo] at h1
    refine h1.trans ?_
    have := red_append_swap ((pv (L0 ++ [x, u])).flatMap (crossA fs k) ++ [((x, u), (u, q))].flatMap (crossA fs k))
      (crossA fs k ((u, q), (q, q2)))
    simpa only [List.append_assoc] using this
  · have h1 := ((red_wordA_rotate fs k (w := u :: v :: u :: p) (by simp)).trans
      (red_wordA_rotate fs k (by simp))).trans (red_wordA_rotate fs k (by simp))
    rw [rn, wn] at h1
    refine h1.trans ?_
    have := red_append_swap ((pv (L0 ++ [x, u])).flatMap (crossA fs k) ++
      [((x, u), (u, v)), ((u, v), (v, u)), ((v, u), (u, q))].flatMap (crossA fs k)) (crossA fs k ((u, q), (q, q2)))
    simpa only [List.append_assoc] using this
  · intro p hp; simp at hp; rcases hp with rfl; simp
  · intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> simp

/-- **The split at a spike from a point** `u ↦ u v` (and so at an unspike to a point): all window. -/
theorem split_spikePt (fs : List (Tri n)) (k : ℕ) (u v : Fin n → ℕ) :
    ∃ C Xo Xn, Red (wordA fs k [u]) (C ++ Xo) ∧ Red (wordA fs k [u, v]) (C ++ Xn) ∧
      (∀ c ∈ Xo, c.x ∈ ({u} : Set (Fin n → ℕ))) ∧ (∀ c ∈ Xn, c.x ∈ ({u, v} : Set (Fin n → ℕ))) := by
  refine ⟨[], [], wordA fs k [u, v], by simp [wordA]; exact Relation.ReflTransGen.refl,
    by simpa using Relation.ReflTransGen.refl, by simp, ?_⟩
  rw [wordA_eq]
  refine mem_window ?_
  intro p hp; simp [pv] at hp; rcases hp with rfl | rfl <;> simp

/-- **Lemma 4 at an event, from a split with corners near `v`.** Given the split of a move (`split_ins`,
`split_spike`, `split_spikePt`, read either way) whose window points all lie within one step of the vertex `v` of
`N`, there is one reduced common part `C'` such that both words reduce to `C'` followed by their windows, every
window crossing is near `v`, Lemma 4(a) holds on a side with a nonempty window, and Lemma 4(b) holds at every
threshold `j ∈ {1, …, k - 2}`. -/
theorem lemma4_event (N : Net n) {k c : ℕ} (hk : 2 ≤ k) {w w' : List (Fin n → ℕ)}
    (hw : IsWalk (latFaces N.faces k) w) (hw' : IsWalk (latFaces N.faces k) w') {v : Fin n}
    {S : Set (Fin n → ℕ)} (hS : ∀ y ∈ S, k - 1 ≤ y v) {C X X' : List (Cross n)}
    (hX : Red (wordA N.faces k w) (C ++ X)) (hX' : Red (wordA N.faces k w') (C ++ X'))
    (hXS : ∀ c ∈ X, c.x ∈ S) (hXS' : ∀ c ∈ X', c.x ∈ S) :
    ∃ C', Red (wordA N.faces k w) (C' ++ X) ∧ Red (wordA N.faces k w') (C' ++ X') ∧
      (∀ p ∈ C'.zip C'.tail, ¬ IsRet p.1 p.2) ∧ (∀ c ∈ X, Near k v c) ∧ (∀ c ∈ X', Near k v c) ∧
      (X ≠ [] → gWalkLen w < (k - 2) * (c + 1) →
        ∃ j ∈ Finset.Icc 1 (k - 2), loopLen ((C' ++ X).map (Cross.round j)) ≤ c) ∧
      (∀ j ∈ Finset.Icc 1 (k - 2),
        (C' ++ X).map (Cross.round j) = C'.map (Cross.round j) ++ List.replicate X.length v ∧
        (C' ++ X').map (Cross.round j) = C'.map (Cross.round j) ++ List.replicate X'.length v) := by
  obtain ⟨C', h1, h2⟩ := exists_path_reduced C
  have hP : Red (wordA N.faces k w) (C' ++ X) := hX.trans (h1 X)
  have hP' : Red (wordA N.faces k w') (C' ++ X') := hX'.trans (h1 X')
  have hOK : ∀ d ∈ X, d.OK N k := fun d hd =>
    wordA_OK N (by omega) hw d (hP.mem d (List.mem_append_right _ hd))
  have hOK' : ∀ d ∈ X', d.OK N k := fun d hd =>
    wordA_OK N (by omega) hw' d (hP'.mem d (List.mem_append_right _ hd))
  have hN : ∀ d ∈ X, Near k v d := fun d hd => near_of_OK hk (hOK d hd) (hS _ (hXS d hd))
  have hN' : ∀ d ∈ X', Near k v d := fun d hd => near_of_OK hk (hOK' d hd) (hS _ (hXS' d hd))
  refine ⟨C', hP, hP', h2, hN, hN', fun hne hL => ?_, fun j hj => ?_⟩
  · exact ⟨_, (exists_short_roundA N (v := v) (by omega) hw hP (by
      intro p hp
      have hadj := Red.cycAdj hP (cycAdj_wordA N (by omega) hw)
      obtain ⟨a, r, har⟩ : ∃ a r, C' ++ X = a :: r := by
        cases h : C' ++ X with
        | nil => exact absurd (List.append_eq_nil_iff.1 h).2 hne
        | cons a r => exact ⟨a, r, rfl⟩
      have hp' := hp
      rw [har, cyc_cons] at hp'
      rcases mem_zip_snoc a r a p hp' with hp' | rfl
      · have : p ∈ (C' ++ X).zip (C' ++ X).tail := by rw [har]; simpa using hp'
        rcases mem_zip_tail_append C' X p this with h | h | h
        · exact Or.inl ⟨hadj p hp, h2 p h⟩
        · exact Or.inr (Or.inl (hN _ h))
        · exact Or.inr (Or.inr (hN _ h))
      · have hlast : (a :: r).getLast (List.cons_ne_nil a r) ∈ X := by
          have e : (a :: r).getLast (List.cons_ne_nil a r) =
              (C' ++ X).getLast (by rw [har]; exact List.cons_ne_nil a r) := by
            congr 1; rw [har]
          rw [e, List.getLast_append_of_ne_nil _ hne]
          exact List.getLast_mem hne
        exact Or.inr (Or.inl (hN _ hlast))) hL).choose_spec⟩
  · have := lemma4b_split (C := C') hOK hOK' hN hN' hj
    exact ⟨this.1, this.2.1⟩

end Chambers.Lat
