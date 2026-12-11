import Chambers.Hex.Lower.Poly239

/-!
# The two kinds of move: net crossings and potentials (item 394(b), part 4; round 239, Opus seat)

`netX L d` is the net number of crossings of the directed edge `d` by the word `L` (crossings with `e = d` minus
those with `e = d.swap`). `IsPot N L λ` says `λ d.2 - λ d.1 = netX L d` on every directed edge of `N`: the sign of
394(b) 3 under which part 3 can hold. (With the faces' winding, a dual loop once round `v` whose loop of ends runs
along the link of `v` in the faces' winding has winding `1` on the faces at `v`, so `λ v - λ a = 1`; each of its
crossings of the spoke `va` has `e = (a, v)`, so `netX (a, v) = 1`.)

PROVED here:
* `netX` is unchanged by reduction (`netX_red`).
* The flux of a dual chain through a face (`chain_flux`), and for a chain all of whose crossings are of one edge
  `uv`, its net crossings of `uv` from its end faces alone (`chain_edge`).
* EDGE MOVE (`edge_move`): two polygons that agree except on a stretch with the same faces before and after, every
  point of either stretch having `u` and `v` in its support, have equal `netX`; so every potential of one is one of
  the other.
* VERTEX MOVE (`vertex_move`): if every point of either stretch has `z`-weight at least `k - ρ` (`ρ < k`), then every
  crossing of either stretch is within `ρ` of `z`, and from any potential `λ` of the first word one gets a potential
  `λ'` of the second with `λ' u = λ u` for every `u ≠ z` (the constant `κ` of 4, through the link of `z`).
-/

namespace Chambers.Lat

variable {n : ℕ}

/-- The sign of the crossing `c` on the directed edge `d`. -/
def xsgn (c : Cross n) (d : Fin n × Fin n) : ℤ := (if c.e = d then 1 else 0) - (if c.e = d.swap then 1 else 0)

/-- The net number of crossings of `d`. -/
def netX (L : List (Cross n)) (d : Fin n × Fin n) : ℤ := (L.map fun c => xsgn c d).sum

/-- A potential of the word `L`: `λ v - λ u` is the net number of crossings of `(u, v)`. -/
def IsPot (N : Net n) (L : List (Cross n)) (lam : Fin n → ℤ) : Prop :=
  ∀ d ∈ dirEdges N.faces, lam d.2 - lam d.1 = netX L d

@[simp] theorem netX_nil (d : Fin n × Fin n) : netX ([] : List (Cross n)) d = 0 := rfl

@[simp] theorem netX_cons (c : Cross n) (L : List (Cross n)) (d : Fin n × Fin n) :
    netX (c :: L) d = xsgn c d + netX L d := by simp [netX]

theorem netX_append (A B : List (Cross n)) (d : Fin n × Fin n) : netX (A ++ B) d = netX A d + netX B d := by
  simp [netX]

theorem xsgn_swap (c : Cross n) (d : Fin n × Fin n) : xsgn c d.swap = - xsgn c d := by
  unfold xsgn; rw [Prod.swap_swap]; ring

theorem netX_swap (L : List (Cross n)) (d : Fin n × Fin n) : netX L d.swap = - netX L d := by
  induction L with
  | nil => simp
  | cons c L ih => rw [netX_cons, netX_cons, ih, xsgn_swap]; ring

theorem xsgn_ret {c c' : Cross n} (hr : IsRet c c') (d : Fin n × Fin n) : xsgn c' d = - xsgn c d := by
  unfold xsgn; unfold IsRet at hr; rw [hr]
  have h1 : (c.e.swap = d) ↔ (c.e = d.swap) := by
    constructor <;> intro h <;> [rw [← h, Prod.swap_swap]; rw [h, Prod.swap_swap]]
  have h2 : (c.e.swap = d.swap) ↔ (c.e = d) := Prod.swap_inj
  have h3 : (d.swap = d) ↔ (d = d.swap) := eq_comm
  by_cases a1 : c.e = d <;> by_cases a2 : c.e = d.swap <;> simp [h1, h2, a1, a2, h3]

theorem netX_red {L L' : List (Cross n)} (h : Red L L') : netX L = netX L' := by
  induction h with
  | refl => rfl
  | tail _ h2 ih =>
    rw [ih]
    cases h2 with
    | rot l k =>
      funext d; unfold netX
      exact ((List.rotate_perm _ _).map _).sum_eq.symm
    | cancel c c' B hr =>
      funext d; rw [netX_cons, netX_cons, xsgn_ret hr]; ring

theorem isPot_red {N : Net n} {L L' : List (Cross n)} (h : Red L L') {lam : Fin n → ℤ} (hp : IsPot N L lam) :
    IsPot N L' lam := by
  intro d hd; rw [hp d hd, netX_red h]

/-! ## Faces -/

theorem sum_map_add' {α : Type*} (l : List α) (f g : α → ℤ) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_map_sub' {α : Type*} (l : List α) (f g : α → ℤ) :
    (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_ind_three {α : Type*} [DecidableEq α] (p q r x : α) (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p) :
    ([p, q, r].map fun d => if x = d then (1 : ℤ) else 0).sum = if x ∈ [p, q, r] then 1 else 0 := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.mem_cons, List.not_mem_nil, or_false]
  by_cases h1 : x = p <;> by_cases h2 : x = q <;> by_cases h3 : x = r <;> simp_all

theorem sum_ind_face {f : Tri n} (hf : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) (x : Fin n × Fin n) :
    ((Tri.dirEdges f).map fun d => if x = d then (1 : ℤ) else 0).sum = if x ∈ Tri.dirEdges f then 1 else 0 := by
  rcases f with ⟨a, b, c⟩
  obtain ⟨h1, h2, h3⟩ := hf
  dsimp only at h1 h2 h3
  have h := sum_ind_three (a, b) (b, c) (c, a) x (by simp [h1]) (by simp [h2]) (by simp [h3])
  simp only [Tri.dirEdges]
  convert h

theorem not_both {f : Tri n} (hf : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) {d : Fin n × Fin n}
    (h : d ∈ Tri.dirEdges f) : d.swap ∉ Tri.dirEdges f := by
  rcases f with ⟨a, b, c⟩
  obtain ⟨h1, h2, h3⟩ := hf
  rcases d with ⟨u, v⟩
  simp only [Tri.dirEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Prod.swap_prod_mk] at h ⊢
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [eq_comm]

/-- **Flux of a dual chain through a face.** -/
theorem chain_flux {N : Net n} {F H : Tri n} {L : List (Cross n)} (h : Chain N F L H) {g : Tri n}
    (hg : g ∈ N.faces) :
    ((Tri.dirEdges g).map (netX L)).sum = (if g = F then 1 else 0) - (if g = H then 1 else 0) := by
  induction h with
  | nil F =>
    have : netX ([] : List (Cross n)) = fun _ => 0 := funext netX_nil
    simp [this]
  | cons F G H c L hF hc hG hc' _ ih =>
    have hd := N.distinct g hg
    have hfun : netX (c :: L) = fun d => ((if c.e = d then (1 : ℤ) else 0) - (if c.e.swap = d then 1 else 0)) +
        netX L d := by
      funext d
      rw [netX_cons]
      unfold xsgn
      have : (c.e = d.swap) ↔ (c.e.swap = d) := by
        constructor <;> intro h <;> [rw [h, Prod.swap_swap]; rw [← h, Prod.swap_swap]]
      simp only [this]
    have e1 : ((Tri.dirEdges g).map (netX (c :: L))).sum =
        ((Tri.dirEdges g).map fun d => if c.e = d then (1 : ℤ) else 0).sum -
        ((Tri.dirEdges g).map fun d => if c.e.swap = d then (1 : ℤ) else 0).sum +
        ((Tri.dirEdges g).map (netX L)).sum := by
      rw [hfun, sum_map_add', sum_map_sub']
    rw [e1, sum_ind_face hd, sum_ind_face hd, ih]
    have k1 : (c.e ∈ Tri.dirEdges g) ↔ g = F :=
      ⟨fun h => face_unique N hg hF h hc, fun h => h ▸ hc⟩
    have k2 : (c.e.swap ∈ Tri.dirEdges g) ↔ g = G :=
      ⟨fun h => face_unique N hg hG h hc', fun h => h ▸ hc'⟩
    simp only [k1, k2]
    ring

/-- A chain all of whose crossings are of the edge `uv`: its net crossings of `(u, v)` from its end faces. -/
theorem chain_edge {N : Net n} {F H : Tri n} {L : List (Cross n)} (h : Chain N F L H) {u v : Fin n}
    (hL : ∀ c ∈ L, c.e = (u, v) ∨ c.e = (v, u)) :
    netX L (u, v) = (if (u, v) ∈ Tri.dirEdges F then 1 else 0) - (if (u, v) ∈ Tri.dirEdges H then 1 else 0) := by
  induction h with
  | nil F => simp
  | cons F G H c L hF hc hG hc' _ ih =>
    rw [netX_cons, ih fun c' hc' => hL c' (List.mem_cons_of_mem _ hc')]
    have hne := dart_ne (N.distinct F hF) hc
    rcases hL c List.mem_cons_self with he | he
    · rw [he] at hc hc' hne
      have h1 : (u, v) ∉ Tri.dirEdges G := by
        have := not_both (N.distinct G hG) hc'; simpa using this
      unfold xsgn
      rw [he, if_pos hc, if_neg h1, if_pos rfl, if_neg (fun h => hne (Prod.ext_iff.1 h).1)]
      ring
    · rw [he] at hc hc' hne
      have h1 : (u, v) ∉ Tri.dirEdges F := by
        have := not_both (N.distinct F hF) hc; simpa using this
      have h2 : (u, v) ∈ Tri.dirEdges G := by simpa using hc'
      unfold xsgn
      rw [he, if_neg h1, if_pos h2, if_neg (fun h => hne (Prod.ext_iff.1 h).1)]
      simp only [Prod.swap_prod_mk, if_true]
      ring

/-! ## The link of a vertex -/

theorem sum_link {g : Tri n} {z a b : Fin n} (hl : Tri.linkAt z g = some (a, b)) (φ : Fin n × Fin n → ℤ) :
    ((Tri.dirEdges g).map φ).sum = φ (z, a) + φ (a, b) + φ (b, z) := by
  rcases g with ⟨p, q, r⟩
  simp only [Tri.linkAt] at hl
  split_ifs at hl with h1 h2 h3
  · cases hl; subst h1; simp [Tri.dirEdges]; ring
  · cases hl; subst h2; simp [Tri.dirEdges]; ring
  · cases hl; subst h3; simp [Tri.dirEdges]; ring

theorem spoke_mem_support (N : Net n) {z a : Fin n} (h : (z, a) ∈ dirEdges N.faces) :
    a ∈ linkSupport N.faces z := by
  obtain ⟨g, hg, hd⟩ := List.mem_flatMap.1 h
  have hdist := N.distinct g hg
  rcases g with ⟨p, q, r⟩
  obtain ⟨h1, h2, h3⟩ := hdist
  dsimp only at h1 h2 h3
  simp only [Tri.dirEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hd
  unfold linkSupport linkOf
  simp only [List.mem_map, List.mem_filterMap]
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨(a, r), ⟨_, hg, by simp [Tri.linkAt]⟩, rfl⟩
  · exact ⟨(a, p), ⟨_, hg, by simp [Tri.linkAt, h1]⟩, rfl⟩
  · exact ⟨(a, q), ⟨_, hg, by simp [Tri.linkAt, h3.symm, h2]⟩, rfl⟩

/-- Two dual chains with the same ends whose crossings are all on spokes of `z`: the difference of their net
crossings of `(z, a)` is the same for every `a` in the link of `z`. -/
theorem spoke_diff_const (N : Net n) {F H : Tri n} {L L' : List (Cross n)} (h : Chain N F L H)
    (h' : Chain N F L' H) {z : Fin n} (hL : ∀ c ∈ L ++ L', c.e.1 = z ∨ c.e.2 = z) {a b : Fin n}
    (ha : a ∈ linkSupport N.faces z) (hb : b ∈ linkSupport N.faces z) :
    netX L (z, a) - netX L' (z, a) = netX L (z, b) - netX L' (z, b) := by
  have step : ∀ x y, LinkRel N.faces z x y →
      netX L (z, x) - netX L' (z, x) = netX L (z, y) - netX L' (z, y) := by
    intro x y hxy
    obtain ⟨g, hg, hl⟩ := List.mem_filterMap.1 hxy
    have f1 := chain_flux h hg
    have f2 := chain_flux h' hg
    rw [sum_link hl] at f1 f2
    obtain ⟨s1, s2, s3⟩ := linkAt_spec3 hl
    have hd := N.distinct g hg
    have n1 := dart_ne hd s1
    have n2 := dart_ne hd s2
    have n3 := dart_ne hd s3
    simp only at n1 n2 n3
    have z0 : ∀ M : List (Cross n), (∀ c ∈ M, c.e.1 = z ∨ c.e.2 = z) → netX M (x, y) = 0 := by
      intro M hM
      unfold netX
      refine List.sum_eq_zero fun t ht => ?_
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
      unfold xsgn
      rcases hM c hc with hz | hz
      · rw [if_neg (by intro e; rw [e] at hz; exact n1 hz.symm),
          if_neg (by intro e; rw [e] at hz; exact n3 hz)]; simp
      · rw [if_neg (by intro e; rw [e] at hz; exact n3 hz),
          if_neg (by intro e; rw [e] at hz; exact n1 hz.symm)]; simp
    rw [z0 L fun c hc => hL c (List.mem_append_left _ hc)] at f1
    rw [z0 L' fun c hc => hL c (List.mem_append_right _ hc)] at f2
    have w1 := netX_swap L (z, y)
    have w2 := netX_swap L' (z, y)
    simp only [Prod.swap_prod_mk] at w1 w2
    linarith
  have := (N.link z).2 a ha b hb
  clear hb
  induction this with
  | refl => rfl
  | tail _ hxy ih => exact ih.trans (step _ _ hxy)

/-! ## Polygon stretches -/

theorem wordP_stretch (fs : List (Tri n)) (k : ℕ) (F : Tri n) (A B C : List (PEnt n)) :
    wordP fs k F (A ++ B ++ C) =
      wordP fs k F A ++ wordP fs k (lastF F A) B ++ wordP fs k (lastF (lastF F A) B) C := by
  rw [wordP_append, wordP_append, lastF_append]

theorem lastF_mem {N : Net n} {k : ℕ} : ∀ (P : List (PEnt n)) (F : Tri n), F ∈ N.faces → Fits N k F P →
    lastF F P ∈ N.faces
  | [], _, hF, _ => hF
  | e :: P, _, _, ⟨he, _, _, hP⟩ => lastF_mem P e.2 he hP

/-- The stretch of a polygon: its face before, its chain, and its crossings' points. -/
theorem stretch_chain (N : Net n) {k : ℕ} (hk : 1 ≤ k) {F : Tri n} {A B C : List (PEnt n)}
    (hP : IsPoly N k F (A ++ B ++ C)) :
    lastF F A ∈ N.faces ∧ Chain N (lastF F A) (wordP N.faces k (lastF F A) B) (lastF (lastF F A) B) ∧
      ∀ c ∈ wordP N.faces k (lastF F A) B, c.OK N k := by
  have h1 := (fits_append F (A ++ B) C).1 hP.fits
  have h2 := (fits_append F A B).1 h1.1
  have hG := lastF_mem A F hP.face h2.1
  exact ⟨hG, chain_wordP N hk B _ hG h2.2⟩

/-- **EDGE MOVE.** -/
theorem edge_move (N : Net n) {k : ℕ} (hk : 1 ≤ k) {F : Tri n} {A B B' C : List (PEnt n)}
    (hP : IsPoly N k F (A ++ B ++ C)) (hP' : IsPoly N k F (A ++ B' ++ C))
    (hface : lastF (lastF F A) B = lastF (lastF F A) B') {u v : Fin n} (huv : u ≠ v)
    (hB : ∀ e ∈ B ++ B', 0 < e.1 u ∧ 0 < e.1 v) :
    netX (wordP N.faces k F (A ++ B ++ C)) = netX (wordP N.faces k F (A ++ B' ++ C)) := by
  obtain ⟨-, hc, hok⟩ := stretch_chain N hk hP
  obtain ⟨-, hc', hok'⟩ := stretch_chain N hk hP'
  rw [← hface] at hc'
  have edge : ∀ M : List (PEnt n), (∀ e ∈ M, 0 < e.1 u ∧ 0 < e.1 v) → ∀ G,
      (∀ c ∈ wordP N.faces k G M, c.OK N k) → ∀ c ∈ wordP N.faces k G M, c.e = (u, v) ∨ c.e = (v, u) := by
    intro M hM G hOK c hc
    obtain ⟨e, he, hx⟩ := mem_wordP_x hc
    have ok := hOK c hc
    have hu := ok.supp u (by rw [hx]; exact (hM e he).1)
    have hv := ok.supp v (by rw [hx]; exact (hM e he).2)
    have hne := ok.ne
    rcases c with ⟨⟨a, b⟩, x⟩
    simp only [Prod.mk.injEq] at hu hv hne ⊢
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all
  have e1 := chain_edge hc (edge B (fun e he => hB e (List.mem_append_left _ he)) _ hok)
  have e2 := chain_edge hc' (edge B' (fun e he => hB e (List.mem_append_right _ he)) _ hok')
  have E1 := edge B (fun e he => hB e (List.mem_append_left _ he)) _ hok
  have E2 := edge B' (fun e he => hB e (List.mem_append_right _ he)) _ hok'
  funext d
  rw [wordP_stretch, wordP_stretch, netX_append, netX_append, netX_append, netX_append, hface]
  congr 2
  -- the stretches have equal net crossings of every directed edge
  have off : ∀ M : List (Cross n), (∀ c ∈ M, c.e = (u, v) ∨ c.e = (v, u)) → d ≠ (u, v) → d ≠ (v, u) →
      netX M d = 0 := by
    intro M hM h1 h2
    unfold netX
    refine List.sum_eq_zero fun t ht => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
    unfold xsgn
    rcases hM c hc with he | he <;> rw [he]
    · rw [if_neg (fun h => h1 h.symm), if_neg (fun h => h2 (by rw [← Prod.swap_swap d, ← h]; rfl))]; simp
    · rw [if_neg (fun h => h2 h.symm), if_neg (fun h => h1 (by rw [← Prod.swap_swap d, ← h]; rfl))]; simp
  by_cases d1 : d = (u, v)
  · subst d1; rw [e1, e2, hface]
  · by_cases d2 : d = (v, u)
    · subst d2
      have s1 := netX_swap (wordP N.faces k (lastF F A) B) (u, v)
      have s2 := netX_swap (wordP N.faces k (lastF F A) B') (u, v)
      simp only [Prod.swap_prod_mk] at s1 s2
      rw [s1, s2, e1, e2, hface]
    · rw [off _ E1 d1 d2, off _ E2 d1 d2]

/-- The crossings of a stretch whose points are all within `ρ` of `z` are within `ρ` of `z`. -/
theorem stretch_near {N : Net n} {k ρ : ℕ} (hρk : ρ < k) {G : Tri n} {M : List (PEnt n)} {z : Fin n}
    (hM : ∀ e ∈ M, k - ρ ≤ e.1 z) (hOK : ∀ c ∈ wordP N.faces k G M, c.OK N k) :
    ∀ c ∈ wordP N.faces k G M, NearR k ρ z c := by
  intro c hc
  obtain ⟨e, he, hx⟩ := mem_wordP_x hc
  exact nearR_of_OK hρk (hOK c hc) (by rw [hx]; exact hM e he)

/-- **VERTEX MOVE.** From a potential of the first word, a potential of the second that agrees off `z`. -/
theorem vertex_move (N : Net n) {k ρ : ℕ} (hk : 1 ≤ k) (hρk : ρ < k) {F : Tri n} {A B B' C : List (PEnt n)}
    (hP : IsPoly N k F (A ++ B ++ C)) (hP' : IsPoly N k F (A ++ B' ++ C))
    (hface : lastF (lastF F A) B = lastF (lastF F A) B') {z : Fin n}
    (hB : ∀ e ∈ B ++ B', k - ρ ≤ e.1 z) {lam : Fin n → ℤ}
    (hpot : IsPot N (wordP N.faces k F (A ++ B ++ C)) lam) :
    ∃ lam' : Fin n → ℤ, IsPot N (wordP N.faces k F (A ++ B' ++ C)) lam' ∧ ∀ u, u ≠ z → lam' u = lam u := by
  obtain ⟨-, hc, hok⟩ := stretch_chain N hk hP
  obtain ⟨-, hc', hok'⟩ := stretch_chain N hk hP'
  rw [← hface] at hc'
  set L := wordP N.faces k (lastF F A) B
  set L' := wordP N.faces k (lastF F A) B'
  have nL := stretch_near hρk (fun e he => hB e (List.mem_append_left _ he)) hok
  have nL' := stretch_near hρk (fun e he => hB e (List.mem_append_right _ he)) hok'
  have hsp : ∀ c ∈ L ++ L', c.e.1 = z ∨ c.e.2 = z := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · rcases (nL c hc).1 with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm]
    · rcases (nL' c hc).1 with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm]
  -- the difference of the two words is the difference of the stretches
  have hW : ∀ d, netX (wordP N.faces k F (A ++ B ++ C)) d - netX (wordP N.faces k F (A ++ B' ++ C)) d =
      netX L d - netX L' d := by
    intro d
    rw [wordP_stretch, wordP_stretch, netX_append, netX_append, netX_append, netX_append, hface]
    ring
  set D : Fin n × Fin n → ℤ := fun d => netX L d - netX L' d
  have hD0 : ∀ d : Fin n × Fin n, d.1 ≠ z → d.2 ≠ z → D d = 0 := by
    intro d h1 h2
    have z0 : ∀ M : List (Cross n), (∀ c ∈ M, c.e.1 = z ∨ c.e.2 = z) → netX M d = 0 := by
      intro M hM
      unfold netX
      refine List.sum_eq_zero fun t ht => ?_
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
      unfold xsgn
      rcases hM c hc with hz | hz
      · rw [if_neg (by intro e; rw [e] at hz; exact h1 hz),
          if_neg (by intro e; rw [e] at hz; exact h2 hz)]; simp
      · rw [if_neg (by intro e; rw [e] at hz; exact h2 hz),
          if_neg (by intro e; rw [e] at hz; exact h1 hz)]; simp
    simp only [D, z0 L fun c hc => hsp c (List.mem_append_left _ hc),
      z0 L' fun c hc => hsp c (List.mem_append_right _ hc), sub_zero]
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 ∈ linkSupport N.faces z := by
    have h3 := (N.link z).1
    unfold linkSupport
    obtain ⟨p, hp⟩ := List.exists_mem_of_length_pos (by omega : 0 < (linkOf N.faces z).length)
    exact ⟨p.1, List.mem_map.2 ⟨p, hp, rfl⟩⟩
  have hconst : ∀ a ∈ linkSupport N.faces z, D (z, a) = D (z, a0) := fun a ha =>
    spoke_diff_const N hc hc' hsp ha ha0
  refine ⟨fun u => if u = z then lam z + D (z, a0) else lam u, ?_, fun u hu => by simp [hu]⟩
  intro d hd
  have hdist : d.1 ≠ d.2 := by
    obtain ⟨g, hg, hdg⟩ := List.mem_flatMap.1 hd
    exact dart_ne (N.distinct g hg) hdg
  have hpd := hpot d hd
  have hWd := hW d
  rcases d with ⟨x, y⟩
  simp only at hdist hpd hWd ⊢
  by_cases hx : x = z
  · subst hx
    have := hconst y (spoke_mem_support N hd)
    simp only [D] at this
    rw [if_pos rfl, if_neg (Ne.symm hdist)]
    linarith
  · by_cases hy : y = z
    · subst hy
      have hsw : (y, x) ∈ dirEdges N.faces := N.dirEdges_symm _ hd
      have := hconst x (spoke_mem_support N hsw)
      simp only [D] at this
      have s1 := netX_swap L (y, x)
      have s2 := netX_swap L' (y, x)
      simp only [Prod.swap_prod_mk] at s1 s2
      rw [if_neg hx, if_pos rfl]
      linarith
    · have := hD0 (x, y) hx hy
      simp only [D] at this
      rw [if_neg hx, if_neg hy]
      linarith

/-- **The rotation of a polygon** reduces its word to the new one. -/
theorem red_wordP_rot (fs : List (Tri n)) (k : ℕ) (F : Tri n) (e : PEnt n) (P : List (PEnt n))
    (hcl : lastF e.2 P = F) :
    Red (wordP fs k F (e :: P)) (wordP fs k e.2 (P ++ [e])) := by
  rw [wordP_cons, wordP_append, hcl]
  have : wordP fs k F [e] = crossV fs k e.1 F e.2 := by simp [wordP, prevs, visitP]
  rw [this]
  exact red_append_swap _ _

end Chambers.Lat
