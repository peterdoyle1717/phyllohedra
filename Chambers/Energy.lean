import Chambers.NetFacts

/-!
# Energy and boxes

An edge state is a finite set of edges `(u, w)`, `u < w`: an edge in the state selects its later end by rank, an edge
not in it its earlier end. A face with vertices `p, q, r` in increasing rank costs `a(1 - b) + b(1 - d)`, where
`(a, b, d)` record whether `pq`, `pr`, `qr` are in the state, and the energy of a state is the sum over the faces.

Box `k` holds the states containing every edge whose ends both have rank `≤ k` and no edge whose ends both have rank
`≥ k`. The energy is submodular, boxes are closed under union and intersection, so the union `A_k` of the minimizers
on box `k` is the largest minimizer, and `A_k ⊆ A_{k+1}` (C2). On box `k` the energy of a state is the number of steps
of the loop it carries on the cut of the first `k` vertices, and the least energy is `mu (σ.X k) v_k` (C1).
-/

namespace Chambers

variable {n : ℕ}

/-- The rank of `v`: its index in the order. -/
def Order.rk (σ : Order n) (v : Fin n) : ℕ := σ.val.idxOf v

/-- The smaller rank of the ends of `e`. -/
def Order.early (σ : Order n) (e : Fin n × Fin n) : ℕ := min (σ.rk e.1) (σ.rk e.2)

/-- The larger rank of the ends of `e`. -/
def Order.late (σ : Order n) (e : Fin n × Fin n) : ℕ := max (σ.rk e.1) (σ.rk e.2)

/-- The edge `{u, w}` as `(min u w, max u w)`. -/
def upair (u w : Fin n) : Fin n × Fin n := (min u w, max u w)

/-- The vertices of `f` in increasing rank. -/
def rankSort (σ : Order n) (f : Tri n) : List (Fin n) :=
  [f.1, f.2.1, f.2.2].insertionSort fun u w => σ.rk u ≤ σ.rk w

/-- The bits `(a, b, d) = ([pq ∈ Z], [pr ∈ Z], [qr ∈ Z])` of `f`, with `p, q, r` its vertices in increasing rank. -/
def faceBits (σ : Order n) (Z : Finset (Fin n × Fin n)) (f : Tri n) : Bool × Bool × Bool :=
  match rankSort σ f with
  | [p, q, r] => (decide (upair p q ∈ Z), decide (upair p r ∈ Z), decide (upair q r ∈ Z))
  | _ => (false, false, false)

/-- The cost `a(1 - b) + b(1 - d)` of a face. -/
def faceCost : Bool × Bool × Bool → ℕ
  | (a, b, d) => (if a && !b then 1 else 0) + (if b && !d then 1 else 0)

/-- The majority of the three bits. -/
def majority : Bool × Bool × Bool → Bool
  | (a, b, d) => (a && b) || (a && d) || (b && d)

/-- C2: the face cost is submodular (64 cases). -/
theorem faceCost_submod : ∀ a b d a' b' d' : Bool,
    (if (a || a') && !(b || b') then 1 else 0) + (if (b || b') && !(d || d') then 1 else 0) +
      ((if (a && a') && !(b && b') then 1 else 0) + (if (b && b') && !(d && d') then 1 else 0)) ≤
    (if a && !b then 1 else 0) + (if b && !d then 1 else 0) + ((if a' && !b' then 1 else 0) + (if b' && !d' then 1 else 0)) := by
  decide

/-! ## Ranks -/

namespace Order

variable (σ : Order n)

/-- Every vertex occurs in the order. -/
theorem mem_val (v : Fin n) : v ∈ σ.val := σ.2.mem_iff.mpr (List.mem_finRange v)

/-- Ranks are below `n`. -/
theorem rk_lt (v : Fin n) : σ.rk v < n :=
  (List.idxOf_lt_length_of_mem (σ.mem_val v)).trans_eq σ.length_eq

/-- Distinct vertices have distinct ranks. -/
theorem rk_inj {u v : Fin n} : σ.rk u = σ.rk v ↔ u = v := List.idxOf_inj (σ.mem_val u)

/-- The vertex at index `i` has rank `i`. -/
theorem rk_getElem {i : ℕ} (h : i < σ.val.length) : σ.rk σ.val[i] = i := σ.nodup.idxOf_getElem i h

/-- The prefix `σ.X j` holds the vertices of rank `< j`. -/
theorem mem_X {j : ℕ} {v : Fin n} : v ∈ σ.X j ↔ σ.rk v < j := by
  rw [Order.X, List.mem_toFinset, List.mem_take_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [σ.rk_getElem]
    omega
  · intro h
    have hv : σ.rk v < σ.val.length := List.idxOf_lt_length_of_mem (σ.mem_val v)
    exact ⟨σ.rk v, by omega, List.getElem_idxOf hv⟩

theorem early_upair (u w : Fin n) : σ.early (upair u w) = min (σ.rk u) (σ.rk w) := by
  rcases le_total u w with h | h
  · simp [Order.early, upair, min_eq_left h, max_eq_right h]
  · simp [Order.early, upair, min_eq_right h, max_eq_left h, min_comm]

theorem late_upair (u w : Fin n) : σ.late (upair u w) = max (σ.rk u) (σ.rk w) := by
  rcases le_total u w with h | h
  · simp [Order.late, upair, min_eq_left h, max_eq_right h]
  · simp [Order.late, upair, min_eq_right h, max_eq_left h, max_comm]

/-- An edge with distinct ends has early rank below its late rank. -/
theorem early_lt_late {e : Fin n × Fin n} (h : e.1 ≠ e.2) : σ.early e < σ.late e := by
  have : σ.rk e.1 ≠ σ.rk e.2 := fun h' => h (σ.rk_inj.mp h')
  simp only [Order.early, Order.late]
  omega

end Order

theorem upair_comm (u w : Fin n) : upair u w = upair w u := by
  simp [upair, min_comm, max_comm]

/-! ## Faces and cut edges -/

/-- Two distinct vertices of a face form one of its directed edges, one way or the other. -/
theorem Tri.mem_dirEdges_or_swap {f : Tri n} {x y : Fin n} (hx : x ∈ f.verts) (hy : y ∈ f.verts) (hxy : x ≠ y) :
    (x, y) ∈ f.dirEdges ∨ (y, x) ∈ f.dirEdges := by
  obtain ⟨a, b, c⟩ := f
  simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all [Tri.dirEdges]

/-- The cut edges of a face are the pairs `(x, y)` of its vertices with `x ∈ X`, `y ∉ X`. -/
theorem mem_cutEdges_iff {X : Finset (Fin n)} {f : Tri n} {e : Fin n × Fin n} :
    e ∈ cutEdges X f ↔ e.1 ∈ X ∧ e.2 ∉ X ∧ e.1 ∈ f.verts ∧ e.2 ∈ f.verts := by
  obtain ⟨x, y⟩ := e
  constructor
  · intro he
    obtain ⟨h1, h2, h3⟩ := mem_cutEdges he
    rcases h3 with h3 | h3
    · exact ⟨h1, h2, (Tri.mem_verts_of_mem_dirEdges h3).1, (Tri.mem_verts_of_mem_dirEdges h3).2⟩
    · exact ⟨h1, h2, (Tri.mem_verts_of_mem_dirEdges h3).2, (Tri.mem_verts_of_mem_dirEdges h3).1⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hxy : x ≠ y := fun h => h2 (h ▸ h1)
    simp only [cutEdges, List.mem_filterMap]
    rcases Tri.mem_dirEdges_or_swap h3 h4 hxy with h | h
    · exact ⟨(x, y), h, by simp [h1, h2]⟩
    · exact ⟨(y, x), h, by simp [h1, h2]⟩

theorem isCutFace_iff {X : Finset (Fin n)} {f : Tri n} :
    IsCutFace X f ↔ (∃ v ∈ f.verts, v ∈ X) ∧ ∃ v ∈ f.verts, v ∉ X := by
  obtain ⟨a, b, c⟩ := f
  simp [IsCutFace, Tri.verts]

/-- Whether a face is a step depends only on its vertices. -/
theorem takesStep_congr {X : Finset (Fin n)} {ch : Choice n} {f g : Tri n} (h : f.verts = g.verts) :
    TakesStep X ch f ↔ TakesStep X ch g := by
  simp only [TakesStep, isCutFace_iff, mem_cutEdges_iff, h]

/-! ## Lists -/

/-- The entries of a list whose bit is `true` are entries of the list. -/
theorem mem_of_mem_select {α : Type*} {l : List α} {bs : List Bool} {e : α}
    (h : e ∈ (l.zip bs).filterMap fun p => if p.2 then some p.1 else none) : e ∈ l := by
  obtain ⟨⟨a, b⟩, hp, hpe⟩ := List.mem_filterMap.mp h
  cases b <;> simp at hpe
  subst hpe
  exact (List.of_mem_zip hp).1

/-- With the bits `g e`, the selected entries are those with `g e = true`. -/
theorem mem_select_map {α : Type*} {l : List α} {g : α → Bool} {e : α} :
    e ∈ ((l.zip (l.map g)).filterMap fun p => if p.2 then some p.1 else none) ↔ e ∈ l ∧ g e = true := by
  have hz : l.zip (l.map g) = l.map fun a => (a, g a) := by
    simpa using (List.zip_map' (f := id) (g := g) (l := l))
  rw [hz, List.filterMap_map, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    simp only [Function.comp_apply] at h
    split_ifs at h with hg
    cases h
    exact ⟨ha, hg⟩
  · rintro ⟨he, hg⟩
    exact ⟨e, he, by simp [hg]⟩

/-- The sum of the indicators of `P` over a list is the number of entries satisfying `P`. -/
theorem sum_map_ite_eq_length_filter {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P] :
    (l.map fun x => if P x then 1 else 0).sum = (l.filter fun x => decide (P x)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : P a
    · simp [h, ih]
      omega
    · simp [h, ih]

/-- A minimum over a list whose entries are at most the start value is attained in the list. -/
theorem foldr_min_mem_of_le {l : List ℕ} {s a : ℕ} (ha : a ∈ l) (h : ∀ b ∈ l, b ≤ s) : l.foldr min s ∈ l := by
  rcases foldr_min_mem l s with h' | h'
  · have h1 : l.foldr min s ≤ a := foldr_min_le ha
    rw [h'] at h1 ⊢
    exact (le_antisymm (h a ha) h1) ▸ ha
  · exact h'

/-- The union of a list of finite sets. -/
theorem mem_foldr_union {α : Type*} [DecidableEq α] {L : List (Finset α)} {e : α} :
    e ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ Z ∈ L, e ∈ Z := by
  induction L with
  | nil => simp
  | cons Z L ih => simp [ih]

/-- The face cost is at most `1`. -/
theorem faceCost_le_one (x : Bool × Bool × Bool) : faceCost x ≤ 1 := by
  obtain ⟨a, b, d⟩ := x
  cases a <;> cases b <;> cases d <;> decide

theorem rankSort_length (σ : Order n) (f : Tri n) : (rankSort σ f).length = 3 := by
  rw [rankSort, List.length_insertionSort]
  rfl

/-- The face cost of a union and an intersection, face by face. -/
theorem faceCost_union_inter (σ : Order n) (Z Z' : Finset (Fin n × Fin n)) (f : Tri n) :
    faceCost (faceBits σ (Z ∪ Z') f) + faceCost (faceBits σ (Z ∩ Z') f) ≤
      faceCost (faceBits σ Z f) + faceCost (faceBits σ Z' f) := by
  obtain ⟨p, q, r, h⟩ := List.length_eq_three.mp (rankSort_length σ f)
  simp only [faceBits, h, faceCost, Finset.mem_union, Finset.mem_inter, Bool.decide_or, Bool.decide_and]
  exact faceCost_submod _ _ _ _ _ _

namespace Net

variable (N : Net n)

/-- The edges, each once, as `(u, w)` with `u < w`. -/
def uedges : List (Fin n × Fin n) := (dirEdges N.faces).filter fun e => e.1 < e.2

/-- The energy of an edge state: the sum of the face costs. -/
def energy (σ : Order n) (Z : Finset (Fin n × Fin n)) : ℕ := (N.faces.map fun f => faceCost (faceBits σ Z f)).sum

/-- Box `k`: edges of late rank `≤ k` in, edges of early rank `≥ k` out. -/
def InBox (σ : Order n) (k : ℕ) (Z : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ Z, e ∈ N.uedges ∧ σ.early e < k) ∧ ∀ e ∈ N.uedges, σ.late e ≤ k → e ∈ Z

/-- The edges forced into box `k`. -/
def boxLow (σ : Order n) (k : ℕ) : List (Fin n × Fin n) := N.uedges.filter fun e => σ.late e ≤ k

/-- The free edges of box `k`. -/
def boxFree (σ : Order n) (k : ℕ) : List (Fin n × Fin n) := N.uedges.filter fun e => σ.early e < k ∧ k < σ.late e

/-- The states of box `k`, one for each list of bits on the free edges. -/
def boxStates (σ : Order n) (k : ℕ) : List (Finset (Fin n × Fin n)) :=
  (boolLists (N.boxFree σ k).length).map fun bs =>
    (N.boxLow σ k ++ ((N.boxFree σ k).zip bs).filterMap fun p => if p.2 then some p.1 else none).toFinset

/-- The least energy on box `k`. -/
def boxEnergy (σ : Order n) (k : ℕ) : ℕ := ((N.boxStates σ k).map (N.energy σ)).foldr min N.faces.length

/-- `A_k`: the union of the minimizers of the energy on box `k`. -/
def boxMin (σ : Order n) (k : ℕ) : Finset (Fin n × Fin n) :=
  let m := N.boxEnergy σ k
  ((N.boxStates σ k).filter fun Z => N.energy σ Z = m).foldr (· ∪ ·) ∅

/-- The states of chain `k`, on the ring of `σ.X (k + 1)`: edges inside `σ.X (k + 1)` in, edges outside it out. -/
def Between (σ : Order n) (k : ℕ) (Z : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ Z, e ∈ N.uedges ∧ σ.early e ≤ k) ∧ ∀ e ∈ N.uedges, σ.late e ≤ k → e ∈ Z

/-! ### Edges -/

theorem mem_uedges {e : Fin n × Fin n} : e ∈ N.uedges ↔ e ∈ dirEdges N.faces ∧ e.1 < e.2 := by
  simp [uedges]

theorem ne_of_mem_uedges {e : Fin n × Fin n} (h : e ∈ N.uedges) : e.1 ≠ e.2 :=
  ((N.mem_uedges.mp h).2).ne

/-- A directed edge of the net, as an unordered pair, is an edge. -/
theorem upair_mem_uedges {u w : Fin n} (h : (u, w) ∈ dirEdges N.faces) : upair u w ∈ N.uedges := by
  have hne : u ≠ w := by
    intro huw
    subst huw
    exact N.not_mem_dirEdges_self u h
  rw [mem_uedges]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · simp only [upair, min_eq_left hlt.le, max_eq_right hlt.le]
    exact ⟨h, hlt⟩
  · simp only [upair, min_eq_right hlt.le, max_eq_left hlt.le]
    exact ⟨N.dirEdges_symm _ h, hlt⟩

theorem upair_mem_uedges_of_adj {u w : Fin n} (h : N.graph.Adj u w) : upair u w ∈ N.uedges := by
  rcases (SimpleGraph.fromRel_adj _ u w).mp h with ⟨-, h | h⟩
  · exact N.upair_mem_uedges h
  · rw [upair_comm]
    exact N.upair_mem_uedges h

/-- Two distinct vertices of a face form an edge. -/
theorem upair_mem_uedges_of_verts {f : Tri n} (hf : f ∈ N.faces) {u w : Fin n} (hu : u ∈ f.verts)
    (hw : w ∈ f.verts) (huw : u ≠ w) : upair u w ∈ N.uedges := by
  rcases Tri.mem_dirEdges_or_swap hu hw huw with h | h
  · exact N.upair_mem_uedges (N.mem_dirEdges_of_mem_face hf h)
  · rw [upair_comm]
    exact N.upair_mem_uedges (N.mem_dirEdges_of_mem_face hf h)

/-! ### Boxes -/

theorem mem_boxStates {σ : Order n} {k : ℕ} {Z : Finset (Fin n × Fin n)} : Z ∈ N.boxStates σ k ↔ N.InBox σ k Z := by
  constructor
  · intro hZ
    obtain ⟨bs, -, rfl⟩ := List.mem_map.mp hZ
    refine ⟨fun e he => ?_, fun e he hl => ?_⟩
    · rcases List.mem_append.mp (List.mem_toFinset.mp he) with h | h
      · obtain ⟨hu, hl⟩ := List.mem_filter.mp h
        exact ⟨hu, lt_of_lt_of_le (σ.early_lt_late (N.ne_of_mem_uedges hu)) (of_decide_eq_true hl)⟩
      · obtain ⟨hu, hl⟩ := List.mem_filter.mp (mem_of_mem_select h)
        exact ⟨hu, (of_decide_eq_true hl).1⟩
    · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_filter.mpr ⟨he, decide_eq_true hl⟩))
  · intro hZ
    refine List.mem_map.mpr ⟨(N.boxFree σ k).map fun e => decide (e ∈ Z), ?_, ?_⟩
    · simpa using mem_boolLists ((N.boxFree σ k).map fun e => decide (e ∈ Z))
    · ext e
      simp only [List.mem_toFinset, List.mem_append, mem_select_map, boxLow, boxFree, List.mem_filter,
        decide_eq_true_eq]
      constructor
      · rintro (⟨hu, hl⟩ | ⟨⟨hu, -⟩, he⟩)
        · exact hZ.2 e hu hl
        · exact he
      · intro he
        obtain ⟨hu, hearly⟩ := hZ.1 e he
        by_cases hl : σ.late e ≤ k
        · exact Or.inl ⟨hu, hl⟩
        · exact Or.inr ⟨⟨hu, hearly, by omega⟩, he⟩

/-- The energy is at most the number of faces. -/
theorem energy_le (σ : Order n) (Z : Finset (Fin n × Fin n)) : N.energy σ Z ≤ N.faces.length := by
  have h := List.sum_le_card_nsmul (N.faces.map fun f => faceCost (faceBits σ Z f)) 1
    (fun x hx => by
      obtain ⟨f, -, rfl⟩ := List.mem_map.mp hx
      exact faceCost_le_one _)
  simpa [energy] using h

/-- C2: the energy is submodular. -/
theorem energy_union_inter (σ : Order n) (Z Z' : Finset (Fin n × Fin n)) :
    N.energy σ (Z ∪ Z') + N.energy σ (Z ∩ Z') ≤ N.energy σ Z + N.energy σ Z' := by
  unfold energy
  rw [← List.sum_map_add, ← List.sum_map_add]
  exact List.sum_le_sum fun f _ => faceCost_union_inter σ Z Z' f

theorem boxEnergy_le {σ : Order n} {k : ℕ} {Z : Finset (Fin n × Fin n)} (h : N.InBox σ k Z) :
    N.boxEnergy σ k ≤ N.energy σ Z :=
  foldr_min_le (List.mem_map.mpr ⟨Z, N.mem_boxStates.mpr h, rfl⟩)

/-- The least energy on box `k` is attained. -/
theorem exists_boxEnergy (σ : Order n) (k : ℕ) :
    ∃ Z, N.InBox σ k Z ∧ N.energy σ Z = N.boxEnergy σ k := by
  have h0 : (N.boxLow σ k ++ ((N.boxFree σ k).zip (List.replicate (N.boxFree σ k).length false)).filterMap
      fun p => if p.2 then some p.1 else none).toFinset ∈ N.boxStates σ k :=
    List.mem_map.mpr ⟨_, by simpa using mem_boolLists (List.replicate (N.boxFree σ k).length false), rfl⟩
  have hmem := foldr_min_mem_of_le (s := N.faces.length) (List.mem_map_of_mem (f := N.energy σ) h0)
    (fun b hb => by
      obtain ⟨Z, -, rfl⟩ := List.mem_map.mp hb
      exact N.energy_le σ Z)
  obtain ⟨Z, hZ, hE⟩ := List.mem_map.mp hmem
  exact ⟨Z, N.mem_boxStates.mp hZ, hE⟩

/-- Boxes are closed under union and intersection, and the union with a later box lies in the later box. -/
theorem inBox_union_inter {σ : Order n} {k k' : ℕ} {A B : Finset (Fin n × Fin n)} (hA : N.InBox σ k A)
    (hB : N.InBox σ k' B) (hkk : k ≤ k') : N.InBox σ k' (A ∪ B) ∧ N.InBox σ k (A ∩ B) := by
  refine ⟨⟨fun e he => ?_, fun e he hl => Finset.mem_union_right _ (hB.2 e he hl)⟩,
    ⟨fun e he => hA.1 e (Finset.mem_inter.mp he).1,
      fun e he hl => Finset.mem_inter.mpr ⟨hA.2 e he hl, hB.2 e he (hl.trans hkk)⟩⟩⟩
  rcases Finset.mem_union.mp he with he | he
  · exact ⟨(hA.1 e he).1, lt_of_lt_of_le (hA.1 e he).2 hkk⟩
  · exact hB.1 e he

/-- The union of a nonempty list of minimizers on box `k` is a minimizer. -/
theorem foldr_union_min {σ : Order n} {k : ℕ} {L : List (Finset (Fin n × Fin n))} (hL0 : L ≠ [])
    (hL : ∀ Z ∈ L, N.InBox σ k Z ∧ N.energy σ Z = N.boxEnergy σ k) :
    N.InBox σ k (L.foldr (· ∪ ·) ∅) ∧ N.energy σ (L.foldr (· ∪ ·) ∅) = N.boxEnergy σ k := by
  induction L with
  | nil => exact (hL0 rfl).elim
  | cons Z L ih =>
    obtain ⟨hZ, hZE⟩ := hL Z List.mem_cons_self
    rcases eq_or_ne L [] with rfl | hne
    · simpa using hL Z List.mem_cons_self
    obtain ⟨hU, hUE⟩ := ih hne fun Y hY => hL Y (List.mem_cons_of_mem _ hY)
    rw [List.foldr_cons]
    obtain ⟨h1, h2⟩ := N.inBox_union_inter hZ hU le_rfl
    refine ⟨h1, le_antisymm ?_ (N.boxEnergy_le h1)⟩
    have hs := N.energy_union_inter σ Z (L.foldr (· ∪ ·) ∅)
    have hl := N.boxEnergy_le h2
    omega

/-- `A_k` lies in box `k` and is a minimizer. -/
theorem boxMin_spec (σ : Order n) (k : ℕ) :
    N.InBox σ k (N.boxMin σ k) ∧ N.energy σ (N.boxMin σ k) = N.boxEnergy σ k := by
  obtain ⟨Z₀, hZ₀, hE₀⟩ := N.exists_boxEnergy σ k
  apply N.foldr_union_min
  · intro h
    have : Z₀ ∈ (N.boxStates σ k).filter fun Z => N.energy σ Z = N.boxEnergy σ k :=
      List.mem_filter.mpr ⟨N.mem_boxStates.mpr hZ₀, decide_eq_true hE₀⟩
    rw [h] at this
    simp at this
  · intro Z hZ
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hZ
    exact ⟨N.mem_boxStates.mp h1, of_decide_eq_true h2⟩

theorem boxMin_inBox (σ : Order n) (k : ℕ) : N.InBox σ k (N.boxMin σ k) := (N.boxMin_spec σ k).1

/-- C2: `A_k` is a minimizer. -/
theorem energy_boxMin (σ : Order n) (k : ℕ) : N.energy σ (N.boxMin σ k) = N.boxEnergy σ k := (N.boxMin_spec σ k).2

/-- C2: `A_k` contains every minimizer. -/
theorem subset_boxMin {σ : Order n} {k : ℕ} {Z : Finset (Fin n × Fin n)} (h : N.InBox σ k Z)
    (hZ : N.energy σ Z = N.boxEnergy σ k) : Z ⊆ N.boxMin σ k := by
  intro e he
  show e ∈ ((N.boxStates σ k).filter fun Z => N.energy σ Z = N.boxEnergy σ k).foldr (· ∪ ·) ∅
  rw [mem_foldr_union]
  exact ⟨Z, List.mem_filter.mpr ⟨N.mem_boxStates.mpr h, decide_eq_true hZ⟩, he⟩

theorem boxMin_zero (σ : Order n) : N.boxMin σ 0 = ∅ :=
  Finset.eq_empty_of_forall_notMem fun e he => absurd ((N.boxMin_inBox σ 0).1 e he).2 (Nat.not_lt_zero _)

theorem boxMin_last (σ : Order n) : N.boxMin σ (n - 1) = N.uedges.toFinset := by
  have h := N.boxMin_inBox σ (n - 1)
  ext e
  rw [List.mem_toFinset]
  constructor
  · intro he
    exact (h.1 e he).1
  · intro he
    have h1 := σ.rk_lt e.1
    have h2 := σ.rk_lt e.2
    exact h.2 e he (by simp only [Order.late]; omega)

/-- C2: `A_k ⊆ A_{k+1}`. -/
theorem boxMin_mono (σ : Order n) (k : ℕ) : N.boxMin σ k ⊆ N.boxMin σ (k + 1) := by
  obtain ⟨hA, hAE⟩ := N.boxMin_spec σ k
  obtain ⟨hB, hBE⟩ := N.boxMin_spec σ (k + 1)
  obtain ⟨h1, h2⟩ := N.inBox_union_inter hA hB (Nat.le_succ k)
  have hs := N.energy_union_inter σ (N.boxMin σ k) (N.boxMin σ (k + 1))
  have hl1 := N.boxEnergy_le h1
  have hl2 := N.boxEnergy_le h2
  have hU : N.energy σ (N.boxMin σ k ∪ N.boxMin σ (k + 1)) = N.boxEnergy σ (k + 1) := by omega
  exact fun e he => N.subset_boxMin h1 hU (Finset.mem_union_left _ he)

/-! ### C1: energy and steps -/

/-- The vertices of a face in increasing rank: three of them, of strictly increasing rank, making up the face. -/
theorem rankSort_spec (σ : Order n) {f : Tri n} (hf : f ∈ N.faces) :
    ∃ p q r, rankSort σ f = [p, q, r] ∧ σ.rk p < σ.rk q ∧ σ.rk q < σ.rk r ∧ f.verts = {p, q, r} := by
  have hperm : (rankSort σ f).Perm [f.1, f.2.1, f.2.2] := List.perm_insertionSort _ _
  haveI : Std.Total (fun u w : Fin n => σ.rk u ≤ σ.rk w) := ⟨fun a b => le_total _ _⟩
  haveI : IsTrans (Fin n) (fun u w : Fin n => σ.rk u ≤ σ.rk w) := ⟨fun a b c => le_trans⟩
  have hsort : (rankSort σ f).Pairwise (fun u w : Fin n => σ.rk u ≤ σ.rk w) :=
    List.pairwise_insertionSort _ _
  obtain ⟨p, q, r, h⟩ := List.length_eq_three.mp (rankSort_length σ f)
  rw [h] at hperm hsort
  have hd := N.distinct f hf
  have hnd : [p, q, r].Nodup := hperm.nodup_iff.mpr (by simp [hd.1, hd.2.1, hd.2.2.symm])
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil, List.Pairwise.nil,
    IsEmpty.forall_iff, implies_true, and_true] at hsort
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
    and_true] at hnd
  have hpq : σ.rk p ≠ σ.rk q := fun h' => hnd.1.1 (σ.rk_inj.mp h')
  have hqr : σ.rk q ≠ σ.rk r := fun h' => hnd.2 (σ.rk_inj.mp h')
  refine ⟨p, q, r, h, by omega, by omega, ?_⟩
  ext v
  have := hperm.mem_iff (a := v)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton]
  exact this.symm

/-- C1 face by face: on box `k`, the cost of a face is `1` when it is a step of the loop carried on the cut of
`σ.X k`, the end of each cut edge `(x, y)` being `y` when `{x, y}` is in the state, and `0` otherwise. -/
theorem faceCost_eq_takesStep {σ : Order n} {k : ℕ} {Z : Finset (Fin n × Fin n)} (hZ : N.InBox σ k Z)
    {f : Tri n} (hf : f ∈ N.faces) :
    faceCost (faceBits σ Z f) = if TakesStep (σ.X k) (fun x y => decide (upair x y ∈ Z)) f then 1 else 0 := by
  obtain ⟨p, q, r, hs, hpq, hqr, hv⟩ := N.rankSort_spec σ hf
  have hp : p ∈ f.verts := by rw [hv]; simp
  have hq : q ∈ f.verts := by rw [hv]; simp
  have hr : r ∈ f.verts := by rw [hv]; simp
  have pq : p ≠ q := fun h => by subst h; omega
  have pr : p ≠ r := fun h => by subst h; omega
  have qr : q ≠ r := fun h => by subst h; omega
  simp only [takesStep_congr (g := (p, q, r)) hv]
  have hbits : faceBits σ Z f = (decide (upair p q ∈ Z), decide (upair p r ∈ Z), decide (upair q r ∈ Z)) := by
    simp only [faceBits, hs]
  rw [hbits]
  have forced : ∀ u w, u ∈ f.verts → w ∈ f.verts → u ≠ w → σ.rk u ≤ k → σ.rk w ≤ k → upair u w ∈ Z :=
    fun u w hu hw huw h1 h2 => hZ.2 _ (N.upair_mem_uedges_of_verts hf hu hw huw) (by rw [σ.late_upair]; omega)
  have excl : ∀ u w, k ≤ σ.rk u → k ≤ σ.rk w → upair u w ∉ Z := fun u w h1 h2 h => by
    have := (hZ.1 _ h).2
    rw [σ.early_upair] at this
    omega
  rcases lt_or_ge (σ.rk r) k with h3 | h3
  · -- all three vertices in `σ.X k`
    have mp : p ∈ σ.X k := σ.mem_X.mpr (by omega)
    have mq : q ∈ σ.X k := σ.mem_X.mpr (by omega)
    have mr : r ∈ σ.X k := σ.mem_X.mpr (by omega)
    have a1 := forced p q hp hq pq (by omega) (by omega)
    have b1 := forced p r hp hr pr (by omega) (by omega)
    have d1 := forced q r hq hr qr (by omega) (by omega)
    simp [TakesStep, IsCutFace, faceCost, mp, mq, mr, a1, b1, d1]
  rcases lt_or_ge (σ.rk q) k with h2 | h2
  · -- `p, q` in `σ.X k`, `r` out
    have mp : p ∈ σ.X k := σ.mem_X.mpr (by omega)
    have mq : q ∈ σ.X k := σ.mem_X.mpr (by omega)
    have mr : r ∉ σ.X k := fun h => by have := σ.mem_X.mp h; omega
    have a1 := forced p q hp hq pq (by omega) (by omega)
    by_cases hb : upair p r ∈ Z <;> by_cases hd : upair q r ∈ Z <;>
      simp [TakesStep, IsCutFace, cutEdges, Tri.dirEdges, chosenEnd, faceCost, mp, mq, mr, a1, hb, hd, pq, pr, qr,
        pq.symm, pr.symm, qr.symm]
  rcases lt_or_ge (σ.rk p) k with h1 | h1
  · -- `p` in `σ.X k`, `q, r` out
    have mp : p ∈ σ.X k := σ.mem_X.mpr (by omega)
    have mq : q ∉ σ.X k := fun h => by have := σ.mem_X.mp h; omega
    have mr : r ∉ σ.X k := fun h => by have := σ.mem_X.mp h; omega
    have d0 := excl q r (by omega) (by omega)
    by_cases ha : upair p q ∈ Z <;> by_cases hb : upair p r ∈ Z <;>
      simp [TakesStep, IsCutFace, cutEdges, Tri.dirEdges, chosenEnd, faceCost, mp, mq, mr, d0, ha, hb, pq, pr, qr,
        pq.symm, pr.symm, qr.symm]
  · -- no vertex in `σ.X k`
    have mp : p ∉ σ.X k := fun h => by have := σ.mem_X.mp h; omega
    have mq : q ∉ σ.X k := fun h => by have := σ.mem_X.mp h; omega
    have mr : r ∉ σ.X k := fun h => by have := σ.mem_X.mp h; omega
    have a0 := excl p q (by omega) (by omega)
    have b0 := excl p r (by omega) (by omega)
    have d0 := excl q r (by omega) (by omega)
    simp [TakesStep, IsCutFace, faceCost, mp, mq, mr, a0, b0, d0]

/-- C1: on box `k` the energy of a state is the number of steps of the loop it carries on the cut of `σ.X k`. -/
theorem energy_eq_steps {σ : Order n} {k : ℕ} {Z : Finset (Fin n × Fin n)} (hZ : N.InBox σ k Z) :
    N.energy σ Z = N.steps (σ.X k) (fun x y => decide (upair x y ∈ Z)) := by
  unfold energy steps
  rw [List.map_congr_left (fun f hf => N.faceCost_eq_takesStep hZ hf), sum_map_ite_eq_length_filter]

/-- A state of box `k` carries a choice that picks `σ[k]` on every edge from `σ.X k` to it. -/
theorem admissible_of_inBox {σ : Order n} {k : ℕ} (hk : k < σ.val.length) {Z : Finset (Fin n × Fin n)}
    (hZ : N.InBox σ k Z) : N.Admissible (σ.X k) σ.val[k] (fun x y => decide (upair x y ∈ Z)) := by
  intro x hx hadj
  simp only [decide_eq_true_eq]
  apply hZ.2 _ (N.upair_mem_uedges_of_adj hadj)
  rw [σ.late_upair, σ.rk_getElem hk]
  have := σ.mem_X.mp hx
  omega

/-- Every choice that picks `σ[k]` on the edges from `σ.X k` to it is carried by a state of box `k` with the same
number of steps. -/
theorem exists_inBox_of_admissible {σ : Order n} {k : ℕ} (hk : k < σ.val.length) {ch : Choice n}
    (hch : N.Admissible (σ.X k) σ.val[k] ch) : ∃ Z, N.InBox σ k Z ∧ N.energy σ Z = N.steps (σ.X k) ch := by
  set Zc : Finset (Fin n × Fin n) := (N.uedges.filter fun e => σ.late e ≤ k ∨ (σ.early e < k ∧
    ((e.1 ∈ σ.X k ∧ ch e.1 e.2 = true) ∨ (e.2 ∈ σ.X k ∧ ch e.2 e.1 = true)))).toFinset with hZc
  have hmem : ∀ e, e ∈ Zc ↔ e ∈ N.uedges ∧ (σ.late e ≤ k ∨ (σ.early e < k ∧
      ((e.1 ∈ σ.X k ∧ ch e.1 e.2 = true) ∨ (e.2 ∈ σ.X k ∧ ch e.2 e.1 = true)))) := by
    intro e
    rw [hZc, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  have hin : N.InBox σ k Zc := by
    refine ⟨fun e he => ?_, fun e he hl => (hmem e).mpr ⟨he, Or.inl hl⟩⟩
    obtain ⟨hu, h | h⟩ := (hmem e).mp he
    · exact ⟨hu, lt_of_lt_of_le (σ.early_lt_late (N.ne_of_mem_uedges hu)) h⟩
    · exact ⟨hu, h.1⟩
  refine ⟨Zc, hin, ?_⟩
  rw [N.energy_eq_steps hin]
  apply N.steps_congr
  intro f hf e he
  obtain ⟨x, y⟩ := e
  obtain ⟨hx, hy, -⟩ := mem_cutEdges he
  have hadj := N.adj_of_mem_cutEdges hf he
  simp only at hx hy hadj ⊢
  have hu := N.upair_mem_uedges_of_adj hadj
  have rx := σ.mem_X.mp hx
  have ry : k ≤ σ.rk y := not_lt.mp fun h => hy (σ.mem_X.mpr h)
  have key : upair x y ∈ Zc ↔ ch x y = true := by
    by_cases hw : y = σ.val[k]
    · have hcx : ch x y = true := hw ▸ hch x hx (hw ▸ hadj)
      have hry : σ.rk y = k := hw ▸ σ.rk_getElem hk
      simp only [hcx, iff_true]
      exact (hmem _).mpr ⟨hu, Or.inl (by rw [σ.late_upair]; omega)⟩
    · have hyk : σ.rk y ≠ k := fun h => hw (σ.rk_inj.mp (h.trans (σ.rk_getElem hk).symm))
      rw [hmem, σ.late_upair, σ.early_upair]
      have h1 : ¬ max (σ.rk x) (σ.rk y) ≤ k := by omega
      have h2 : min (σ.rk x) (σ.rk y) < k := by omega
      simp only [hu, h1, h2, true_and, false_or]
      rcases le_total x y with hxy | hxy
      · simp [upair, min_eq_left hxy, max_eq_right hxy, hx, hy]
      · simp [upair, min_eq_right hxy, max_eq_left hxy, hx, hy]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact key

/-- C1: the least energy on box `k` is `mu (σ.X k) v_k`, computed by `minSteps`. -/
theorem boxEnergy_eq_minSteps (σ : Order n) {k : ℕ} (hk : 1 ≤ k) (hk' : k + 2 ≤ n) :
    N.boxEnergy σ k = N.minSteps (σ.X k) (σ.val[k]'(by rw [σ.length_eq]; omega)) := by
  -- `1 ≤ k` is not needed: the correspondence below holds on every box.
  have _ := hk
  have hkl : k < σ.val.length := by rw [σ.length_eq]; omega
  rw [← N.mu_eq_minSteps]
  apply le_antisymm
  · haveI : Nonempty {ch : Choice n // N.Admissible (σ.X k) σ.val[k] ch} :=
      ⟨⟨fun _ _ => true, fun _ _ _ => rfl⟩⟩
    apply le_ciInf
    rintro ⟨ch, hch⟩
    obtain ⟨Z, hZ, hE⟩ := N.exists_inBox_of_admissible hkl hch
    exact hE ▸ N.boxEnergy_le hZ
  · obtain ⟨Z, hZ, hE⟩ := N.exists_boxEnergy σ k
    rw [← hE, N.energy_eq_steps hZ]
    exact N.mu_le_steps (N.admissible_of_inBox hkl hZ)

/-- C1 with `GoodAt`: `energy A_k ≤ c`. -/
theorem energy_boxMin_le {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {k : ℕ} (hk : 1 ≤ k) (hk' : k + 2 ≤ n) :
    N.energy σ (N.boxMin σ k) ≤ c := by
  rw [N.energy_boxMin, N.boxEnergy_eq_minSteps σ hk hk', ← N.mu_eq_minSteps]
  have := h.2 (k + 1) ⟨by omega, by omega⟩
  simpa using this

/-- `A_k` and `A_{k+1}` are both states of chain `k`. -/
theorem between_boxMin (σ : Order n) (k : ℕ) :
    N.Between σ k (N.boxMin σ k) ∧ N.Between σ k (N.boxMin σ (k + 1)) := by
  obtain ⟨hA1, hA2⟩ := N.boxMin_inBox σ k
  obtain ⟨hB1, hB2⟩ := N.boxMin_inBox σ (k + 1)
  exact ⟨⟨fun e he => ⟨(hA1 e he).1, (hA1 e he).2.le⟩, hA2⟩,
    ⟨fun e he => ⟨(hB1 e he).1, Nat.lt_succ_iff.mp (hB1 e he).2⟩,
      fun e he hl => hB2 e he (hl.trans (Nat.le_succ k))⟩⟩

end Net

end Chambers
