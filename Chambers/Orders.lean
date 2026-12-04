import Chambers.Net
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Nat.Lattice

/-!
# Good sets, `lam`, `mu`, good orders and `c_alpha`

A set `X` of vertices is *good* when `X` and its complement each induce a connected graph. A face is *cut* by `X`
when it has a vertex in `X` and one outside; it then has exactly two cut edges `(x, y)`, `x ∈ X`, `y ∉ X`. A
*choice* picks an end of every cut edge; a cut face whose two cut edges get different ends is a *step* of the loop
the choice carries. `lam X` is the least number of steps; `mu X w` the least number of steps over the choices that
pick `w` on every edge from `X` to `w`. An order of the vertices is *good at `c`* when every proper prefix is good
and passing each vertex in between costs at most `c`; `cAlpha` is the least such `c`.

The last section holds decision procedures (connectedness of induced subgraphs, an exact formula for `mu` over the
free cut edges, and a check of `GoodAt`), each proved sound.
-/

namespace Chambers

variable {n : ℕ}

/-- `X` is good: `X` and its complement are nonempty and each induces a connected subgraph of the edge graph. -/
def Net.Good (N : Net n) (X : Finset (Fin n)) : Prop :=
  X.Nonempty ∧ Xᶜ.Nonempty ∧ (N.graph.induce (X : Set (Fin n))).Connected ∧
    (N.graph.induce (Xᶜ : Set (Fin n))).Connected

/-- The face `f` is cut by `X`: it has a vertex in `X` and one outside. -/
def IsCutFace (X : Finset (Fin n)) (f : Tri n) : Prop :=
  (f.1 ∈ X ∨ f.2.1 ∈ X ∨ f.2.2 ∈ X) ∧ (f.1 ∉ X ∨ f.2.1 ∉ X ∨ f.2.2 ∉ X)

instance (X : Finset (Fin n)) (f : Tri n) : Decidable (IsCutFace X f) := inferInstanceAs (Decidable (_ ∧ _))

/-- The cut edges of the face `f`: its edges with one end in `X` and one outside, each written `(x, y)` with
`x ∈ X`, `y ∉ X`. A cut face has exactly two (`length_cutEdges`). -/
def cutEdges (X : Finset (Fin n)) (f : Tri n) : List (Fin n × Fin n) :=
  (Tri.dirEdges f).filterMap fun e =>
    if e.1 ∈ X ∧ e.2 ∉ X then some e else if e.2 ∈ X ∧ e.1 ∉ X then some (e.2, e.1) else none

/-- A choice of an end for every cut edge. -/
abbrev Choice (n : ℕ) := Fin n → Fin n → Bool

/-- The chosen end of the cut edge `(x, y)`: `y` if `ch x y`, else `x`. -/
def chosenEnd (ch : Choice n) (e : Fin n × Fin n) : Fin n := if ch e.1 e.2 then e.2 else e.1

/-- The cut face `f` is a step of the loop carried under `ch`: its two cut edges have different chosen ends. -/
def TakesStep (X : Finset (Fin n)) (ch : Choice n) (f : Tri n) : Prop :=
  IsCutFace X f ∧ ∃ e ∈ cutEdges X f, ∃ e' ∈ cutEdges X f, chosenEnd ch e ≠ chosenEnd ch e'

instance (X : Finset (Fin n)) (ch : Choice n) (f : Tri n) : Decidable (TakesStep X ch f) :=
  inferInstanceAs (Decidable (_ ∧ _))

namespace Net

variable (N : Net n)

/-- The number of cut faces whose two cut edges have different chosen ends. -/
def steps (X : Finset (Fin n)) (ch : Choice n) : ℕ := (N.faces.filter fun f => TakesStep X ch f).length

/-- The choice picks `w` on every edge from `X` to `w`. -/
def Admissible (X : Finset (Fin n)) (w : Fin n) (ch : Choice n) : Prop := ∀ x ∈ X, N.graph.Adj x w → ch x w = true

instance (X : Finset (Fin n)) (w : Fin n) (ch : Choice n) : Decidable (N.Admissible X w ch) :=
  inferInstanceAs (Decidable (∀ x ∈ X, _))

/-- The least number of steps of a loop carried by the cut of `X`. -/
noncomputable def lam (X : Finset (Fin n)) : ℕ := ⨅ ch : Choice n, N.steps X ch

/-- The least number of steps over the choices that pick `w` on every edge from `X` to `w`: one infimum over the
admissible choices, a nonempty type (the all-`true` choice). This is the report's `mu` when `w ∉ X` has a neighbour
in `X`, and a total extension otherwise. -/
noncomputable def mu (X : Finset (Fin n)) (w : Fin n) : ℕ :=
  ⨅ ch : {ch : Choice n // N.Admissible X w ch}, N.steps X ch.val

end Net

/-- An order of the vertices: a list that is a permutation of `0, …, n - 1`. -/
abbrev Order (n : ℕ) := {σ : List (Fin n) // σ.Perm (List.finRange n)}

theorem Order.length_eq (σ : Order n) : σ.val.length = n := by
  simpa using σ.2.length_eq

/-- The prefix `{v_1, …, v_j}` of the order. -/
def Order.X (σ : Order n) (j : ℕ) : Finset (Fin n) := (σ.val.take j).toFinset

/-- The order is good at `c`: the prefixes `X σ j`, `1 ≤ j < n`, are good, and passing each `v_j`, `1 < j < n`,
costs at most `c` (`σ.val[j - 1]` is `v_j`; no costs at the ends). -/
def Net.GoodAt (N : Net n) (σ : Order n) (c : ℕ) : Prop :=
  (∀ j, 1 ≤ j → j < n → N.Good (σ.X j)) ∧
    ∀ j (h : 1 < j ∧ j < n), N.mu (σ.X (j - 1)) (σ.val[j - 1]'(by rw [σ.length_eq]; omega)) ≤ c

/-- The least `c` at which some order is good (`⊤` if there is none). -/
noncomputable def cAlpha (N : Net n) : ℕ∞ := ⨅ (c : ℕ) (_ : ∃ σ : Order n, N.GoodAt σ c), (c : ℕ∞)

/-! ## Facts about cut faces -/

theorem mem_cutEdges {X : Finset (Fin n)} {f : Tri n} {e : Fin n × Fin n} (he : e ∈ cutEdges X f) :
    e.1 ∈ X ∧ e.2 ∉ X ∧ (e ∈ Tri.dirEdges f ∨ (e.2, e.1) ∈ Tri.dirEdges f) := by
  simp only [cutEdges, List.mem_filterMap] at he
  obtain ⟨d, hd, hde⟩ := he
  split_ifs at hde with h1 h2
  · cases hde; exact ⟨h1.1, h1.2, Or.inl hd⟩
  · cases hde; exact ⟨h2.1, h2.2, Or.inr hd⟩

/-- A cut face has exactly two cut edges. -/
theorem length_cutEdges {X : Finset (Fin n)} {f : Tri n} (hcut : IsCutFace X f) :
    (cutEdges X f).length = 2 := by
  obtain ⟨a, b, c⟩ := f
  simp only [IsCutFace] at hcut
  by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> by_cases hc : c ∈ X <;>
    simp_all [cutEdges, Tri.dirEdges]

theorem Net.adj_of_mem_cutEdges (N : Net n) {X : Finset (Fin n)} {f : Tri n} (hf : f ∈ N.faces)
    {e : Fin n × Fin n} (he : e ∈ cutEdges X f) : N.graph.Adj e.1 e.2 := by
  obtain ⟨h1, h2, h3⟩ := mem_cutEdges he
  refine ⟨fun h => h2 (h ▸ h1), ?_⟩
  rcases h3 with h3 | h3
  · exact Or.inl (List.mem_flatMap.mpr ⟨f, hf, h3⟩)
  · exact Or.inr (List.mem_flatMap.mpr ⟨f, hf, h3⟩)

/-- `steps X ch` depends on `ch` only through its values on the cut edges. -/
theorem Net.steps_congr (N : Net n) {X : Finset (Fin n)} {ch ch' : Choice n}
    (h : ∀ f ∈ N.faces, ∀ e ∈ cutEdges X f, ch e.1 e.2 = ch' e.1 e.2) : N.steps X ch = N.steps X ch' := by
  unfold steps
  congr 1
  refine List.filter_congr fun f hf => ?_
  have key : ∀ e ∈ cutEdges X f, chosenEnd ch e = chosenEnd ch' e := fun e he => by
    simp only [chosenEnd, h f hf e he]
  simp only [TakesStep, decide_eq_decide]
  constructor
  · rintro ⟨hc, e, he, e', he', hne⟩
    exact ⟨hc, e, he, e', he', by rwa [← key e he, ← key e' he']⟩
  · rintro ⟨hc, e, he, e', he', hne⟩
    exact ⟨hc, e, he, e', he', by rwa [key e he, key e' he']⟩

theorem Net.steps_le_length (N : Net n) (X : Finset (Fin n)) (ch : Choice n) : N.steps X ch ≤ N.faces.length :=
  List.length_filter_le _ _

theorem Net.mu_le_steps (N : Net n) {X : Finset (Fin n)} {w : Fin n} {ch : Choice n}
    (h : N.Admissible X w ch) : N.mu X w ≤ N.steps X ch :=
  ciInf_le' (fun ch : {ch : Choice n // N.Admissible X w ch} => N.steps X ch.val) ⟨ch, h⟩

theorem Net.lam_le_steps (N : Net n) (X : Finset (Fin n)) (ch : Choice n) : N.lam X ≤ N.steps X ch :=
  ciInf_le' (fun ch : Choice n => N.steps X ch) ch

theorem Net.GoodAt.mono {N : Net n} {σ : Order n} {c c' : ℕ} (h : N.GoodAt σ c) (hc : c ≤ c') :
    N.GoodAt σ c' :=
  ⟨h.1, fun j hj => (h.2 j hj).trans hc⟩

/-! ## Prefixes of an order -/

theorem Order.nodup (σ : Order n) : σ.val.Nodup := σ.2.nodup_iff.mpr (List.nodup_finRange n)

theorem Order.X_zero (σ : Order n) : σ.X 0 = ∅ := by simp [Order.X]

/-- The prefixes grow one vertex at a time: `X σ (j + 1) = insert v_{j+1} (X σ j)`. -/
theorem Order.X_succ (σ : Order n) {j : ℕ} (hj : j < n) :
    σ.X (j + 1) = insert (σ.val[j]'(by rw [σ.length_eq]; exact hj)) (σ.X j) := by
  rw [Order.X, List.take_add_one, List.getElem?_eq_getElem (by rw [σ.length_eq]; exact hj), Option.toList_some,
    List.toFinset_append, Finset.union_comm, Finset.insert_eq]
  simp [Order.X]

/-- `v_{j+1}` is not in the prefix `X σ j`. -/
theorem Order.getElem_not_mem_X (σ : Order n) {j : ℕ} (hj : j < n) :
    σ.val[j]'(by rw [σ.length_eq]; exact hj) ∉ σ.X j := by
  rw [Order.X, List.mem_toFinset, List.mem_take_iff_getElem]
  rintro ⟨i, hi, he⟩
  have := σ.nodup.getElem_inj_iff.mp he
  omega

/-- At an interior passage of a good order, `v_j` is outside `X σ (j - 1)` and has a neighbour in it: there `mu` is
the report's `mu`. -/
theorem Net.GoodAt.passage {N : Net n} {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {j : ℕ} (hj : 1 < j ∧ j < n) :
    σ.val[j - 1]'(by rw [σ.length_eq]; omega) ∉ σ.X (j - 1) ∧
      ∃ x ∈ σ.X (j - 1), N.graph.Adj x (σ.val[j - 1]'(by rw [σ.length_eq]; omega)) := by
  have hw := σ.getElem_not_mem_X (j := j - 1) (by omega)
  refine ⟨hw, ?_⟩
  have hX : σ.X j = insert (σ.val[j - 1]'(by rw [σ.length_eq]; omega)) (σ.X (j - 1)) := by
    have := σ.X_succ (j := j - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at this
  have hsub : ∀ v ∈ σ.X j, v = σ.val[j - 1]'(by rw [σ.length_eq]; omega) ∨ v ∈ σ.X (j - 1) := by
    rw [hX]; exact fun v hv => Finset.mem_insert.mp hv
  obtain ⟨x0, hx0⟩ := (h.1 (j - 1) (by omega) (by omega)).1
  have hconn := (h.1 j (by omega) hj.2).2.2.1
  by_contra hno
  have hwj : σ.val[j - 1]'(by rw [σ.length_eq]; omega) ∈ (σ.X j : Set (Fin n)) := by
    rw [hX]; exact Finset.mem_insert_self _ _
  have hx0j : x0 ∈ (σ.X j : Set (Fin n)) := by
    rw [hX]; exact Finset.mem_insert_of_mem hx0
  have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hconn.preconnected ⟨_, hwj⟩ ⟨x0, hx0j⟩)
  refine hw ((reflTransGen_closed (s := fun v => v.val = σ.val[j - 1]'(by rw [σ.length_eq]; omega)) ?_ hr rfl) ▸ hx0)
  intro a b hab ha
  rcases hsub b.val b.2 with hb | hb
  · exact hb
  · have hadj : N.graph.Adj b.val a.val := hab.symm
    rw [ha] at hadj
    exact (hno ⟨_, hb, hadj⟩).elim

/-! ## Decision procedures -/

/-- Connectedness of the subgraph induced on `{v | p v}`: the first such vertex finds all the others along the
directed edges inside the set. -/
def connectedOnCheck (faces : List (Tri n)) (p : Fin n → Bool) : Bool :=
  match (List.finRange n).filter p with
  | [] => false
  | r :: rest =>
    (r :: rest).all fun v => decide (v ∈ reachWithin ((dirEdges faces).filter fun e => p e.1 && p e.2) r n)

theorem induce_reachable_of_reflTransGen {faces : List (Tri n)} {p : Fin n → Bool} {u v : Fin n}
    (h : Relation.ReflTransGen (fun a b => (a, b) ∈ (dirEdges faces).filter fun e => p e.1 && p e.2) u v) :
    ∀ (hu : p u = true) (hv : p v = true),
      ((edgeGraph faces).induce {v | p v = true}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction h with
  | refl => intro hu hv; rfl
  | @tail b c _ hbc ih =>
    intro hu hc
    rw [List.mem_filter, Bool.and_eq_true] at hbc
    obtain ⟨hbc, hb, -⟩ := hbc
    refine (ih hu hb).trans ?_
    by_cases h : b = c
    · subst h; rfl
    · exact SimpleGraph.Adj.reachable (show (edgeGraph faces).Adj b c from ⟨h, Or.inl hbc⟩)

theorem connected_induce_of_check {faces : List (Tri n)} {p : Fin n → Bool} (h : connectedOnCheck faces p = true) :
    ((edgeGraph faces).induce {v | p v = true}).Connected := by
  unfold connectedOnCheck at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i r rest hl
    have hr : p r = true := (List.mem_filter.mp (hl ▸ List.mem_cons_self : r ∈ (List.finRange n).filter p)).2
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨r, hr⟩, fun ⟨v, hv⟩ => ?_⟩
    have hv' : v ∈ r :: rest := hl ▸ List.mem_filter.mpr ⟨List.mem_finRange v, hv⟩
    simp only [List.all_eq_true, decide_eq_true_eq] at h
    exact induce_reachable_of_reflTransGen (reachWithin_sound (h v hv')) hr hv

/-- Decision procedure for `Good`. -/
def Net.goodCheck (N : Net n) (X : Finset (Fin n)) : Bool :=
  connectedOnCheck N.faces (fun v => decide (v ∈ X)) && connectedOnCheck N.faces (fun v => decide (v ∉ X))

theorem Net.good_of_goodCheck (N : Net n) {X : Finset (Fin n)} (h : N.goodCheck X = true) : N.Good X := by
  simp only [goodCheck, Bool.and_eq_true] at h
  have h1 := connected_induce_of_check h.1
  have h2 := connected_induce_of_check h.2
  have e1 : {v | decide (v ∈ X) = true} = (X : Set (Fin n)) := by ext; simp
  have e2 : {v | decide (v ∉ X) = true} = (Xᶜ : Set (Fin n)) := by ext; simp
  rw [e1] at h1
  rw [e2] at h2
  obtain ⟨⟨x, hx⟩⟩ := h1.nonempty
  obtain ⟨⟨y, hy⟩⟩ := h2.nonempty
  exact ⟨⟨x, hx⟩, ⟨y, Finset.mem_compl.mpr hy⟩, h1, h2⟩

/-- The cut edges `(x, y)`, `x ∈ X`, `y ∉ X`, with `y ≠ w`: those an admissible choice for `w` leaves free. -/
def Net.freeEdges (N : Net n) (X : Finset (Fin n)) (w : Fin n) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun x => (List.finRange n).map fun y => (x, y)).filter
    fun e => e.1 ∈ X ∧ e.2 ∉ X ∧ e.2 ≠ w ∧ N.graph.Adj e.1 e.2

/-- The choice with the values `bs` on the edges `es` (first occurrence) and `true` elsewhere. -/
def choiceOn (es : List (Fin n × Fin n)) (bs : List Bool) : Choice n :=
  fun x y => ((es.zip bs).lookup (x, y)).getD true

/-- All lists of `k` booleans. -/
def boolLists : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (boolLists k).flatMap fun bs => [false :: bs, true :: bs]

/-- The least number of steps over the choices on the free cut edges, the other cut edges choosing `w`. -/
def Net.minSteps (N : Net n) (X : Finset (Fin n)) (w : Fin n) : ℕ :=
  ((boolLists (N.freeEdges X w).length).map fun bs => N.steps X (choiceOn (N.freeEdges X w) bs)).foldr min
    N.faces.length

theorem mem_boolLists (bs : List Bool) : bs ∈ boolLists bs.length := by
  induction bs with
  | nil => simp [boolLists]
  | cons b bs ih =>
    simp only [boolLists, List.length_cons, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨bs, ih, by cases b <;> simp⟩

theorem lookup_zip_of_not_mem {α β : Type*} [BEq α] [LawfulBEq α] {a : α} :
    ∀ {es : List α} (bs : List β), a ∉ es → (es.zip bs).lookup a = none
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | e :: es, b :: bs, h => by
    rw [List.mem_cons, not_or] at h
    have : (a == e) = false := beq_false_of_ne h.1
    simp only [List.zip_cons_cons, List.lookup, this]
    exact lookup_zip_of_not_mem bs h.2

theorem lookup_zip_map_of_mem {α β : Type*} [BEq α] [LawfulBEq α] (g : α → β) {a : α} :
    ∀ {es : List α}, a ∈ es → (es.zip (es.map g)).lookup a = some (g a)
  | [], h => by simp at h
  | e :: es, h => by
    by_cases hae : a = e
    · subst hae; simp
    · have : (a == e) = false := beq_false_of_ne hae
      simp only [List.map_cons, List.zip_cons_cons, List.lookup, this]
      exact lookup_zip_map_of_mem g ((List.mem_cons.mp h).resolve_left hae)

theorem foldr_min_le {l : List ℕ} {s a : ℕ} (h : a ∈ l) : l.foldr min s ≤ a := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

theorem foldr_min_mem (l : List ℕ) (s : ℕ) : l.foldr min s = s ∨ l.foldr min s ∈ l := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases min_choice b (l.foldr min s) with h | h <;> rw [h]
    · exact Or.inr List.mem_cons_self
    · rcases ih with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_cons_of_mem _ h')

theorem Net.mem_freeEdges (N : Net n) {X : Finset (Fin n)} {w : Fin n} {e : Fin n × Fin n} :
    e ∈ N.freeEdges X w ↔ e.1 ∈ X ∧ e.2 ∉ X ∧ e.2 ≠ w ∧ N.graph.Adj e.1 e.2 := by
  simp [freeEdges]

theorem Net.admissible_choiceOn (N : Net n) (X : Finset (Fin n)) (w : Fin n) (bs : List Bool) :
    N.Admissible X w (choiceOn (N.freeEdges X w) bs) := by
  intro x _ _
  have : (x, w) ∉ N.freeEdges X w := fun h => (N.mem_freeEdges.mp h).2.2.1 rfl
  simp [choiceOn, lookup_zip_of_not_mem bs this]

/-- `mu` is computed exactly by enumerating the choices on the free cut edges. -/
theorem Net.mu_eq_minSteps (N : Net n) (X : Finset (Fin n)) (w : Fin n) : N.mu X w = N.minSteps X w := by
  haveI : Nonempty {ch : Choice n // N.Admissible X w ch} := ⟨⟨fun _ _ => true, fun _ _ _ => rfl⟩⟩
  apply le_antisymm
  · rcases foldr_min_mem ((boolLists (N.freeEdges X w).length).map
        fun bs => N.steps X (choiceOn (N.freeEdges X w) bs)) N.faces.length with h | h
    · rw [minSteps, h]
      exact (N.mu_le_steps (X := X) (w := w) (ch := fun _ _ => true) fun _ _ _ => rfl).trans
        (N.steps_le_length _ _)
    · obtain ⟨bs, -, hbs⟩ := List.mem_map.mp h
      rw [minSteps, ← hbs]
      exact N.mu_le_steps (N.admissible_choiceOn X w bs)
  · apply le_ciInf
    rintro ⟨ch, hch⟩
    set es := N.freeEdges X w
    have hbs : es.map (fun e => ch e.1 e.2) ∈ boolLists es.length := by
      simpa using mem_boolLists (es.map fun e => ch e.1 e.2)
    have heq : N.steps X ch = N.steps X (choiceOn es (es.map fun e => ch e.1 e.2)) := by
      refine N.steps_congr fun f hf e he => ?_
      obtain ⟨h1, h2, -⟩ := mem_cutEdges he
      have hadj := N.adj_of_mem_cutEdges hf he
      by_cases hw : e.2 = w
      · have hnot : (e.1, e.2) ∉ es := fun h => (N.mem_freeEdges.mp h).2.2.1 hw
        simp only [choiceOn, lookup_zip_of_not_mem _ hnot, Option.getD_none]
        exact hw ▸ hch e.1 h1 (hw ▸ hadj)
      · have hmem : (e.1, e.2) ∈ es := N.mem_freeEdges.mpr ⟨h1, h2, hw, hadj⟩
        simp only [choiceOn, lookup_zip_map_of_mem (fun e : Fin n × Fin n => ch e.1 e.2) hmem,
          Option.getD_some]
    rw [heq]
    exact foldr_min_le (List.mem_map.mpr ⟨_, hbs, rfl⟩)

/-- Decision procedure for `GoodAt`. -/
def Net.goodAtCheck (N : Net n) (σ : Order n) (c : ℕ) : Bool :=
  ((List.range n).filter (1 ≤ ·)).all (fun j => N.goodCheck (σ.X j)) &&
    ((List.range n).filter (1 < ·)).all fun j =>
      match σ.val[j - 1]? with
      | some w => decide (N.minSteps (σ.X (j - 1)) w ≤ c)
      | none => false

theorem Net.goodAt_of_check (N : Net n) {σ : Order n} {c : ℕ} (h : N.goodAtCheck σ c = true) : N.GoodAt σ c := by
  simp only [goodAtCheck, Bool.and_eq_true, List.all_eq_true, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at h
  refine ⟨fun j h1 h2 => N.good_of_goodCheck (h.1 j ⟨h2, h1⟩), fun j hj => ?_⟩
  have := h.2 j ⟨hj.2, hj.1⟩
  rw [List.getElem?_eq_getElem (by rw [σ.length_eq]; omega)] at this
  simpa [N.mu_eq_minSteps] using this

end Chambers
