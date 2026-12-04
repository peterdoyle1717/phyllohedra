import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Nets

A *net* is a triangulated 2-sphere given by its list of coherently oriented faces, with vertices `Fin n`.
The conditions: no directed edge occurs twice and each occurs reversed, the link of every vertex is one cycle,
the edge graph is connected, and `V - E + F = 2`. (With the classification of closed surfaces, not formalized
here, these are the simplicial, coherently oriented triangulations of the sphere.) Faces arrive oriented: nothing
here tests or corrects an orientation.

The last section holds decision procedures for the fields that are not decidable as stated (link reachability,
connectedness), each proved sound, and the closed-set lemma used to refute reachability.
-/

namespace Chambers

/-- An oriented face `(a, b, c)`, read cyclically. -/
abbrev Tri (n : ℕ) := Fin n × Fin n × Fin n

namespace Tri

variable {n : ℕ}

/-- The directed edges `a → b → c → a` of the face `(a, b, c)`. -/
def dirEdges : Tri n → List (Fin n × Fin n)
  | (a, b, c) => [(a, b), (b, c), (c, a)]

/-- The pair a face contributes to the link of `v`: the face's edge opposite `v`, in the face's orientation. -/
def linkAt (v : Fin n) : Tri n → Option (Fin n × Fin n)
  | (a, b, c) =>
    if a = v then some (b, c) else if b = v then some (c, a) else if c = v then some (a, b) else none

end Tri

variable {n : ℕ}

/-- The directed edges of a face list (`D`). -/
def dirEdges (faces : List (Tri n)) : List (Fin n × Fin n) := faces.flatMap Tri.dirEdges

/-- The link of `v` (`L v`): the pairs contributed by the faces at `v`. The list is not assumed to be in
cyclic order. -/
def linkOf (faces : List (Tri n)) (v : Fin n) : List (Fin n × Fin n) := faces.filterMap (Tri.linkAt v)

/-- `R v x y`: `(x, y)` is a pair of the link of `v`. -/
def LinkRel (faces : List (Tri n)) (v x y : Fin n) : Prop := (x, y) ∈ linkOf faces v

/-- `S v`: the first coordinates of the pairs of the link of `v`. -/
def linkSupport (faces : List (Tri n)) (v : Fin n) : List (Fin n) := (linkOf faces v).map Prod.fst

/-- The edge graph: `u` and `v` are adjacent when `u ≠ v` and `(u, v)` or `(v, u)` is a directed edge. -/
def edgeGraph (faces : List (Tri n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => (u, v) ∈ dirEdges faces

instance (faces : List (Tri n)) : DecidableRel (edgeGraph faces).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun u v => (u, v) ∈ dirEdges faces).Adj)

/-- A net: a triangulated 2-sphere on the vertices `Fin n`, given by its coherently oriented faces. -/
structure Net (n : ℕ) where
  /-- The oriented faces. -/
  faces : List (Tri n)
  /-- Each face has three distinct vertices (redundant given the other fields; kept). -/
  distinct : ∀ f ∈ faces, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1
  /-- No directed edge occurs twice. -/
  dirEdges_nodup : (dirEdges faces).Nodup
  /-- Every directed edge occurs reversed: the faces are coherently oriented. -/
  dirEdges_symm : ∀ e ∈ dirEdges faces, (e.2, e.1) ∈ dirEdges faces
  /-- The link of every vertex is one cycle: at least three pairs, and every vertex of the link reaches every
  other along the pairs. -/
  link : ∀ v, 3 ≤ (linkOf faces v).length ∧
    ∀ x ∈ linkSupport faces v, ∀ y ∈ linkSupport faces v, Relation.ReflTransGen (LinkRel faces v) x y
  /-- The edge graph is connected. -/
  connected : (edgeGraph faces).Connected
  /-- Euler's formula `V - E + F = 2`, with `E` half the number of directed edges. -/
  euler : (n : ℤ) - (((dirEdges faces).length / 2 : ℕ) : ℤ) + (faces.length : ℤ) = 2

namespace Net

variable (N : Net n)

/-- The edge graph of the net (`G`). -/
abbrev graph : SimpleGraph (Fin n) := edgeGraph N.faces

/-- `u` and `v` are equal or joined by an edge. -/
def Near (u v : Fin n) : Prop := u = v ∨ (u, v) ∈ dirEdges N.faces

instance (u v : Fin n) : Decidable (N.Near u v) := inferInstanceAs (Decidable (u = v ∨ _))

/-- Every vertex has degree at most 6. -/
def SixNet : Prop := ∀ v, (linkOf N.faces v).length ≤ 6

end Net

/-! ## Decision procedures -/

section Reach

variable {α : Type*}

/-- One pass through the pairs `ps`: the target of every pair whose source is already listed is added. -/
def reachPass [DecidableEq α] (ps : List (α × α)) (R : List α) : List α :=
  ps.foldl (fun R p => if p.1 ∈ R ∧ p.2 ∉ R then p.2 :: R else R) R

/-- The elements found from `x` along the pairs `ps` in `k` passes. -/
def reachWithin [DecidableEq α] (ps : List (α × α)) (x : α) : ℕ → List α
  | 0 => [x]
  | k + 1 => reachPass ps (reachWithin ps x k)

theorem reachPass_sound [DecidableEq α] {ps : List (α × α)} {r : α → α → Prop} (hr : ∀ p ∈ ps, r p.1 p.2) {x : α} :
    ∀ R : List α, (∀ y ∈ R, Relation.ReflTransGen r x y) →
      ∀ y ∈ reachPass ps R, Relation.ReflTransGen r x y := by
  unfold reachPass
  induction ps with
  | nil => intro R hR; simpa using hR
  | cons p ps ih =>
    intro R hR
    rw [List.foldl_cons]
    refine ih (fun q hq => hr q (List.mem_cons_of_mem _ hq)) _ ?_
    intro y hy
    split_ifs at hy with hp
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact (hR _ hp.1).tail (hr p List.mem_cons_self)
      · exact hR y hy
    · exact hR y hy

/-- Soundness: whatever the search finds is reachable along the pairs. -/
theorem reachWithin_sound [DecidableEq α] {ps : List (α × α)} {x y : α} {k : ℕ} (h : y ∈ reachWithin ps x k) :
    Relation.ReflTransGen (fun a b => (a, b) ∈ ps) x y := by
  induction k generalizing y with
  | zero =>
    rw [reachWithin, List.mem_singleton] at h
    subst h
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    exact reachPass_sound (fun p hp => hp) _ (fun z hz => ih hz) y h

/-- A set containing `x` and closed under `r` contains everything reachable from `x`. -/
theorem reflTransGen_closed {r : α → α → Prop} {s : α → Prop} (hs : ∀ a b, r a b → s a → s b) {x y : α}
    (h : Relation.ReflTransGen r x y) (hx : s x) : s y := by
  induction h with
  | refl => exact hx
  | tail _ hab ih => exact hs _ _ hab ih

/-- Refuting reachability by a closed set: a set containing `x`, closed under `r`, and missing `y`. -/
theorem not_reflTransGen_of_closed {r : α → α → Prop} (s : α → Prop) (hs : ∀ a b, r a b → s a → s b)
    {x y : α} (hx : s x) (hy : ¬ s y) : ¬ Relation.ReflTransGen r x y :=
  fun h => hy (reflTransGen_closed hs h hx)

end Reach

/-- Decision procedure for the `link` field. -/
def linkCheck (faces : List (Tri n)) : Bool :=
  (List.finRange n).all fun v =>
    decide (3 ≤ (linkOf faces v).length) &&
      (linkSupport faces v).all fun x =>
        (linkSupport faces v).all fun y => decide (y ∈ reachWithin (linkOf faces v) x n)

theorem link_of_linkCheck {faces : List (Tri n)} (h : linkCheck faces = true) (v : Fin n) :
    3 ≤ (linkOf faces v).length ∧
      ∀ x ∈ linkSupport faces v, ∀ y ∈ linkSupport faces v, Relation.ReflTransGen (LinkRel faces v) x y := by
  simp only [linkCheck, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h3, hr⟩ := h v (List.mem_finRange v)
  exact ⟨h3, fun x hx y hy => reachWithin_sound (hr x hx y hy)⟩

theorem edgeGraph_reachable_of_reflTransGen {faces : List (Tri n)} {u v : Fin n}
    (h : Relation.ReflTransGen (fun a b => (a, b) ∈ dirEdges faces) u v) : (edgeGraph faces).Reachable u v := by
  induction h with
  | refl => rfl
  | @tail b c _ hbc ih =>
    by_cases h : b = c
    · exact h ▸ ih
    · exact ih.trans (SimpleGraph.Adj.reachable ⟨h, Or.inl hbc⟩)

/-- Decision procedure for the `connected` field: everything is found from the root `r`. -/
def connectedCheck (faces : List (Tri n)) (r : Fin n) : Bool :=
  (List.finRange n).all fun v => decide (v ∈ reachWithin (dirEdges faces) r n)

theorem connected_of_connectedCheck {faces : List (Tri n)} {r : Fin n} (h : connectedCheck faces r = true) :
    (edgeGraph faces).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  simp only [connectedCheck, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨r, fun v => edgeGraph_reachable_of_reflTransGen (reachWithin_sound (h v (List.mem_finRange v)))⟩

/-- Refuting connectedness by a closed set: a set of vertices that every directed edge either stays inside or
stays outside, containing `x` but not `y`. -/
theorem not_connected_of_closed {faces : List (Tri n)} (s : Fin n → Prop)
    (hs : ∀ e ∈ dirEdges faces, (s e.1 ↔ s e.2)) {x y : Fin n} (hx : s x) (hy : ¬ s y) :
    ¬ (edgeGraph faces).Connected := by
  intro h
  refine not_reflTransGen_of_closed s ?_ hx hy ((SimpleGraph.reachable_iff_reflTransGen x y).mp (h x y))
  intro a b hab ha
  rcases hab.2 with h1 | h1
  · exact (hs _ h1).mp ha
  · exact (hs _ h1).mpr ha

/-- All six fields at once (connectedness searched from the root `r`). -/
def netCheck (faces : List (Tri n)) (r : Fin n) : Bool :=
  decide (∀ f ∈ faces, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) &&
    decide (dirEdges faces).Nodup &&
    decide (∀ e ∈ dirEdges faces, (e.2, e.1) ∈ dirEdges faces) &&
    linkCheck faces &&
    connectedCheck faces r &&
    decide ((n : ℤ) - (((dirEdges faces).length / 2 : ℕ) : ℤ) + (faces.length : ℤ) = 2)

theorem netCheck_sound {faces : List (Tri n)} {r : Fin n} (h : netCheck faces r = true) :
    (∀ f ∈ faces, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) ∧ (dirEdges faces).Nodup ∧
      (∀ e ∈ dirEdges faces, (e.2, e.1) ∈ dirEdges faces) ∧ linkCheck faces = true ∧
      (edgeGraph faces).Connected ∧
      (n : ℤ) - (((dirEdges faces).length / 2 : ℕ) : ℤ) + (faces.length : ℤ) = 2 := by
  simp only [netCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hd, hn⟩, hs⟩, hl⟩, hc⟩, he⟩ := h
  exact ⟨hd, hn, hs, hl, connected_of_connectedCheck hc, he⟩

/-- The net with the given faces, when `netCheck` accepts them. -/
def Net.ofCheck (faces : List (Tri n)) (r : Fin n) (h : netCheck faces r = true) : Net n where
  faces := faces
  distinct := (netCheck_sound h).1
  dirEdges_nodup := (netCheck_sound h).2.1
  dirEdges_symm := (netCheck_sound h).2.2.1
  link := link_of_linkCheck (netCheck_sound h).2.2.2.1
  connected := (netCheck_sound h).2.2.2.2.1
  euler := (netCheck_sound h).2.2.2.2.2

end Chambers
