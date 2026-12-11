import Chambers.Hex.Lower.Run240

/-!
# The label update at an edge or vertex move (round 240, Opus seat)

* `spans_of_corners`: three corners of a face span.
* `verts_eq_of_faceMatch`: a triangle matching a face has the face's corners.
* `label_edge_move`: at an edge move whose four labels `y, r, r', y⁺` are corners of a face `g` holding `u` and `v`,
  `Q' = Q + faceMatch (y, r', r) + faceMatch (r', y⁺, r)` is a winding of the new label row and equals `Q` on every
  face not holding both `u` and `v`.
* `label_vertex_move`: when every label of both stretches is `z`, `Q' = Q`.
-/

namespace Chambers.Lat

variable {n : ℕ}

open Chambers.Net Chambers.SixNetLower

theorem near_of_corners {N : Net n} {f : Tri n} (hf : f ∈ N.faces) {a b : Fin n}
    (ha : a ∈ f.verts) (hb : b ∈ f.verts) : N.Near a b := by
  have h : a = b ∨ (a, b) ∈ f.dirEdges ∨ (b, a) ∈ f.dirEdges := by
    rcases f with ⟨p, q, r⟩
    simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp [Tri.dirEdges]
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (N.mem_dirEdges_of_mem_face hf h)
  · exact Or.inr (N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hf h))

theorem spans_of_corners {N : Net n} {f : Tri n} (hf : f ∈ N.faces) {a b c : Fin n}
    (ha : a ∈ f.verts) (hb : b ∈ f.verts) (hc : c ∈ f.verts) : N.Spans a b c := by
  by_cases hab : a = b
  · exact Or.inl ⟨hab, near_of_corners hf hb hc⟩
  by_cases hbc : b = c
  · exact Or.inr (Or.inl ⟨hbc, near_of_corners hf hc ha⟩)
  by_cases hca : c = a
  · exact Or.inr (Or.inr (Or.inl ⟨hca, near_of_corners hf ha hb⟩))
  refine Or.inr (Or.inr (Or.inr ⟨f, hf, ?_⟩))
  have hd := N.distinct f hf
  rcases f with ⟨p, q, r⟩
  simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  obtain ⟨h1, h2, h3⟩ := hd
  simp only at h1 h2 h3
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
    simp_all [faceMatch]

theorem verts_eq_of_faceMatch {x f : Tri n} (h : faceMatch x f ≠ 0) : x.verts = f.verts := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨p, q, r⟩ := f
  simp only [faceMatch] at h
  have : (a, b, c) ∈ [(p, q, r), (q, r, p), (r, p, q)] ∨ (a, b, c) ∈ [(p, r, q), (r, q, p), (q, p, r)] := by
    by_contra hn
    push Not at hn
    simp only [hn.1, hn.2, if_false] at h
    exact h rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
  simp only [Tri.verts]
  rcases this with (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) |
    (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> ext <;> simp <;> tauto

theorem verts_eq_of_subset {N : Net n} {f g : Tri n} (hf : f ∈ N.faces) (hg : g ∈ N.faces)
    (h : f.verts ⊆ g.verts) : f.verts = g.verts :=
  Finset.eq_of_subset_of_card_le h (by rw [card_verts (N.distinct f hf), card_verts (N.distinct g hg)])

/-- The 2-chain of an edge move. -/
def moveChain (y r r' y' : Fin n) (f : Tri n) : ℤ := faceMatch (y, r', r) f + faceMatch (r', y', r) f

theorem psum_blocks (e : Fin n × Fin n) (y r w : Fin n) (p q : ℕ) :
    psum (fun a b => edgeVec a b e) (y :: (List.replicate p y ++ r :: List.replicate q r ++ [w])) =
      edgeVec y r e + edgeVec r w e := by
  have hr : ∀ q, psum (fun a b => edgeVec a b e) (r :: (List.replicate q r ++ [w])) = edgeVec r w e := by
    intro q; induction q with
    | zero => simp [psum]
    | succ q ih => simp only [List.replicate_succ, List.cons_append, psum, edgeVec_self, zero_add]; exact ih
  induction p with
  | zero => simp only [List.replicate_zero, List.nil_append, psum, List.cons_append]; rw [hr]
  | succ p ih =>
    simp only [List.replicate_succ, List.cons_append, psum, edgeVec_self, zero_add] at ih ⊢; exact ih

theorem bdry_moveChain {N : Net n} {g : Tri n} (hg : g ∈ N.faces) {y r r' y' : Fin n}
    (hy : y ∈ g.verts) (hr : r ∈ g.verts) (hr' : r' ∈ g.verts) (hy' : y' ∈ g.verts) (e : Fin n × Fin n) :
    (edgeVec y r' e + edgeVec r' y' e) - (edgeVec y r e + edgeVec r y' e) =
      ∑ f ∈ N.faces.toFinset, moveChain y r r' y' f * f.bdry e := by
  simp only [moveChain, add_mul, Finset.sum_add_distrib]
  rw [← bdry_eq_sum N (x := (y, r', r)) (spans_of_corners hg hy hr' hr),
    ← bdry_eq_sum N (x := (r', y', r)) (spans_of_corners hg hr' hy' hr), bdry_mk, bdry_mk,
    edgeVec_swap r y e, edgeVec_swap y' r e, edgeVec_swap r r' e]
  ring

theorem moveChain_off {N : Net n} {g : Tri n} (hg : g ∈ N.faces) {y r r' y' u v : Fin n}
    (hy : y ∈ g.verts) (hr : r ∈ g.verts) (hr' : r' ∈ g.verts) (hy' : y' ∈ g.verts) (hu : u ∈ g.verts)
    (hv : v ∈ g.verts) {f : Tri n} (hf : f ∈ N.faces) (huv : ¬ (u ∈ f.verts ∧ v ∈ f.verts)) :
    moveChain y r r' y' f = 0 := by
  have key : ∀ x : Tri n, x.verts ⊆ g.verts → faceMatch x f = 0 := by
    intro x hx
    by_contra h
    have h1 := verts_eq_of_faceMatch h
    have h2 := verts_eq_of_subset hf hg (h1 ▸ hx)
    exact huv ⟨h2 ▸ hu, h2 ▸ hv⟩
  have s1 : Tri.verts ((y, r', r) : Tri n) ⊆ g.verts := by
    intro w hw; simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have s2 : Tri.verts ((r', y', r) : Tri n) ⊆ g.verts := by
    intro w hw; simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  simp [moveChain, key _ s1, key _ s2]

/-- **The label update at an edge move.** The stretch is at the head of the list: `a :: B ++ [b]` with `a`'s label
`y`, then `p` more `y`'s and `q + 1` labels `r`, then `b` with label `y'`; after the move `p'` and `q' + 1` labels `r'`. -/
theorem label_edge_move {N : Net n} {g : Tri n} (hg : g ∈ N.faces) {y r r' y' : Fin n}
    (hy : y ∈ g.verts) (hr : r ∈ g.verts) (hr' : r' ∈ g.verts) (hy' : y' ∈ g.verts)
    {a b a' b' : LEnt n} {B B' C : List (LEnt n)} {Q : Tri n → ℤ}
    (hw : N.IsWinding (labRow ((a :: B ++ [b]) ++ C)) Q) (ha : a.2 = y) (hb : b.2 = y') (ha' : a'.2 = y)
    (hb' : b'.2 = y') {p q p' q' : ℕ} (hB : B.map Prod.snd = List.replicate p y ++ r :: List.replicate q r)
    (hB' : B'.map Prod.snd = List.replicate p' y ++ r' :: List.replicate q' r') :
    N.IsWinding (labRow ((a' :: B' ++ [b']) ++ C)) (fun f => Q f + moveChain y r r' y' f) := by
  refine winding_move hw (ha'.trans ha.symm) (hb'.trans hb.symm) fun e => ?_
  have m1 : (a :: B ++ [b]).map Prod.snd = y :: (List.replicate p y ++ r :: List.replicate q r ++ [y']) := by
    simp [ha, hb, ← hB]
  have m2 : (a' :: B' ++ [b']).map Prod.snd = y :: (List.replicate p' y ++ r' :: List.replicate q' r' ++ [y']) := by
    simp [ha', hb', ← hB']
  rw [m1, m2, psum_blocks, psum_blocks]
  exact bdry_moveChain hg hy hr hr' hy' e

/-- **The label update at a vertex move**: all labels `z` on both stretches. -/
theorem label_vertex_move {N : Net n} {z : Fin n} {a b a' b' : LEnt n} {B B' C : List (LEnt n)} {Q : Tri n → ℤ}
    (hw : N.IsWinding (labRow ((a :: B ++ [b]) ++ C)) Q) (ha : a.2 = z) (hb : b.2 = z) (ha' : a'.2 = z)
    (hb' : b'.2 = z) (hB : ∀ e ∈ B, e.2 = z) (hB' : ∀ e ∈ B', e.2 = z) :
    N.IsWinding (labRow ((a' :: B' ++ [b']) ++ C)) Q := by
  have := winding_move (D := fun _ => 0) hw (ha'.trans ha.symm) (hb'.trans hb.symm) fun e => by
    have hc : ∀ X : List (LEnt n), ∀ x y : LEnt n, x.2 = z → y.2 = z → (∀ e ∈ X, e.2 = z) →
        psum (fun x y => edgeVec x y e) ((x :: X ++ [y]).map Prod.snd) = 0 := by
      intro X x y hx hy hX
      have : (x :: X ++ [y]).map Prod.snd = List.replicate (X.length + 2) z := by
        apply List.eq_replicate_iff.2
        refine ⟨by simp, fun w hw => ?_⟩
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.mem_map,
          List.not_mem_nil, or_false] at hw
        rcases hw with (rfl | ⟨e', he', rfl⟩) | rfl
        · exact hx
        · exact hX e' he'
        · exact hy
      rw [this]
      generalize X.length + 2 = m
      induction m with
      | zero => simp [psum]
      | succ m ih =>
        cases m with
        | zero => simp [psum]
        | succ m => simp only [List.replicate_succ, psum, edgeVec_self, zero_add] at ih ⊢; exact ih
    rw [hc B' a' b' ha' hb' hB', hc B a b ha hb hB]
    simp
  simpa using this

end Chambers.Lat
