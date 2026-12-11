import Chambers.Hex.Lower.SegQ241

/-!
# One move of the sampled movie (round 241, Opus seat)

The point `p (h + 1)` of the state at head `h` is replaced by `p' (h + 1)`; the two segments from `p h` to `p (h + 2)`
are replaced, the rest of the list is unchanged. `Q` gains `moveChain y r r' y'` with `y, r, r', y'` the tops of
`p h, p (h+1), p' (h+1), p (h+2)`. PROVED: the move is an `LStep` (edge or vertex) and keeps `Q` a winding.
-/

namespace Chambers.Q241

open Chambers.Lat Chambers.Ch240 Chambers.Net

variable {n : ℕ} {N : Net n}

namespace Kit

variable (K : Kit n)

/-- The four real segments of a move. -/
def stretch (p p' : ℕ → Fin n → ℝ) (h : ℕ) : List ((Fin n → ℝ) × Tri n) :=
  K.rseg (p h) (p (h + 1)) ++ K.rseg (p (h + 1)) (p (h + 2)) ++ K.rseg (p h) (p' (h + 1)) ++
    K.rseg (p' (h + 1)) (p (h + 2))

/-- The labels of a move. -/
noncomputable def mc (p p' : ℕ → Fin n → ℝ) (h : ℕ) : Tri n → ℤ :=
  moveChain (top K.hn (p h)) (top K.hn (p (h + 1))) (top K.hn (p' (h + 1))) (top K.hn (p (h + 2)))

variable {K}

section
variable {m : ℕ} {p p' : ℕ → Fin n → ℝ} {h : ℕ}
  (hsame : ∀ i, h + 2 ≤ i → i ≤ h + m + 3 → p' i = p i) (hh : p' h = p h)
include hsame hh

theorem lst_move_split :
    K.lst (m + 3) p h = [] ++ (K.lseg (p h) (p (h + 1)) ++ K.lseg (p (h + 1)) (p (h + 2))) ++
        blocks (fun i => K.lseg (p i) (p (i + 1))) (h + 2) (m + 1) ∧
    K.lst (m + 3) p' h = [] ++ (K.lseg (p h) (p' (h + 1)) ++ K.lseg (p' (h + 1)) (p (h + 2))) ++
        blocks (fun i => K.lseg (p i) (p (i + 1))) (h + 2) (m + 1) := by
  have hc : blocks (fun i => K.lseg (p' i) (p' (i + 1))) (h + 2) (m + 1) =
      blocks (fun i => K.lseg (p i) (p (i + 1))) (h + 2) (m + 1) :=
    blocks_congr _ _ fun i h1 h2 => by rw [hsame i h1 (by omega), hsame (i + 1) (by omega) (by omega)]
  constructor
  · simp [lst, blocks, List.append_assoc]
  · rw [← hc, ← hh, ← hsame (h + 2) le_rfl (by omega)]
    simp [lst, blocks, List.append_assoc]

omit hsame hh in
theorem hface_move (F : Tri n) :
    lastF (lastF F (([] : List (LEnt n)).map Prod.fst))
        ((K.lseg (p h) (p (h + 1)) ++ K.lseg (p (h + 1)) (p (h + 2))).map Prod.fst) =
      lastF (lastF F (([] : List (LEnt n)).map Prod.fst))
        ((K.lseg (p h) (p' (h + 1)) ++ K.lseg (p' (h + 1)) (p (h + 2))).map Prod.fst) := by
  simp only [List.map_append, lastF_append, lastF_lseg]

omit hsame hh in
theorem stretch_mem (Pr : (Fin n → ℕ) → Prop) (H : ∀ e ∈ K.stretch p p' h, Pr (rnd K.hn K.k e.1)) :
    ∀ e ∈ (K.lseg (p h) (p (h + 1)) ++ K.lseg (p (h + 1)) (p (h + 2))) ++
      (K.lseg (p h) (p' (h + 1)) ++ K.lseg (p' (h + 1)) (p (h + 2))), Pr e.1.1 := by
  intro e he
  simp only [List.mem_append] at he
  have key : ∀ {a b : Fin n → ℝ}, (∀ e0 ∈ K.rseg a b, e0 ∈ K.stretch p p' h) → e ∈ K.lseg a b → Pr e.1.1 := by
    intro a b hab he
    obtain ⟨e0, h0, h1, -⟩ := K.mem_lseg he
    rw [h1]; exact H e0 (hab e0 h0)
  rcases he with (he | he) | (he | he) <;> refine key (fun e0 h0 => ?_) he <;> simp [stretch, h0]

/-- **An edge move is an `LStep`.** -/
theorem lstep_edge (ρ : ℕ) (Q Q' : Tri n → ℤ) {u v : Fin n} (huv : u ≠ v)
    (hpos : ∀ e ∈ K.stretch p p' h, 0 < rnd K.hn K.k e.1 u ∧ 0 < rnd K.hn K.k e.1 v)
    (hQ : ∀ f ∈ N.faces, ¬ (u ∈ f.verts ∧ v ∈ f.verts) → Q' f = Q f) :
    LStep N K.k ρ none (K.state (m + 3) p h Q) (K.state (m + 3) p' h Q') := by
  obtain ⟨e1, e2⟩ := lst_move_split (K := K) hsame hh
  unfold state
  rw [e1, e2, hh]
  exact LStep.edge _ _ _ _ _ Q Q' u v (hface_move _) huv
    (stretch_mem (fun x : Fin n → ℕ => 0 < x u ∧ 0 < x v) hpos) hQ

/-- **A vertex move is an `LStep`.** -/
theorem lstep_vertex (ρ : ℕ) (Q Q' : Tri n → ℤ) {z : Fin n}
    (hpos : ∀ e ∈ K.stretch p p' h, K.k - ρ ≤ rnd K.hn K.k e.1 z)
    (hQ : ∀ f ∈ N.faces, z ∉ f.verts → Q' f = Q f) :
    LStep N K.k ρ (some z) (K.state (m + 3) p h Q) (K.state (m + 3) p' h Q') := by
  obtain ⟨e1, e2⟩ := lst_move_split (K := K) hsame hh
  unfold state
  rw [e1, e2, hh]
  exact LStep.vertex _ _ _ _ _ Q Q' z (hface_move _)
    (stretch_mem (fun x : Fin n → ℕ => K.k - ρ ≤ x z) hpos) hQ

omit hsame hh in
theorem snd_tail {L L' : List (LEnt n)} {c : LEnt n} {y : Fin n} (hL : L = c :: L')
    (h : L.map Prod.snd = List.replicate L.length y) : L'.map Prod.snd = List.replicate L'.length y := by
  subst hL
  simp only [List.map_cons, List.length_cons, List.replicate_succ] at h
  exact (List.cons.inj h).2

omit hsame hh in
theorem snd_cons {L : List (LEnt n)} {y : Fin n} (hne : L ≠ [])
    (h : L.map Prod.snd = List.replicate L.length y) : L.map Prod.snd = y :: List.replicate (L.length - 1) y := by
  obtain ⟨c, L', rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [h]; simp [List.replicate_succ]

/-- **The winding at a move.** -/
theorem winding_move_state {Q : Tri n → ℤ} {g : Tri n} (hg : g ∈ N.faces)
    (hy : top K.hn (p h) ∈ g.verts) (hr : top K.hn (p (h + 1)) ∈ g.verts)
    (hr' : top K.hn (p' (h + 1)) ∈ g.verts) (hy' : top K.hn (p (h + 2)) ∈ g.verts)
    (hw : N.IsWinding (labRow (K.lst (m + 3) p h)) Q) :
    N.IsWinding (labRow (K.lst (m + 3) p' h)) (fun f => Q f + K.mc p p' h f) := by
  obtain ⟨e1, e2⟩ := lst_move_split (K := K) hsame hh
  obtain ⟨a, A1, hA⟩ := List.exists_cons_of_ne_nil (K.lseg_ne_nil (p h) (p (h + 1)))
  obtain ⟨a', A1', hA'⟩ := List.exists_cons_of_ne_nil (K.lseg_ne_nil (p h) (p' (h + 1)))
  obtain ⟨b, C1, hC⟩ := List.exists_cons_of_ne_nil (K.lseg_ne_nil (p (h + 2)) (p (h + 2 + 1)))
  have hR : blocks (fun i => K.lseg (p i) (p (i + 1))) (h + 2) (m + 1) =
      b :: (C1 ++ blocks (fun i => K.lseg (p i) (p (i + 1))) (h + 2 + 1) m) := by
    rw [blocks, hC]; rfl
  have l1 : K.lst (m + 3) p h =
      (a :: (A1 ++ K.lseg (p (h + 1)) (p (h + 2))) ++ [b]) ++
        (C1 ++ blocks (fun i => K.lseg (p i) (p (i + 1))) (h + 2 + 1) m) := by
    rw [e1, hR, hA]; simp
  have l2 : K.lst (m + 3) p' h =
      (a' :: (A1' ++ K.lseg (p' (h + 1)) (p (h + 2))) ++ [b]) ++
        (C1 ++ blocks (fun i => K.lseg (p i) (p (i + 1))) (h + 2 + 1) m) := by
    rw [e2, hR, hA']; simp
  rw [l1] at hw
  rw [l2]
  have ha : a.2 = top K.hn (p h) := K.label_lseg (by rw [hA]; exact List.mem_cons_self)
  have ha' : a'.2 = top K.hn (p h) := K.label_lseg (by rw [hA']; exact List.mem_cons_self)
  have hb : b.2 = top K.hn (p (h + 2)) := K.label_lseg (by rw [hC]; exact List.mem_cons_self)
  have hB : (A1 ++ K.lseg (p (h + 1)) (p (h + 2))).map Prod.snd =
      List.replicate A1.length (top K.hn (p h)) ++ top K.hn (p (h + 1)) ::
        List.replicate ((K.lseg (p (h + 1)) (p (h + 2))).length - 1) (top K.hn (p (h + 1))) := by
    rw [List.map_append, snd_tail hA (K.map_snd_lseg _ _),
      snd_cons (K.lseg_ne_nil _ _) (K.map_snd_lseg _ _)]
  have hB' : (A1' ++ K.lseg (p' (h + 1)) (p (h + 2))).map Prod.snd =
      List.replicate A1'.length (top K.hn (p h)) ++ top K.hn (p' (h + 1)) ::
        List.replicate ((K.lseg (p' (h + 1)) (p (h + 2))).length - 1) (top K.hn (p' (h + 1))) := by
    rw [List.map_append, snd_tail hA' (K.map_snd_lseg _ _),
      snd_cons (K.lseg_ne_nil _ _) (K.map_snd_lseg _ _)]
  exact label_edge_move hg hy hr hr' hy' hw ha hb ha' hb hB hB'

end

end Kit

end Chambers.Q241
