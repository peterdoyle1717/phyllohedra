import Chambers.Seq

/-!
# Serialization (G1-f spec r1 §3)

A sweepout by edge loops of length `c` gives a sequential sweepout of width at most `c + 2` (the committed
`Serialization N`). The proof is the round table's (round 160): lazy closed walks are moved strip by strip, each strip
at width at most `c + 2`, and collapsed to walks with no lazy step.

## Paths of elementary moves, and the reduction of serialization to a path
-/

namespace Chambers

variable {n : ℕ}

/-- `SeqPath N L w w' xs`: a sequence of elementary moves (`SeqStep`) from the walk `w` to the walk `w'`, every walk
of it (both ends included) a closed walk (`IsWalk`) of length (`walkLen`, a point counting `0`) at most `L`,
recording the triangles `xs` in order. `refl` is the path of one walk and no move (it records nothing); `cons`
puts one move in front of a path. -/
inductive SeqPath (N : Net n) (L : ℕ) : List (Fin n) → List (Fin n) → List (Tri n) → Prop
  | refl (w : List (Fin n)) (hw : N.IsWalk w) (hl : walkLen w ≤ L) : SeqPath N L w w []
  | cons (w w' w'' : List (Fin n)) (xs ys : List (Tri n)) (hw : N.IsWalk w) (hl : walkLen w ≤ L)
      (h : SeqStep N w w' xs) (p : SeqPath N L w' w'' ys) : SeqPath N L w w'' (xs ++ ys)

namespace SeqPath

variable {N : Net n} {L : ℕ}

/-- The first walk of a path is a walk of length at most `L`. -/
theorem head_spec {w w' : List (Fin n)} {xs : List (Tri n)} (h : SeqPath N L w w' xs) :
    N.IsWalk w ∧ walkLen w ≤ L := by
  cases h with
  | refl _ hw hl => exact ⟨hw, hl⟩
  | cons _ _ _ _ _ hw hl _ _ => exact ⟨hw, hl⟩

/-- Paths compose; the recorded triangles are concatenated. -/
theorem trans {w w' w'' : List (Fin n)} {xs ys : List (Tri n)} (h : SeqPath N L w w' xs)
    (h' : SeqPath N L w' w'' ys) : SeqPath N L w w'' (xs ++ ys) := by
  induction h with
  | refl _ _ _ => exact h'
  | cons w₁ w₂ w₃ as bs hw hl hs _ ih =>
    rw [List.append_assoc]
    exact .cons _ _ _ _ _ hw hl hs (ih h')

/-- One move, as a path. -/
theorem single {w w' : List (Fin n)} {xs : List (Tri n)} (hw : N.IsWalk w) (hl : walkLen w ≤ L)
    (hw' : N.IsWalk w') (hl' : walkLen w' ≤ L) (h : SeqStep N w w' xs) : SeqPath N L w w' xs := by
  have := SeqPath.cons w w' w' xs [] hw hl h (.refl w' hw' hl')
  rwa [List.append_nil] at this

/-- A path is a sequential movie with the same ends, steps and recorded triangles, of width at most `L`. -/
theorem exists_movie {w w' : List (Fin n)} {xs : List (Tri n)} (h : SeqPath N L w w' xs) :
    ∃ Q : SeqMovie N, (∀ t, N.IsWalk (Q.walk t)) ∧ Q.walk 0 = w ∧ Q.walk (Fin.last Q.m) = w' ∧
      (∀ t : Fin Q.m, SeqStep N (Q.walk t.castSucc) (Q.walk t.succ) (Q.occ t)) ∧ Q.width ≤ L ∧
      Q.triangles = xs := by
  induction h with
  | refl w hw hl =>
    refine ⟨⟨0, fun _ => w, fun i => i.elim0⟩, fun _ => hw, rfl, rfl, fun i => i.elim0, ?_, rfl⟩
    exact Finset.sup_le fun t _ => hl
  | cons w w' w'' xs ys hw hl hs _ ih =>
    obtain ⟨Q, hQw, hQ0, hQl, hQs, hQwd, hQt⟩ := ih
    refine ⟨⟨Q.m + 1, Fin.cons w Q.walk, Fin.cons xs Q.occ⟩, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · intro t
      refine Fin.cases ?_ (fun s => ?_) t
      · exact hw
      · simpa using hQw s
    · show (Fin.cons w Q.walk : Fin (Q.m + 1 + 1) → List (Fin n)) (Fin.last Q.m).succ = w''
      rw [Fin.cons_succ]; exact hQl
    · intro t
      refine Fin.cases ?_ (fun s => ?_) t
      · show SeqStep N ((Fin.cons w Q.walk : Fin (Q.m + 1 + 1) → List (Fin n)) 0)
          ((Fin.cons w Q.walk : Fin (Q.m + 1 + 1) → List (Fin n)) (0 : Fin (Q.m + 1)).succ)
          ((Fin.cons xs Q.occ : Fin (Q.m + 1) → List (Tri n)) 0)
        rw [Fin.cons_zero, Fin.cons_succ, Fin.cons_zero, hQ0]
        exact hs
      · show SeqStep N ((Fin.cons w Q.walk : Fin (Q.m + 1 + 1) → List (Fin n)) s.succ.castSucc)
          ((Fin.cons w Q.walk : Fin (Q.m + 1 + 1) → List (Fin n)) s.succ.succ)
          ((Fin.cons xs Q.occ : Fin (Q.m + 1) → List (Tri n)) s.succ)
        rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
        exact hQs s
    · apply Finset.sup_le
      intro t _
      refine Fin.cases ?_ (fun s => ?_) t
      · simpa using hl
      · simpa using (Q.walkLen_le_width s).trans hQwd
    · simp only [SeqMovie.triangles] at hQt ⊢
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, ← hQt]
      simp

end SeqPath

/-- The path form of serialization: a sweepout by edge loops of length `c` gives a path of elementary moves from a
point to a point, all walks of length at most `c + 2`, whose recorded triangles have, on every face, the signed count
of the sweepout. Proved below as `pathSerialization`. -/
def PathSerialization (N : Net n) : Prop :=
  ∀ (c : ℕ) (S : EdgeSweep N c), S.IsSweep → ∃ (u v : Fin n) (xs : List (Tri n)),
    SeqPath N (c + 2) [u] [v] xs ∧ ∀ f ∈ N.faces, (xs.map (faceMatch · f)).sum = S.signedCount f

/-- The path form of serialization gives serialization. -/
theorem serialization_of_path (N : Net n) (h : PathSerialization N) : Serialization N := by
  intro c S hS
  obtain ⟨u, v, xs, hp, hc⟩ := h c S hS
  obtain ⟨Q, hQw, hQ0, hQl, hQs, hQwd, hQt⟩ := hp.exists_movie
  refine ⟨Q, ⟨⟨hQw, by rw [hQ0]; rfl, by rw [hQl]; rfl, hQs⟩, ?_⟩, hQwd⟩
  have hsc : ∀ f ∈ N.faces, Q.signedCount f = S.signedCount f := by
    intro f hf
    rw [SeqMovie.signedCount, hQt, hc f hf]
  rcases hS.2 with h1 | h1
  · exact Or.inl fun f hf => (hsc f hf).trans (h1 f hf)
  · exact Or.inr fun f hf => (hsc f hf).trans (h1 f hf)

end Chambers


/-! ## Lazy closed walks and their collapse -/

namespace Chambers

variable {n : ℕ}

/-- Rotating a triangle does not change how it meets a face. -/
theorem faceMatch_rot (x y z : Fin n) (f : Tri n) : faceMatch (y, z, x) f = faceMatch (x, y, z) f := by
  obtain ⟨p, q, r⟩ := f
  have h1 : (y, z, x) ∈ [(p, q, r), (q, r, p), (r, p, q)] ↔ (x, y, z) ∈ [(p, q, r), (q, r, p), (r, p, q)] := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    constructor <;> rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp
  have h2 : (y, z, x) ∈ [(p, r, q), (r, q, p), (q, p, r)] ↔ (x, y, z) ∈ [(p, r, q), (r, q, p), (q, p, r)] := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    constructor <;> rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp
  unfold faceMatch
  simp only [h1, h2]

/-- Rotating a triangle does not change whether it spans. -/
theorem Net.spans_rot (N : Net n) {x y z : Fin n} (h : N.Spans x y z) : N.Spans y z x := by
  rcases h with h | h | h | ⟨f, hf, hm⟩
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr ⟨f, hf, by rwa [faceMatch_rot]⟩))

/-- The first side of a triangle matching a face is a directed edge of the net. -/
theorem Net.dir_of_faceMatch (N : Net n) {x y z : Fin n} {f : Tri n} (hf : f ∈ N.faces)
    (h : faceMatch (x, y, z) f ≠ 0) : (x, y) ∈ dirEdges N.faces := by
  have hd : (x, y) ∈ Tri.dirEdges (x, y, z) := by simp [Tri.dirEdges]
  rcases EdgeSweep.scJ_faceMatch_cases (x, y, z) f with h1 | h1 | h1
  · exact N.mem_dirEdges_of_mem_face hf ((EdgeSweep.scJ_dirEdges_of_faceMatch hd).1 h1)
  · exact N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hf ((EdgeSweep.scJ_dirEdges_of_faceMatch hd).2 h1))
  · exact absurd h1 h

/-- Two distinct vertices of a spanning triangle, its first two corners, are joined by a directed edge. -/
theorem Net.dir_of_spans (N : Net n) {x y z : Fin n} (h : N.Spans x y z) (hxy : x ≠ y) :
    (x, y) ∈ dirEdges N.faces := by
  rcases h with ⟨h, -⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨f, hf, hm⟩
  · exact absurd h hxy
  · rcases h with h | h
    · exact absurd h.symm hxy
    · exact N.dirEdges_symm _ h
  · exact h.resolve_left hxy
  · exact N.dir_of_faceMatch hf hm

/-! ### `IsWalk` as a chain -/

/-- `IsWalk` of a list of at least two vertices: every vertex and the next, the last and the first, form a directed
edge, read as a chain of the list with its first vertex appended. -/
theorem Net.isWalk_cons_iff (N : Net n) (u : Fin n) {p : List (Fin n)} (hp : p ≠ []) :
    N.IsWalk (u :: p) ↔ List.IsChain (fun a b => (a, b) ∈ dirEdges N.faces) (u :: p ++ [u]) := by
  have hlen : 2 ≤ (u :: p).length := by
    cases p with
    | nil => exact absurd rfl hp
    | cons _ _ => simp
  unfold Net.IsWalk
  rw [List.isChain_iff_getElem]
  constructor
  · rintro (h | ⟨-, h⟩)
    · omega
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      have hi' : i < (u :: p).length := by omega
      have := h ⟨i, hi'⟩
      simp only [List.get_eq_getElem] at this
      rw [List.getElem_append_left hi']
      by_cases hl : i + 1 < (u :: p).length
      · rw [List.getElem_append_left hl]
        have e : (u :: p)[(i + 1) % (u :: p).length]'(Nat.mod_lt _ (by omega)) = (u :: p)[i + 1] := by
          congr 1; exact Nat.mod_eq_of_lt hl
        rwa [e] at this
      · have he : i + 1 = (u :: p).length := by omega
        rw [List.getElem_append_right (by omega)]
        simp only [he, Nat.mod_self] at this
        simpa [he] using this
  · intro h
    refine Or.inr ⟨hlen, fun i => ?_⟩
    have := h i.val (by simp only [List.length_append, List.length_singleton]; omega)
    simp only [List.get_eq_getElem]
    rw [List.getElem_append_left i.isLt] at this
    by_cases hl : i.val + 1 < (u :: p).length
    · rw [List.getElem_append_left hl] at this
      have e : (u :: p)[(i.val + 1) % (u :: p).length]'(Nat.mod_lt _ (by omega)) = (u :: p)[i.val + 1] := by
        congr 1; exact Nat.mod_eq_of_lt hl
      rwa [e]
    · have he : i.val + 1 = (u :: p).length := by omega
      rw [List.getElem_append_right (by omega)] at this
      simp only [he, Nat.mod_self]
      simpa [he] using this

/-- A rotation of a walk is a walk. -/
theorem Net.isWalk_rotate (N : Net n) {w : List (Fin n)} (h : N.IsWalk w) (k : ℕ) : N.IsWalk (w.rotate k) := by
  rcases h with h | ⟨h2, h⟩
  · exact Or.inl (by rw [List.length_rotate]; exact h)
  · refine Or.inr ⟨by rw [List.length_rotate]; exact h2, fun i => ?_⟩
    have hL : (w.rotate k).length = w.length := List.length_rotate _ _
    have hi : i.val < w.length := hL ▸ i.isLt
    have := h ⟨(i.val + k) % w.length, Nat.mod_lt _ (by omega)⟩
    simp only [List.get_eq_getElem, List.getElem_rotate] at this ⊢
    have e : ((i.val + 1) % w.length + k) % w.length = ((i.val + k) % w.length + 1) % w.length := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod, show i.val + 1 + k = i.val + k + 1 by omega]
    simp only [List.length_rotate, e]
    exact this

/-! ### The collapse of a lazy closed walk -/

/-- `keepAux l h`: the entries of `l` that differ from the entry after them, the entry after the last being `h`;
each run of equal consecutive entries keeps its last entry, and a final run equal to `h` keeps none. `[]` for `[]`. -/
def keepAux : List (Fin n) → Fin n → List (Fin n)
  | [], _ => []
  | [x], h => if x = h then [] else [x]
  | x :: y :: r, h => if x = y then keepAux (y :: r) h else x :: keepAux (y :: r) h

/-- The collapse of a lazy closed walk `a :: r`, read cyclically: `keepAux` with the first entry following the last
(each maximal run of equal consecutive entries, cyclically, kept once); if that is empty (every entry equal to `a`),
the point `[a]`. `[]` for `[]`. -/
def red : List (Fin n) → List (Fin n)
  | [] => []
  | a :: r => if keepAux (a :: r) a = [] then [a] else keepAux (a :: r) a

theorem keepAux_cons_cons (x y : Fin n) (r : List (Fin n)) (h : Fin n) :
    keepAux (x :: y :: r) h = if x = y then keepAux (y :: r) h else x :: keepAux (y :: r) h := rfl

theorem keepAux_eq_nil {l : List (Fin n)} {h : Fin n} (hk : keepAux l h = []) : ∀ x ∈ l, x = h := by
  induction l with
  | nil => simp
  | cons x r ih =>
    cases r with
    | nil =>
      simp only [keepAux] at hk
      split_ifs at hk with he
      · simpa using he
    | cons y r =>
      rw [keepAux_cons_cons] at hk
      split_ifs at hk with he
      · have := ih hk
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · rw [he]; exact this y List.mem_cons_self
        · exact this z hz

theorem keepAux_head {b : Fin n} {r : List (Fin n)} {h : Fin n} (hk : keepAux (b :: r) h ≠ []) :
    ∃ t, keepAux (b :: r) h = b :: t := by
  induction r generalizing b with
  | nil =>
    simp only [keepAux] at hk ⊢
    split_ifs at hk ⊢ with he
    · exact absurd rfl hk
    · exact ⟨[], rfl⟩
  | cons y r ih =>
    rw [keepAux_cons_cons] at hk ⊢
    split_ifs at hk ⊢ with he
    · subst he; exact ih hk
    · exact ⟨_, rfl⟩

theorem keepAux_ne_single {b : Fin n} {r : List (Fin n)} {h z : Fin n} (hk : keepAux (b :: r) h = [z]) : b ≠ h := by
  induction r generalizing b with
  | nil =>
    simp only [keepAux] at hk
    split_ifs at hk with he
    exact he
  | cons y r ih =>
    rw [keepAux_cons_cons] at hk
    split_ifs at hk with he
    · rw [he]; exact ih hk
    · simp only [List.cons.injEq] at hk
      have := keepAux_eq_nil hk.2 y List.mem_cons_self
      rwa [← this]

theorem keepAux_length_le (l : List (Fin n)) (h : Fin n) : (keepAux l h).length ≤ l.length := by
  induction l with
  | nil => simp [keepAux]
  | cons x r ih =>
    cases r with
    | nil => simp only [keepAux]; split_ifs <;> simp
    | cons y r =>
      rw [keepAux_cons_cons]
      split_ifs <;> simp only [List.length_cons] at ih ⊢ <;> omega

theorem keepAux_append_single (l : List (Fin n)) (hl : l ≠ []) (x h : Fin n) :
    keepAux (l ++ [x]) h = keepAux l x ++ keepAux [x] h := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a r ih =>
    cases r with
    | nil =>
      show keepAux [a, x] h = keepAux [a] x ++ keepAux [x] h
      rw [keepAux_cons_cons]
      simp only [keepAux]
      split_ifs <;> simp_all
    | cons b r =>
      show keepAux (a :: b :: (r ++ [x])) h = keepAux (a :: b :: r) x ++ keepAux [x] h
      rw [keepAux_cons_cons, keepAux_cons_cons]
      have := ih (by simp)
      simp only [List.cons_append] at this
      split_ifs <;> simp [this]

theorem red_cons (a : Fin n) (r : List (Fin n)) :
    red (a :: r) = if keepAux (a :: r) a = [] then [a] else keepAux (a :: r) a := rfl

/-- The collapse of a lazy walk is no longer than the lazy walk. -/
theorem walkLen_red_le (l : List (Fin n)) : walkLen (red l) ≤ l.length := by
  cases l with
  | nil => simp [red, walkLen]
  | cons a r =>
    rw [red_cons]
    split_ifs
    · simp [walkLen]
    · unfold walkLen
      split_ifs
      · omega
      · exact keepAux_length_le _ _

/-- The collapse of a rotation by one is a rotation of the collapse. -/
theorem red_rotate_one (l : List (Fin n)) : ∃ k, red (l.rotate 1) = (red l).rotate k := by
  match l with
  | [] => exact ⟨0, rfl⟩
  | [a] => exact ⟨0, by simp⟩
  | a :: y :: r =>
    have e : (a :: y :: r).rotate 1 = y :: (r ++ [a]) := by simp
    have e2 : keepAux (y :: (r ++ [a])) y = keepAux (y :: r) a ++ keepAux [a] y := by
      have := keepAux_append_single (y :: r) (by simp) a y
      simpa using this
    rw [e, red_cons, red_cons, e2, keepAux_cons_cons]
    simp only [keepAux]
    by_cases hay : a = y
    · subst hay
      simp only [if_true, List.append_nil]
      exact ⟨0, by simp⟩
    · have hya : ¬ y = a := fun h => hay h.symm
      simp only [hay, if_false]
      refine ⟨1, ?_⟩
      simp only [reduceCtorEq, if_false]
      split_ifs with h1
      · exact absurd h1 (by simp)
      · simp

end Chambers


namespace Chambers

variable {n : ℕ}

theorem SeqPath.last_spec {N : Net n} {L : ℕ} {w w' : List (Fin n)} {xs : List (Tri n)} (h : SeqPath N L w w' xs) :
    N.IsWalk w' ∧ walkLen w' ≤ L := by
  induction h with
  | refl _ hw hl => exact ⟨hw, hl⟩
  | cons _ _ _ _ _ _ _ _ _ ih => exact ih

theorem faceMatch_deg {N : Net n} {x y z : Fin n} {f : Tri n} (hf : f ∈ N.faces) (h : x = y ∨ y = z ∨ z = x) :
    faceMatch (x, y, z) f = 0 := faceMatch_eq_zero_of_degenerate (N.distinct f hf) h

theorem keepAux_ne_nil_of_ne {b : Fin n} {r : List (Fin n)} {h : Fin n} (hb : b ≠ h) : keepAux (b :: r) h ≠ [] :=
  fun hk => hb (keepAux_eq_nil hk b List.mem_cons_self)

/-- A spanning triangle with three distinct corners matches a face. -/
theorem Net.face_of_spans (N : Net n) {x y z : Fin n} (h : N.Spans x y z) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    ∃ f ∈ N.faces, faceMatch (x, y, z) f ≠ 0 := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | h
  · exact absurd h hxy
  · exact absurd h hyz
  · exact absurd h hzx
  · exact h

variable {N : Net n} {L : ℕ}

/-- A lazy insertion of `x` between the first two entries `a`, `b`, on a spanning triangle `(a, b, x)`, is a path
of at most one elementary move between the collapses, recording on each face the count of `(a, b, x)`. -/
theorem red_ins {a x b : Fin n} {r : List (Fin n)} (hs : N.Spans a b x) (hw : N.IsWalk (red (a :: b :: r)))
    (hL : (a :: x :: b :: r).length ≤ L) :
    ∃ ys, SeqPath N L (red (a :: b :: r)) (red (a :: x :: b :: r)) ys ∧
      ∀ f ∈ N.faces, (ys.map (faceMatch · f)).sum = faceMatch (a, b, x) f := by
  have hL0 : walkLen (red (a :: b :: r)) ≤ L := (walkLen_red_le _).trans (by simp at hL ⊢; omega)
  have hL1 : walkLen (red (a :: x :: b :: r)) ≤ L := (walkLen_red_le _).trans hL
  by_cases hxa : x = a
  · subst hxa
    have : red (x :: x :: b :: r) = red (x :: b :: r) := by
      rw [red_cons, red_cons, keepAux_cons_cons, if_pos rfl]
    rw [this]
    exact ⟨[], .refl _ hw hL0, fun f hf => (faceMatch_deg hf (Or.inr (Or.inr rfl))).symm⟩
  by_cases hxb : x = b
  · subst hxb
    have : red (a :: x :: x :: r) = red (a :: x :: r) := by
      rw [red_cons, red_cons, keepAux_cons_cons, keepAux_cons_cons, keepAux_cons_cons, if_pos rfl]
    rw [this]
    exact ⟨[], .refl _ hw hL0, fun f hf => (faceMatch_deg hf (Or.inr (Or.inl rfl))).symm⟩
  by_cases hab : a = b
  · -- a spike
    subst hab
    have hD1 : (a, x) ∈ dirEdges N.faces := N.dir_of_spans (N.spans_rot hs) (Ne.symm hxa)
    have hD2 : (x, a) ∈ dirEdges N.faces := N.dir_of_spans (N.spans_rot (N.spans_rot hs)) hxa
    have e1 : keepAux (a :: x :: a :: r) a = a :: x :: keepAux (a :: r) a := by
      rw [keepAux_cons_cons, if_neg (Ne.symm hxa), keepAux_cons_cons, if_neg hxa]
    have e0 : keepAux (a :: a :: r) a = keepAux (a :: r) a := by rw [keepAux_cons_cons, if_pos rfl]
    have hr1 : red (a :: x :: a :: r) = a :: x :: keepAux (a :: r) a := by
      rw [red_cons, e1, if_neg (by simp)]
    rw [hr1]
    have hdeg : ∀ f ∈ N.faces, faceMatch (a, a, x) f = 0 := fun f hf => faceMatch_deg hf (Or.inl rfl)
    rw [hr1] at hL1
    by_cases hK : keepAux (a :: r) a = []
    · have hr0 : red (a :: a :: r) = [a] := by rw [red_cons, e0, if_pos hK]
      rw [hr0, hK]
      refine ⟨[], SeqPath.single (Or.inl rfl) (by simp [walkLen]) ?_ (by rw [← hK]; exact hL1)
        (SeqStep.spikePt a x), fun f hf => (hdeg f hf).symm⟩
      rw [N.isWalk_cons_iff a (by simp)]
      simp [hD1, hD2]
    · obtain ⟨p, hp⟩ := keepAux_head hK
      have hp0 : p ≠ [] := by
        rintro rfl
        exact keepAux_ne_single hp rfl
      have hr0 : red (a :: a :: r) = a :: p := by rw [red_cons, e0, if_neg hK, hp]
      rw [hr0] at hw hL0 ⊢
      rw [hp] at hL1 ⊢
      refine ⟨[], SeqPath.single hw hL0 ?_ hL1 (SeqStep.spike a x p hp0), fun f hf => (hdeg f hf).symm⟩
      rw [N.isWalk_cons_iff a hp0] at hw
      rw [N.isWalk_cons_iff a (by simp)]
      simp only [List.cons_append, List.isChain_cons_cons] at hw ⊢
      exact ⟨hD1, hD2, hw⟩
  · -- a flip
    obtain ⟨f₀, hf₀, hm₀⟩ := N.face_of_spans hs hab (fun h => hxb h.symm) hxa
    have hK : keepAux (b :: r) a ≠ [] := keepAux_ne_nil_of_ne (Ne.symm hab)
    obtain ⟨t, ht⟩ := keepAux_head hK
    have hr0 : red (a :: b :: r) = a :: b :: t := by
      rw [red_cons, keepAux_cons_cons, if_neg hab, if_neg (by simp), ht]
    have hr1 : red (a :: x :: b :: r) = a :: x :: b :: t := by
      rw [red_cons, keepAux_cons_cons, if_neg (Ne.symm hxa), keepAux_cons_cons, if_neg hxb, if_neg (by simp), ht]
    rw [hr0] at hw hL0
    rw [hr1] at hL1
    rw [hr0, hr1]
    have dab : (a, b) ∈ dirEdges N.faces := N.dir_of_faceMatch hf₀ hm₀
    have dbx : (b, x) ∈ dirEdges N.faces := N.dir_of_faceMatch hf₀ (by rwa [faceMatch_rot])
    have dxa : (x, a) ∈ dirEdges N.faces := N.dir_of_faceMatch hf₀ (by rwa [faceMatch_rot, faceMatch_rot])
    refine ⟨[(a, b, x)], SeqPath.single hw hL0 ?_ hL1 (SeqStep.ins a x b t ⟨f₀, hf₀, hm₀⟩), fun f _ => by simp⟩
    rw [N.isWalk_cons_iff a (by simp)] at hw ⊢
    simp only [List.cons_append, List.isChain_cons_cons] at hw ⊢
    exact ⟨N.dirEdges_symm _ dxa, N.dirEdges_symm _ dbx, hw.2⟩

/-- A lazy deletion of `x` from between the first and third entries `a`, `b`, on a spanning triangle `(a, x, b)`, is a
path of at most one elementary move between the collapses, recording on each face the count of `(a, x, b)`. -/
theorem red_del {a x b : Fin n} {r : List (Fin n)} (hs : N.Spans a x b) (hw : N.IsWalk (red (a :: x :: b :: r)))
    (hL : (a :: x :: b :: r).length ≤ L) :
    ∃ ys, SeqPath N L (red (a :: x :: b :: r)) (red (a :: b :: r)) ys ∧
      ∀ f ∈ N.faces, (ys.map (faceMatch · f)).sum = faceMatch (a, x, b) f := by
  have hL1 : walkLen (red (a :: x :: b :: r)) ≤ L := (walkLen_red_le _).trans hL
  have hL0 : walkLen (red (a :: b :: r)) ≤ L := (walkLen_red_le _).trans (by simp at hL ⊢; omega)
  by_cases hxa : x = a
  · subst hxa
    have : red (x :: x :: b :: r) = red (x :: b :: r) := by
      rw [red_cons, red_cons, keepAux_cons_cons, if_pos rfl]
    rw [this] at hw ⊢
    exact ⟨[], .refl _ hw hL0, fun f hf => (faceMatch_deg hf (Or.inl rfl)).symm⟩
  by_cases hxb : x = b
  · subst hxb
    have : red (a :: x :: x :: r) = red (a :: x :: r) := by
      rw [red_cons, red_cons, keepAux_cons_cons, keepAux_cons_cons, keepAux_cons_cons, if_pos rfl]
    rw [this] at hw ⊢
    exact ⟨[], .refl _ hw hL0, fun f hf => (faceMatch_deg hf (Or.inr (Or.inl rfl))).symm⟩
  by_cases hab : a = b
  · -- an unspike
    subst hab
    have e1 : keepAux (a :: x :: a :: r) a = a :: x :: keepAux (a :: r) a := by
      rw [keepAux_cons_cons, if_neg (Ne.symm hxa), keepAux_cons_cons, if_neg hxa]
    have e0 : keepAux (a :: a :: r) a = keepAux (a :: r) a := by rw [keepAux_cons_cons, if_pos rfl]
    have hr1 : red (a :: x :: a :: r) = a :: x :: keepAux (a :: r) a := by
      rw [red_cons, e1, if_neg (by simp)]
    rw [hr1] at hw hL1 ⊢
    have hdeg : ∀ f ∈ N.faces, faceMatch (a, x, a) f = 0 := fun f hf => faceMatch_deg hf (Or.inr (Or.inr rfl))
    by_cases hK : keepAux (a :: r) a = []
    · have hr0 : red (a :: a :: r) = [a] := by rw [red_cons, e0, if_pos hK]
      rw [hr0, hK]
      rw [hK] at hw hL1
      exact ⟨[], SeqPath.single hw hL1 (Or.inl rfl) (by simp [walkLen]) (SeqStep.unspikePt a x),
        fun f hf => (hdeg f hf).symm⟩
    · obtain ⟨p, hp⟩ := keepAux_head hK
      have hp0 : p ≠ [] := by
        rintro rfl
        exact keepAux_ne_single hp rfl
      have hr0 : red (a :: a :: r) = a :: p := by rw [red_cons, e0, if_neg hK, hp]
      rw [hr0] at hL0 ⊢
      rw [hp] at hw hL1 ⊢
      refine ⟨[], SeqPath.single hw hL1 ?_ hL0 (SeqStep.unspike a x p hp0), fun f hf => (hdeg f hf).symm⟩
      rw [N.isWalk_cons_iff a (by simp)] at hw
      rw [N.isWalk_cons_iff a hp0]
      simp only [List.cons_append, List.isChain_cons_cons] at hw ⊢
      exact hw.2.2
  · -- a flip
    obtain ⟨f₀, hf₀, hm₀⟩ := N.face_of_spans hs (Ne.symm hxa) hxb (fun h => hab h.symm)
    have hK : keepAux (b :: r) a ≠ [] := keepAux_ne_nil_of_ne (Ne.symm hab)
    obtain ⟨t, ht⟩ := keepAux_head hK
    have hr0 : red (a :: b :: r) = a :: b :: t := by
      rw [red_cons, keepAux_cons_cons, if_neg hab, if_neg (by simp), ht]
    have hr1 : red (a :: x :: b :: r) = a :: x :: b :: t := by
      rw [red_cons, keepAux_cons_cons, if_neg (Ne.symm hxa), keepAux_cons_cons, if_neg hxb, if_neg (by simp), ht]
    rw [hr1] at hw hL1
    rw [hr0] at hL0
    rw [hr0, hr1]
    have dba : (b, a) ∈ dirEdges N.faces := N.dir_of_faceMatch hf₀ (by rwa [faceMatch_rot, faceMatch_rot])
    refine ⟨[(a, x, b)], SeqPath.single hw hL1 ?_ hL0 (SeqStep.del a x b t ⟨f₀, hf₀, hm₀⟩), fun f _ => by simp⟩
    rw [N.isWalk_cons_iff a (by simp)] at hw ⊢
    simp only [List.cons_append, List.isChain_cons_cons] at hw ⊢
    exact ⟨N.dirEdges_symm _ dba, hw.2.2⟩

end Chambers


namespace Chambers

variable {n : ℕ}

/-- `LPath N L l l' xs`: arbitrary lists of vertices (meant as lazy closed walks; equal consecutive entries allowed)
moved from `l` to
`l'`, every list on the way of length at most `L`, by rotations by one (`rot`, recording nothing), insertions of a
vertex `x` between the first two entries (`ins`, the triangle `(a, b, x)` spanning) and deletions of the second entry
(`del`, the triangle `(a, x, b)` spanning). Each insertion or deletion records one triangle `τ` that meets every face
of the net as its own triangle does (in the uses here, a rotation of it). `refl` is the path of one list, recording
nothing. No walk validity is imposed: `refl` permits any list, including `[]`, within the length bound; `LPath.toSeq`
separately assumes that the collapse of the starting list is a walk (`IsWalk`). -/
inductive LPath (N : Net n) (L : ℕ) : List (Fin n) → List (Fin n) → List (Tri n) → Prop
  | refl (l : List (Fin n)) (hl : l.length ≤ L) : LPath N L l l []
  | rot (l l' : List (Fin n)) (xs : List (Tri n)) (hl : l.length ≤ L) (p : LPath N L (l.rotate 1) l' xs) :
      LPath N L l l' xs
  | ins (a x b : Fin n) (r l' : List (Fin n)) (τ : Tri n) (xs : List (Tri n)) (hl : (a :: x :: b :: r).length ≤ L)
      (hs : N.Spans a b x) (hτ : ∀ f ∈ N.faces, faceMatch τ f = faceMatch (a, b, x) f)
      (p : LPath N L (a :: x :: b :: r) l' xs) : LPath N L (a :: b :: r) l' (τ :: xs)
  | del (a x b : Fin n) (r l' : List (Fin n)) (τ : Tri n) (xs : List (Tri n)) (hl : (a :: x :: b :: r).length ≤ L)
      (hs : N.Spans a x b) (hτ : ∀ f ∈ N.faces, faceMatch τ f = faceMatch (a, x, b) f)
      (p : LPath N L (a :: b :: r) l' xs) : LPath N L (a :: x :: b :: r) l' (τ :: xs)

namespace LPath

variable {N : Net n} {L : ℕ}

theorem trans {l l' l'' : List (Fin n)} {xs ys : List (Tri n)} (h : LPath N L l l' xs) (h' : LPath N L l' l'' ys) :
    LPath N L l l'' (xs ++ ys) := by
  induction h with
  | refl _ _ => exact h'
  | rot _ _ _ hl _ ih => exact .rot _ _ _ hl (ih h')
  | ins a x b r _ τ _ hl hs hτ _ ih => exact .ins a x b r _ τ _ hl hs hτ (ih h')
  | del a x b r _ τ _ hl hs hτ _ ih => exact .del a x b r _ τ _ hl hs hτ (ih h')

theorem length_le {l l' : List (Fin n)} {xs : List (Tri n)} (h : LPath N L l l' xs) : l.length ≤ L := by
  cases h with
  | refl _ hl => exact hl
  | rot _ _ _ hl _ => exact hl
  | ins _ _ _ _ _ _ _ hl _ _ _ => simp at hl ⊢; omega
  | del _ _ _ _ _ _ _ hl _ _ _ => exact hl

/-- Rotating by `k` costs nothing. -/
theorem rotN {l l' : List (Fin n)} {xs : List (Tri n)} (k : ℕ) (hl : l.length ≤ L)
    (h : LPath N L (l.rotate k) l' xs) : LPath N L l l' xs := by
  induction k generalizing l with
  | zero => simpa using h
  | succ k ih =>
    refine .rot _ _ _ hl (ih (by simpa using hl) ?_)
    rwa [List.rotate_rotate, Nat.add_comm]

/-- A lazy path collapses to a path of elementary moves between the collapses, with the same signed counts. -/
theorem toSeq {l l' : List (Fin n)} {xs : List (Tri n)} (h : LPath N L l l' xs) (hw : N.IsWalk (red l)) :
    ∃ ys, SeqPath N L (red l) (red l') ys ∧
      ∀ f ∈ N.faces, (ys.map (faceMatch · f)).sum = (xs.map (faceMatch · f)).sum := by
  induction h with
  | refl l hl => exact ⟨[], .refl _ hw ((walkLen_red_le l).trans hl), fun _ _ => rfl⟩
  | rot l l' xs hl p ih =>
    obtain ⟨k, hk⟩ := red_rotate_one l
    have hw' : N.IsWalk (red (l.rotate 1)) := by rw [hk]; exact N.isWalk_rotate hw k
    obtain ⟨ys, hp, hs⟩ := ih hw'
    have h1 : SeqPath N L (red l) (red (l.rotate 1)) [] :=
      SeqPath.single hw ((walkLen_red_le l).trans hl) hw' ((walkLen_red_le _).trans (by simpa using hl))
        (SeqStep.rotate _ _ k hk)
    exact ⟨ys, by simpa using h1.trans hp, hs⟩
  | ins a x b r l' τ xs hl hs hτ p ih =>
    obtain ⟨ys₁, hp₁, hs₁⟩ := red_ins hs hw hl
    obtain ⟨ys₂, hp₂, hs₂⟩ := ih hp₁.last_spec.1
    refine ⟨ys₁ ++ ys₂, hp₁.trans hp₂, fun f hf => ?_⟩
    rw [List.map_append, List.sum_append, hs₁ f hf, hs₂ f hf, List.map_cons, List.sum_cons, hτ f hf]
  | del a x b r l' τ xs hl hs hτ p ih =>
    obtain ⟨ys₁, hp₁, hs₁⟩ := red_del hs hw hl
    obtain ⟨ys₂, hp₂, hs₂⟩ := ih hp₁.last_spec.1
    refine ⟨ys₁ ++ ys₂, hp₁.trans hp₂, fun f hf => ?_⟩
    rw [List.map_append, List.sum_append, hs₁ f hf, hs₂ f hf, List.map_cons, List.sum_cons, hτ f hf]

end LPath

end Chambers


namespace Chambers

variable {n : ℕ}

theorem faceMatch_fr (x y z : Fin n) (f : Tri n) : faceMatch (x, y, z) f = faceMatch (y, z, x) f :=
  (faceMatch_rot x y z f).symm

/-- The triangles of a strip given by lists: square `i` has bottom corners `bb[i]`, `bb[i+1]`, top corners
`uu[i]`, `uu[i+1]` and diagonal `δ[i]`, in the order of `squareTriangles`; it processes
`min (bb.length - 1) (min (uu.length - 1) δ.length)` squares (`[]` when `bb` or `uu` has fewer than two entries or
`δ` is empty). -/
def stripTris : List (Fin n) → List (Fin n) → List Bool → List (Tri n)
  | b :: B :: β, u :: C :: υ, d :: δ => squareTriangles b B C u d ++ stripTris (B :: β) (C :: υ) δ
  | _, _, _ => []

/-- `stripEnd b u β υ P`: consume the entries of `β` and `υ` in pairs until either is empty, each pair making the next
`b` and `u` and appending the previous top corner `u` to `P`; then return the current `u :: b :: P`, discarding any
unmatched tail. When `β.length = υ.length`, this is the frontier reached after sweeping the strip given by lists
from the frontier `u :: b :: β ++ P`, one step per square, each moving the first top corner to the end. -/
def stripEnd : Fin n → Fin n → List (Fin n) → List (Fin n) → List (Fin n) → List (Fin n)
  | _, u, B :: β, C :: υ, P => stripEnd B C β υ (P ++ [u])
  | b, u, _, _, P => u :: b :: P

theorem stripEnd_eq : ∀ (b u : Fin n) (β υ P : List (Fin n)), β.length = υ.length →
    stripEnd b u β υ P = ((u :: υ).getLast (by simp)) :: ((b :: β).getLast (by simp)) :: (P ++ (u :: υ).dropLast)
  | b, u, [], [], P, _ => by simp [stripEnd]
  | b, u, B :: β, C :: υ, P, h => by
    rw [stripEnd, stripEnd_eq B C β υ (P ++ [u]) (by simpa using h)]
    simp

variable {N : Net n} {L : ℕ}

/-- Sweeping a strip given by lists, square by square: from the frontier `u :: b :: β ++ P` (top corner, bottom
corner, the rest of the bottom, then `P`) to `stripEnd b u β υ P`, recording on every face the signed count of the
strip's triangles. Each square is an insertion and a deletion and a rotation; a square cut `A–C` passes through a
list one longer than the frontier. -/
theorem strip_path : ∀ (δ : List Bool) (b u : Fin n) (β υ P : List (Fin n)), β.length = δ.length →
    υ.length = δ.length → (∀ x ∈ stripTris (b :: β) (u :: υ) δ, N.Spans x.1 x.2.1 x.2.2) →
    (u :: b :: (β ++ P)).length ≤ L → (false ∈ δ → (u :: b :: (β ++ P)).length + 1 ≤ L) →
    ∃ xs, LPath N L (u :: b :: (β ++ P)) (stripEnd b u β υ P) xs ∧
      ∀ f ∈ N.faces, (xs.map (faceMatch · f)).sum = ((stripTris (b :: β) (u :: υ) δ).map (faceMatch · f)).sum
  | [], b, u, [], [], P, _, _, _, hl, _ => ⟨[], .refl _ hl, fun _ _ => by simp [stripTris]⟩
  | d :: δ, b, u, B :: β, C :: υ, P, hβ, hυ, hsp, hl, hfl => by
    have hsp' : ∀ x ∈ stripTris (B :: β) (C :: υ) δ, N.Spans x.1 x.2.1 x.2.2 :=
      fun x hx => hsp x (by simp only [stripTris]; exact List.mem_append_right _ hx)
    have hsq : ∀ x ∈ squareTriangles b B C u d, N.Spans x.1 x.2.1 x.2.2 :=
      fun x hx => hsp x (by simp only [stripTris]; exact List.mem_append_left _ hx)
    obtain ⟨xs, hp, hs⟩ := strip_path δ B C β υ (P ++ [u]) (by simpa using hβ) (by simpa using hυ) hsp'
      (by simp at hl ⊢; omega) (fun h => by have := hfl (List.mem_cons_of_mem _ h); simp at this ⊢; omega)
    have hend : stripEnd b u (B :: β) (C :: υ) P = stripEnd B C β υ (P ++ [u]) := rfl
    rw [hend]
    have hst : stripTris (b :: B :: β) (u :: C :: υ) (d :: δ) =
        squareTriangles b B C u d ++ stripTris (B :: β) (C :: υ) δ := rfl
    cases d with
    | false =>
      have h1 : N.Spans b C u := hsq (b, C, u) (by simp [squareTriangles])
      have h2 : N.Spans b B C := hsq (b, B, C) (by simp [squareTriangles])
      have hl1 : (u :: C :: b :: B :: (β ++ P)).length ≤ L := by
        have := hfl (by simp); simp at this ⊢; omega
      refine ⟨(b, C, u) :: (b, B, C) :: xs, ?_, ?_⟩
      · refine .ins u C b (B :: (β ++ P)) _ _ _ hl1 (N.spans_rot (N.spans_rot h1))
          (fun f _ => (faceMatch_fr b C u f).trans (faceMatch_fr C u b f)) ?_
        refine .rot _ _ _ hl1 ?_
        have e : (u :: C :: b :: B :: (β ++ P)).rotate 1 = C :: b :: B :: (β ++ P ++ [u]) := by simp
        rw [e]
        refine .del C b B (β ++ P ++ [u]) _ _ _ (by simp at hl1 ⊢; omega) (N.spans_rot (N.spans_rot h2))
          (fun f _ => (faceMatch_fr b B C f).trans (faceMatch_fr B C b f)) ?_
        simpa using hp
      · intro f hf
        rw [hst]
        simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, hs f hf, squareTriangles,
          Bool.false_eq_true, if_false, List.map_nil, List.sum_nil]
        ring
    | true =>
      have h1 : N.Spans b B u := hsq (b, B, u) (by simp [squareTriangles])
      have h2 : N.Spans B C u := hsq (B, C, u) (by simp [squareTriangles])
      refine ⟨(b, B, u) :: (B, C, u) :: xs, ?_, ?_⟩
      · refine .del u b B (β ++ P) _ _ _ hl (N.spans_rot (N.spans_rot h1))
          (fun f _ => (faceMatch_fr b B u f).trans (faceMatch_fr B u b f)) ?_
        refine .ins u C B (β ++ P) _ _ _ (by simp at hl ⊢; omega) (N.spans_rot (N.spans_rot h2))
          (fun f _ => (faceMatch_fr B C u f).trans (faceMatch_fr C u B f)) ?_
        refine .rot _ _ _ (by simp at hl ⊢; omega) ?_
        have e : (u :: C :: B :: (β ++ P)).rotate 1 = C :: B :: (β ++ (P ++ [u])) := by simp
        rw [e]
        exact hp
      · intro f hf
        rw [hst]
        simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, hs f hf, squareTriangles,
          if_true, List.map_nil, List.sum_nil]
        ring

end Chambers


namespace Chambers

variable {n : ℕ} {N : Net n}

theorem dropLast_cons_append_single (a x : Fin n) (l : List (Fin n)) : (a :: (l ++ [x])).dropLast = a :: l := by
  rw [← List.cons_append, List.dropLast_concat]

theorem Net.near_symm {u v : Fin n} (h : N.Near u v) : N.Near v u := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (N.dirEdges_symm _ h)

/-- One whole strip, given by lists: bottom `b0 :: b1 :: rest`, top `u0 :: u1 :: urest`, diagonals `d0 :: δ`, the
first entries following the last. If the first square is cut `A–C` (`d0 = false`), or every square is cut `B–D'`,
a lazy path within `c + 2` (`c = rest.length + 2`) takes the bottom list to the top list, recording on every face
the signed count of the strip's triangles. -/
theorem full_strip (b0 b1 u0 u1 : Fin n) (rest urest : List (Fin n)) (d0 : Bool) (δ : List Bool)
    (hlen : urest.length = rest.length) (hδ : δ.length = rest.length + 1)
    (hsp : ∀ x ∈ stripTris (b0 :: b1 :: (rest ++ [b0])) (u0 :: u1 :: (urest ++ [u0])) (d0 :: δ),
      N.Spans x.1 x.2.1 x.2.2)
    (hn1 : N.Near b0 b1) (hn2 : N.Near b0 u0) (hn3 : N.Near u0 u1)
    (hd : d0 = false ∨ (d0 = true ∧ ∀ d ∈ δ, d = true)) :
    ∃ xs, LPath N (rest.length + 4) (b0 :: b1 :: rest) (u0 :: u1 :: urest) xs ∧
      ∀ f ∈ N.faces, (xs.map (faceMatch · f)).sum =
        ((stripTris (b0 :: b1 :: (rest ++ [b0])) (u0 :: u1 :: (urest ++ [u0])) (d0 :: δ)).map (faceMatch · f)).sum := by
  have hst : stripTris (b0 :: b1 :: (rest ++ [b0])) (u0 :: u1 :: (urest ++ [u0])) (d0 :: δ) =
      squareTriangles b0 b1 u1 u0 d0 ++ stripTris (b1 :: (rest ++ [b0])) (u1 :: (urest ++ [u0])) δ := rfl
  rcases hd with rfl | ⟨rfl, hall⟩
  · -- the first square is cut `A–C`
    have h1 : N.Spans b0 b1 u1 := hsp (b0, b1, u1) (by rw [hst]; simp [squareTriangles])
    have h2 : N.Spans b0 u1 u0 := hsp (b0, u1, u0) (by rw [hst]; simp [squareTriangles])
    have hsp' : ∀ x ∈ stripTris (b1 :: (rest ++ [b0])) (u1 :: (urest ++ [u0])) δ, N.Spans x.1 x.2.1 x.2.2 :=
      fun x hx => hsp x (by rw [hst]; exact List.mem_append_right _ hx)
    obtain ⟨xs, hp, hs⟩ := strip_path (N := N) (L := rest.length + 4) δ b1 u1 (rest ++ [b0]) (urest ++ [u0]) []
      (by simp [hδ]) (by simp [hδ, hlen]) hsp' (by simp) (fun _ => by simp)
    have hend : stripEnd b1 u1 (rest ++ [b0]) (urest ++ [u0]) [] = u0 :: b0 :: u1 :: urest := by
      rw [stripEnd_eq _ _ _ _ _ (by simp [hlen])]
      simp [dropLast_cons_append_single]
    rw [hend] at hp
    refine ⟨(b0, b1, u1) :: (xs ++ [(b0, u1, u0)]), ?_, ?_⟩
    · refine .ins b0 u1 b1 rest _ _ _ (by simp) h1 (fun _ _ => rfl) ?_
      refine .rot _ _ _ (by simp) ?_
      have e : (b0 :: u1 :: b1 :: rest).rotate 1 = u1 :: b1 :: (rest ++ [b0] ++ []) := by simp
      rw [e]
      refine hp.trans ?_
      refine .del u0 b0 u1 urest _ _ _ (by simp [hlen]) (N.spans_rot (N.spans_rot h2))
        (fun f _ => (faceMatch_fr b0 u1 u0 f).trans (faceMatch_fr u1 u0 b0 f)) (.refl _ (by simp [hlen]))
    · intro f hf
      rw [hst]
      simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, hs f hf, squareTriangles,
        Bool.false_eq_true, if_false, List.map_nil, List.sum_nil]
      ring
  · -- every square is cut `B–D'`
    have hd0 : ∀ f ∈ N.faces, faceMatch (b0, b1, b0) f = 0 := fun f hf => faceMatch_deg hf (Or.inr (Or.inr rfl))
    have hd1 : ∀ f ∈ N.faces, faceMatch (b0, b0, u0) f = 0 := fun f hf => faceMatch_deg hf (Or.inl rfl)
    have hd2 : ∀ f ∈ N.faces, faceMatch (u0, b0, u0) f = 0 := fun f hf => faceMatch_deg hf (Or.inr (Or.inr rfl))
    have hd3 : ∀ f ∈ N.faces, faceMatch (u0, u0, u1) f = 0 := fun f hf => faceMatch_deg hf (Or.inl rfl)
    obtain ⟨xs, hp, hs⟩ := strip_path (N := N) (L := rest.length + 4) (true :: δ) b0 u0 (b1 :: (rest ++ [b0]))
      (u1 :: (urest ++ [u0])) [] (by simp [hδ]) (by simp [hδ, hlen]) hsp (by simp)
      (fun h => by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h (by decide)
        · exact absurd (hall _ h) (by decide))
    have hend : stripEnd b0 u0 (b1 :: (rest ++ [b0])) (u1 :: (urest ++ [u0])) [] = u0 :: b0 :: u0 :: u1 :: urest := by
      rw [stripEnd_eq _ _ _ _ _ (by simp [hlen])]
      simp [dropLast_cons_append_single]
    rw [hend] at hp
    refine ⟨(b0, b1, b0) :: (b0, b0, u0) :: (xs ++ [(u0, b0, u0), (u0, u0, u1)]), ?_, ?_⟩
    · refine .ins b0 b0 b1 rest _ _ _ (by simp) (Or.inr (Or.inr (Or.inl ⟨rfl, hn1⟩))) (fun _ _ => rfl) ?_
      refine .ins b0 u0 b0 (b1 :: rest) _ _ _ (by simp) (Or.inl ⟨rfl, hn2⟩) (fun _ _ => rfl) ?_
      refine .rot _ _ _ (by simp) ?_
      have e : (b0 :: u0 :: b0 :: b1 :: rest).rotate 1 = u0 :: b0 :: (b1 :: (rest ++ [b0]) ++ []) := by simp
      rw [e]
      refine hp.trans ?_
      refine .del u0 b0 u0 (u1 :: urest) _ _ _ (by simp [hlen])
        (Or.inr (Or.inr (Or.inl ⟨rfl, N.near_symm hn2⟩))) (fun _ _ => rfl) ?_
      exact .del u0 u0 u1 urest _ _ _ (by simp [hlen]) (Or.inl ⟨rfl, hn3⟩) (fun _ _ => rfl)
        (.refl _ (by simp [hlen]))
    · intro f hf
      simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, hs f hf, List.map_nil,
        List.sum_nil, hd0 f hf, hd1 f hf, hd2 f hf, hd3 f hf]
      ring

end Chambers


namespace Chambers

variable {n : ℕ} {N : Net n}

theorem getD_eq_getElem' {α : Type} (l : List α) (d : α) {i : ℕ} (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem stripTris_eq_range (v : Fin n) : ∀ (δ : List Bool) (bb uu : List (Fin n)), bb.length = δ.length + 1 →
    uu.length = δ.length + 1 → stripTris bb uu δ = (List.range δ.length).flatMap (fun i =>
      squareTriangles (bb.getD i v) (bb.getD (i + 1) v) (uu.getD (i + 1) v) (uu.getD i v) (δ.getD i false)) := by
  intro δ
  induction δ with
  | nil =>
    intro bb uu h1 h2
    rcases bb with _ | ⟨b, _ | ⟨B, β⟩⟩ <;> rcases uu with _ | ⟨u, _ | ⟨C, υ⟩⟩ <;> simp [stripTris]
  | cons d δ ih =>
    intro bb uu h1 h2
    rcases bb with _ | ⟨b, _ | ⟨B, β⟩⟩
    · simp at h1
    · simp at h1
    rcases uu with _ | ⟨u, _ | ⟨C, υ⟩⟩
    · simp at h2
    · simp at h2
    rw [show stripTris (b :: B :: β) (u :: C :: υ) (d :: δ) =
      squareTriangles b B C u d ++ stripTris (B :: β) (C :: υ) δ from rfl,
      ih (B :: β) (C :: υ) (by simpa using h1) (by simpa using h2), List.length_cons, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map]
    simp

/-- The slot `(i + j) mod c` of `c > 0` slots: entry `i` of a row listed from slot `j mod c` round. -/
def rotIdx {c : ℕ} (hc : 0 < c) (j i : ℕ) : Fin c := ⟨(i + j) % c, Nat.mod_lt _ hc⟩

theorem rotIdx_succ {c : ℕ} (hc : 0 < c) (j i : ℕ) : rotIdx hc j (i + 1) = next (rotIdx hc j i) := by
  apply Fin.ext
  simp only [rotIdx, next]
  rw [Nat.mod_add_mod, show i + 1 + j = i + j + 1 by omega]

theorem rotIdx_congr {c : ℕ} (hc : 0 < c) {j j' : ℕ} (h : j % c = j' % c) (i : ℕ) : rotIdx hc j i = rotIdx hc j' i := by
  apply Fin.ext
  simp only [rotIdx]
  rw [Nat.add_mod, h, ← Nat.add_mod]

/-- The slots `j mod c, j + 1 mod c, …` of `c` slots list every slot once. -/
theorem rotIdx_perm {c : ℕ} (hc : 0 < c) (j : ℕ) : ((List.range c).map (rotIdx hc j)).Perm (List.finRange c) := by
  have hinj : ∀ i ∈ List.range c, ∀ i' ∈ List.range c, rotIdx hc j i = rotIdx hc j i' → i = i' := by
    intro i hi i' hi' h
    simp only [List.mem_range] at hi hi'
    have h' : (i + j) % c = (i' + j) % c := congrArg Fin.val h
    have := Nat.ModEq.add_right_cancel' j h'
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at this
  rw [List.perm_ext_iff_of_nodup (List.Nodup.map_on hinj List.nodup_range) (List.nodup_finRange c)]
  intro k
  simp only [List.mem_map, List.mem_range, List.mem_finRange, iff_true]
  refine ⟨(k.val + (c - j % c)) % c, Nat.mod_lt _ hc, Fin.ext ?_⟩
  simp only [rotIdx]
  rw [Nat.mod_add_mod]
  have e : k.val + (c - j % c) + j = k.val + c * (j / c + 1) := by
    have := Nat.mod_add_div j c
    have := Nat.mod_lt j hc
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]

namespace EdgeSweep

variable {c : ℕ} (S : EdgeSweep N c)

/-- Row `r` as a list of its `c` slots, from slot `j mod c` round. -/
def rowL (hc : 0 < c) (r : Fin (S.T + 1)) (j : ℕ) : List (Fin n) := (List.range c).map fun i => S.row r (rotIdx hc j i)

/-- The diagonals of step `t` as a list, from slot `j mod c` round. -/
def diagL (hc : 0 < c) (t : Fin S.T) (j : ℕ) : List Bool := (List.range c).map fun i => S.diag t (rotIdx hc j i)

theorem rowL_rotate (hc : 0 < c) (r : Fin (S.T + 1)) (j k : ℕ) : (S.rowL hc r j).rotate k = S.rowL hc r (j + k) := by
  apply List.ext_getElem (by simp [rowL])
  intro i h1 h2
  simp only [List.getElem_rotate, rowL, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  congr 1
  apply Fin.ext
  simp only [rotIdx]
  rw [Nat.mod_add_mod, show i + k + j = i + (j + k) by omega]

theorem rowL_congr (hc : 0 < c) (r : Fin (S.T + 1)) {j j' : ℕ} (h : j % c = j' % c) :
    S.rowL hc r j = S.rowL hc r j' := by
  simp only [rowL, rotIdx_congr hc h]

theorem stripTris_rowL (hc : 0 < c) (t : Fin S.T) (j : ℕ) (v : Fin n) :
    stripTris (S.rowL hc t.castSucc j ++ [S.row t.castSucc (rotIdx hc j 0)])
      (S.rowL hc t.succ j ++ [S.row t.succ (rotIdx hc j 0)]) (S.diagL hc t j) =
      (List.range c).flatMap fun i => S.square t (rotIdx hc j i) := by
  have hget : ∀ (r : Fin (S.T + 1)) i, i < c →
      (S.rowL hc r j ++ [S.row r (rotIdx hc j 0)]).getD i v = S.row r (rotIdx hc j i) ∧
      (S.rowL hc r j ++ [S.row r (rotIdx hc j 0)]).getD (i + 1) v = S.row r (next (rotIdx hc j i)) := by
    intro r i hi
    have hl : (S.rowL hc r j).length = c := by simp [rowL]
    constructor
    · rw [getD_eq_getElem' _ _ (by simp [hl]; omega), List.getElem_append_left (by omega)]
      simp [rowL]
    · rw [← rotIdx_succ, getD_eq_getElem' _ _ (by simp [hl]; omega)]
      by_cases h : i + 1 < c
      · rw [List.getElem_append_left (by omega)]
        simp [rowL]
      · rw [List.getElem_append_right (by omega)]
        simp only [hl, show i + 1 - c = 0 by omega, List.getElem_cons_zero]
        congr 1
        apply Fin.ext
        simp only [rotIdx]
        rw [show i + 1 = c by omega, Nat.zero_add, Nat.add_mod_left]
  rw [stripTris_eq_range v _ _ _ (by simp [rowL, diagL]) (by simp [rowL, diagL])]
  simp only [diagL, List.length_map, List.length_range]
  apply List.flatMap_congr
  intro i hi
  rw [List.mem_range] at hi
  rw [(hget _ i hi).1, (hget _ i hi).2, (hget _ i hi).1, (hget _ i hi).2,
    getD_eq_getElem' _ _ (by simp; omega)]
  simp [square]

end EdgeSweep

end Chambers


namespace Chambers

variable {n : ℕ} {N : Net n}

theorem keepAux_const : ∀ (l : List (Fin n)) (h : Fin n), (∀ x ∈ l, x = h) → keepAux l h = []
  | [], _, _ => rfl
  | [x], h, hl => by simp [keepAux, hl x List.mem_cons_self]
  | x :: y :: r, h, hl => by
    rw [keepAux_cons_cons, if_pos ((hl x List.mem_cons_self).trans (hl y (by simp)).symm)]
    exact keepAux_const (y :: r) h (fun z hz => hl z (List.mem_cons_of_mem _ hz))

theorem red_const (a : Fin n) (r : List (Fin n)) (h : ∀ x ∈ r, x = a) : red (a :: r) = [a] := by
  rw [red_cons, if_pos (keepAux_const _ a (fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact h x hx))]

namespace EdgeSweep

variable {c : ℕ} (S : EdgeSweep N c)

theorem rowL_cons (hc : 0 < c) (r : Fin (S.T + 1)) (j : ℕ) :
    ∃ rest, S.rowL hc r j = S.row r (rotIdx hc j 0) :: rest ∧ rest.length = c - 1 ∧
      ∀ i (hi : i < rest.length), rest[i] = S.row r (rotIdx hc j (i + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
  refine ⟨(List.range m).map fun i => S.row r (rotIdx hc j (i + 1)), ?_, by simp, fun i hi => by simp⟩
  simp only [rowL, List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

/-- One strip of a valid family: for some start slot `j < c`, a lazy path within `c + 2` from row `t` to row `t + 1`,
both listed from slot `j`, recording on every face the strip's signed count. -/
theorem strip_lpath (hS : S.ValidFamily) (hc : 2 ≤ c) (t : Fin S.T) :
    ∃ j < c, ∃ xs, LPath N (c + 2) (S.rowL (by omega) t.castSucc j) (S.rowL (by omega) t.succ j) xs ∧
      ∀ f ∈ N.faces, (xs.map (faceMatch · f)).sum =
        (((List.finRange c).flatMap (S.square t)).map (faceMatch · f)).sum := by
  have hc0 : 0 < c := by omega
  -- the start slot
  obtain ⟨j, hj, hd⟩ : ∃ j < c, S.diag t (rotIdx hc0 j 0) = false ∨ ∀ k, S.diag t k = true := by
    by_cases hex : ∃ k : Fin c, S.diag t k = false
    · obtain ⟨k, hk⟩ := hex
      refine ⟨k.val, k.isLt, Or.inl ?_⟩
      have : rotIdx hc0 k.val 0 = k := Fin.ext (by simp [rotIdx, Nat.mod_eq_of_lt k.isLt])
      rw [this, hk]
    · push Not at hex
      exact ⟨0, hc0, Or.inr fun k => by simpa using hex k⟩
  obtain ⟨rb, hB, hrbl, hrb⟩ := S.rowL_cons hc0 t.castSucc j
  obtain ⟨ru, hU, hrul, hru⟩ := S.rowL_cons hc0 t.succ j
  obtain ⟨b1, rest, rfl⟩ : ∃ b1 rest, rb = b1 :: rest := by
    rcases rb with _ | ⟨b1, rest⟩
    · simp at hrbl; omega
    · exact ⟨b1, rest, rfl⟩
  obtain ⟨u1, urest, rfl⟩ : ∃ u1 urest, ru = u1 :: urest := by
    rcases ru with _ | ⟨u1, urest⟩
    · simp at hrul; omega
    · exact ⟨u1, urest, rfl⟩
  have hb1 : b1 = S.row t.castSucc (next (rotIdx hc0 j 0)) := by
    rw [← rotIdx_succ]; exact hrb 0 (by simp)
  have hu1 : u1 = S.row t.succ (next (rotIdx hc0 j 0)) := by
    rw [← rotIdx_succ]; exact hru 0 (by simp)
  obtain ⟨d0, δ, hΔ⟩ : ∃ d0 δ, S.diagL hc0 t j = d0 :: δ := by
    rcases h : S.diagL hc0 t j with _ | ⟨d0, δ⟩
    · have := congrArg List.length h; simp [diagL] at this; omega
    · exact ⟨d0, δ, rfl⟩
  have hδl : δ.length = rest.length + 1 := by
    have := congrArg List.length hΔ; simp [diagL] at this hrbl; omega
  have hd0 : d0 = S.diag t (rotIdx hc0 j 0) := by
    have h := congrArg (fun l : List Bool => l[0]?) hΔ
    simp only [diagL, List.getElem?_map, List.getElem?_cons_zero] at h
    simp only [List.getElem?_range hc0, Option.map_some, Option.some.injEq] at h
    exact h.symm
  have htris : stripTris (S.row t.castSucc (rotIdx hc0 j 0) :: b1 :: (rest ++ [S.row t.castSucc (rotIdx hc0 j 0)]))
      (S.row t.succ (rotIdx hc0 j 0) :: u1 :: (urest ++ [S.row t.succ (rotIdx hc0 j 0)])) (d0 :: δ) =
      (List.range c).flatMap fun i => S.square t (rotIdx hc0 j i) := by
    rw [← S.stripTris_rowL hc0 t j (S.row t.castSucc (rotIdx hc0 j 0)), hB, hU, hΔ]
    rfl
  have hsp : ∀ x ∈ stripTris (S.row t.castSucc (rotIdx hc0 j 0) :: b1 :: (rest ++ [S.row t.castSucc (rotIdx hc0 j 0)]))
      (S.row t.succ (rotIdx hc0 j 0) :: u1 :: (urest ++ [S.row t.succ (rotIdx hc0 j 0)])) (d0 :: δ),
      N.Spans x.1 x.2.1 x.2.2 := by
    rw [htris]
    intro x hx
    obtain ⟨i, -, hxi⟩ := List.mem_flatMap.mp hx
    exact hS.2.2.2.2 x (S.mem_triangles hxi)
  obtain ⟨xs, hp, hs⟩ := full_strip (N := N) _ b1 _ u1 rest urest d0 δ
    (by simp at hrbl hrul; omega) hδl hsp (by rw [hb1]; exact hS.1 _ _) (hS.2.2.2.1 t _) (by rw [hu1]; exact hS.1 _ _)
    (by
      rcases hd with h | h
      · exact Or.inl (hd0.trans h)
      · refine Or.inr ⟨hd0.trans (h _), fun d hd' => ?_⟩
        have : d ∈ S.diagL hc0 t j := by rw [hΔ]; exact List.mem_cons_of_mem _ hd'
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp this
        exact h _)
  refine ⟨j, hj, xs, ?_, fun f hf => ?_⟩
  · rw [hB, hU]
    have : rest.length + 4 = c + 2 := by simp at hrbl; omega
    rwa [this] at hp
  · rw [hs f hf, htris, ← List.flatMap_map]
    exact (((rotIdx_perm hc0 j).flatMap_right (S.square t)).map _).sum_eq

/-- The whole family: a lazy path within `c + 2` from row `0` to the last row, both listed from slot `0`, recording on
every face the signed count of the family. -/
theorem sweep_lpath (hS : S.ValidFamily) (hc : 2 ≤ c) :
    ∃ xs, LPath N (c + 2) (S.rowL (by omega) 0 0) (S.rowL (by omega) (Fin.last S.T) 0) xs ∧
      ∀ f ∈ N.faces, (xs.map (faceMatch · f)).sum = S.signedCount f := by
  have hc0 : 0 < c := by omega
  have hlen : ∀ r j, (S.rowL hc0 r j).length ≤ c + 2 := fun r j => by simp [rowL]
  let g : Tri n → ℕ → ℤ := fun f i =>
    if h : i < S.T then (((List.finRange c).flatMap (S.square ⟨i, h⟩)).map (faceMatch · f)).sum else 0
  have key : ∀ k (hk : k ≤ S.T), ∃ xs, LPath N (c + 2) (S.rowL hc0 0 0) (S.rowL hc0 ⟨k, by omega⟩ 0) xs ∧
      ∀ f ∈ N.faces, (xs.map (faceMatch · f)).sum = ∑ i ∈ Finset.range k, g f i := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨[], .refl _ (hlen _ _), fun _ _ => by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨xs, hp, hs⟩ := ih (by omega)
      let t : Fin S.T := ⟨k, by omega⟩
      obtain ⟨j, hj, ys, hq, hqs⟩ := S.strip_lpath hS hc t
      have h1 : LPath N (c + 2) (S.rowL hc0 t.castSucc 0) (S.rowL hc0 t.castSucc j) [] :=
        LPath.rotN j (hlen _ _) (by rw [S.rowL_rotate, Nat.zero_add]; exact .refl _ (hlen _ _))
      have h2 : LPath N (c + 2) (S.rowL hc0 t.succ j) (S.rowL hc0 t.succ 0) [] := by
        refine LPath.rotN (c - j) (hlen _ _) ?_
        rw [S.rowL_rotate, S.rowL_congr hc0 _ (show (j + (c - j)) % c = 0 % c by
          rw [show j + (c - j) = c by omega, Nat.mod_self, Nat.zero_mod])]
        exact .refl _ (hlen _ _)
      have e1 : (⟨k, by omega⟩ : Fin (S.T + 1)) = t.castSucc := rfl
      have e2 : (⟨k + 1, by omega⟩ : Fin (S.T + 1)) = t.succ := rfl
      refine ⟨xs ++ ([] ++ (ys ++ [])), ?_, fun f hf => ?_⟩
      · rw [e2]
        rw [e1] at hp
        exact hp.trans (h1.trans (hq.trans h2))
      · rw [Finset.sum_range_succ, ← hs f hf]
        simp only [List.nil_append, List.append_nil, List.map_append, List.sum_append, hqs f hf, g,
          dif_pos (show k < S.T by omega)]
        rfl
  obtain ⟨xs, hp, hs⟩ := key S.T le_rfl
  refine ⟨xs, hp, fun f hf => ?_⟩
  rw [hs f hf, signedCount_eq_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [g, t.isLt]

end EdgeSweep

/-- Serialization in path form, proved. -/
theorem pathSerialization (N : Net n) : PathSerialization N := by
  intro c S hS
  have hc : 2 ≤ c := by
    by_contra h
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ N.faces_ne_nil
    have h0 := S.signedCount_eq_zero_of_le_one (by omega) hf
    rcases hS.2 with h1 | h1 <;> rw [h1 f hf] at h0 <;> exact absurd h0 (by decide)
  have hc0 : 0 < c := by omega
  obtain ⟨xs, hp, hs⟩ := S.sweep_lpath hS.1 hc
  have hconst : ∀ r : Fin (S.T + 1), (∀ i j, S.row r i = S.row r j) →
      S.rowL hc0 r 0 = [S.row r (rotIdx hc0 0 0)] ++ ((S.rowL hc0 r 0).drop 1) ∧
        red (S.rowL hc0 r 0) = [S.row r (rotIdx hc0 0 0)] := by
    intro r hr
    obtain ⟨rest, hrest, -, -⟩ := S.rowL_cons hc0 r 0
    refine ⟨by rw [hrest]; rfl, ?_⟩
    rw [hrest]
    apply red_const
    intro x hx
    have : x ∈ S.rowL hc0 r 0 := by rw [hrest]; exact List.mem_cons_of_mem _ hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp this
    exact hr _ _
  obtain ⟨-, h0⟩ := hconst 0 hS.1.2.1
  obtain ⟨-, hT⟩ := hconst (Fin.last S.T) hS.1.2.2.1
  obtain ⟨ys, hq, hqs⟩ := hp.toSeq (by rw [h0]; exact Or.inl rfl)
  rw [h0, hT] at hq
  exact ⟨_, _, ys, hq, fun f hf => (hqs f hf).trans (hs f hf)⟩

/-- Serialization: a sweepout by edge loops of length `c` gives a sequential sweepout of width at most `c + 2`. -/
theorem serialization (N : Net n) : Serialization N := serialization_of_path N (pathSerialization N)

end Chambers
