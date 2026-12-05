import Chambers.Ring
import Chambers.Energy
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Sort

namespace Chambers

variable {n : ℕ}

namespace Net

variable (N : Net n)

/-- A vertex, for defaults: the first vertex of the first face. -/
def v0 (N : Net n) : Fin n := (N.faces.head N.faces_ne_nil).1

/-- The index of a face in `N.faces` (`N.faces.length` for a triangle not in it): the order of the tags. -/
def faceIdx (f : Tri n) : ℕ := N.faces.idxOf f

/-- The edge of ring position `i`, as an unordered pair; `(v0, v0)` if there is no position `i`. -/
def ringU (X : Finset (Fin n)) (i : ℕ) : Fin n × Fin n := ((N.ring X)[i]?.map fun e => upair e.1 e.2).getD (N.v0, N.v0)

/-- The edges of the ring, as unordered pairs. -/
def ringSet (X : Finset (Fin n)) : Finset (Fin n × Fin n) := ((N.ring X).map fun e => upair e.1 e.2).toFinset

/-- The ring faces `g_i = faceOf x_i y_i`: the tags. -/
def ringFaces (X : Finset (Fin n)) : List (Tri n) := (N.ring X).map fun e => N.faceOf e.1 e.2

/-- The word of the state `Z` on the ring of `X`: `y_i` if `e_i ∈ Z`, else `x_i`. -/
def ringWord (X : Finset (Fin n)) (Z : Finset (Fin n × Fin n)) : List (Fin n) :=
  (N.ring X).map fun e => if upair e.1 e.2 ∈ Z then e.2 else e.1

end Net

/-- The move columns of a cyclic word: the `i` with `W i ≠ W (i + 1)`. -/
def moveCols (W : List (Fin n)) : List ℕ := (List.range W.length).filter fun i => decide (W[i]? ≠ W[(i + 1) % W.length]?)

/-- A list of vertices and a list of optional tags; in the construction, a row of slots with the tags of its
passages. -/
abbrev TRow (n : ℕ) := List (Fin n) × List (Option (Tri n))

/-- C7, C9: the columns selected for the two rows of the strip of a flip at ring index `j`, from word `W₀` to `W₁`.
`K` is the set of columns where `W₀` or `W₁` moves. If `|K| ≤ c`, both rows use `K`, its first column repeated to
fill `c` slots; otherwise `W₀` uses its move columns and `W₁` the same columns with `j - 1` (modulo the ring length)
and `j` exchanged. In the construction the second branch is the relabel case, `|K| = c + 1`. -/
def flipSel (W₀ W₁ : List (Fin n)) (j c : ℕ) : List ℕ × List ℕ :=
  let m := W₀.length
  let K := (List.range m).filter fun i => decide (i ∈ moveCols W₀ ∨ i ∈ moveCols W₁)
  if K.length ≤ c then
    let s := List.replicate (c - K.length + 1) (K.headD 0) ++ K.tail
    (s, s)
  else
    let jm := (j + m - 1) % m
    let s₀ := moveCols W₀
    (s₀, s₀.map fun i => if jm ∈ s₀ then (if i = jm then j else i) else (if i = j then jm else i))

/-- C10: the tube's columns `i₀ + 2k` modulo the length of `G`, `k < c`, where `i₀` is `0` if the first face of `G`
has exactly one vertex in `X` and `1` otherwise; on an alternating ring `g_{i₀}` is then a face with one vertex in
`X`. -/
def tubeSel (X : Finset (Fin n)) (G : List (Tri n)) (c : ℕ) : List ℕ :=
  let i₀ := match G with
    | g :: _ => if ([g.1, g.2.1, g.2.2].filter (· ∈ X)).length = 1 then 0 else 1
    | [] => 0
  (List.range c).map fun k => (i₀ + 2 * k) % G.length

namespace Net

variable (N : Net n)

/-- The row `W ∘ s` and its tags: slot `q` carries the tag `G i` for the first move column `i` of `W` among
`s_q, s_q + 1, …, s_{q+1} - 1` (cyclically; none when `s_{q+1} = s_q`), and no tag if there is none. -/
def selRow (W : List (Fin n)) (G : List (Tri n)) (s : List ℕ) : TRow n :=
  (s.map fun i => W.getD i N.v0,
   (List.range s.length).map fun q =>
     let a := s.getD q 0
     let b := s.getD ((q + 1) % s.length) 0
     (((List.range ((b + W.length - a) % W.length)).map fun d => (a + d) % W.length).find?
        fun i => decide (i ∈ moveCols W)).bind fun i => G[i]?)

/-- NF: the passages of `W` packed into slots `0, …, k - 1` from the move with the least tag index, the other slots
holding the vertex of slot 0. -/
def nfRow (W : List (Fin n)) (G : List (Tri n)) (c : ℕ) : TRow n :=
  let mv := moveCols W
  match mv.argmin fun i => (G[i]?.map N.faceIdx).getD 0 with
  | none => (List.replicate c (W.headD N.v0), List.replicate c none)
  | some i₀ =>
    let o := mv.rotate (mv.idxOf i₀)
    (o.map (fun i => W.getD i N.v0) ++ List.replicate (c - mv.length) (W.getD i₀ N.v0),
     o.map (fun i => G[i]?) ++ List.replicate (c - mv.length) none)

/-- Slot `p` takes the vertex of slot `p + 1` (cyclically); the tag of slot `p` is written to slot `p - 1` (natural
subtraction) and slot `p`'s tag is then cleared. At a pause `(a, a, b)` on slots `p - 1, p, p + 1` with `p ≥ 1`, as
`packMoves` applies it, this is the pause move `(a, a, b) ↦ (a, b, b)`, the tag moving from `p` to `p - 1`. -/
def pauseMove (r : TRow n) (p : ℕ) : TRow n :=
  (r.1.set p (r.1.getD ((p + 1) % r.1.length) N.v0), (r.2.set (p - 1) (r.2.getD p none)).set p none)

end Net

/-- The slots of the pause moves that pack a row whose first passage is at slot 0: passage `j` moves from its slot
`p_j` to `j`, one slot at a time, for `j = 1, 2, …`. -/
def packMoves (tags : List (Option (Tri n))) : List ℕ :=
  let ps := (List.range tags.length).filter fun q => (tags.getD q none).isSome
  (List.range ps.length).flatMap fun j => (List.range (ps.getD j 0 - j)).reverse.map fun d => j + d + 1

namespace Net

variable (N : Net n)

/-- C8: forward rotations (`B–D'`, `true`) until the slot whose tag has the least face index is at slot 0, then the
pause moves of `packMoves` (`A–C`, `false`): the frames after the start, with their diagonals, none for a row with
no tag. That they end at the row's NF is `toNF_spec`. -/
def toNF (r : TRow n) : List (TRow n) × List Bool :=
  let ps := (List.range r.2.length).filter fun q => (r.2.getD q none).isSome
  match ps.argmin fun q => ((r.2.getD q none).map N.faceIdx).getD 0 with
  | none => ([], [])
  | some q₀ =>
    let r' : TRow n := (r.1.rotate q₀, r.2.rotate q₀)
    ((List.range q₀).map (fun k => (r.1.rotate (k + 1), r.2.rotate (k + 1))) ++
        ((packMoves r'.2).scanl N.pauseMove r').tail,
      List.replicate q₀ true ++ List.replicate (packMoves r'.2).length false)

end Net

/-- C7, C9: one ring face `(0, 1, 2)`, of type I (`o = false`: vertex 0 inside, cut edges `(0, 1)`, `(0, 2)`) or O
(`o = true`: vertex 0 outside, cut edges `(2, 0)`, `(1, 0)`), its cut-edge bits growing from `(z₁, z₂)` to
`(z₁', z₂')`. The square between the old and the new local path covers the face once with sign `-1` iff its majority
changes, and not at all otherwise, for either diagonal `d`. -/
theorem strip_table : ∀ o z₁ z₂ z₁' z₂' d : Bool, (z₁ → z₁') → (z₂ → z₂') →
    let e₁ : Fin 3 × Fin 3 := if o then (2, 0) else (0, 1)
    let e₂ : Fin 3 × Fin 3 := if o then (1, 0) else (0, 2)
    let W := fun (e : Fin 3 × Fin 3) (z : Bool) => if z then e.2 else e.1
    let tris := squareTriangles (W e₁ z₁) (W e₂ z₂) (W e₂ z₂') (W e₁ z₁') d
    let maj := fun a b : Bool => if o then a || b else a && b
    (tris.map fun x => faceMatch x (0, 1, 2)).sum = (if maj z₁ z₂ ≠ maj z₁' z₂' then -1 else 0) ∧
      (tris.filter fun x => faceMatch x (0, 1, 2) ≠ 0).length = (if maj z₁ z₂ ≠ maj z₁' z₂' then 1 else 0) := by
  decide

/-- C10: the tube square `(a_k, a_{k+1}, x_{k+1}, x_k) = (0, 1, 2, 3)` cut `A–C` covers the O face `(2, 1, 0)` and the
I face `(0, 3, 2)` once each, with sign `-1`. -/
theorem tube_table :
    let tris := squareTriangles (0 : Fin 4) 1 2 3 false
    (tris.map fun x => faceMatch x (2, 1, 0)).sum = -1 ∧ (tris.map fun x => faceMatch x (0, 3, 2)).sum = -1 ∧
      (tris.filter fun x => faceMatch x (2, 1, 0) ≠ 0).length = 1 ∧
      (tris.filter fun x => faceMatch x (0, 3, 2) ≠ 0).length = 1 := by
  decide

/-- C10: cut `B–D'`, the tube square covers the O face zero times, counted with sign. -/
theorem tube_table_BD :
    let tris := squareTriangles (0 : Fin 4) 1 2 3 true
    (tris.map fun x => faceMatch x (2, 1, 0)).sum = 0 := by
  decide

/-- A triangle with a repeated vertex. -/
def Degen (x : Tri n) : Prop := x.1 = x.2.1 ∨ x.2.1 = x.2.2 ∨ x.2.2 = x.1

instance (x : Tri n) : Decidable (Degen x) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- C8: a forward rotation `r'_i = r_{i+1}` cut `B–D'`, a reversed rotation `r'_i = r_{i-1}` cut `A–C`, a square
whose top equals its bottom, and the two squares of a pause move `(a, a, b) ↦ (a, b, b)` (either diagonal) give only
degenerate triangles. -/
theorem transport_degen (a b e : Fin n) (d : Bool) :
    (∀ x ∈ squareTriangles a b e b true, Degen x) ∧ (∀ x ∈ squareTriangles b e b a false, Degen x) ∧
    (∀ x ∈ squareTriangles a b b a d, Degen x) ∧ (∀ x ∈ squareTriangles a a b a d, Degen x) ∧
    (∀ x ∈ squareTriangles a b b b d, Degen x) := by
  cases d <;> simp [squareTriangles, Degen]

end Chambers
