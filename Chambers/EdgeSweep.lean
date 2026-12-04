import Chambers.Net
import Mathlib.Data.ENat.Lattice

/-!
# Sweepouts by edge loops

A sweepout by edge loops of length `c` is a sequence of rows of `c` slots, constant at the start and at the end,
in which the vertex in each slot stays or moves to a neighbour from one row to the next. Two consecutive rows bound
a strip of `c` squares, each cut by a diagonal into two triangles; every triangle must go to a vertex, an edge or a
face, and the map must have degree `±1`: every face is covered with signed count `1`, or every face with `-1`.

The parameter space has the slot as `x` (cyclic) and the time as `y`; the triangles are counterclockwise there.
-/

namespace Chambers

variable {n : ℕ}

/-- How the triangle `(x, y, z)` meets the oriented face `(p, q, r)`: `1` if it is the face, `-1` if it is the
face reversed, `0` otherwise. -/
def faceMatch : Tri n → Tri n → ℤ
  | (x, y, z), (p, q, r) =>
    if (x, y, z) ∈ [(p, q, r), (q, r, p), (r, p, q)] then 1
    else if (x, y, z) ∈ [(p, r, q), (r, q, p), (q, p, r)] then -1
    else 0

namespace Net

variable (N : Net n)

/-- The triangle `(x, y, z)` goes to a vertex, an edge or a face: two corners equal and the third equal or adjacent
to them, or a face in either orientation. Three pairwise adjacent vertices that are not a face do not span. -/
def Spans (x y z : Fin n) : Prop :=
  (x = y ∧ N.Near y z) ∨ (y = z ∧ N.Near z x) ∨ (z = x ∧ N.Near x y) ∨ ∃ f ∈ N.faces, faceMatch (x, y, z) f ≠ 0

instance (x y z : Fin n) : Decidable (N.Spans x y z) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

end Net

/-- The cyclic successor on the slots: `next i = i + 1 mod c`. -/
def next {c : ℕ} (i : Fin c) : Fin c := ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- A row of `c` slots: consecutive slots, cyclically, hold the same vertex or adjacent ones. -/
def Net.IsRow (N : Net n) {c : ℕ} (r : Fin c → Fin n) : Prop := ∀ i, N.Near (r i) (r (next i))

instance (N : Net n) {c : ℕ} (r : Fin c → Fin n) : Decidable (N.IsRow r) := inferInstanceAs (Decidable (∀ _, _))

/-- Rows of `c` slots at the times `0, …, T`, and a diagonal for every square. -/
structure EdgeSweep (N : Net n) (c : ℕ) where
  /-- The number of steps. -/
  T : ℕ
  /-- The vertex in slot `i` at time `t`. -/
  row : Fin (T + 1) → Fin c → Fin n
  /-- The diagonal of the square at step `t` between slots `i` and `next i`: `false` for `A–C`, `true` for
  `B–D'`. -/
  diag : Fin T → Fin c → Bool

/-- The two triangles of the square `A = (i, t)`, `B = (i + 1, t)`, `C = (i + 1, t + 1)`, `D' = (i, t + 1)` of the
(slot, time) plane, cut by `A–C` (`d = false`) or by `B–D'` (`d = true`). All four triangles are counterclockwise. -/
def squareTriangles (A B C D' : Fin n) (d : Bool) : List (Tri n) :=
  if d then [(A, B, D'), (B, C, D')] else [(A, B, C), (A, C, D')]

namespace EdgeSweep

variable {N : Net n} {c : ℕ} (S : EdgeSweep N c)

/-- The triangles of the square at step `t`, slot `i`. -/
def square (t : Fin S.T) (i : Fin c) : List (Tri n) :=
  squareTriangles (S.row t.castSucc i) (S.row t.castSucc (next i)) (S.row t.succ (next i)) (S.row t.succ i)
    (S.diag t i)

/-- All `2cT` triangles, with repetitions. -/
def triangles : List (Tri n) :=
  (List.finRange S.T).flatMap fun t => (List.finRange c).flatMap fun i => S.square t i

theorem length_triangles : S.triangles.length = 2 * c * S.T := by
  have hsq : ∀ t i, (S.square t i).length = 2 := by
    intro t i
    unfold square squareTriangles
    split <;> rfl
  simp only [triangles, List.length_flatMap, hsq, List.map_const', List.length_finRange, List.sum_replicate,
    smul_eq_mul]
  ac_rfl

/-- Every row is a row, the first and last rows are constant, every slot stays or moves to a neighbour, and every
triangle spans. -/
def ValidFamily : Prop :=
  (∀ t, N.IsRow (S.row t)) ∧
    (∀ i j, S.row 0 i = S.row 0 j) ∧
    (∀ i j, S.row (Fin.last S.T) i = S.row (Fin.last S.T) j) ∧
    (∀ (t : Fin S.T) i, N.Near (S.row t.castSucc i) (S.row t.succ i)) ∧
    ∀ x ∈ S.triangles, N.Spans x.1 x.2.1 x.2.2

/-- The signed number of triangles on the face `f`. -/
def signedCount (f : Tri n) : ℤ := (S.triangles.map (faceMatch · f)).sum

/-- The number of triangles on the face `f`, either orientation. -/
def coverCount (f : Tri n) : ℕ := (S.triangles.filter fun x => faceMatch x f ≠ 0).length

/-- Degree one: signed count `1` on every face, or `-1` on every face. -/
def DegreeOne : Prop := (∀ f ∈ N.faces, S.signedCount f = 1) ∨ (∀ f ∈ N.faces, S.signedCount f = -1)

/-- A sweepout by edge loops of length `c`. -/
def IsSweep : Prop := S.ValidFamily ∧ S.DegreeOne

/-- A fold-free sweepout: a sweepout covering every face exactly once. -/
def FoldFree : Prop := S.IsSweep ∧ ∀ f ∈ N.faces, S.coverCount f = 1

instance : Decidable S.ValidFamily := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

instance : Decidable S.DegreeOne := inferInstanceAs (Decidable (_ ∨ _))

instance : Decidable S.IsSweep := inferInstanceAs (Decidable (_ ∧ _))

instance : Decidable S.FoldFree := inferInstanceAs (Decidable (_ ∧ _))

end EdgeSweep

/-- The discrete circumference: the least length of a sweepout by edge loops (`⊤` if there is none). -/
noncomputable def cDisc (N : Net n) : ℕ∞ := ⨅ (c : ℕ) (_ : ∃ S : EdgeSweep N c, S.IsSweep), (c : ℕ∞)

/-- The least length of a fold-free sweepout (`⊤` if there is none). -/
noncomputable def cFF (N : Net n) : ℕ∞ := ⨅ (c : ℕ) (_ : ∃ S : EdgeSweep N c, S.FoldFree), (c : ℕ∞)

theorem cDisc_le_cFF (N : Net n) : cDisc N ≤ cFF N :=
  le_iInf₂ fun c ⟨S, hS⟩ => iInf₂_le c ⟨S, hS.1⟩

/-! ## Rows of at most one slot cover no face -/

/-- A triangle with two equal corners does not match a face with distinct vertices. -/
theorem faceMatch_eq_zero_of_degenerate {x y z : Fin n} {f : Tri n}
    (hf : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) (h : x = y ∨ y = z ∨ z = x) : faceMatch (x, y, z) f = 0 := by
  obtain ⟨p, q, r⟩ := f
  obtain ⟨hpq, hqr, hrp⟩ := hf
  simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  rcases h with rfl | rfl | rfl <;> grind

theorem next_eq_self_of_le_one {c : ℕ} (hc : c ≤ 1) (i : Fin c) : next i = i := by
  obtain rfl : c = 1 := by have := i.isLt; omega
  exact Subsingleton.elim _ _

namespace EdgeSweep

variable {N : Net n} {c : ℕ} (S : EdgeSweep N c)

theorem degenerate_of_le_one (hc : c ≤ 1) : ∀ x ∈ S.triangles, x.1 = x.2.1 ∨ x.2.1 = x.2.2 ∨ x.2.2 = x.1 := by
  intro x hx
  simp only [triangles, List.mem_flatMap, List.mem_finRange, true_and] at hx
  obtain ⟨t, i, hx⟩ := hx
  simp only [square, squareTriangles, next_eq_self_of_le_one hc] at hx
  split at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with rfl | rfl <;> simp

/-- Rows of 0 or 1 slot cover no face. -/
theorem coverCount_eq_zero_of_le_one (hc : c ≤ 1) {f : Tri n} (hf : f ∈ N.faces) : S.coverCount f = 0 := by
  rw [coverCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro x hx
  obtain ⟨a, b, d⟩ := x
  simpa using faceMatch_eq_zero_of_degenerate (N.distinct f hf) (S.degenerate_of_le_one hc _ hx)

theorem signedCount_eq_zero_of_le_one (hc : c ≤ 1) {f : Tri n} (hf : f ∈ N.faces) : S.signedCount f = 0 := by
  rw [signedCount, List.sum_eq_zero]
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  obtain ⟨a, b, d⟩ := x
  exact faceMatch_eq_zero_of_degenerate (N.distinct f hf) (S.degenerate_of_le_one hc _ hx)

end EdgeSweep

theorem Net.faces_ne_nil (N : Net n) : N.faces ≠ [] := by
  intro h
  obtain ⟨v⟩ := N.connected.nonempty
  have := (N.link v).1
  simp [linkOf, h] at this

theorem two_le_cDisc (N : Net n) : 2 ≤ cDisc N := by
  refine le_iInf₂ fun c ⟨S, hS⟩ => ?_
  by_contra hlt
  have hc : c ≤ 1 := by
    have : (c : ℕ∞) < 2 := not_le.mp hlt
    have : c < 2 := by exact_mod_cast this
    omega
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ N.faces_ne_nil
  have h0 := S.signedCount_eq_zero_of_le_one hc hf
  rcases hS.2 with h | h <;> simp [h f hf] at h0

end Chambers
