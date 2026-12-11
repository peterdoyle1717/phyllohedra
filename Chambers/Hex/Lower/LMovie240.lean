import Chambers.Hex.Lower.LevelP239
import Chambers.Hex.Lower.Grid239
import Chambers.Hex.Sweepout

/-!
# Labelled movies: states, `LStep`, `LMovie`; the statement of Theorem Q'

* `LEnt`, `LState`, `LState.Ok`, `LStep`, `LMovie`: polygons with labels and a winding, and their moves.
* `LMovie.toPMovie`: the PMovie under an LMovie (PROVED).
* `StmtQ'`: a sweepout by curves shorter than `m` gives a labelled movie of short polygons (proved in `EqualTargetSol242`).
-/

local notation "I" => unitInterval

open scoped ENNReal

namespace Chambers.Lat

variable {n : ℕ}

open Chambers.Net

/-- A labelled entry: an entry of a polygon (a point and a face) and a vertex, its label. -/
abbrev LEnt (n : ℕ) := PEnt n × Fin n

/-- A state: a face `F`, a list of labelled entries, and a count `Q`. -/
abbrev LState (n : ℕ) := Tri n × List (LEnt n) × (Tri n → ℤ)

/-- The polygon of a state. -/
def LState.poly (a : LState n) : Tri n × List (PEnt n) := (a.1, a.2.1.map Prod.fst)

/-- The row of the labels. -/
def labRow (P : List (LEnt n)) : Fin P.length → Fin n := fun i => (P.get i).2

/-- A state with `IsPoly`, every label of positive weight at its point, and `Q` a winding of the row of labels. -/
structure LState.Ok (N : Net n) (k : ℕ) (a : LState n) : Prop where
  poly : IsPoly N k a.1 (a.2.1.map Prod.fst)
  label : ∀ e ∈ a.2.1, 0 < e.1.1 e.2
  winding : N.IsWinding (labRow a.2.1) a.2.2

/-- Constant labels. -/
def ConstLab (P : List (LEnt n)) : Prop := ∀ e ∈ P, ∀ e' ∈ P, e.2 = e'.2

/-- A step of a labelled movie, as `PStep`: a rotation (`Q' = Q`), an edge move at `u v` (`Q' f = Q f` on every
face not holding both `u` and `v`), a vertex move at `z` (`Q' f = Q f` on every face not at `z`). -/
inductive LStep (N : Net n) (k ρ : ℕ) : Option (Fin n) → LState n → LState n → Prop
  | rot (F : Tri n) (e : LEnt n) (P : List (LEnt n)) (Q : Tri n → ℤ) :
      LStep N k ρ none (F, e :: P, Q) (e.1.2, P ++ [e], Q)
  | edge (F : Tri n) (A B B' C : List (LEnt n)) (Q Q' : Tri n → ℤ) (u v : Fin n)
      (hface : lastF (lastF F (A.map Prod.fst)) (B.map Prod.fst) =
        lastF (lastF F (A.map Prod.fst)) (B'.map Prod.fst))
      (huv : u ≠ v) (hB : ∀ e ∈ B ++ B', 0 < e.1.1 u ∧ 0 < e.1.1 v)
      (hQ : ∀ f ∈ N.faces, ¬ (u ∈ f.verts ∧ v ∈ f.verts) → Q' f = Q f) :
      LStep N k ρ none (F, A ++ B ++ C, Q) (F, A ++ B' ++ C, Q')
  | vertex (F : Tri n) (A B B' C : List (LEnt n)) (Q Q' : Tri n → ℤ) (z : Fin n)
      (hface : lastF (lastF F (A.map Prod.fst)) (B.map Prod.fst) =
        lastF (lastF F (A.map Prod.fst)) (B'.map Prod.fst))
      (hB : ∀ e ∈ B ++ B', k - ρ ≤ e.1.1 z)
      (hQ : ∀ f ∈ N.faces, z ∉ f.verts → Q' f = Q f) :
      LStep N k ρ (some z) (F, A ++ B ++ C, Q) (F, A ++ B' ++ C, Q')

/-- A labelled movie: from empty word, constant labels and `Q = 0` to empty word, constant labels and `Q = s` on
every face, `s = 1` or `s = -1`. -/
structure LMovie (N : Net n) (k ρ : ℕ) where
  T : ℕ
  w : ℕ → LState n
  kind : ℕ → Option (Fin n)
  ok : ∀ t ≤ T, (w t).Ok N k
  step : ∀ t < T, LStep N k ρ (kind t) (w t) (w (t + 1))
  start : wordP N.faces k (w 0).1 ((w 0).2.1.map Prod.fst) = []
  startLab : ConstLab (w 0).2.1
  startQ : ∀ f ∈ N.faces, (w 0).2.2 f = 0
  sgn : ℤ
  sgn_eq : sgn = 1 ∨ sgn = -1
  stop : wordP N.faces k (w T).1 ((w T).2.1.map Prod.fst) = []
  stopLab : ConstLab (w T).2.1
  stopQ : ∀ f ∈ N.faces, (w T).2.2 f = sgn

theorem LStep.toPStep {N : Net n} {k ρ : ℕ} {κ : Option (Fin n)} {a b : LState n} (h : LStep N k ρ κ a b) :
    PStep k ρ κ a.poly b.poly := by
  cases h with
  | rot F e P Q =>
    simpa [LState.poly] using PStep.rot (k := k) (ρ := ρ) F e.1 (P.map Prod.fst)
  | edge F A B B' C Q Q' u v hface huv hB =>
    simpa [LState.poly, List.map_append] using
      PStep.edge (k := k) (ρ := ρ) F (A.map Prod.fst) (B.map Prod.fst) (B'.map Prod.fst) (C.map Prod.fst) u v
        hface huv (by
          intro e he
          simp only [List.mem_append, List.mem_map] at he
          rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
          · exact hB e' (List.mem_append_left _ he')
          · exact hB e' (List.mem_append_right _ he'))
  | vertex F A B B' C Q Q' z hface hB =>
    simpa [LState.poly, List.map_append] using
      PStep.vertex (k := k) (ρ := ρ) F (A.map Prod.fst) (B.map Prod.fst) (B'.map Prod.fst) (C.map Prod.fst) z
        hface (by
          intro e he
          simp only [List.mem_append, List.mem_map] at he
          rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
          · exact hB e' (List.mem_append_left _ he')
          · exact hB e' (List.mem_append_right _ he'))

/-- **The PMovie under an LMovie.** -/
def LMovie.toPMovie {N : Net n} {k ρ : ℕ} (M : LMovie N k ρ) : PMovie N k ρ where
  T := M.T
  w t := (M.w t).poly
  kind := M.kind
  poly t ht := (M.ok t ht).poly
  step t ht := (M.step t ht).toPStep
  start := M.start
  stop := M.stop

/-- **Theorem Q', as a statement**: a hex sweepout with every curve shorter than `m` gives `k`,
`ρ` and an LMovie with every polygon of `l1` length below `2 (k - 2ρ) m`. -/
def StmtQ' (N : Net n) : Prop :=
  ∀ (S : HexSweepout N) (m : ℕ), S.maxLen < m → ∃ k ρ : ℕ, 1 ≤ ρ ∧ 2 * ρ < k ∧
    ∃ M : LMovie N k ρ, ∀ t ≤ M.T, lenP ((M.w t).2.1.map Prod.fst) < 2 * ((k - 2 * ρ : ℕ) : ℤ) * m

end Chambers.Lat
