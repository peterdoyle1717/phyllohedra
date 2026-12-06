import Chambers.CellHomology
import Chambers.Cap
import Chambers.Trim
import Chambers.Strips
import Mathlib.Tactic.DeriveFintype

namespace Chambers

variable {n : ℕ}

/-- Vertices of `X`: the grid and the two poles. -/
inductive DV (T c : ℕ) where
  | grid (t : Fin (T + 1)) (i : Fin c)
  | lo
  | hi
  deriving DecidableEq, Repr, Fintype

/-- Edge keys of `X`, distinct even when two edges have the same ends (`c = 2`). -/
inductive DE (T c : ℕ) where
  | H (t : Fin (T + 1)) (i : Fin c)
  | V (t : Fin T) (i : Fin c)
  | Dg (t : Fin T) (i : Fin c)
  | L (i : Fin c)
  | U (i : Fin c)
  deriving DecidableEq, Repr, Fintype

/-- Triangles of `X`: two halves of each square, and the two cap fans. -/
inductive DT (T c : ℕ) where
  | sq (t : Fin T) (i : Fin c) (h : Bool)
  | lo (i : Fin c)
  | hi (i : Fin c)
  deriving DecidableEq, Repr, Fintype

/-- Whether an edge key is horizontal (an edge of a row). -/
def DE.isH {T c : ℕ} : DE T c → Bool
  | .H _ _ => true
  | _ => false

namespace EdgeSweep

variable {N : Net n} {c : ℕ} (S : EdgeSweep N c)

open Matrix

/-- Every vertex of `X`, each once. -/
def allDV : List (DV S.T c) :=
  ((List.finRange (S.T + 1)).flatMap fun t => (List.finRange c).map (DV.grid t)) ++ [DV.lo, DV.hi]

/-- Every edge key of `X`, each once. -/
def allDE : List (DE S.T c) :=
  ((List.finRange (S.T + 1)).flatMap fun t => (List.finRange c).map (DE.H t)) ++
    ((List.finRange S.T).flatMap fun t => (List.finRange c).flatMap fun i => [DE.V t i, DE.Dg t i]) ++
      ((List.finRange c).flatMap fun i => [DE.L i, DE.U i])

/-- Every triangle of `X`, each once. -/
def allDT : List (DT S.T c) :=
  ((List.finRange S.T).flatMap fun t => (List.finRange c).flatMap fun i => [DT.sq t i false, DT.sq t i true]) ++
    ((List.finRange c).flatMap fun i => [DT.lo i, DT.hi i])

/-- Corners and sides of a triangle, side `j` joining corners `j` and `j + 1`, as `squareTriangles` orders them. -/
def cell (τ : DT S.T c) : (DV S.T c × DV S.T c × DV S.T c) × (DE S.T c × DE S.T c × DE S.T c) :=
  match τ with
  | .sq t i h =>
    let A := DV.grid t.castSucc i
    let B := DV.grid t.castSucc (next i)
    let C := DV.grid t.succ (next i)
    let D := DV.grid t.succ i
    match S.diag t i, h with
    | false, false => ((A, B, C), (.H t.castSucc i, .V t (next i), .Dg t i))
    | false, true => ((A, C, D), (.Dg t i, .H t.succ i, .V t i))
    | true, false => ((A, B, D), (.H t.castSucc i, .Dg t i, .V t i))
    | true, true => ((B, C, D), (.V t (next i), .H t.succ i, .Dg t i))
  | .lo i => ((.lo, .grid 0 (next i), .grid 0 i), (.L (next i), .H 0 i, .L i))
  | .hi i => ((.hi, .grid (Fin.last _) i, .grid (Fin.last _) (next i)), (.U i, .H (Fin.last _) i, .U (next i)))

/-- The three corners of a triangle, in the order of `cell`. -/
def corners (τ : DT S.T c) : List (DV S.T c) := let v := (S.cell τ).1; [v.1, v.2.1, v.2.2]

/-- The three sides of a triangle, in the order of `cell`. -/
def sides (τ : DT S.T c) : List (DE S.T c) := let e := (S.cell τ).2; [e.1, e.2.1, e.2.2]

/-- The ends of an edge key. -/
def ends (e : DE S.T c) : DV S.T c × DV S.T c :=
  match e with
  | .H t i => (.grid t i, .grid t (next i))
  | .V t i => (.grid t.castSucc i, .grid t.succ i)
  | .Dg t i => if S.diag t i then (.grid t.castSucc (next i), .grid t.succ i) else (.grid t.castSucc i, .grid t.succ (next i))
  | .L i => (.lo, .grid 0 i)
  | .U i => (.hi, .grid (Fin.last _) i)

/-- `X` as a cell complex. -/
def cx : Cx (DV S.T c) (DE S.T c) (DT S.T c) where
  ends := S.ends
  sides τ := (S.sides τ).toFinset

/-- B1 (Sol `bounds`). -/
theorem bounds (hS : S.FoldFree) : 2 ≤ c ∧ 0 < S.T := by
  refine ⟨?_, hS.1.T_pos⟩
  by_contra h
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ N.faces_ne_nil
  have h1 := hS.2 f hf
  rw [S.coverCount_eq_zero_of_le_one (by omega) hf] at h1
  exact absurd h1 (by decide)

theorem scC_next_val (i : Fin c) : (next i).val = if i.val + 1 = c then 0 else i.val + 1 := by
  show (i.val + 1) % c = _
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by have := i.isLt; omega)

theorem scC_next_injective : Function.Injective (next : Fin c → Fin c) := by
  intro i j h
  have h' := congrArg Fin.val h
  rw [scC_next_val, scC_next_val] at h'
  apply Fin.ext
  have := i.isLt
  have := j.isLt
  split_ifs at h' <;> omega

theorem scC_next_ne (hc : 2 ≤ c) (i : Fin c) : next i ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  rw [scC_next_val] at h'
  have := i.isLt
  split_ifs at h' <;> omega

theorem scC_exists_next_eq (j : Fin c) : ∃ p, next p = j :=
  Finite.injective_iff_surjective.mp scC_next_injective j

theorem scC_mem_sides_sq (e : DE S.T c) (t : Fin S.T) (i : Fin c) (h : Bool) :
    e ∈ S.sides (.sq t i h) ↔
      e = (if h then DE.H t.succ i else DE.H t.castSucc i) ∨ e = DE.Dg t i ∨
        e = (if h = S.diag t i then DE.V t (next i) else DE.V t i) := by
  cases h <;> cases hd : S.diag t i <;> simp [sides, cell, hd] <;> tauto

theorem scC_mem_sides_lo (e : DE S.T c) (i : Fin c) :
    e ∈ S.sides (.lo i) ↔ e = DE.L (next i) ∨ e = DE.H 0 i ∨ e = DE.L i := by
  simp [sides, cell]

theorem scC_mem_sides_hi (e : DE S.T c) (i : Fin c) :
    e ∈ S.sides (.hi i) ↔ e = DE.U i ∨ e = DE.H (Fin.last _) i ∨ e = DE.U (next i) := by
  simp [sides, cell]

theorem scC_H_mem (u : Fin (S.T + 1)) (j : Fin c) :
    ∃ τ₁ τ₂ : DT S.T c, τ₁ ≠ τ₂ ∧ ∀ τ, DE.H u j ∈ S.sides τ ↔ τ = τ₁ ∨ τ = τ₂ := by
  have hu := u.isLt
  rcases Nat.eq_zero_or_pos (u : ℕ) with h0 | h0 <;>
    rcases Nat.lt_or_ge (u : ℕ) S.T with hT | hT
  · refine ⟨.lo j, .sq ⟨u, hT⟩ j false, by simp, fun τ => ?_⟩
    cases τ with
    | sq t i h =>
      rw [scC_mem_sides_sq]
      cases h <;> cases S.diag t i <;>
        simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_or, or_false, DE.H.injEq, DT.sq.injEq,
          Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Bool.true_eq_false, and_true, and_false] <;>
        (constructor <;> intro hh <;> first | omega | exact hh.elim)
    | lo i =>
      rw [scC_mem_sides_lo]
      simp only [reduceCtorEq, false_or, or_false, DE.H.injEq, DT.lo.injEq, Fin.ext_iff, Fin.val_zero]
      constructor <;> intro hh <;> omega
    | hi i =>
      rw [scC_mem_sides_hi]
      simp only [reduceCtorEq, false_or, or_false, DE.H.injEq, Fin.ext_iff, Fin.val_last]
      constructor <;> intro hh <;> first | omega | exact hh.elim
  · refine ⟨.lo j, .hi j, by simp, fun τ => ?_⟩
    cases τ with
    | sq t i h =>
      rw [scC_mem_sides_sq]
      cases h <;> cases S.diag t i <;>
        simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, or_false, DE.H.injEq,
          Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Bool.true_eq_false] <;>
        (constructor <;> intro hh <;> first | omega | exact hh.elim)
    | lo i =>
      rw [scC_mem_sides_lo]
      simp only [reduceCtorEq, false_or, or_false, DE.H.injEq, DT.lo.injEq, Fin.ext_iff, Fin.val_zero]
      constructor <;> intro hh <;> omega
    | hi i =>
      rw [scC_mem_sides_hi]
      simp only [reduceCtorEq, false_or, or_false, DE.H.injEq, DT.hi.injEq, Fin.ext_iff, Fin.val_last]
      constructor <;> intro hh <;> omega
  · refine ⟨.sq ⟨u - 1, by omega⟩ j true, .sq ⟨u, hT⟩ j false, by simp, fun τ => ?_⟩
    cases τ with
    | sq t i h =>
      rw [scC_mem_sides_sq]
      cases h <;> cases S.diag t i <;>
        simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_or, or_false, DE.H.injEq, DT.sq.injEq,
          Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Bool.true_eq_false, and_true, and_false] <;>
        (constructor <;> intro hh <;> omega)
    | lo i =>
      rw [scC_mem_sides_lo]
      simp only [reduceCtorEq, false_or, or_false, DE.H.injEq, Fin.ext_iff, Fin.val_zero]
      constructor <;> intro hh <;> first | omega | exact hh.elim
    | hi i =>
      rw [scC_mem_sides_hi]
      simp only [reduceCtorEq, false_or, or_false, DE.H.injEq, Fin.ext_iff, Fin.val_last]
      constructor <;> intro hh <;> first | omega | exact hh.elim
  · refine ⟨.sq ⟨u - 1, by omega⟩ j true, .hi j, by simp, fun τ => ?_⟩
    cases τ with
    | sq t i h =>
      rw [scC_mem_sides_sq]
      cases h <;> cases S.diag t i <;>
        simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, or_false, DE.H.injEq, DT.sq.injEq,
          Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Bool.true_eq_false, and_true, and_false] <;>
        (constructor <;> intro hh <;> first | omega | exact hh.elim)
    | lo i =>
      rw [scC_mem_sides_lo]
      simp only [reduceCtorEq, false_or, or_false, DE.H.injEq, Fin.ext_iff, Fin.val_zero]
      constructor <;> intro hh <;> first | omega | exact hh.elim
    | hi i =>
      rw [scC_mem_sides_hi]
      simp only [reduceCtorEq, false_or, or_false, DE.H.injEq, DT.hi.injEq, Fin.ext_iff, Fin.val_last]
      constructor <;> intro hh <;> omega

theorem scC_V_mem (hc : 2 ≤ c) (u : Fin S.T) {j p : Fin c} (hp : next p = j) (τ : DT S.T c) :
    DE.V u j ∈ S.sides τ ↔ τ = .sq u j (!S.diag u j) ∨ τ = .sq u p (S.diag u p) := by
  have hinj := @scC_next_injective c
  have hne := scC_next_ne hc
  cases τ with
  | sq t i h =>
    rw [scC_mem_sides_sq]
    cases h <;> cases hd : S.diag t i <;> simp <;> grind
  | lo i => simp [scC_mem_sides_lo]
  | hi i => simp [scC_mem_sides_hi]

theorem scC_Dg_mem (u : Fin S.T) (j : Fin c) (τ : DT S.T c) :
    DE.Dg u j ∈ S.sides τ ↔ τ = .sq u j false ∨ τ = .sq u j true := by
  cases τ with
  | sq t i h =>
    rw [scC_mem_sides_sq]
    cases h <;> cases hd : S.diag t i <;> simp <;> grind
  | lo i => simp [scC_mem_sides_lo]
  | hi i => simp [scC_mem_sides_hi]

theorem scC_L_mem {j p : Fin c} (hp : next p = j) (τ : DT S.T c) :
    DE.L j ∈ S.sides τ ↔ τ = .lo j ∨ τ = .lo p := by
  have hinj := @scC_next_injective c
  cases τ with
  | sq t i h =>
    rw [scC_mem_sides_sq]
    cases h <;> cases hd : S.diag t i <;> simp
  | lo i => rw [scC_mem_sides_lo]; simp; grind
  | hi i => simp [scC_mem_sides_hi]

theorem scC_U_mem {j p : Fin c} (hp : next p = j) (τ : DT S.T c) :
    DE.U j ∈ S.sides τ ↔ τ = .hi j ∨ τ = .hi p := by
  have hinj := @scC_next_injective c
  cases τ with
  | sq t i h =>
    rw [scC_mem_sides_sq]
    cases h <;> cases hd : S.diag t i <;> simp
  | lo i => simp [scC_mem_sides_lo]
  | hi i => rw [scC_mem_sides_hi]; simp; grind

theorem scC_two_faces (hc : 2 ≤ c) (e : DE S.T c) :
    (Finset.univ.filter fun f => e ∈ S.cx.sides f).card = 2 := by
  have key : ∃ τ₁ τ₂ : DT S.T c, τ₁ ≠ τ₂ ∧ ∀ τ, e ∈ S.sides τ ↔ τ = τ₁ ∨ τ = τ₂ := by
    cases e with
    | H u j => exact S.scC_H_mem u j
    | V u j =>
      obtain ⟨p, hp⟩ := scC_exists_next_eq j
      refine ⟨_, _, ?_, S.scC_V_mem hc u hp⟩
      intro h
      simp only [DT.sq.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact scC_next_ne hc _ hp
    | Dg u j => exact ⟨_, _, by simp, S.scC_Dg_mem u j⟩
    | L j =>
      obtain ⟨p, hp⟩ := scC_exists_next_eq j
      refine ⟨_, _, ?_, S.scC_L_mem hp⟩
      intro h
      simp only [DT.lo.injEq] at h
      subst h
      exact scC_next_ne hc _ hp
    | U j =>
      obtain ⟨p, hp⟩ := scC_exists_next_eq j
      refine ⟨_, _, ?_, S.scC_U_mem hp⟩
      intro h
      simp only [DT.hi.injEq] at h
      subst h
      exact scC_next_ne hc _ hp
  obtain ⟨τ₁, τ₂, hne, h⟩ := key
  rw [Finset.card_eq_two]
  refine ⟨τ₁, τ₂, hne, ?_⟩
  ext τ
  simp [cx, h]

/-- Side `j` of a triangle joins its corners `j` and `j + 1`, in either order. -/
theorem scC_ends_sides (τ : DT S.T c) :
    ((S.ends (S.cell τ).2.1 = ((S.cell τ).1.1, (S.cell τ).1.2.1)) ∨ (S.ends (S.cell τ).2.1 = ((S.cell τ).1.2.1, (S.cell τ).1.1))) ∧
    ((S.ends (S.cell τ).2.2.1 = ((S.cell τ).1.2.1, (S.cell τ).1.2.2)) ∨ (S.ends (S.cell τ).2.2.1 = ((S.cell τ).1.2.2, (S.cell τ).1.2.1))) ∧
    ((S.ends (S.cell τ).2.2.2 = ((S.cell τ).1.2.2, (S.cell τ).1.1)) ∨ (S.ends (S.cell τ).2.2.2 = ((S.cell τ).1.1, (S.cell τ).1.2.2))) := by
  cases τ with
  | sq t i h =>
    cases hd : S.diag t i <;> cases h <;> simp [cell, ends, hd]
  | lo i => simp [cell, ends]
  | hi i => simp [cell, ends]

theorem scC_corners_ne (hc : 2 ≤ c) (τ : DT S.T c) :
    (S.cell τ).1.1 ≠ (S.cell τ).1.2.1 ∧ (S.cell τ).1.2.1 ≠ (S.cell τ).1.2.2 ∧ (S.cell τ).1.2.2 ≠ (S.cell τ).1.1 := by
  have h1 := scC_next_ne hc
  cases τ with
  | sq t i h =>
    have h2 : t.castSucc ≠ t.succ := Fin.castSucc_lt_succ.ne
    cases hd : S.diag t i <;> cases h <;> simp [cell, hd, h1, h2, h2.symm, (h1 i).symm]
  | lo i => simp [cell, h1]
  | hi i => simp [cell, (h1 i).symm]

theorem scC_sides_nodup (hc : 2 ≤ c) (τ : DT S.T c) : (S.sides τ).Nodup := by
  have h1 := scC_next_ne hc
  cases τ with
  | sq t i h => cases hd : S.diag t i <;> cases h <;> simp [sides, cell, hd]
  | lo i => simp [sides, cell, h1]
  | hi i => simp [sides, cell, (h1 i).symm]

theorem scC_tri_sum {α β : Type} [DecidableEq α] {a b d : α} (hab : a ≠ b) (hbd : b ≠ d) (hda : d ≠ a)
    (g : β → α × α) {x y z : β} (hx : g x = (a, b) ∨ g x = (b, a)) (hy : g y = (b, d) ∨ g y = (d, b))
    (hz : g z = (d, a) ∨ g z = (a, d)) (v : α) :
    ([x, y, z].map fun e => if v = (g e).1 ∨ v = (g e).2 then (1 : ZMod 2) else 0).sum = 0 := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
    simp only [hx, hy, hz] <;>
    by_cases hva : v = a <;> by_cases hvb : v = b <;> by_cases hvd : v = d <;> simp_all <;> decide

theorem scC_boundary (hc : 2 ≤ c) : S.cx.d1 * S.cx.d2 = 0 := by
  ext v τ
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp only [Cx.d1, Cx.d2, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  show ∑ e ∈ (S.sides τ).toFinset, _ = 0
  rw [List.sum_toFinset _ (S.scC_sides_nodup hc τ)]
  obtain ⟨h1, h2, h3⟩ := S.scC_ends_sides τ
  obtain ⟨n1, n2, n3⟩ := S.scC_corners_ne hc τ
  exact scC_tri_sum n1 n2 n3 S.ends h1 h2 h3 v

theorem scC_connected (hc : 2 ≤ c) (u w : DV S.T c) :
    Relation.ReflTransGen (fun a b => ∃ e, S.cx.ends e = (a, b) ∨ S.cx.ends e = (b, a)) u w := by
  have hsymm : Symmetric (fun a b : DV S.T c => ∃ e, S.cx.ends e = (a, b) ∨ S.cx.ends e = (b, a)) :=
    fun _ _ ⟨e, he⟩ => ⟨e, he.symm⟩
  have hgrid : ∀ (t : Fin (S.T + 1)) (i : Fin c), Relation.ReflTransGen
      (fun a b => ∃ e, S.cx.ends e = (a, b) ∨ S.cx.ends e = (b, a)) DV.lo (DV.grid t i) := by
    intro t i
    induction t using Fin.induction with
    | zero => exact Relation.ReflTransGen.single ⟨DE.L i, Or.inl rfl⟩
    | succ k ih => exact ih.tail ⟨DE.V k i, Or.inl rfl⟩
  have hR : ∀ u : DV S.T c, Relation.ReflTransGen
      (fun a b => ∃ e, S.cx.ends e = (a, b) ∨ S.cx.ends e = (b, a)) DV.lo u := by
    intro u
    cases u with
    | grid t i => exact hgrid t i
    | lo => exact Relation.ReflTransGen.refl
    | hi => exact (hgrid (Fin.last _) ⟨0, by omega⟩).tail ⟨DE.U ⟨0, by omega⟩, Or.inr rfl⟩
  exact (Relation.ReflTransGen.symmetric hsymm (hR u)).trans (hR w)

theorem scC_ends_ne (hc : 2 ≤ c) (e : DE S.T c) : (S.cx.ends e).1 ≠ (S.cx.ends e).2 := by
  have h1 := scC_next_ne hc
  show (S.ends e).1 ≠ (S.ends e).2
  cases e with
  | H t i => simp [ends, (h1 i).symm]
  | V t i =>
    have h2 : t.castSucc ≠ t.succ := Fin.castSucc_lt_succ.ne
    simp [ends, h2]
  | Dg t i =>
    have h2 : t.castSucc ≠ t.succ := Fin.castSucc_lt_succ.ne
    cases hd : S.diag t i <;> simp [ends, hd, h2]
  | L i => simp [ends]
  | U i => simp [ends]

theorem scC_H_lo (i : Fin c) : DE.H 0 i ∈ S.cx.sides (.lo i) := by
  show _ ∈ (S.sides _).toFinset
  rw [List.mem_toFinset, scC_mem_sides_lo]
  simp

theorem scC_H_hi (i : Fin c) : DE.H (Fin.last _) i ∈ S.cx.sides (.hi i) := by
  show _ ∈ (S.sides _).toFinset
  rw [List.mem_toFinset, scC_mem_sides_hi]
  simp

theorem scC_H_bot (t : Fin S.T) (i : Fin c) : DE.H t.castSucc i ∈ S.cx.sides (.sq t i false) := by
  show _ ∈ (S.sides _).toFinset
  rw [List.mem_toFinset, scC_mem_sides_sq]
  simp

theorem scC_H_top (t : Fin S.T) (i : Fin c) : DE.H t.succ i ∈ S.cx.sides (.sq t i true) := by
  show _ ∈ (S.sides _).toFinset
  rw [List.mem_toFinset, scC_mem_sides_sq]
  simp

theorem scC_Dg_sq (t : Fin S.T) (i : Fin c) (h : Bool) : DE.Dg t i ∈ S.cx.sides (.sq t i h) := by
  show _ ∈ (S.sides _).toFinset
  rw [List.mem_toFinset, scC_mem_sides_sq]
  simp

theorem scC_L_lo (i : Fin c) : DE.L i ∈ S.cx.sides (.lo i) := by
  show _ ∈ (S.sides _).toFinset
  rw [List.mem_toFinset, scC_mem_sides_lo]
  simp

theorem scC_L_lo_next (i : Fin c) : DE.L (next i) ∈ S.cx.sides (.lo i) := by
  show _ ∈ (S.sides _).toFinset
  rw [List.mem_toFinset, scC_mem_sides_lo]
  simp

theorem scC_dual_connected (hc : 2 ≤ c) (f g : DT S.T c) :
    Relation.ReflTransGen (fun f g => ∃ e, e ∈ S.cx.sides f ∧ e ∈ S.cx.sides g) f g := by
  have hsymm : Symmetric (fun f g : DT S.T c => ∃ e, e ∈ S.cx.sides f ∧ e ∈ S.cx.sides g) :=
    fun _ _ ⟨e, h1, h2⟩ => ⟨e, h2, h1⟩
  have h0 : 0 < c := by omega
  have hlo : ∀ k (hk : k < c), Relation.ReflTransGen
      (fun f g : DT S.T c => ∃ e, e ∈ S.cx.sides f ∧ e ∈ S.cx.sides g) (DT.lo ⟨0, h0⟩) (DT.lo ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => intro hk; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      have hn : next (⟨k, by omega⟩ : Fin c) = ⟨k + 1, hk⟩ :=
        Fin.ext (by rw [scC_next_val, if_neg (by show ¬ k + 1 = c; omega)])
      refine (ih (by omega)).tail ⟨DE.L ⟨k + 1, hk⟩, ?_, S.scC_L_lo _⟩
      rw [← hn]
      exact S.scC_L_lo_next _
  have hsq : ∀ (i : Fin c) k (hk : k < S.T) (h : Bool), Relation.ReflTransGen
      (fun f g : DT S.T c => ∃ e, e ∈ S.cx.sides f ∧ e ∈ S.cx.sides g) (DT.lo i) (DT.sq ⟨k, hk⟩ i h) := by
    intro i k
    induction k with
    | zero =>
      intro hk h
      have hf : Relation.ReflTransGen (fun f g : DT S.T c => ∃ e, e ∈ S.cx.sides f ∧ e ∈ S.cx.sides g)
          (DT.lo i) (DT.sq ⟨0, hk⟩ i false) := by
        refine Relation.ReflTransGen.single ⟨DE.H 0 i, S.scC_H_lo i, ?_⟩
        have he : (0 : Fin (S.T + 1)) = (⟨0, hk⟩ : Fin S.T).castSucc := Fin.ext (by simp)
        rw [he]
        exact S.scC_H_bot _ i
      cases h with
      | false => exact hf
      | true => exact hf.tail ⟨DE.Dg ⟨0, hk⟩ i, S.scC_Dg_sq _ i false, S.scC_Dg_sq _ i true⟩
    | succ k ih =>
      intro hk h
      have hf : Relation.ReflTransGen (fun f g : DT S.T c => ∃ e, e ∈ S.cx.sides f ∧ e ∈ S.cx.sides g)
          (DT.lo i) (DT.sq ⟨k + 1, hk⟩ i false) := by
        refine (ih (by omega) true).tail ⟨DE.H (⟨k, by omega⟩ : Fin S.T).succ i, S.scC_H_top _ i, ?_⟩
        have he : (⟨k, by omega⟩ : Fin S.T).succ = (⟨k + 1, hk⟩ : Fin S.T).castSucc := Fin.ext (by simp)
        rw [he]
        exact S.scC_H_bot _ i
      cases h with
      | false => exact hf
      | true => exact hf.tail ⟨DE.Dg ⟨k + 1, hk⟩ i, S.scC_Dg_sq _ i false, S.scC_Dg_sq _ i true⟩
  have hhi : ∀ i : Fin c, Relation.ReflTransGen
      (fun f g : DT S.T c => ∃ e, e ∈ S.cx.sides f ∧ e ∈ S.cx.sides g) (DT.lo i) (DT.hi i) := by
    intro i
    rcases Nat.eq_zero_or_pos S.T with hT | hT
    · refine Relation.ReflTransGen.single ⟨DE.H 0 i, S.scC_H_lo i, ?_⟩
      have he : (0 : Fin (S.T + 1)) = Fin.last S.T := Fin.ext (by simp [hT])
      rw [he]
      exact S.scC_H_hi i
    · refine (hsq i (S.T - 1) (by omega) true).tail ⟨DE.H (Fin.last S.T) i, ?_, S.scC_H_hi i⟩
      have he : Fin.last S.T = (⟨S.T - 1, by omega⟩ : Fin S.T).succ := Fin.ext (by simp; omega)
      rw [he]
      exact S.scC_H_top _ i
  have hall : ∀ τ : DT S.T c, Relation.ReflTransGen
      (fun f g : DT S.T c => ∃ e, e ∈ S.cx.sides f ∧ e ∈ S.cx.sides g) (DT.lo ⟨0, h0⟩) τ := by
    intro τ
    cases τ with
    | sq t i h => exact (hlo i i.isLt).trans (hsq i t t.isLt h)
    | lo i => exact hlo i i.isLt
    | hi i => exact (hlo i i.isLt).trans (hhi i)
  exact (Relation.ReflTransGen.symmetric hsymm (hall f)).trans (hall g)

theorem scC_euler : Fintype.card (DV S.T c) + Fintype.card (DT S.T c) = Fintype.card (DE S.T c) + 2 := by
  have eV : DV S.T c ≃ (Fin (S.T + 1) × Fin c) ⊕ Bool :=
    { toFun := fun v => match v with
        | .grid t i => .inl (t, i)
        | .lo => .inr false
        | .hi => .inr true
      invFun := fun x => match x with
        | .inl p => .grid p.1 p.2
        | .inr false => .lo
        | .inr true => .hi
      left_inv := fun v => by cases v <;> rfl
      right_inv := fun x => by rcases x with ⟨t, i⟩ | (_ | _) <;> rfl }
  have eE : DE S.T c ≃ (Fin (S.T + 1) × Fin c) ⊕ (Fin S.T × Fin c) ⊕ (Fin S.T × Fin c) ⊕ Fin c ⊕ Fin c :=
    { toFun := fun e => match e with
        | .H t i => .inl (t, i)
        | .V t i => .inr (.inl (t, i))
        | .Dg t i => .inr (.inr (.inl (t, i)))
        | .L i => .inr (.inr (.inr (.inl i)))
        | .U i => .inr (.inr (.inr (.inr i)))
      invFun := fun x => match x with
        | .inl p => .H p.1 p.2
        | .inr (.inl p) => .V p.1 p.2
        | .inr (.inr (.inl p)) => .Dg p.1 p.2
        | .inr (.inr (.inr (.inl i))) => .L i
        | .inr (.inr (.inr (.inr i))) => .U i
      left_inv := fun e => by cases e <;> rfl
      right_inv := fun x => by rcases x with ⟨t, i⟩ | ⟨t, i⟩ | ⟨t, i⟩ | i | i <;> rfl }
  have eT : DT S.T c ≃ (Fin S.T × Fin c × Bool) ⊕ Fin c ⊕ Fin c :=
    { toFun := fun τ => match τ with
        | .sq t i h => .inl (t, i, h)
        | .lo i => .inr (.inl i)
        | .hi i => .inr (.inr i)
      invFun := fun x => match x with
        | .inl p => .sq p.1 p.2.1 p.2.2
        | .inr (.inl i) => .lo i
        | .inr (.inr i) => .hi i
      left_inv := fun τ => by cases τ <;> rfl
      right_inv := fun x => by rcases x with ⟨t, i, h⟩ | i | i <;> rfl }
  rw [Fintype.card_congr eV, Fintype.card_congr eE, Fintype.card_congr eT]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- B2 (Opus `cx_sphere`; Sol `incidence`, `cell_connected` give its fields). -/
theorem cx_sphere (hc : 2 ≤ c) : S.cx.Sphere := by
  exact ⟨⟨DV.lo⟩, ⟨DT.lo ⟨0, by omega⟩⟩, S.scC_ends_ne hc, S.scC_boundary hc, S.scC_two_faces hc,
    S.scC_connected hc, S.scC_dual_connected hc, S.scC_euler⟩

/-- B3 (Opus `ends_sides`): side `j` joins corners `j` and `j + 1`. -/
theorem ends_sides (τ : DT S.T c) :
    ((S.ends (S.cell τ).2.1 = ((S.cell τ).1.1, (S.cell τ).1.2.1)) ∨ (S.ends (S.cell τ).2.1 = ((S.cell τ).1.2.1, (S.cell τ).1.1))) ∧
    ((S.ends (S.cell τ).2.2.1 = ((S.cell τ).1.2.1, (S.cell τ).1.2.2)) ∨ (S.ends (S.cell τ).2.2.1 = ((S.cell τ).1.2.2, (S.cell τ).1.2.1))) ∧
    ((S.ends (S.cell τ).2.2.2 = ((S.cell τ).1.2.2, (S.cell τ).1.1)) ∨ (S.ends (S.cell τ).2.2.2 = ((S.cell τ).1.1, (S.cell τ).1.2.2))) := by
  exact S.scC_ends_sides τ

/-- For `2 ≤ c`, the cyclic successor of a slot is another slot. -/
theorem scD_next_ne (hc : 2 ≤ c) (k : Fin c) : next k ≠ k := by
  intro h
  have h2 : (k.val + 1) % c = k.val := congrArg Fin.val h
  have hk := k.isLt
  by_cases h3 : k.val + 1 < c
  · rw [Nat.mod_eq_of_lt h3] at h2; omega
  · have h4 : k.val + 1 = c := by omega
    rw [h4, Nat.mod_self] at h2; omega

/-- A corner of a triangle of square `(u, k)` is one of the four corners of that square. -/
theorem scD_corner_sq (u : Fin S.T) (k : Fin c) (h : Bool) {w : DV S.T c} (hw : w ∈ S.corners (.sq u k h)) :
    w = .grid u.castSucc k ∨ w = .grid u.castSucc (next k) ∨ w = .grid u.succ (next k) ∨
      w = .grid u.succ k := by
  cases hd : S.diag u k <;> cases h <;> simp [corners, cell, hd] at hw <;> tauto

/-- The diagonal of square `(u, k)` is a side of both its triangles. -/
theorem scD_Dg_mem (u : Fin S.T) (k : Fin c) (h : Bool) : DE.Dg u k ∈ S.sides (.sq u k h) := by
  cases hd : S.diag u k <;> cases h <;> simp [sides, cell, hd]

/-- The lower edge of square `(u, k)` is a side of its triangle `false`. -/
theorem scD_H_bot (u : Fin S.T) (k : Fin c) : DE.H u.castSucc k ∈ S.sides (.sq u k false) := by
  cases hd : S.diag u k <;> simp [sides, cell, hd]

/-- The upper edge of square `(u, k)` is a side of its triangle `true`. -/
theorem scD_H_top (u : Fin S.T) (k : Fin c) : DE.H u.succ k ∈ S.sides (.sq u k true) := by
  cases hd : S.diag u k <;> simp [sides, cell, hd]

/-- The right edge of square `(u, k)` is a side of its triangle `S.diag u k`. -/
theorem scD_V_right (u : Fin S.T) (k : Fin c) : DE.V u (next k) ∈ S.sides (.sq u k (S.diag u k)) := by
  cases hd : S.diag u k <;> simp [sides, cell, hd]

/-- The left edge of square `(u, k)` is a side of its triangle `!S.diag u k`. -/
theorem scD_V_left (u : Fin S.T) (k : Fin c) : DE.V u k ∈ S.sides (.sq u k (!S.diag u k)) := by
  cases hd : S.diag u k <;> simp [sides, cell, hd]

/-- The lower left corner of square `(u, k)` is a corner of its triangle `false`. -/
theorem scD_A_mem (u : Fin S.T) (k : Fin c) : DV.grid u.castSucc k ∈ S.corners (.sq u k false) := by
  cases hd : S.diag u k <;> simp [corners, cell, hd]

/-- The lower right corner of square `(u, k)` is a corner of its triangle `false`. -/
theorem scD_B_mem (u : Fin S.T) (k : Fin c) : DV.grid u.castSucc (next k) ∈ S.corners (.sq u k false) := by
  cases hd : S.diag u k <;> simp [corners, cell, hd]

/-- The upper right corner of square `(u, k)` is a corner of its triangles `true` and `S.diag u k`. -/
theorem scD_C_mem (u : Fin S.T) (k : Fin c) :
    DV.grid u.succ (next k) ∈ S.corners (.sq u k true) ∧
      DV.grid u.succ (next k) ∈ S.corners (.sq u k (S.diag u k)) := by
  cases hd : S.diag u k <;> simp [corners, cell, hd]

/-- The upper left corner of square `(u, k)` is a corner of its triangles `true` and `!S.diag u k`. -/
theorem scD_D_mem (u : Fin S.T) (k : Fin c) :
    DV.grid u.succ k ∈ S.corners (.sq u k true) ∧ DV.grid u.succ k ∈ S.corners (.sq u k (!S.diag u k)) := by
  cases hd : S.diag u k <;> simp [corners, cell, hd]

/-- A common corner of the two triangles of square `(u, k)` is an end of its diagonal, a side of both. -/
theorem scD_sq_link (hc : 2 ≤ c) (u : Fin S.T) (k : Fin c) {w : DV S.T c}
    (h1 : w ∈ S.corners (.sq u k false)) (h2 : w ∈ S.corners (.sq u k true)) :
    ∃ e ∈ S.sides (.sq u k false), e ∈ S.sides (.sq u k true) ∧ (w = (S.ends e).1 ∨ w = (S.ends e).2) := by
  have hne := scD_next_ne hc k
  have hne' : k ≠ next k := fun h => hne h.symm
  have hcs : u.castSucc ≠ u.succ := Fin.castSucc_lt_succ.ne
  have hcs' : u.succ ≠ u.castSucc := fun h => hcs h.symm
  refine ⟨.Dg u k, S.scD_Dg_mem u k false, S.scD_Dg_mem u k true, ?_⟩
  cases hd : S.diag u k <;> simp [corners, cell, ends, hd] at h1 h2 ⊢
  · rcases h1 with rfl | rfl | rfl
    · exact Or.inl rfl
    · simp [hne, hcs] at h2
    · exact Or.inr rfl
  · rcases h1 with rfl | rfl | rfl
    · simp [hne', hcs] at h2
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Two triangles of square `(u, k)` with a common corner `w` are joined through an edge at `w`. -/
theorem scD_sq_conn (hc : 2 ≤ c) (u : Fin S.T) (k : Fin c) {w : DV S.T c} {h h' : Bool}
    (hw : w ∈ S.corners (.sq u k h)) (hw' : w ∈ S.corners (.sq u k h')) :
    Relation.ReflTransGen (fun σ σ' => ∃ e ∈ S.sides σ, e ∈ S.sides σ' ∧
      (w = (S.ends e).1 ∨ w = (S.ends e).2)) (.sq u k h) (.sq u k h') := by
  cases h <;> cases h'
  · exact .refl
  · exact .single (S.scD_sq_link hc u k hw hw')
  · obtain ⟨e, he, he', hv⟩ := S.scD_sq_link hc u k hw' hw
    exact .single ⟨e, he', he, hv⟩
  · exact .refl

/-- At the grid vertex `(t, i)`, with `u` the step from row `t` and `s` the step into it: a triangle of the
square `(s, k)`, `next k = i`, with corner `(t, i)`, is joined to the triangle `false` of the square `(u, i)`, through
edges at `(t, i)`. -/
theorem scD_LL (hc : 2 ≤ c) {t : Fin (S.T + 1)} {i : Fin c} {u s : Fin S.T} (hu : u.castSucc = t)
    (hs : s.succ = t) {k : Fin c} (hk : next k = i) {h : Bool} (hτ : DV.grid t i ∈ S.corners (.sq s k h)) :
    Relation.ReflTransGen (fun σ σ' => ∃ e ∈ S.sides σ, e ∈ S.sides σ' ∧
      (DV.grid t i = (S.ends e).1 ∨ DV.grid t i = (S.ends e).2)) (.sq s k h) (.sq u i false) := by
  subst hs hk
  have h1 := S.scD_sq_conn hc s k hτ (S.scD_C_mem s k).2
  have h3 := S.scD_sq_conn hc s (next k) (S.scD_D_mem s (next k)).2 (S.scD_D_mem s (next k)).1
  have hH : DE.H s.succ (next k) ∈ S.sides (.sq u (next k) false) := by
    rw [← hu]; exact S.scD_H_bot u (next k)
  exact h1.trans (.head ⟨DE.V s (next k), S.scD_V_right s k, S.scD_V_left s (next k), Or.inr rfl⟩
    (h3.trans (.single ⟨DE.H s.succ (next k), S.scD_H_top s (next k), hH, Or.inl rfl⟩)))

/-- At the grid vertex `(t, i)`, with `u` the step from row `t` and `s` the step into it, every triangle with
corner `(t, i)` is joined to the triangle `false` of the square `(u, i)`, through edges at `(t, i)`. -/
theorem scD_to_base (hc : 2 ≤ c) {t : Fin (S.T + 1)} {i : Fin c} {u s : Fin S.T} (hu : u.castSucc = t)
    (hs : s.succ = t) {τ : DT S.T c} (hτ : DV.grid t i ∈ S.corners τ) :
    Relation.ReflTransGen (fun σ σ' => ∃ e ∈ S.sides σ, e ∈ S.sides σ' ∧
      (DV.grid t i = (S.ends e).1 ∨ DV.grid t i = (S.ends e).2)) τ (.sq u i false) := by
  cases τ with
  | sq u' k h =>
    rcases S.scD_corner_sq u' k h hτ with h1 | h1 | h1 | h1 <;> simp only [DV.grid.injEq] at h1 <;>
      obtain ⟨h1t, h1i⟩ := h1 <;> subst h1t
    · -- the square after row `t`, at slot `i`
      obtain rfl := Fin.castSucc_inj.mp hu
      subst h1i
      exact S.scD_sq_conn hc _ _ hτ (S.scD_A_mem _ _)
    · -- the square after row `t`, at the slot before `i`
      obtain rfl := Fin.castSucc_inj.mp hu
      subst h1i
      have hH : DE.H s.succ k ∈ S.sides (.sq s k true) := S.scD_H_top s k
      rw [hs] at hH
      have hC : DV.grid s.succ (next k) ∈ S.corners (.sq s k true) := (S.scD_C_mem s k).1
      rw [hs] at hC
      exact (S.scD_sq_conn hc _ _ hτ (S.scD_B_mem _ _)).trans
        (.head ⟨DE.H u.castSucc k, S.scD_H_bot u k, hH, Or.inr rfl⟩ (S.scD_LL hc rfl hs rfl hC))
    · -- the square before row `t`, at the slot before `i`
      obtain rfl := Fin.succ_inj.mp hs
      subst h1i
      exact S.scD_LL hc hu rfl rfl hτ
    · -- the square before row `t`, at slot `i`
      obtain rfl := Fin.succ_inj.mp hs
      subst h1i
      have hH : DE.H s.succ i ∈ S.sides (.sq u i false) := by rw [← hu]; exact S.scD_H_bot u i
      exact (S.scD_sq_conn hc _ _ hτ (S.scD_D_mem _ _).1).trans
        (.single ⟨DE.H s.succ i, S.scD_H_top s i, hH, Or.inl rfl⟩)
  | lo k =>
    simp [corners, cell] at hτ
    rcases hτ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact absurd hs (Fin.succ_ne_zero s)
  | hi k =>
    simp [corners, cell] at hτ
    rcases hτ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact absurd hu (Fin.castSucc_lt_last u).ne

/-- B4 (Opus `star_connected`, inner rows only; Sol's sector proof). -/
theorem star_connected (hc : 2 ≤ c) {t : Fin (S.T + 1)} (ht : 0 < (t : ℕ)) (htT : (t : ℕ) < S.T) (i : Fin c)
    {τ τ' : DT S.T c} (hτ : DV.grid t i ∈ S.corners τ) (hτ' : DV.grid t i ∈ S.corners τ') :
    Relation.ReflTransGen (fun σ σ' => ∃ e ∈ S.sides σ, e ∈ S.sides σ' ∧
      (DV.grid t i = (S.ends e).1 ∨ DV.grid t i = (S.ends e).2)) τ τ' := by
  have hu : (⟨t, htT⟩ : Fin S.T).castSucc = t := Fin.ext rfl
  have hs : (⟨t - 1, by omega⟩ : Fin S.T).succ = t := Fin.ext (by simp; omega)
  exact (S.scD_to_base hc hu hs hτ).trans
    (Relation.ReflTransGen.symmetric (fun _ _ ⟨e, he, he', hv⟩ => ⟨e, he', he, hv⟩) (S.scD_to_base hc hu hs hτ'))

end EdgeSweep

end Chambers
