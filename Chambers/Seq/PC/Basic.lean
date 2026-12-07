import Chambers.Seq
import Chambers.Examples.Seq

/-!
# Peak compression, part 1: cyclic reading of lists, padded rows, spanning facts
-/

namespace Chambers.PC

variable {n : ℕ} (N : Net n)

/-- `ix N l i`: the entry of `l` at `i mod (length l)`, the list read cyclically; `N.v0` if `l = []`. -/
def ix (l : List (Fin n)) (i : ℕ) : Fin n := l.getD (i % l.length) N.v0

/-- `l` is a lazy closed walk: every entry, read cyclically, is equal or adjacent to the next (the last to the
first). For `l = []`, every cyclic entry is `N.v0`, so the condition holds by reflexivity. -/
def CycNear (l : List (Fin n)) : Prop := ∀ i, N.Near (ix N l i) (ix N l (i + 1))

/-- The padded row of `l` in `c` slots: slot `k` holds entry `min k (length l - 1)` of `l`. For nonempty `l`, the
first `min c (length l)` entries are read, and any remaining slots repeat its last entry. For `l = []`, every slot
holds `N.v0`. -/
def padRow (c : ℕ) (l : List (Fin n)) : Fin c → Fin n := fun k => ix N l (min k.val (l.length - 1))

variable {N}

theorem near_refl (u : Fin n) : N.Near u u := Or.inl rfl

theorem near_symm {u v : Fin n} (h : N.Near u v) : N.Near v u := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (N.dirEdges_symm _ h)

theorem ix_eq_of_mod {l : List (Fin n)} {i j : ℕ} (h : i % l.length = j % l.length) : ix N l i = ix N l j := by
  simp only [ix, h]

theorem ix_add_len (l : List (Fin n)) (i : ℕ) : ix N l (i + l.length) = ix N l i :=
  ix_eq_of_mod (Nat.add_mod_right _ _)

theorem ix_lt {l : List (Fin n)} {i : ℕ} (h : i < l.length) : ix N l i = l[i] := by
  simp [ix, Nat.mod_eq_of_lt h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem ix_rotate (l : List (Fin n)) (s i : ℕ) : ix N (l.rotate s) i = ix N l (i + s) := by
  rcases Nat.eq_zero_or_pos l.length with h0 | hpos
  · have : l = [] := List.eq_nil_of_length_eq_zero h0
    subst this
    simp [ix]
  · have hl : (l.rotate s).length = l.length := List.length_rotate _ _
    rw [ix_eq_of_mod (l := l.rotate s) (i := i) (j := i % l.length) (by rw [hl, Nat.mod_mod]),
      ix_lt (by rw [hl]; exact Nat.mod_lt _ hpos), List.getElem_rotate, ← ix_lt (Nat.mod_lt _ hpos)]
    apply ix_eq_of_mod
    rw [Nat.mod_mod, Nat.mod_add_mod]

theorem ix_cons_zero (a : Fin n) (l : List (Fin n)) : ix N (a :: l) 0 = a := by
  simp [ix]

theorem ix_cons_succ (a : Fin n) (l : List (Fin n)) {i : ℕ} (h : i < l.length) :
    ix N (a :: l) (i + 1) = ix N l i := by
  rw [ix_lt (by simp; omega), ix_lt h]
  simp

/-- Spanning triangles have all three pairs of corners equal or adjacent. -/
theorem dir_of_faceMatch {x y z : Fin n} {f : Tri n} (hf : f ∈ N.faces) (h : faceMatch (x, y, z) f ≠ 0) :
    (x, y) ∈ dirEdges N.faces := by
  have hd : (x, y) ∈ Tri.dirEdges (x, y, z) := by simp [Tri.dirEdges]
  rcases EdgeSweep.scJ_faceMatch_cases (x, y, z) f with h1 | h1 | h1
  · exact N.mem_dirEdges_of_mem_face hf ((EdgeSweep.scJ_dirEdges_of_faceMatch hd).1 h1)
  · exact N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hf ((EdgeSweep.scJ_dirEdges_of_faceMatch hd).2 h1))
  · exact absurd h1 h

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

/-- Reversing a triangle negates how it meets a face of the net. -/
theorem faceMatch_rev {x y z : Fin n} {f : Tri n} (hf : f ∈ N.faces) :
    faceMatch (z, y, x) f = - faceMatch (x, y, z) f := by
  obtain ⟨hpq, hqr, hrp⟩ := N.distinct f hf
  obtain ⟨p, q, r⟩ := f
  simp only at hpq hqr hrp
  unfold faceMatch
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  by_cases h1 : (x = p ∧ y = q ∧ z = r) ∨ (x = q ∧ y = r ∧ z = p) ∨ (x = r ∧ y = p ∧ z = q)
  · have h2 : ¬ ((z = p ∧ y = q ∧ x = r) ∨ (z = q ∧ y = r ∧ x = p) ∨ (z = r ∧ y = p ∧ x = q)) := by
      rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> grind
    have h3 : (z = p ∧ y = r ∧ x = q) ∨ (z = r ∧ y = q ∧ x = p) ∨ (z = q ∧ y = p ∧ x = r) := by
      rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    rw [if_neg h2, if_pos h3, if_pos h1]
  · by_cases h4 : (x = p ∧ y = r ∧ z = q) ∨ (x = r ∧ y = q ∧ z = p) ∨ (x = q ∧ y = p ∧ z = r)
    · have h5 : (z = p ∧ y = q ∧ x = r) ∨ (z = q ∧ y = r ∧ x = p) ∨ (z = r ∧ y = p ∧ x = q) := by
        rcases h4 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
      rw [if_pos h5, if_neg h1, if_pos h4]
      norm_num
    · have h5 : ¬ ((z = p ∧ y = q ∧ x = r) ∨ (z = q ∧ y = r ∧ x = p) ∨ (z = r ∧ y = p ∧ x = q)) := by
        intro h; apply h4; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
      have h6 : ¬ ((z = p ∧ y = r ∧ x = q) ∨ (z = r ∧ y = q ∧ x = p) ∨ (z = q ∧ y = p ∧ x = r)) := by
        intro h; apply h1; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
      rw [if_neg h5, if_neg h6, if_neg h1, if_neg h4]
      simp

/-- A triangle with two equal corners matches no face of the net. -/
theorem faceMatch_degen {x y z : Fin n} {f : Tri n} (hf : f ∈ N.faces) (h : x = y ∨ y = z ∨ z = x) :
    faceMatch (x, y, z) f = 0 :=
  faceMatch_eq_zero_of_degenerate (N.distinct f hf) h

theorem spans_near {x y z : Fin n} (h : N.Spans x y z) : N.Near x y ∧ N.Near y z ∧ N.Near z x := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨f, hf, hm⟩
  · exact ⟨near_refl _, h, near_symm h⟩
  · exact ⟨near_symm h, near_refl _, h⟩
  · exact ⟨h, near_symm h, near_refl _⟩
  · refine ⟨Or.inr (dir_of_faceMatch hf hm), Or.inr (dir_of_faceMatch hf (x := y) (y := z) (z := x) ?_),
      Or.inr (dir_of_faceMatch hf (x := z) (y := x) (z := y) ?_)⟩
    · rwa [faceMatch_rot]
    · rwa [faceMatch_rot, faceMatch_rot]

/-- A triangle with two equal corners and its three pairs of corners equal or adjacent spans. -/
theorem spans_of_degen {x y z : Fin n} (h : x = y ∨ y = z ∨ z = x) (h1 : N.Near x y) (h2 : N.Near y z)
    (h3 : N.Near z x) : N.Spans x y z := by
  rcases h with h | h | h
  · exact Or.inl ⟨h, h2⟩
  · exact Or.inr (Or.inl ⟨h, h3⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))

theorem spans_rot {x y z : Fin n} (h : N.Spans x y z) : N.Spans y z x := by
  rcases h with h | h | h | ⟨f, hf, hm⟩
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr ⟨f, hf, by rwa [faceMatch_rot]⟩))

theorem spans_rev {x y z : Fin n} (h : N.Spans x y z) : N.Spans z y x := by
  obtain ⟨h1, h2, h3⟩ := spans_near h
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨f, hf, hm⟩
  · exact spans_of_degen (Or.inr (Or.inl h.symm)) (near_symm h2) (near_symm h1) (near_symm h3)
  · exact spans_of_degen (Or.inl h.symm) (near_symm h2) (near_symm h1) (near_symm h3)
  · exact spans_of_degen (Or.inr (Or.inr h.symm)) (near_symm h2) (near_symm h1) (near_symm h3)
  · exact Or.inr (Or.inr (Or.inr ⟨f, hf, by rw [faceMatch_rev hf]; exact neg_ne_zero.mpr hm⟩))

/-- A walk is a lazy closed walk. -/
theorem cycNear_of_isWalk {l : List (Fin n)} (h : N.IsWalk l) : CycNear N l := by
  intro i
  rcases h with h1 | ⟨h2, h⟩
  · rw [ix_eq_of_mod (j := 0) (by simp [h1, Nat.mod_one]), ix_eq_of_mod (i := i + 1) (j := 0) (by simp [h1, Nat.mod_one])]
    exact near_refl _
  · have hpos : 0 < l.length := by omega
    have := h ⟨i % l.length, Nat.mod_lt _ hpos⟩
    simp only [List.get_eq_getElem] at this
    rw [← ix_lt (N := N) (Nat.mod_lt _ hpos), ← ix_lt (N := N) (Nat.mod_lt _ hpos)] at this
    rw [ix_eq_of_mod (i := i) (j := i % l.length) (by rw [Nat.mod_mod]),
      ix_eq_of_mod (i := i + 1) (j := (i % l.length + 1) % l.length) (by rw [Nat.mod_mod, Nat.mod_add_mod])]
    exact Or.inr this

theorem cycNear_rotate {l : List (Fin n)} (h : CycNear N l) (s : ℕ) : CycNear N (l.rotate s) := by
  intro i
  rw [ix_rotate, ix_rotate, show i + 1 + s = i + s + 1 by omega]
  exact h _

/-- The padded row of a lazy closed walk of length `1` to `c` is a row. -/
theorem isRow_padRow {c : ℕ} {l : List (Fin n)} (h : CycNear N l) (h1 : 1 ≤ l.length) (hc : l.length ≤ c) :
    N.IsRow (padRow N c l) := by
  intro k
  have hk := k.isLt
  simp only [padRow, next]
  by_cases hk1 : k.val + 1 < c
  · rw [Nat.mod_eq_of_lt hk1]
    by_cases hkl : k.val + 1 ≤ l.length - 1
    · rw [min_eq_left (by omega), min_eq_left hkl]
      exact h _
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
      exact near_refl _
  · rw [show k.val + 1 = c by omega, Nat.mod_self, min_eq_right (by omega), Nat.zero_min]
    have := h (l.length - 1)
    rwa [show l.length - 1 + 1 = 0 + l.length by omega, ix_add_len] at this

end Chambers.PC
