import Chambers.Grow.Count

/-!
# Periodic walks with a set of faces on the left (spec notes/g1-specs/2026-12-16-growth-r1.md)

A closed walk with `c` steps is a function `ρ : ℤ → Fin n` of period `c`; `row c ρ` lists one period. `Bounds N c ρ
A`: the walk moves along an edge at every step and the set `A` of faces is on its left, that is, its winding is the
indicator of `A`. -/

namespace Chambers.Grow

open Classical PC Chambers.Disc

variable {n c : ℕ} {N : Net n} {ρ : ℤ → Fin n} {A : Finset (Tri n)}

/-- One period of the walk `ρ`. -/
def row (c : ℕ) (ρ : ℤ → Fin n) : Fin c → Fin n := fun i => ρ i.val

/-- The closed walk `ρ`, with `c` steps along edges of the net, has the set `A` of faces on its left. -/
structure Bounds (N : Net n) (c : ℕ) (ρ : ℤ → Fin n) (A : Finset (Tri n)) : Prop where
  per : ∀ s, ρ (s + c) = ρ s
  edge : ∀ s, (ρ s, ρ (s + 1)) ∈ dirEdges N.faces
  sub : ∀ f ∈ A, f ∈ N.faces
  wind : N.IsWinding (row c ρ) (fun f => if f ∈ A then 1 else 0)

/-! ## Periodic functions -/

section Periodic

variable {α : Type*} {g : ℤ → α}

theorem per_mul (h : ∀ s, g (s + c) = g s) (s : ℤ) (k : ℤ) : g (s + k * c) = g s := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [show s + ((k : ℤ) + 1) * c = s + k * c + c by ring, h, ih]
  | pred k ih => rw [← ih, ← h (s + (-(k : ℤ) - 1) * c)]; congr 1; ring

theorem exists_slot_mod (hc : 0 < c) (s : ℤ) : ∃ (i : Fin c) (m : ℤ), s = i.val + m * c := by
  have h0 : (c : ℤ) ≠ 0 := by omega
  have h1 := Int.emod_nonneg s h0
  have h2 := Int.emod_lt_of_pos s (by omega : (0 : ℤ) < c)
  refine ⟨⟨(s % c).toNat, by omega⟩, s / c, ?_⟩
  have h3 := Int.emod_add_mul_ediv s c
  simp only [Int.toNat_of_nonneg h1]
  linarith

/-- Every slot of the walk is listed in one period. -/
theorem exists_slot_eq (h : ∀ s, g (s + c) = g s) (hc : 0 < c) (s : ℤ) :
    ∃ i : Fin c, ∀ t : ℤ, g (s + t) = g (i.val + t) := by
  have h0 : (c : ℤ) ≠ 0 := by omega
  have h1 := Int.emod_nonneg s h0
  have h2 := Int.emod_lt_of_pos s (by omega : (0 : ℤ) < c)
  refine ⟨⟨(s % c).toNat, by omega⟩, fun t => ?_⟩
  have h3 := Int.emod_add_mul_ediv s c
  simp only [Int.toNat_of_nonneg h1]
  rw [← per_mul h (s % c + t) (s / c)]
  congr 1
  linarith

theorem apply_next (h : ∀ s, g (s + c) = g s) (i : Fin c) : g ((next i).val : ℤ) = g (i.val + 1) := by
  rw [SixNetLower.next_val']
  split_ifs with hi
  · have := h 0
    rw [zero_add] at this
    rw [Nat.cast_zero, ← this]
    congr 1
    omega
  · push_cast
    rfl

/-- The sum over a period does not depend on where the period starts. -/
theorem sum_period {M : Type*} [AddCommGroup M] {g : ℤ → M} (h : ∀ s, g (s + c) = g s) (t : ℤ) :
    ∑ i ∈ Finset.range c, g (t + i) = ∑ i ∈ Finset.range c, g i := by
  have key : ∀ t : ℤ, ∑ i ∈ Finset.range c, g (t + 1 + i) = ∑ i ∈ Finset.range c, g (t + i) := by
    intro t
    have h1 := Finset.sum_range_succ (fun i : ℕ => g (t + i)) c
    have h2 := Finset.sum_range_succ' (fun i : ℕ => g (t + i)) c
    rw [h1, h t] at h2
    simp only [Nat.cast_zero, add_zero] at h2
    have h3 := add_right_cancel h2
    rw [h3]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    push_cast
    ring
  induction t using Int.induction_on with
  | zero => simp
  | succ t ih => rw [key, ih]
  | pred t ih => rw [← ih, ← key (-(t : ℤ) - 1)]; simp

theorem sum_period_neg {M : Type*} [AddCommGroup M] {g : ℤ → M} (h : ∀ s, g (s + c) = g s) :
    ∑ i ∈ Finset.range c, g (-i) = ∑ i ∈ Finset.range c, g i := by
  rw [← Finset.sum_range_reflect, ← sum_period h (1 - c)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  congr 1
  omega

end Periodic

/-! ## The row of a periodic walk -/

theorem row_next (h : ∀ s, ρ (s + c) = ρ s) (i : Fin c) : row c ρ (next i) = ρ (i.val + 1) := apply_next h i

theorem walkChain_row (h : ∀ s, ρ (s + c) = ρ s) (e : Fin n × Fin n) :
    Net.walkChain (row c ρ) e = ∑ i ∈ Finset.range c, edgeVec (ρ i) (ρ (i + 1)) e := by
  rw [Net.walkChain, ← Fin.sum_univ_eq_sum_range (fun i : ℕ => edgeVec (ρ i) (ρ (i + 1)) e)]
  exact Finset.sum_congr rfl fun i _ => by rw [row_next h]; rfl

namespace Bounds

variable (h : Bounds N c ρ A)
include h

theorem isRow : N.IsRow (row c ρ) := fun i => by rw [row_next h.per]; exact .inr (h.edge i.val)

theorem ne (s : ℤ) : ρ s ≠ ρ (s + 1) := fun he => N.not_mem_dirEdges_self (ρ s) (by
  have := h.edge s; rwa [← he] at this)

theorem moves (i : Fin c) : row c ρ i ≠ row c ρ (next i) := by rw [row_next h.per]; exact h.ne i.val

theorem exists_move (hc : 0 < c) : ∃ i, row c ρ i ≠ row c ρ (next i) := ⟨⟨0, hc⟩, h.moves _⟩

theorem edge' (s : ℤ) : (ρ s, ρ (s - 1)) ∈ dirEdges N.faces := by
  have := N.dirEdges_symm _ (h.edge (s - 1))
  rwa [sub_add_cancel] at this

/-- The support edges of the walk. -/
theorem supp_iff (hc : 0 < c) {a b : Fin n} :
    Net.SuppEdge (row c ρ) a b ↔ ∃ s, (ρ s = a ∧ ρ (s + 1) = b) ∨ (ρ s = b ∧ ρ (s + 1) = a) := by
  constructor
  · rintro ⟨i, -, hi⟩
    rw [row_next h.per] at hi
    exact ⟨i.val, hi⟩
  · rintro ⟨s, hs⟩
    obtain ⟨i, hi⟩ := exists_slot_eq h.per hc s
    refine ⟨i, h.moves i, ?_⟩
    have h0 := hi 0
    rw [add_zero, add_zero] at h0
    rw [row_next h.per, ← hi 1]
    change (ρ i.val = a ∧ _) ∨ (ρ i.val = b ∧ _)
    rw [← h0]
    exact hs

theorem supp_step (hc : 0 < c) (s : ℤ) : Net.SuppEdge (row c ρ) (ρ s) (ρ (s + 1)) :=
  (h.supp_iff hc).mpr ⟨s, .inl ⟨rfl, rfl⟩⟩

/-- A vertex is interior to `A` when it is off the walk and all its faces are in `A`. -/
theorem mem_interior_iff (hc : 0 < c) {v : Fin n} :
    v ∈ interior N A (Net.SuppEdge (row c ρ)) ↔ (∀ f ∈ N.faces, v ∈ f.verts → f ∈ A) ∧ ∀ s, ρ s ≠ v := by
  rw [mem_interior]
  refine and_congr_right fun _ => ⟨fun h1 s hs => ?_, fun h1 w _ hw => ?_⟩
  · have := h.supp_step hc s
    rw [hs] at this
    exact h1 _ (R205.suppEdge_dir h.isRow this) this
  · obtain ⟨s, ⟨hs, -⟩ | ⟨-, hs⟩⟩ := (h.supp_iff hc).mp hw
    · exact h1 _ hs
    · exact h1 _ hs

end Bounds

end Chambers.Grow
