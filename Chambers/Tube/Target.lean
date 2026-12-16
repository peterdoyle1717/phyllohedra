import Chambers.Tube.Defs

/-!
# The tube target with end pieces (G1 spec 2026-12-16 r5, notes/g1-specs/2026-12-16-tube-target-r5.md)

A tube of a net leaves two closed pieces, one beyond each end. `NetTube.Ends Z K₀ K₁` says that `K₀` and `K₁` are the
vertex sets of these pieces; it determines them (`NetTube.Ends.unique`). `TargetTube N` is the statement to be proved:
a large 6-net whose shortest balanced closed walk has length `g`, `3 ≤ g ≤ 6`, has a tube of circumference `g` and
length at least `g` with small end pieces. It implies the earlier `TargetC1` (`TargetTube.targetC1`).
-/

namespace Chambers

open Tube

variable {n : ℕ} {N : Net n} {τ : ℤ × ℤ} {T : ℕ} {ε : ℤ}

/-- The vertex `v` is on the open tube: it is the image of a lattice point strictly between the end lines. -/
def NetTube.Inner (Z : NetTube N τ T ε) (v : Fin n) : Prop := ∃ z, 0 < height τ z ∧ height τ z < T ∧ Z.φ z = v

/-- The face `f` of `N` is the image of a lattice triangle that meets the open strip. -/
def NetTube.Covers (Z : NetTube N τ T ε) (f : Tri n) : Prop :=
  ∃ Δ, Active τ T Δ ∧ faceMatch (Z.φ (corners Δ).1, Z.φ (corners Δ).2.1, Z.φ (corners Δ).2.2) f ≠ 0

/-- `K₀` and `K₁` are the vertex sets of the two closed pieces of the net beyond the ends of the tube. They are disjoint
and hold the vertices off the open tube; a corner, on or beyond an end line, of a triangle that meets the open strip
belongs to the piece at that end, unless its image is on the open tube; and a face that the tube does not
cover lies in one piece. -/
structure NetTube.Ends (Z : NetTube N τ T ε) (K₀ K₁ : Finset (Fin n)) : Prop where
  disjoint : Disjoint K₀ K₁
  cover : ∀ v, (v ∈ K₀ ∨ v ∈ K₁) ↔ ¬ Z.Inner v
  near0 : ∀ Δ, Active τ T Δ → ∀ z ∈ [(corners Δ).1, (corners Δ).2.1, (corners Δ).2.2], height τ z ≤ 0 →
    ¬ Z.Inner (Z.φ z) → Z.φ z ∈ K₀
  near1 : ∀ Δ, Active τ T Δ → ∀ z ∈ [(corners Δ).1, (corners Δ).2.1, (corners Δ).2.2], (T : ℤ) ≤ height τ z →
    ¬ Z.Inner (Z.φ z) → Z.φ z ∈ K₁
  beyond : ∀ f ∈ N.faces, ¬ Z.Covers f → f.verts ⊆ K₀ ∨ f.verts ⊆ K₁

/-- Twice an upper bound for the number of vertices of an end piece of a tube of type `(a, b)`, `c = a + b`:
`c² + c − 2` for `b = 0`, and `c² − c` otherwise. -/
def endBound (a b : ℕ) : ℕ := if b = 0 then (a + b) ^ 2 + (a + b) - 2 else (a + b) ^ 2 - (a + b)

/-- **Target.** Let `N` be a 6-net whose shortest balanced closed walk has length `g`, `3 ≤ g ≤ 6`, with at least
`g² − 1` vertices (9 for `g = 3`). Then `N` has a tube of a type `(a, b)`, `a + b = g`, of length at least `g`, whose end
pieces have at most `endBound a b / 2` vertices each. -/
def TargetTube (N : Net n) : Prop :=
  N.SixNet → ∀ g : ℕ, N.balLen = g → 3 ≤ g → g ≤ 6 → (if g = 3 then 9 else g ^ 2 - 1) ≤ n →
    ∃ (τ : ℤ × ℤ) (a b T : ℕ) (ε : ℤ) (Z : NetTube N τ T ε) (K₀ K₁ : Finset (Fin n)),
      HasType τ a b ∧ a + b = g ∧ g ≤ T ∧ Z.Ends K₀ K₁ ∧ 2 * K₀.card ≤ endBound a b ∧ 2 * K₁.card ≤ endBound a b

/-! ## `Ends` determines the two pieces -/

theorem mem_of_faceMatch {x y z v : Fin n} {f : Tri n} (h : faceMatch (x, y, z) f ≠ 0) (hv : v ∈ f.verts) :
    v = x ∨ v = y ∨ v = z := by
  obtain ⟨p, q, r⟩ := f
  simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton] at hv
  simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  split_ifs at h with h1 h2
  · aesop
  · aesop
  · exact absurd rfl h

/-- Some lattice triangle meets the open strip. -/
theorem NetTube.exists_active (Z : NetTube N τ T ε) : ∃ Δ, Active τ T Δ := by
  obtain ⟨⟨i, j⟩, hz, -⟩ := Z.end0
  have hT := Z.T_pos
  have hne : τ.1 ≠ 0 ∨ τ.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact Z.tau_ne (Prod.ext h.1 h.2)
  simp only [height] at hz
  by_cases h : 0 < τ.2 ∨ τ.1 < 0
  · refine ⟨(true, (i, j)), ?_⟩
    simp only [Active, corners, height, mul_add, mul_one]
    omega
  · refine ⟨(false, (i - 1, j - 1)), ?_⟩
    simp only [Active, corners, height, mul_add, mul_sub, mul_one]
    omega

/-- On a covered face two pairs of pieces agree. -/
theorem NetTube.Ends.agree_of_covers {Z : NetTube N τ T ε} {K₀ K₁ L₀ L₁ : Finset (Fin n)} (hK : Z.Ends K₀ K₁)
    (hL : Z.Ends L₀ L₁) {f : Tri n} (hc : Z.Covers f) {v : Fin n} (hv : v ∈ f.verts) : v ∈ K₀ ↔ v ∈ L₀ := by
  obtain ⟨Δ, hΔ, hm⟩ := hc
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ [(corners Δ).1, (corners Δ).2.1, (corners Δ).2.2], Z.φ z = v := by
    rcases mem_of_faceMatch hm hv with h | h | h <;> exact ⟨_, by simp, h.symm⟩
  by_cases hi : Z.Inner (Z.φ z)
  · exact ⟨fun h => absurd hi ((hK.cover _).mp (.inl h)), fun h => absurd hi ((hL.cover _).mp (.inl h))⟩
  · rcases le_or_gt (height τ z) 0 with h0 | h0
    · exact iff_of_true (hK.near0 Δ hΔ z hz h0 hi) (hL.near0 Δ hΔ z hz h0 hi)
    · have h1 : (T : ℤ) ≤ height τ z := by
        by_contra h
        exact hi ⟨z, h0, not_le.mp h, rfl⟩
      exact iff_of_false (fun h => Finset.disjoint_left.mp hK.disjoint h (hK.near1 Δ hΔ z hz h1 hi))
        (fun h => Finset.disjoint_left.mp hL.disjoint h (hL.near1 Δ hΔ z hz h1 hi))

/-- Two pairs of pieces that agree at one corner of a face agree on the face. -/
theorem NetTube.Ends.agree_face {Z : NetTube N τ T ε} {K₀ K₁ L₀ L₁ : Finset (Fin n)} (hK : Z.Ends K₀ K₁)
    (hL : Z.Ends L₀ L₁) {f : Tri n} (hf : f ∈ N.faces) {v w : Fin n} (hv : v ∈ f.verts) (hw : w ∈ f.verts)
    (h : v ∈ K₀ ↔ v ∈ L₀) : w ∈ K₀ ↔ w ∈ L₀ := by
  by_cases hc : Z.Covers f
  · exact hK.agree_of_covers hL hc hw
  · have a := fun u (h0 : u ∈ K₀) (h1 : u ∈ K₁) => Finset.disjoint_left.mp hK.disjoint h0 h1
    have b := fun u (h0 : u ∈ L₀) (h1 : u ∈ L₁) => Finset.disjoint_left.mp hL.disjoint h0 h1
    rcases hK.beyond f hf hc with k | k <;> rcases hL.beyond f hf hc with l | l
    · exact iff_of_true (k hw) (l hw)
    · exact absurd (l hv) (b v (h.mp (k hv)))
    · exact absurd (k hv) (a v (h.mpr (l hv)))
    · exact iff_of_false (fun h => a w h (k hw)) (fun h => b w h (l hw))

/-- **The pieces are determined by the tube.** -/
theorem NetTube.Ends.unique {Z : NetTube N τ T ε} {K₀ K₁ L₀ L₁ : Finset (Fin n)} (hK : Z.Ends K₀ K₁)
    (hL : Z.Ends L₀ L₁) : K₀ = L₀ ∧ K₁ = L₁ := by
  obtain ⟨Δ, hΔ⟩ := Z.exists_active
  obtain ⟨f, hf, hm⟩ := Z.faces Δ hΔ
  have hc : Z.Covers f := ⟨Δ, hΔ, by rcases Z.eps with h | h <;> rw [hm, h] <;> decide⟩
  have step : ∀ u w, N.graph.Adj u w → (u ∈ K₀ ↔ u ∈ L₀) → (w ∈ K₀ ↔ w ∈ L₀) := by
    intro u w huw h
    have key : ∀ u w, (u, w) ∈ dirEdges N.faces → ∃ f ∈ N.faces, u ∈ f.verts ∧ w ∈ f.verts := by
      intro u w he
      obtain ⟨g, hg, he⟩ := List.mem_flatMap.mp he
      refine ⟨g, hg, ?_⟩
      simp only [Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
      simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton]
      tauto
    obtain ⟨g, hg, hu, hw⟩ : ∃ g ∈ N.faces, u ∈ g.verts ∧ w ∈ g.verts := by
      simp only [Net.graph, edgeGraph, SimpleGraph.fromRel_adj] at huw
      rcases huw.2 with h | h
      · exact key u w h
      · obtain ⟨g, hg, a, b⟩ := key w u h
        exact ⟨g, hg, b, a⟩
    exact hK.agree_face hL hg hu hw h
  have all : ∀ v, v ∈ K₀ ↔ v ∈ L₀ := by
    intro v
    obtain ⟨u, h0⟩ : ∃ u, u ∈ K₀ ↔ u ∈ L₀ := ⟨f.1, hK.agree_of_covers hL hc (by simp [Tri.verts])⟩
    obtain ⟨p⟩ := N.connected.preconnected u v
    induction p with
    | nil => exact h0
    | cons h _ ih => exact ih (step _ _ h h0)
  have h0 : K₀ = L₀ := Finset.ext all
  refine ⟨h0, Finset.ext fun v => ?_⟩
  have a := hK.cover v
  have b := hL.cover v
  have c : v ∈ K₀ → v ∉ K₁ := fun h => Finset.disjoint_left.mp hK.disjoint h
  have d : v ∈ L₀ → v ∉ L₁ := fun h => Finset.disjoint_left.mp hL.disjoint h
  have e := all v
  tauto

/-! ## The new target implies the old one -/

/-- A period of type `(a, b)` has hex norm `a + b`. -/
theorem hexNorm_eq {a b : ℕ} (h : HasType τ a b) : hexNorm τ = a + b := by
  obtain ⟨-, g, hg, h⟩ := h
  obtain ⟨p, q⟩ := τ
  simp only [symmetries, List.mem_cons, List.not_mem_nil, or_false] at hg
  simp only [hexNorm]
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Prod.mk.injEq] at h <;> omega

theorem TargetTube.targetC1 (h : TargetTube N) : TargetC1 N := by
  intro h6 g hg h3 hg6 hn
  obtain ⟨τ, a, b, T, ε, Z, -, -, hty, hab, hT, -⟩ := h h6 g ((N.sixNet h6).2 ▸ hg) h3 hg6 (by
    interval_cases g <;> simp at hn ⊢ <;> omega)
  have := hexNorm_eq hty
  exact ⟨τ, T, ε, by omega, by omega, by omega, ⟨Z⟩⟩

end Chambers
