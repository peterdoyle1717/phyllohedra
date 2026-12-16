import Chambers.Tube.Low

/-!
# Triangles of a tube by a corner and an edge (spec notes/g1-specs/2026-12-16-splice-r2.md, §4)

The triangle on the left of the lattice edge from `p` to `p + v` has the corners `p`, `p + v`, `p + rot v`, where `rot v`
is the next of the six edge vectors. `Act τ T p v` says that it meets the open strip. The statements on the faces of a
tube and on a tight end are put in this form, and the bound on folded corners (`LowEnd.bound`) is proved. -/

namespace Chambers

open Classical

variable {n : ℕ} {N : Net n} {τ : ℤ × ℤ} {T : ℕ} {ε : ℤ}

namespace Tube

/-- The six edge vectors, counterclockwise. -/
abbrev dirs : List (ℤ × ℤ) := [((1 : ℤ), (0 : ℤ)), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

/-- The next edge vector, counterclockwise. -/
def rot (v : ℤ × ℤ) : ℤ × ℤ := (-v.2, v.1 + v.2)

theorem rot_mem {v : ℤ × ℤ} (hv : v ∈ dirs) : rot v ∈ dirs := (next_mem hv).1

theorem neg_mem {v : ℤ × ℤ} (hv : v ∈ dirs) : -v ∈ dirs := by
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rot_neg (v : ℤ × ℤ) : rot (-v) = -rot v := by simp only [rot, Prod.fst_neg, Prod.snd_neg]; ext <;> simp; ring

/-- The same triangle from its second corner. -/
theorem shift (p v : ℤ × ℤ) : p + v + rot (rot v) = p + rot v ∧ p + v + rot (rot (rot v)) = p := by
  constructor <;> ext <;> simp only [rot, Prod.fst_add, Prod.snd_add] <;> ring

theorem height_rot (τ v : ℤ × ℤ) : height τ (rot (rot v)) = height τ (rot v) - height τ v := by
  simp only [height, rot]; ring

/-- The triangle on the left of the edge from `p` to `p + v` meets the open strip. -/
def Act (τ : ℤ × ℤ) (T : ℕ) (p v : ℤ × ℤ) : Prop :=
  (height τ p < T ∨ height τ (p + v) < T ∨ height τ (p + rot v) < T) ∧
    (0 < height τ p ∨ 0 < height τ (p + v) ∨ 0 < height τ (p + rot v))

theorem Act.next {p v : ℤ × ℤ} (h : Act τ T p v) : Act τ T (p + v) (rot (rot v)) := by
  unfold Act at h ⊢
  rw [(shift p v).1, (shift p v).2]
  tauto

/-- A lattice triangle by a corner and an edge, and the other way round. -/
def IsTri (Δ : Bool × (ℤ × ℤ)) (p v : ℤ × ℤ) : Prop :=
  corners Δ = (p, p + v, p + rot v) ∨ corners Δ = (p + rot v, p, p + v) ∨ corners Δ = (p + v, p + rot v, p)

theorem exists_isTri (p : ℤ × ℤ) {v : ℤ × ℤ} (hv : v ∈ dirs) : ∃ Δ, IsTri Δ p v := exists_corner p hv

theorem IsTri.active {Δ : Bool × (ℤ × ℤ)} {p v : ℤ × ℤ} (h : IsTri Δ p v) : Active τ T Δ ↔ Act τ T p v := by
  rcases h with h | h | h <;> simp only [Active, Act, h] <;> omega

theorem IsTri.mem {Δ : Bool × (ℤ × ℤ)} {p v : ℤ × ℤ} (h : IsTri Δ p v) {z : ℤ × ℤ} :
    z ∈ [(corners Δ).1, (corners Δ).2.1, (corners Δ).2.2] ↔ z = p ∨ z = p + v ∨ z = p + rot v := by
  rcases h with h | h | h <;> simp only [h, List.mem_cons, List.not_mem_nil, or_false] <;> tauto

theorem IsTri.match_eq {Δ : Bool × (ℤ × ℤ)} {p v : ℤ × ℤ} (h : IsTri Δ p v) (φ : ℤ × ℤ → Fin n) (f : Tri n) :
    faceMatch (φ (corners Δ).1, φ (corners Δ).2.1, φ (corners Δ).2.2) f = faceMatch (φ p, φ (p + v), φ (p + rot v)) f := by
  rcases h with h | h | h <;> rw [h]
  · exact match_rot.symm
  · exact match_rot

/-- Every corner of a lattice triangle starts an edge with the triangle on its left. -/
theorem exists_edge {Δ : Bool × (ℤ × ℤ)} {p : ℤ × ℤ} (hp : p ∈ [(corners Δ).1, (corners Δ).2.1, (corners Δ).2.2]) :
    ∃ v ∈ dirs, IsTri Δ p v := by
  obtain ⟨t, i, j⟩ := Δ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  cases t <;> simp only [corners] at hp <;> rcases hp with rfl | rfl | rfl
  · exact ⟨(0, 1), by simp, .inl (by simp [corners, rot])⟩
  · exact ⟨(-1, 0), by simp, .inr (.inl (by simp [corners, rot]))⟩
  · exact ⟨(1, -1), by simp, .inr (.inr (by simp [corners, rot]))⟩
  · exact ⟨(1, 0), by simp, .inl (by simp [corners, rot])⟩
  · exact ⟨(-1, 1), by simp, .inr (.inl (by simp [corners, rot]))⟩
  · exact ⟨(0, -1), by simp, .inr (.inr (by simp [corners, rot]))⟩

theorem height_dir (τ p : ℤ × ℤ) {v : ℤ × ℤ} (hv : v ∈ dirs) :
    height τ (p + v) ≤ height τ p + hexNorm τ ∧ height τ p - hexNorm τ ≤ height τ (p + v) := by
  have := abs_le.mp (height_edge τ p v hv)
  omega

/-- The heights of any two corners of a triangle differ by at most the circumference. -/
theorem height_tri (τ p : ℤ × ℤ) {v : ℤ × ℤ} (hv : v ∈ dirs) :
    (height τ (p + v) ≤ height τ p + hexNorm τ ∧ height τ p ≤ height τ (p + v) + hexNorm τ) ∧
    (height τ (p + rot v) ≤ height τ p + hexNorm τ ∧ height τ p ≤ height τ (p + rot v) + hexNorm τ) ∧
    (height τ (p + rot v) ≤ height τ (p + v) + hexNorm τ ∧ height τ (p + v) ≤ height τ (p + rot v) + hexNorm τ) := by
  have h1 := height_dir τ p hv
  have h2 := height_dir τ p (rot_mem hv)
  have h3 := height_dir τ (p + v) (rot_mem (rot_mem hv))
  rw [(shift p v).1] at h3
  omega

end Tube

open Tube Net

theorem srel_dirEdge {x y z : Fin n} (hε : ε = 1 ∨ ε = -1) (h : N.srel ε x y z) : (x, y) ∈ dirEdges N.faces := srel_dir hε h

theorem srel_ne {x y z : Fin n} (hε : ε = 1 ∨ ε = -1) (h : N.srel ε x y z) : x ≠ y ∧ y ≠ z ∧ z ≠ x := by
  have key : ∀ {x y z : Fin n}, N.srel ε x y z → x ≠ y := fun h e => by
    subst e; exact N.not_mem_dirEdges_self _ (srel_dir hε h)
  exact ⟨key h, key (srel_rot h), key (srel_rot (srel_rot h))⟩

namespace NetTube

variable (Z : NetTube N τ T ε)

theorem per_smul {p q : ℤ × ℤ} {k : ℤ} (h : p = q + k • τ) (w : ℤ × ℤ) : Z.φ (p + w) = Z.φ (q + w) := by
  rw [h, add_right_comm]; exact Z.periodic_mul _ _

theorem tri {p v : ℤ × ℤ} (hv : v ∈ dirs) (h : Act τ T p v) : N.srel ε (Z.φ p) (Z.φ (p + v)) (Z.φ (p + rot v)) := by
  obtain ⟨Δ, hΔ⟩ := exists_isTri p hv
  obtain ⟨f, hf, hm⟩ := Z.faces Δ (hΔ.active.mpr h)
  exact ⟨f, hf, (hΔ.match_eq _ _).symm.trans hm⟩

/-- A tight end, for triangles given by a corner and an edge. -/
theorem LowEnd.tri {Z : NetTube N τ T ε} {K : Finset (Fin n)} (h : Z.LowEnd K) {p v q w : ℤ × ℤ} (hv : v ∈ dirs)
    (hw : w ∈ dirs) (h1 : Act τ T p v) (h2 : Act τ T q w)
    (hl : height τ p ≤ 0 ∨ height τ (p + v) ≤ 0 ∨ height τ (p + rot v) ≤ 0) (e1 : Z.φ p = Z.φ q)
    (e2 : Z.φ (p + v) = Z.φ (q + w)) : Z.φ (p + rot v) = Z.φ (q + rot w) ∧ ((v = w ∧ ∃ k : ℤ, p = q + k • τ) ∨
      (height τ p + height τ q ≤ 0 ∧ height τ (p + v) + height τ (q + w) ≤ 0 ∧
        height τ (p + rot v) + height τ (q + rot w) ≤ 0)) := by
  have t1 := Z.tri hv h1
  have t2 := Z.tri hw h2
  rw [← e1, ← e2] at t2
  have e3 := srel_next Z.eps t1 t2
  refine ⟨e3, ?_⟩
  obtain ⟨Δ, hΔ⟩ := exists_isTri p hv
  obtain ⟨Δ', hΔ'⟩ := exists_isTri q hw
  obtain ⟨f, hf, hm⟩ := t1
  obtain ⟨n1, n2, n3⟩ := srel_ne Z.eps ⟨f, hf, hm⟩
  have hlow : ∃ z ∈ [(corners Δ).1, (corners Δ).2.1, (corners Δ).2.2], height τ z ≤ 0 := by
    rcases hl with k | k | k <;> exact ⟨_, hΔ.mem.mpr (by simp), k⟩
  rcases h.fold Δ Δ' (hΔ.active.mpr h1) (hΔ'.active.mpr h2) hlow f hf (by rw [hΔ.match_eq]; exact hm)
    (by rw [hΔ'.match_eq, ← e1, ← e2, ← e3]; exact hm) with ⟨k1, k, k2⟩ | k
  · left
    have hc : corners Δ = ((corners Δ').1 + k • τ, (corners Δ').2.1 + k • τ, (corners Δ').2.2 + k • τ) := by
      obtain ⟨t, i, j⟩ := Δ
      obtain ⟨t', i', j'⟩ := Δ'
      simp only at k1 k2
      subst k1
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at k2
      cases t <;> simp only [corners, Prod.ext_iff, Prod.fst_add, Prod.snd_add] <;> omega
    have hper : ∀ z : ℤ × ℤ, Z.φ (z + k • τ) = Z.φ z := fun z => Z.periodic_mul z k
    have fin : p = q + k • τ → p + v = q + w + k • τ → v = w ∧ ∃ k : ℤ, p = q + k • τ := fun a b => by
      refine ⟨?_, k, a⟩
      rw [a, add_right_comm] at b
      exact add_left_cancel (add_right_cancel b)
    rcases hΔ with c1 | c1 | c1 <;> rcases hΔ' with c2 | c2 | c2 <;> rw [c1, c2] at hc <;>
      simp only [Prod.mk.injEq] at hc <;> obtain ⟨a1, a2, a3⟩ := hc
    · exact fin a1 a2
    · have := congrArg Z.φ a1; rw [hper, ← e3] at this; exact absurd this.symm n3
    · have := congrArg Z.φ a1; rw [hper, ← e2] at this; exact absurd this n1
    · have := congrArg Z.φ a1; rw [hper, ← e1] at this; exact absurd this n3
    · exact fin a2 a3
    · have := congrArg Z.φ a1; rw [hper, ← e2] at this; exact absurd this.symm n2
    · have := congrArg Z.φ a1; rw [hper, ← e1] at this; exact absurd this.symm n1
    · have := congrArg Z.φ a1; rw [hper, ← e3] at this; exact absurd this n2
    · exact fin a3 a1
  · exact .inr ⟨k _ (hΔ.mem.mpr (by simp)) _ (hΔ'.mem.mpr (by simp)) e1,
      k _ (hΔ.mem.mpr (by simp)) _ (hΔ'.mem.mpr (by simp)) e2, k _ (hΔ.mem.mpr (by simp)) _ (hΔ'.mem.mpr (by simp)) e3⟩

/-- **Folded corners are low.** If an edge goes from a point `p` of positive height to one at height at most 0 whose image
is that of the inner point `q`, then the heights of `p` and `q` add to at most the circumference. -/
theorem LowEnd.bound {Z : NetTube N τ T ε} {K : Finset (Fin n)} (h : Z.LowEnd K) (hT : hexNorm τ ≤ T) {p v q : ℤ × ℤ}
    (hv : v ∈ dirs) (hp : 0 < height τ p) (hr : height τ (p + v) ≤ 0) (hq : 0 < height τ q) (hq' : height τ q < T)
    (he : Z.φ (p + v) = Z.φ q) : height τ p < T ∧ height τ p + height τ q ≤ hexNorm τ := by
  have h1 := (height_tri τ p hv).1
  have hp' : height τ p < T := by
    by_contra hcon
    exact Z.end_ne_inner (.inl (by omega)) hq hq' he
  refine ⟨hp', ?_⟩
  have ha : Act τ T p v := ⟨.inl hp', .inl hp⟩
  have hd := N.dirEdges_symm _ (srel_dir Z.eps (Z.tri hv ha))
  simp only at hd
  rw [he] at hd
  obtain ⟨v', hv', e⟩ := Z.neighbour hq hq' hd
  have hb : Act τ T (q + v') (-v') := ⟨.inr (.inl (by rwa [add_neg_cancel_right])), .inr (.inl (by rwa [add_neg_cancel_right]))⟩
  have h2 := height_dir τ q hv'
  obtain ⟨-, ⟨k1, k, k2⟩ | ⟨k1, -⟩⟩ := h.tri hv (neg_mem hv') ha hb (.inr (.inl hr)) e.symm (by rw [add_neg_cancel_right, he])
  · exfalso
    have : height τ (p + v) = height τ q := by
      rw [k1, k2, add_right_comm, add_neg_cancel_right]
      simp only [height, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    omega
  · omega

end NetTube

end Chambers
