import Chambers.Tube.Splice

/-!
# A tube from lattice data

For an explicit net: `LatticeTube N τ T ε φ` holds conditions on the vertex map `φ` at lattice points and lattice
triangles only. They give a tube (`LatticeTube.tube`), which is tight at the end at height 0 when the end piece has
curvature 6 (`LatticeTube.lowEnd`). For the period `(a, b)` with `a > 0` the two conditions on pairs need checking only
for points with first coordinate in `[0, a)` (`mid_of_window`, `fold_of_window`). -/

namespace Chambers

open Classical Tube Net NetTube

variable {n : ℕ} {N : Net n} {τ : ℤ × ℤ} {T : ℕ} {ε : ℤ} {φ : ℤ × ℤ → Fin n} {K : Finset (Fin n)}

/-- Lattice data for a tube: `NetTube` with the embedding replaced by conditions on lattice points (`mid`) and on pairs
of lattice triangles with one directed image edge (`fold`). Sufficient for a tube, not necessary: `fold` fails for some
tubes shorter than their circumference, where two triangles with one image meet the open strip in different parts. -/
structure LatticeTube (N : Net n) (τ : ℤ × ℤ) (T : ℕ) (ε : ℤ) (φ : ℤ × ℤ → Fin n) : Prop where
  tau_ne : τ ≠ 0
  T_pos : 0 < T
  eps : ε = 1 ∨ ε = -1
  periodic : ∀ z, φ (z + τ) = φ z
  face : ∀ p v, v ∈ dirs → Act τ T p v → N.srel ε (φ p) (φ (p + v)) (φ (p + rot v))
  mid : ∀ p q, 0 < height τ p → height τ p < T → 0 < height τ q → height τ q < T → φ p = φ q → ∃ k : ℤ, p = q + k • τ
  fold : ∀ p v q u, v ∈ dirs → u ∈ dirs → Act τ T p v → Act τ T q u → φ p = φ q → φ (p + v) = φ (q + u) →
    Folded τ T p v q u
  flat : ∀ z, 0 < height τ z → height τ z < T → (linkOf N.faces (φ z)).length = 6
  end0 : ∃ z, height τ z = 0 ∧ (linkOf N.faces (φ z)).length ≠ 6
  end1 : ∃ z, height τ z = T ∧ (linkOf N.faces (φ z)).length ≠ 6

/-- **The tube of lattice data.** -/
def LatticeTube.tube (h : LatticeTube N τ T ε φ) : NetTube N τ T ε where
  φ := φ
  tau_ne := h.tau_ne
  T_pos := h.T_pos
  eps := h.eps
  periodic := h.periodic
  faces Δ hΔ := by
    obtain ⟨v, hv, hT⟩ := exists_edge (Δ := Δ) (p := (corners Δ).1) (by simp)
    obtain ⟨f, hf, e⟩ := h.face _ _ hv (hT.active.mp hΔ)
    exact ⟨f, hf, by rw [hT.match_eq]; exact e⟩
  embedded A B := embedded_of_folded h.eps h.face h.mid h.fold A B
  flat := h.flat
  end0 := h.end0
  end1 := h.end1

@[simp] theorem LatticeTube.tube_φ (h : LatticeTube N τ T ε φ) : h.tube.φ = φ := rfl

/-- A triangle is determined, up to a translation, by an edge vector. -/
theorem Tube.IsTri.same {Δ Δ' : Bool × (ℤ × ℤ)} {p q v t : ℤ × ℤ} (hv : v ∈ dirs) (h : IsTri Δ p v) (h' : IsTri Δ' q v)
    (he : p = q + t) : Δ.1 = Δ'.1 ∧ Δ.2 = Δ'.2 + t := by
  obtain ⟨x, i, j⟩ := Δ
  obtain ⟨x', i', j'⟩ := Δ'
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  obtain ⟨t1, t2⟩ := t
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at he
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hv
  simp only [Prod.mk_add_mk, Prod.mk.injEq]
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> cases x <;> cases x' <;>
    simp only [IsTri, corners, rot, Prod.mk_add_mk, Prod.mk.injEq] at h h' <;>
    first
      | exact ⟨rfl, by omega, by omega⟩
      | exfalso; omega

/-- **The end at height 0 is tight** when its piece has curvature 6. -/
theorem LatticeTube.lowEnd (h : LatticeTube N τ T ε φ) (hT : hexNorm τ ≤ T) (hK : ∑ v ∈ K, N.deficit v = 6) :
    h.tube.LowEnd K where
  deficit := hK
  fold Δ Δ' hΔ hΔ' hlow f hf e1 e2 := by
    have hε0 : ε ≠ 0 := by rcases h.eps with h | h <;> rw [h] <;> decide
    simp only [tube_φ] at e1 e2 ⊢
    obtain ⟨p, v, hv, t1⟩ : ∃ p, ∃ v ∈ dirs, IsTri Δ p v := ⟨(corners Δ).1, exists_edge (by simp)⟩
    rw [t1.match_eq] at e1
    have a1 := t1.active.mp hΔ
    -- the corner of the second triangle with the same image
    obtain ⟨q, hq, hpq⟩ : ∃ q ∈ [(corners Δ').1, (corners Δ').2.1, (corners Δ').2.2], φ p = φ q := by
      have hm : φ p ∈ f.verts := by rw [verts_of_match (by rw [e1]; exact hε0)]; simp
      rcases mem_of_faceMatch (by rw [e2]; exact hε0) hm with k | k | k <;> exact ⟨_, by simp, k⟩
    obtain ⟨u, hu, t2⟩ := exists_edge hq
    rw [t2.match_eq, ← hpq] at e2
    have a2 := t2.active.mp hΔ'
    obtain ⟨m1, m2⟩ := match_unique hf h.eps e1 e2
    obtain ⟨d1, d2, d3⟩ := srel_ne h.eps (h.face p v hv a1)
    have hp := height_tri τ p hv
    have hq' := height_tri τ q hu
    have hl : height τ p ≤ 0 ∨ height τ (p + v) ≤ 0 ∨ height τ (p + rot v) ≤ 0 := by
      obtain ⟨z, hz, hz0⟩ := hlow
      rcases t1.mem.mp hz with rfl | rfl | rfl <;> tauto
    rcases h.fold p v q u hv hu a1 a2 hpq m1 with ⟨rfl, k, hk⟩ | ⟨g1, g2, g3⟩ | g
    · obtain ⟨r1, r2⟩ := t1.same hv t2 hk
      exact .inl ⟨r1, k, r2⟩
    · right
      intro z hz z' hz' he
      rcases t1.mem.mp hz with rfl | rfl | rfl <;> rcases t2.mem.mp hz' with rfl | rfl | rfl
      · exact g1
      · exact absurd (he.trans m1.symm) d1
      · exact absurd (he.trans m2.symm) d3.symm
      · exact absurd (he.trans hpq.symm) d1.symm
      · exact g2
      · exact absurd (he.trans m2.symm) d2
      · exact absurd (he.trans hpq.symm) d3
      · exact absurd (he.trans m1.symm) d2.symm
      · exact g3
    · exfalso
      have := a2.1
      omega

/-! ## Checking one period -/

variable {a b : ℕ}

theorem eq_wrap (a b : ℕ) (p : ℤ × ℤ) : p = wrap a b p + (p.1 / a) • ((a : ℤ), (b : ℤ)) := by
  rw [wrap_eq, neg_smul]; abel

theorem wrap_bounds (ha : 0 < a) (p : ℤ × ℤ) : 0 ≤ (wrap a b p).1 ∧ (wrap a b p).1 < a :=
  ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

theorem apply_wrap (per : ∀ z, φ (z + ((a : ℤ), (b : ℤ))) = φ z) (p w : ℤ × ℤ) : φ (wrap a b p + w) = φ (p + w) := by
  have key : ∀ (k : ℤ) z, φ (z + k • ((a : ℤ), (b : ℤ))) = φ z := fun k z => by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih => rw [add_smul, one_smul, ← add_assoc, per, ih]
    | pred k ih => rw [← ih, ← per (z + (-(k : ℤ) - 1) • _), sub_smul, one_smul]; congr 1; abel
  rw [wrap_eq, add_right_comm, key]

theorem height_wrap_add (p w : ℤ × ℤ) :
    height ((a : ℤ), (b : ℤ)) (wrap a b p + w) = height ((a : ℤ), (b : ℤ)) (p + w) := by
  rw [height_add, height_wrap, ← height_add]

/-- `LatticeTube.mid` from one period. -/
theorem mid_of_window (ha : 0 < a) (per : ∀ z, φ (z + ((a : ℤ), (b : ℤ))) = φ z)
    (h : ∀ p q : ℤ × ℤ, 0 ≤ p.1 → p.1 < a → 0 ≤ q.1 → q.1 < a → 0 < height ((a : ℤ), (b : ℤ)) p →
      height ((a : ℤ), (b : ℤ)) p < T → 0 < height ((a : ℤ), (b : ℤ)) q → height ((a : ℤ), (b : ℤ)) q < T →
      φ p = φ q → p = q) (p q : ℤ × ℤ) (h1 : 0 < height ((a : ℤ), (b : ℤ)) p) (h2 : height ((a : ℤ), (b : ℤ)) p < T)
    (h3 : 0 < height ((a : ℤ), (b : ℤ)) q) (h4 : height ((a : ℤ), (b : ℤ)) q < T) (he : φ p = φ q) :
    ∃ k : ℤ, p = q + k • ((a : ℤ), (b : ℤ)) := by
  have e1 := apply_wrap per p 0
  have e2 := apply_wrap per q 0
  simp only [add_zero] at e1 e2
  exact wrap_inj (h _ _ (wrap_bounds ha p).1 (wrap_bounds ha p).2 (wrap_bounds ha q).1 (wrap_bounds ha q).2
    (by rwa [height_wrap]) (by rwa [height_wrap]) (by rwa [height_wrap]) (by rwa [height_wrap]) (by rw [e1, e2, he]))

/-- `LatticeTube.fold` from one period. -/
theorem fold_of_window (ha : 0 < a) (per : ∀ z, φ (z + ((a : ℤ), (b : ℤ))) = φ z)
    (h : ∀ p v q u : ℤ × ℤ, 0 ≤ p.1 → p.1 < a → 0 ≤ q.1 → q.1 < a → v ∈ dirs → u ∈ dirs →
      Act ((a : ℤ), (b : ℤ)) T p v → Act ((a : ℤ), (b : ℤ)) T q u → φ p = φ q → φ (p + v) = φ (q + u) →
      Folded ((a : ℤ), (b : ℤ)) T p v q u) (p v q u : ℤ × ℤ) (hv : v ∈ dirs) (hu : u ∈ dirs)
    (h1 : Act ((a : ℤ), (b : ℤ)) T p v) (h2 : Act ((a : ℤ), (b : ℤ)) T q u) (e1 : φ p = φ q)
    (e2 : φ (p + v) = φ (q + u)) : Folded ((a : ℤ), (b : ℤ)) T p v q u := by
  have f1 := apply_wrap per p 0
  have f2 := apply_wrap per q 0
  simp only [add_zero] at f1 f2
  have key := h (wrap a b p) v (wrap a b q) u (wrap_bounds ha p).1 (wrap_bounds ha p).2 (wrap_bounds ha q).1
    (wrap_bounds ha q).2 hv hu (by unfold Act at h1 ⊢; rwa [height_wrap, height_wrap_add, height_wrap_add])
    (by unfold Act at h2 ⊢; rwa [height_wrap, height_wrap_add, height_wrap_add]) (by rw [f1, f2, e1])
    (by rw [apply_wrap per, apply_wrap per, e2])
  unfold Folded at key ⊢
  simp only [height_wrap, height_wrap_add] at key
  rcases key with ⟨k1, k, k2⟩ | k | k
  · refine .inl ⟨k1, ?_⟩
    refine ⟨p.1 / a + k - q.1 / a, ?_⟩
    have g1 := eq_wrap a b p
    have g2 := eq_wrap a b q
    generalize p.1 / (a : ℤ) = r at g1 ⊢
    generalize q.1 / (a : ℤ) = s at g2 ⊢
    rw [g1, k2, sub_smul, add_smul]
    nth_rewrite 2 [g2]
    abel
  · exact .inr (.inl k)
  · exact .inr (.inr k)

end Chambers
