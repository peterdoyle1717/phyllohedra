import Chambers.Tube.Weave

/-!
# Turning a tube by a sixth (spec notes/g1-specs/2026-12-16-converse-r1.md, §2)

The vertex map of a tube read through the rotation `rot` is again a tube (`NetTube.rotate`). So a tube of type `(a, b)`
has a tube of period `(a, b)` or `(b, a)` with sign 1 and the same length (`NetTube.exists_normal`). -/

namespace Chambers

open Classical Tube Net NetTube

variable {n : ℕ} {N : Net n} {τ σ : ℤ × ℤ} {T : ℕ} {ε : ℤ}

namespace Tube

/-- The piecewise linear extension at a point given by weights at the corners of any lattice triangle. -/
theorem extend_at (φ : ℤ × ℤ → Fin n) (p : ℤ × ℤ) {v : ℤ × ℤ} (hv : v ∈ dirs) {α β γ : ℝ} (h1 : 0 ≤ α) (h2 : 0 ≤ β)
    (h3 : 0 ≤ γ) (hs : α + β + γ = 1) :
    extend φ ((p.1 : ℝ) + β * v.1 + γ * (rot v).1, (p.2 : ℝ) + β * v.2 + γ * (rot v).2) =
      Pi.single (φ p) α + Pi.single (φ (p + v)) β + Pi.single (φ (p + rot v)) γ := by
  obtain ⟨x, y⟩ := p
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hv
  -- the point and the weights as `extend_up` and `extend_down` have them
  have up : ∀ (i j : ℤ) (β' γ' : ℝ) (P : ℝ × ℝ), 0 ≤ β' → 0 ≤ γ' → β' + γ' ≤ 1 → P.1 = i + β' → P.2 = j + γ' →
      extend φ P = Pi.single (φ (i, j)) (1 - β' - γ') + Pi.single (φ (i + 1, j)) β' + Pi.single (φ (i, j + 1)) γ' := by
    rintro i j β' γ' ⟨P1, P2⟩ k1 k2 k3 e1 e2
    simp only at e1 e2
    rw [e1, e2]; exact extend_up φ i j k1 k2 k3
  have down : ∀ (i j : ℤ) (β' γ' : ℝ) (P : ℝ × ℝ), β' ≤ 1 → γ' ≤ 1 → 1 ≤ β' + γ' → P.1 = i + β' → P.2 = j + γ' →
      extend φ P = Pi.single (φ (i + 1, j + 1)) (β' + γ' - 1) + Pi.single (φ (i + 1, j)) (1 - γ') +
        Pi.single (φ (i, j + 1)) (1 - β') := by
    rintro i j β' γ' ⟨P1, P2⟩ k1 k2 k3 e1 e2
    simp only at e1 e2
    rw [e1, e2]; exact extend_down φ i j k1 k2 k3
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [rot, Prod.mk_add_mk]
  · rw [up x y β γ _ h2 h3 (by linarith) (by push_cast; ring) (by push_cast; ring),
      show 1 - β - γ = α by linarith]
    simp
  · rw [down (x - 1) y (1 - γ) (β + γ) _ (by linarith) (by linarith) (by linarith) (by push_cast; ring)
      (by push_cast; ring), show 1 - γ + (β + γ) - 1 = β by ring, show 1 - (β + γ) = α by linarith,
      show 1 - (1 - γ) = γ by ring]
    simp [sub_eq_add_neg]; abel
  · rw [up (x - 1) y α β _ h1 h2 (by linarith) (by push_cast; linarith) (by push_cast; ring),
      show 1 - α - β = γ by linarith]
    simp [sub_eq_add_neg]; abel
  · rw [down (x - 1) (y - 1) (1 - β) (1 - γ) _ (by linarith) (by linarith) (by linarith) (by push_cast; ring)
      (by push_cast; ring), show 1 - β + (1 - γ) - 1 = α by linarith, show 1 - (1 - γ) = γ by ring,
      show 1 - (1 - β) = β by ring]
    simp [sub_eq_add_neg]; abel
  · rw [up x (y - 1) γ α _ h3 h1 (by linarith) (by push_cast; ring) (by push_cast; linarith),
      show 1 - γ - α = β by linarith]
    simp [sub_eq_add_neg]; abel
  · rw [down x (y - 1) (β + γ) (1 - β) _ (by linarith) (by linarith) (by linarith) (by push_cast; ring)
      (by push_cast; ring), show β + γ + (1 - β) - 1 = γ by ring, show 1 - (1 - β) = β by ring,
      show 1 - (β + γ) = α by linarith]
    simp [sub_eq_add_neg]; abel

/-- The rotation `rot` on the plane. -/
def rotR (P : ℝ × ℝ) : ℝ × ℝ := (-P.2, P.1 + P.2)

theorem extend_rot (φ : ℤ × ℤ → Fin n) (P : ℝ × ℝ) : extend (fun z => φ (rot z)) P = extend φ (rotR P) := by
  obtain ⟨p, v, α, β, γ, r, -⟩ := exists_rep (fun z => φ (rot z)) P
  have e := extend_at φ (rot p) (rot_mem r.dir) r.h1 r.h2 r.h3 r.sum
  have a : ∀ u, rot (p + u) = rot p + rot u := fun u => by
    ext <;> simp only [rot, Prod.fst_add, Prod.snd_add] <;> ring
  rw [r.val, a, a, ← e]
  congr 1
  ext
  · simp only [rotR, r.snd, rot]; push_cast; ring
  · simp only [rotR, r.fst, r.snd, rot]; push_cast; ring

theorem rot_add (z w : ℤ × ℤ) : rot (z + w) = rot z + rot w := by
  ext <;> simp only [rot, Prod.fst_add, Prod.snd_add] <;> ring

theorem height_rot_rot (σ z : ℤ × ℤ) : height (rot σ) (rot z) = height σ z := by simp only [height, rot]; ring

theorem heightR_rot (σ : ℤ × ℤ) (P : ℝ × ℝ) : heightR (rot σ) (rotR P) = heightR σ P := by
  simp only [heightR, rot, rotR]; push_cast; ring

theorem exists_rot (z : ℤ × ℤ) : ∃ w, rot w = z := ⟨(z.1 + z.2, -z.1), by ext <;> simp [rot]⟩

end Tube

/-- **The tube turned by a sixth.** -/
def NetTube.rotate (Z : NetTube N (rot σ) T ε) : NetTube N σ T ε where
  φ z := Z.φ (rot z)
  tau_ne h := Z.tau_ne (by rw [h]; rfl)
  T_pos := Z.T_pos
  eps := Z.eps
  periodic z := by rw [rot_add]; exact Z.periodic _
  faces Δ hΔ := by
    obtain ⟨v, hv, hT⟩ := exists_edge (Δ := Δ) (p := (corners Δ).1) (by simp)
    have ha := hT.active.mp hΔ
    have ha' : Act (rot σ) T (rot (corners Δ).1) (rot v) := by
      unfold Act at ha ⊢
      rwa [← rot_add, ← rot_add, height_rot_rot, height_rot_rot, height_rot_rot]
    obtain ⟨f, hf, h⟩ := Z.tri (rot_mem hv) ha'
    refine ⟨f, hf, ?_⟩
    rw [hT.match_eq (fun z => Z.φ (rot z)), rot_add, rot_add]
    exact h
  embedded P Q h1 h2 h3 h4 he := by
    rw [extend_rot, extend_rot] at he
    obtain ⟨k, hk⟩ := Z.embedded (rotR P) (rotR Q) (by rwa [heightR_rot]) (by rwa [heightR_rot]) (by rwa [heightR_rot])
      (by rwa [heightR_rot]) he
    rw [Prod.ext_iff] at hk
    obtain ⟨k1, k2⟩ := hk
    simp only [rotR, rot, Prod.fst_sub, Prod.snd_sub] at k1 k2
    push_cast at k1 k2
    refine ⟨k, Prod.ext ?_ ?_⟩
    · rw [Prod.fst_sub]; push_cast; linarith
    · rw [Prod.snd_sub]; push_cast; linarith
  flat z h0 h1 := Z.flat _ (by rwa [height_rot_rot]) (by rwa [height_rot_rot])
  end0 := by
    obtain ⟨z, h0, h1⟩ := Z.end0
    obtain ⟨y, rfl⟩ := exists_rot z
    exact ⟨y, by rwa [height_rot_rot] at h0, h1⟩
  end1 := by
    obtain ⟨z, h0, h1⟩ := Z.end1
    obtain ⟨y, rfl⟩ := exists_rot z
    exact ⟨y, by rwa [height_rot_rot] at h0, h1⟩

/-- **Normal form.** A tube of type `(a, b)` can be read with period `(a, b)` or `(b, a)` and sign 1. -/
theorem NetTube.exists_normal_type {a b : ℕ} (Z : NetTube N τ T ε) (h : HasType τ a b) : ∃ a' b' : ℕ,
    (a' = a ∧ b' = b ∨ a' = b ∧ b' = a) ∧ Nonempty (NetTube N ((a' : ℤ), (b' : ℤ)) T 1) := by
  -- by rotations to a period with nonnegative coordinates
  obtain ⟨σ, hσ, ⟨Y⟩⟩ : ∃ σ : ℤ × ℤ, (σ = ((a : ℤ), (b : ℤ)) ∨ σ = ((b : ℤ), (a : ℤ))) ∧ Nonempty (NetTube N σ T ε) := by
    obtain ⟨-, g, hg, h⟩ := h
    obtain ⟨p, q⟩ := τ
    have r : ∀ {σ : ℤ × ℤ}, NetTube N (rot σ) T ε → NetTube N σ T ε := fun Y => Y.rotate
    have e : ∀ {σ σ' : ℤ × ℤ}, σ = σ' → NetTube N σ T ε → NetTube N σ' T ε := fun e Y => e ▸ Y
    have t0 : NetTube N (p, q) T ε := Z
    have t1 : NetTube N (p + q, -p) T ε := r (e (by ext <;> simp only [rot] <;> ring) t0)
    have t2 : NetTube N (q, -p - q) T ε := r (e (by ext <;> simp only [rot] <;> ring) t1)
    have t3 : NetTube N (-p, -q) T ε := r (e (by ext <;> simp only [rot] <;> ring) t2)
    have t4 : NetTube N (-p - q, p) T ε := r (e (by ext <;> simp only [rot]; ring) t3)
    have t5 : NetTube N (-q, p + q) T ε := r (e (by ext <;> simp only [rot] <;> ring) t4)
    simp only [symmetries, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Prod.mk.injEq] at h <;> obtain ⟨h1, h2⟩ := h
    · exact ⟨_, .inl (Prod.ext h1 h2), ⟨t0⟩⟩
    · exact ⟨_, .inl (Prod.ext h1 h2), ⟨t5⟩⟩
    · exact ⟨_, .inl (Prod.ext h1 h2), ⟨t4⟩⟩
    · exact ⟨_, .inl (Prod.ext h1 h2), ⟨t3⟩⟩
    · exact ⟨_, .inl (Prod.ext h1 h2), ⟨t2⟩⟩
    · exact ⟨_, .inl (Prod.ext h1 h2), ⟨t1⟩⟩
    · exact ⟨_, .inr (Prod.ext h2 h1), ⟨t5⟩⟩
    · exact ⟨_, .inr (Prod.ext h2 h1), ⟨t0⟩⟩
    · exact ⟨_, .inr (Prod.ext h2 h1), ⟨t1⟩⟩
    · exact ⟨_, .inr (Prod.ext h2 h1), ⟨t2⟩⟩
    · exact ⟨_, .inr (Prod.ext h2 h1), ⟨t3⟩⟩
    · exact ⟨_, .inr (Prod.ext h2 h1), ⟨t4⟩⟩
  have fin : ∀ x y : ℕ, NetTube N ((x : ℤ), (y : ℤ)) T ε → Nonempty (NetTube N ((x : ℤ), (y : ℤ)) T 1) ∨
      Nonempty (NetTube N ((y : ℤ), (x : ℤ)) T 1) := fun x y Y => by
    rcases Y.eps with rfl | rfl
    · exact .inl ⟨Y⟩
    · obtain ⟨Y', -⟩ := Y.reflect
      exact .inr ⟨Y'⟩
  have key : ∀ x y : ℕ, (x = a ∧ y = b ∨ x = b ∧ y = a) → NetTube N ((x : ℤ), (y : ℤ)) T ε → ∃ a' b' : ℕ,
      (a' = a ∧ b' = b ∨ a' = b ∧ b' = a) ∧ Nonempty (NetTube N ((a' : ℤ), (b' : ℤ)) T 1) := fun x y hxy Y => by
    rcases fin _ _ Y with h | h
    · exact ⟨x, y, by omega, h⟩
    · exact ⟨y, x, by omega, h⟩
  rcases hσ with rfl | rfl
  · exact key a b (.inl ⟨rfl, rfl⟩) Y
  · exact key b a (.inr ⟨rfl, rfl⟩) Y

/-- The same, with the sum and the greatest common divisor of the type. -/
theorem NetTube.exists_normal {a b : ℕ} (Z : NetTube N τ T ε) (h : HasType τ a b) : ∃ a' b' : ℕ, a' + b' = a + b ∧
    Nat.gcd a' b' = Nat.gcd a b ∧ Nonempty (NetTube N ((a' : ℤ), (b' : ℤ)) T 1) := by
  obtain ⟨a', b', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hY⟩ := Z.exists_normal_type h
  · exact ⟨_, _, rfl, rfl, hY⟩
  · exact ⟨_, _, by omega, Nat.gcd_comm _ _, hY⟩

end Chambers
