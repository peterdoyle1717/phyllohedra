import Chambers.Tube.Faces

/-!
# A tube turned upside down (spec notes/g1-specs/2026-12-16-splice-r1.md, §2)

For a lattice point `w` at height `T`, the half turn `z ↦ w − z` exchanges the two end lines of a tube of length `T`
and keeps the orientation of the lattice. `NetTube.turn` is the same tube read through it: the period, the length
and the sign do not change, and the two end pieces are exchanged (`NetTube.Ends.turn`). -/

namespace Chambers

open Tube

variable {n : ℕ} {N : Net n} {τ : ℤ × ℤ} {T : ℕ} {ε : ℤ} {K₀ K₁ : Finset (Fin n)}

namespace Tube

/-- The lattice triangle that the half turn `z ↦ w − z` makes of `Δ`. -/
def turnTri (w : ℤ × ℤ) (Δ : Bool × (ℤ × ℤ)) : Bool × (ℤ × ℤ) := (!Δ.1, (w.1 - Δ.2.1 - 1, w.2 - Δ.2.2 - 1))

theorem height_turn (τ w z : ℤ × ℤ) : height τ (w - z) = height τ w - height τ z := by
  simp only [height, Prod.fst_sub, Prod.snd_sub]; ring

theorem turnTri_turnTri (w : ℤ × ℤ) (Δ : Bool × (ℤ × ℤ)) : turnTri w (turnTri w Δ) = Δ := by
  obtain ⟨t, i, j⟩ := Δ
  simp only [turnTri, Bool.not_not, Prod.mk.injEq, true_and]
  constructor <;> ring

/-- The corners of the turned triangle are the turned corners, in the same cyclic order. -/
theorem corners_turn (w : ℤ × ℤ) (Δ : Bool × (ℤ × ℤ)) :
    corners (turnTri w Δ) = (w - (corners Δ).2.2, w - (corners Δ).1, w - (corners Δ).2.1) ∨
      corners (turnTri w Δ) = (w - (corners Δ).2.1, w - (corners Δ).2.2, w - (corners Δ).1) := by
  obtain ⟨a, b⟩ := w
  obtain ⟨t, i, j⟩ := Δ
  cases t
  · right; simp only [turnTri, corners, Bool.not_false, Prod.mk_sub_mk, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ring
  · left; simp only [turnTri, corners, Bool.not_true, Prod.mk_sub_mk, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

theorem mem_corners_turn {w z : ℤ × ℤ} {Δ : Bool × (ℤ × ℤ)}
    (hz : z ∈ [(corners Δ).1, (corners Δ).2.1, (corners Δ).2.2]) :
    w - z ∈ [(corners (turnTri w Δ)).1, (corners (turnTri w Δ)).2.1, (corners (turnTri w Δ)).2.2] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
  rcases corners_turn w Δ with h | h <;> rw [h] <;> rcases hz with rfl | rfl | rfl <;> simp

theorem active_turn {w : ℤ × ℤ} (hw : height τ w = T) {Δ : Bool × (ℤ × ℤ)} (h : Active τ T Δ) :
    Active τ T (turnTri w Δ) := by
  simp only [Active] at h ⊢
  rcases corners_turn w Δ with e | e <;> rw [e] <;> simp only [height_turn, hw] <;> omega

theorem faceMatch_turn (φ : ℤ × ℤ → Fin n) (w : ℤ × ℤ) (Δ : Bool × (ℤ × ℤ)) (f : Tri n) :
    faceMatch (φ (w - (corners Δ).1), φ (w - (corners Δ).2.1), φ (w - (corners Δ).2.2)) f =
      faceMatch (φ (corners (turnTri w Δ)).1, φ (corners (turnTri w Δ)).2.1, φ (corners (turnTri w Δ)).2.2) f := by
  rcases corners_turn w Δ with e | e <;> rw [e]
  · exact match_rot
  · exact match_rot.symm

theorem extend_turn (φ : ℤ × ℤ → Fin n) (w : ℤ × ℤ) (P : ℝ × ℝ) :
    extend (fun z => φ (w - z)) P = extend φ ((w.1 : ℝ) - P.1, (w.2 : ℝ) - P.2) := by
  obtain ⟨X, Y⟩ := P
  obtain ⟨a, b⟩ := w
  set i := ⌊X⌋ with hi
  set j := ⌊Y⌋ with hj
  obtain ⟨α, hα, a0, a1⟩ : ∃ α : ℝ, X = i + α ∧ 0 ≤ α ∧ α < 1 :=
    ⟨X - i, by ring, sub_nonneg.mpr (Int.floor_le X), by have := Int.lt_floor_add_one X; linarith⟩
  obtain ⟨β, hβ, b0, b1⟩ : ∃ β : ℝ, Y = j + β ∧ 0 ≤ β ∧ β < 1 :=
    ⟨Y - j, by ring, sub_nonneg.mpr (Int.floor_le Y), by have := Int.lt_floor_add_one Y; linarith⟩
  have e : (((a : ℝ) - X, (b : ℝ) - Y) : ℝ × ℝ) =
      (((a - i - 1 : ℤ) : ℝ) + (1 - α), ((b - j - 1 : ℤ) : ℝ) + (1 - β)) := by
    rw [hα, hβ]; push_cast; ext <;> simp <;> ring
  simp only
  rw [e, hα, hβ]
  have p1 : a - i - 1 + 1 = a - i := by ring
  have p2 : b - j - 1 + 1 = b - j := by ring
  have p3 : a - (i + 1) = a - i - 1 := by ring
  have p4 : b - (j + 1) = b - j - 1 := by ring
  rcases le_total (α + β) 1 with h | h
  · rw [extend_up _ i j a0 b0 h, extend_down φ (a - i - 1) (b - j - 1) (by linarith) (by linarith) (by linarith)]
    simp only [Prod.mk_sub_mk, p1, p2, p3, p4]
    rw [show 1 - α + (1 - β) - 1 = 1 - α - β by ring, show 1 - (1 - α) = α by ring, show 1 - (1 - β) = β by ring]
    abel
  · rw [extend_down _ i j a1.le b1.le h, extend_up φ (a - i - 1) (b - j - 1) (by linarith) (by linarith) (by linarith)]
    simp only [Prod.mk_sub_mk, p1, p2, p3, p4]
    rw [show 1 - (1 - α) - (1 - β) = α + β - 1 by ring]
    abel

end Tube

/-- **The tube turned upside down**, by the half turn `z ↦ w − z` about half a lattice point `w` of height `T`. -/
def NetTube.turn (Z : NetTube N τ T ε) (w : ℤ × ℤ) (hw : height τ w = T) : NetTube N τ T ε where
  φ z := Z.φ (w - z)
  tau_ne := Z.tau_ne
  T_pos := Z.T_pos
  eps := Z.eps
  periodic z := by
    rw [← Z.periodic (w - (z + τ))]
    congr 1
    abel
  faces Δ hΔ := by
    obtain ⟨f, hf, h⟩ := Z.faces _ (active_turn hw hΔ)
    exact ⟨f, hf, (faceMatch_turn Z.φ w Δ f).trans h⟩
  embedded P Q h1 h2 h3 h4 h := by
    have hR : ∀ P : ℝ × ℝ, heightR τ ((w.1 : ℝ) - P.1, (w.2 : ℝ) - P.2) = T - heightR τ P := fun P => by
      have hw' : (τ.2 : ℝ) * w.1 - τ.1 * w.2 = T := by exact_mod_cast hw
      simp only [heightR]
      linear_combination hw'
    rw [extend_turn, extend_turn] at h
    obtain ⟨k, hk⟩ := Z.embedded _ _ (by rw [hR]; linarith) (by rw [hR]; linarith) (by rw [hR]; linarith)
      (by rw [hR]; linarith) h
    refine ⟨-k, ?_⟩
    rw [Prod.mk_sub_mk, Prod.mk.injEq] at hk
    obtain ⟨k1, k2⟩ := hk
    push_cast at k1 k2
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sub]; push_cast; linarith
    · simp only [Prod.snd_sub]; push_cast; linarith
  flat z h1 h2 := Z.flat _ (by rw [height_turn, hw]; omega) (by rw [height_turn, hw]; omega)
  end0 := by
    obtain ⟨z, h1, h2⟩ := Z.end1
    exact ⟨w - z, by rw [height_turn, hw, h1]; ring, by rwa [sub_sub_cancel]⟩
  end1 := by
    obtain ⟨z, h1, h2⟩ := Z.end0
    exact ⟨w - z, by rw [height_turn, hw, h1]; ring, by rwa [sub_sub_cancel]⟩

section

variable (Z : NetTube N τ T ε) (w : ℤ × ℤ) (hw : height τ w = T)

@[simp] theorem NetTube.turn_φ (z : ℤ × ℤ) : (Z.turn w hw).φ z = Z.φ (w - z) := rfl

theorem NetTube.turn_inner (v : Fin n) : (Z.turn w hw).Inner v ↔ Z.Inner v := by
  constructor
  · rintro ⟨z, h1, h2, h3⟩
    exact ⟨w - z, by rw [height_turn, hw]; omega, by rw [height_turn, hw]; omega, h3⟩
  · rintro ⟨z, h1, h2, h3⟩
    exact ⟨w - z, by rw [height_turn, hw]; omega, by rw [height_turn, hw]; omega, by rwa [turn_φ, sub_sub_cancel]⟩

theorem NetTube.turn_covers (f : Tri n) : (Z.turn w hw).Covers f ↔ Z.Covers f := by
  constructor
  · rintro ⟨Δ, h1, h2⟩
    exact ⟨_, active_turn hw h1, by rwa [← faceMatch_turn]⟩
  · rintro ⟨Δ, h1, h2⟩
    refine ⟨_, active_turn hw h1, ?_⟩
    simp only [turn_φ]
    rwa [faceMatch_turn, turnTri_turnTri]

/-- The end pieces of the turned tube are those of the tube, exchanged. -/
theorem NetTube.Ends.turn {Z : NetTube N τ T ε} (h : Z.Ends K₀ K₁) (w : ℤ × ℤ) (hw : height τ w = T) :
    (Z.turn w hw).Ends K₁ K₀ where
  disjoint := h.disjoint.symm
  cover v := by rw [NetTube.turn_inner, ← h.cover v, or_comm]
  near0 Δ hΔ z hz h0 hi := by
    rw [NetTube.turn_inner] at hi
    exact h.near1 _ (active_turn hw hΔ) _ (mem_corners_turn hz) (by rw [height_turn, hw]; omega) hi
  near1 Δ hΔ z hz h1 hi := by
    rw [NetTube.turn_inner] at hi
    exact h.near0 _ (active_turn hw hΔ) _ (mem_corners_turn hz) (by rw [height_turn, hw]; omega) hi
  beyond f hf hc := (h.beyond f hf fun hc' => hc ((NetTube.turn_covers Z w hw f).mpr hc')).symm

end

/-- There is a lattice point of height `T`. -/
theorem NetTube.exists_top (Z : NetTube N τ T ε) : ∃ w, height τ w = T := Z.end1.imp fun _ h => h.1

end Chambers
