import Chambers.Tube.Defs
import Chambers.Examples.Nets

/-!
# A net with no vertex of degree 6 is not a phyllohedron

A test of the definitions of `Chambers/Tube/Defs.lean` (G1 spec r2, §6.8): on the tetrahedron and the octahedron,
where no vertex has degree 6, `Net.Phyllohedron` fails for every type.

The proof: the lattice symmetries carry heights to heights up to sign, so a tube of type `(a, b)` has a lattice point
of height `a`; if `a < T` that point is inside the strip and has degree 6. So `T ≤ a`, and `(a + b)² < 2T` forces
`(a, b) = (1, 0)` and `T = 1`; but then two corners of an active triangle differ by the period and go to one vertex,
and no face has a repeated vertex.
-/

namespace Chambers

namespace Tube

/-- Every symmetry carries heights to heights, up to sign. -/
theorem height_sym {g : ℤ × ℤ → ℤ × ℤ} (hg : g ∈ symmetries) (τ z : ℤ × ℤ) :
    height (g τ) (g z) = height τ z ∨ height (g τ) (g z) = -height τ z := by
  simp only [symmetries, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only [height] <;> first | (left; ring1) | (right; ring1)

/-- Every symmetry is onto. -/
theorem sym_surj {g : ℤ × ℤ → ℤ × ℤ} (hg : g ∈ symmetries) (w : ℤ × ℤ) : ∃ z, g z = w := by
  simp only [symmetries, List.mem_cons, List.not_mem_nil, or_false] at hg
  obtain ⟨x, y⟩ := w
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(x, y), rfl⟩
  · exact ⟨(x + y, -x), by ext <;> dsimp only <;> ring⟩
  · exact ⟨(y, -x - y), by ext <;> dsimp only; ring⟩
  · exact ⟨(-x, -y), by simp⟩
  · exact ⟨(-x - y, x), by ext <;> dsimp only; ring⟩
  · exact ⟨(-y, x + y), by ext <;> dsimp only <;> ring⟩
  · exact ⟨(x + y, -y), by ext <;> dsimp only <;> ring⟩
  · exact ⟨(y, x), rfl⟩
  · exact ⟨(-x, x + y), by ext <;> dsimp only <;> ring⟩
  · exact ⟨(-x - y, y), by ext <;> dsimp only; ring⟩
  · exact ⟨(-y, -x), by simp⟩
  · exact ⟨(x, -x - y), by ext <;> dsimp only; ring⟩

/-- A period of type `(a, b)` has a lattice point of height `a`. -/
theorem exists_height_eq {τ : ℤ × ℤ} {a b : ℕ} (h : HasType τ a b) : ∃ z, height τ z = a := by
  obtain ⟨-, g, hg, hgτ⟩ := h
  obtain ⟨z, hz⟩ := sym_surj hg (0, -1)
  have hw : height (g τ) (g z) = a := by rw [hgτ, hz]; simp [height]
  rcases height_sym hg τ z with e | e
  · exact ⟨z, by rw [← e, hw]⟩
  · refine ⟨-z, ?_⟩
    have : height τ (-z) = -height τ z := by simp only [height, Prod.fst_neg, Prod.snd_neg]; ring
    rw [this, ← neg_eq_iff_eq_neg.mpr e, hw, neg_neg]

/-- A period of type `(1, 0)` is one of the six unit vectors. -/
theorem unit_of_type {τ : ℤ × ℤ} (h : HasType τ 1 0) :
    τ = (1, 0) ∨ τ = (0, 1) ∨ τ = (-1, 1) ∨ τ = (-1, 0) ∨ τ = (0, -1) ∨ τ = (1, -1) := by
  obtain ⟨-, g, hg, hgτ⟩ := h
  obtain ⟨p, q⟩ := τ
  simp only [symmetries, List.mem_cons, List.not_mem_nil, or_false] at hg
  simp only [Prod.mk.injEq]
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Prod.mk.injEq, Nat.cast_one, Nat.cast_zero] at hgτ <;> omega

end Tube

open Tube

/-- No face has a repeated vertex, so `faceMatch` of a triple with a repeated vertex is `0`. -/
theorem faceMatch_rep {n : ℕ} (N : Net n) {f : Tri n} (hf : f ∈ N.faces) (x y : Fin n) :
    faceMatch (x, x, y) f = 0 ∧ faceMatch (x, y, x) f = 0 ∧ faceMatch (y, x, x) f = 0 := by
  obtain ⟨p, q, r⟩ := f
  obtain ⟨h1, h2, h3⟩ := N.distinct _ hf
  simp only at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩ <;> simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] <;>
    split_ifs with ha hb <;> first | rfl | (exfalso; aesop)

/-- **A net with no vertex of degree 6 is not a phyllohedron**, of any type. -/
theorem Net.not_phyllohedron_of_no_six {n : ℕ} (N : Net n) (h : ∀ v, (linkOf N.faces v).length ≠ 6) (a b : ℕ) :
    ¬ N.Phyllohedron a b := by
  rintro ⟨-, τ, T, ε, hty, ⟨t⟩, hT⟩
  obtain ⟨z, hz⟩ := exists_height_eq hty
  -- `T ≤ a`: otherwise the point of height `a` is inside the strip
  have hTa : T ≤ a := by
    by_contra hlt
    push Not at hlt
    have ha : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · subst h0
        have hb : b = 0 := Nat.le_zero.mp hty.1
        subst hb
        obtain ⟨-, g, hg, hgτ⟩ := hty
        have hz0 : ∀ w, height τ w = 0 := fun w => by
          rcases height_sym hg τ w with e | e <;> rw [hgτ] at e <;> simp only [height] at e ⊢ <;> push_cast at e <;>
            linarith
        exfalso
        apply t.tau_ne
        have h1 := hz0 (1, 0)
        have h2 := hz0 (0, 1)
        simp only [height] at h1 h2
        ext <;> simp <;> linarith
      · exact h0
    exact h _ (t.flat z (by rw [hz]; exact_mod_cast ha) (by rw [hz]; exact_mod_cast hlt))
  have hab : a + b = 1 := by nlinarith [hty.1]
  have ha1 : a = 1 := by omega
  have hb0 : b = 0 := by omega
  subst ha1; subst hb0
  have hT1 : T = 1 := by have := t.T_pos; omega
  subst hT1
  -- the period is a unit vector; an active triangle has two corners differing by it
  rcases unit_of_type hty with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨f, hf, hm⟩ := t.faces (true, (0, -1)) (by norm_num [Active, corners, height])
    have e := t.periodic (0, -1)
    simp only [corners] at hm
    norm_num at hm e
    rw [e] at hm
    rw [(faceMatch_rep N hf _ _).1] at hm
    rcases t.eps with h' | h' <;> omega
  · obtain ⟨f, hf, hm⟩ := t.faces (true, (0, 0)) (by norm_num [Active, corners, height])
    have e := t.periodic (0, 0)
    simp only [corners] at hm
    norm_num at hm e
    rw [e] at hm
    rw [(faceMatch_rep N hf _ _).2.1] at hm
    rcases t.eps with h' | h' <;> omega
  · obtain ⟨f, hf, hm⟩ := t.faces (true, (0, 0)) (by norm_num [Active, corners, height])
    have e := t.periodic (1, 0)
    simp only [corners] at hm
    norm_num at hm e
    rw [e] at hm
    rw [(faceMatch_rep N hf _ _).2.2] at hm
    rcases t.eps with h' | h' <;> omega
  · obtain ⟨f, hf, hm⟩ := t.faces (true, (0, 0)) (by norm_num [Active, corners, height])
    have e := t.periodic (1, 0)
    simp only [corners] at hm
    norm_num at hm e
    rw [← e] at hm
    rw [(faceMatch_rep N hf _ _).1] at hm
    rcases t.eps with h' | h' <;> omega
  · obtain ⟨f, hf, hm⟩ := t.faces (true, (-1, 0)) (by norm_num [Active, corners, height])
    have e := t.periodic (-1, 1)
    simp only [corners] at hm
    norm_num at hm e
    rw [← e] at hm
    rw [(faceMatch_rep N hf _ _).2.1] at hm
    rcases t.eps with h' | h' <;> omega
  · obtain ⟨f, hf, hm⟩ := t.faces (true, (-1, 0)) (by norm_num [Active, corners, height])
    have e := t.periodic (-1, 1)
    simp only [corners] at hm
    norm_num at hm e
    rw [e] at hm
    rw [(faceMatch_rep N hf _ _).2.2] at hm
    rcases t.eps with h' | h' <;> omega

theorem Examples.tetra_not_phyllohedron (a b : ℕ) : ¬ Examples.tetra.Phyllohedron a b :=
  Examples.tetra.not_phyllohedron_of_no_six (by decide +kernel) a b

theorem Examples.octa_not_phyllohedron (a b : ℕ) : ¬ Examples.octa.Phyllohedron a b :=
  Examples.octa.not_phyllohedron_of_no_six (by decide +kernel) a b

end Chambers
