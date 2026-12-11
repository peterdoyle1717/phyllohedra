import Chambers.SixNet.Upper.Assembly224o
import Chambers.SixNet.Upper.List206
import Chambers.SixNet.Upper.Outside222

/-! Round 224 (Opus seat). Link facts used by the move residuals: the iterates of the link successor are periodic
with period the degree, injective below it, and cover the link; a face is determined by any of its three darts. -/

namespace Chambers.R224o
open PC Classical
variable {n : ℕ} {N : Net n}

theorem link_orbit_spec {v x : Fin n} (he : (v, x) ∈ dirEdges N.faces) :
    (N.succAt v)^[(linkOf N.faces v).length] x = x ∧
    Set.InjOn (fun i => (N.succAt v)^[i] x) (Set.Iio (linkOf N.faces v).length) ∧
    ∀ y, (v, y) ∈ dirEdges N.faces → ∃ i < (linkOf N.faces v).length, (N.succAt v)^[i] x = y := by
  have ha := N.mem_linkSupport_iff.mpr he
  have ho := orbit_spec (N.linkSupport_nodup v) ha
    (fun z hz => N.succAt_mem_linkSupport hz)
    (fun z hz w hw => N.exists_iterate_of_reflTransGen ((N.link v).2 z hz w hw))
  have hl : (linkSupport N.faces v).length = (linkOf N.faces v).length := by
    simp only [linkSupport, List.length_map]
  rw [hl] at ho
  exact ⟨ho.1, ho.2.1, fun y hy => ho.2.2 y (N.mem_linkSupport_iff.mpr hy)⟩

theorem iter_inj_lt {v x : Fin n} (he : (v, x) ∈ dirEdges N.faces) {t t' : ℕ}
    (ht : t < (linkOf N.faces v).length) (ht' : t' < (linkOf N.faces v).length)
    (h : (N.succAt v)^[t] x = (N.succAt v)^[t'] x) : t = t' :=
  (link_orbit_spec he).2.1 ht ht' h

theorem iter_ne_self {v x : Fin n} (he : (v, x) ∈ dirEdges N.faces) {t : ℕ} (h0 : 0 < t)
    (ht : t < (linkOf N.faces v).length) : (N.succAt v)^[t] x ≠ x := by
  intro h
  have := iter_inj_lt he ht (by have := (N.link v).1; omega) (h.trans (by rfl : x = (N.succAt v)^[0] x))
  omega

theorem deg_ge_three (v : Fin n) : 3 ≤ (linkOf N.faces v).length := (N.link v).1

/-- The face of `v → x` is the face of `x → succ_v x`. -/
theorem faceOf_rot2 {v x : Fin n} (h : (v, x) ∈ dirEdges N.faces) :
    N.faceOf x (N.succAt v x) = N.faceOf v x := by
  obtain ⟨f, hf, h1, h2, -⟩ :=
    N.exists_face_of_mem_linkOf (N.mem_linkOf_succAt (N.mem_linkSupport_iff.mpr h))
  rw [N.faceOf_eq_of_mem hf h2, N.faceOf_eq_of_mem hf h1]

theorem dart_rot2 {v x : Fin n} (h : (v, x) ∈ dirEdges N.faces) :
    (x, N.succAt v x) ∈ dirEdges N.faces := by
  obtain ⟨f, hf, -, h2, -⟩ :=
    N.exists_face_of_mem_linkOf (N.mem_linkOf_succAt (N.mem_linkSupport_iff.mpr h))
  exact N.mem_dirEdges_of_mem_face hf h2

theorem dart_rot3 {v x : Fin n} (h : (v, x) ∈ dirEdges N.faces) :
    (N.succAt v x, v) ∈ dirEdges N.faces := by
  obtain ⟨f, hf, -, -, h3⟩ :=
    N.exists_face_of_mem_linkOf (N.mem_linkOf_succAt (N.mem_linkSupport_iff.mpr h))
  exact N.mem_dirEdges_of_mem_face hf h3

/-- A dart of the face of `v → x` is one of its three darts. -/
theorem face_dart_cases {v x u y : Fin n} (h : (v, x) ∈ dirEdges N.faces) (hu : (u, y) ∈ dirEdges N.faces)
    (heq : N.faceOf u y = N.faceOf v x) :
    (u = v ∧ y = x) ∨ (u = x ∧ y = N.succAt v x) ∨ (u = N.succAt v x ∧ y = v) := by
  obtain ⟨f, hf, h1, h2, h3⟩ :=
    N.exists_face_of_mem_linkOf (N.mem_linkOf_succAt (N.mem_linkSupport_iff.mpr h))
  have hfv : N.faceOf v x = f := N.faceOf_eq_of_mem hf h1
  have huy := (N.faceOf_spec hu).2
  rw [heq, hfv] at huy
  have hd := N.distinct f hf
  obtain ⟨p, q, r⟩ := f
  simp only [Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1 h2 h3 huy hd
  obtain ⟨hpq, hqr, hrp⟩ := hd
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
  rcases huy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  simp_all

/-- Vertices of the face of `v → x`, read through a dart at them. -/
theorem face_vertex_cases {v x u y : Fin n} (h : (v, x) ∈ dirEdges N.faces) (hu : (u, y) ∈ dirEdges N.faces)
    (heq : N.faceOf u y = N.faceOf v x) : u = v ∨ u = x ∨ u = N.succAt v x := by
  rcases face_dart_cases h hu heq with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

end Chambers.R224o
