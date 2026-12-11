import Chambers.SixNet.Upper.Edge232s

namespace Chambers.R232s
open Classical R205 R206 R229s R230s R231s
variable {n c : ℕ} {N : Net n}

noncomputable def supportDarts (N : Net n) (P : Finset (Fin n × Fin n))
    (F : Finset (Tri n)) : Finset (Fin n × Fin n) :=
  P.filter fun e => N.faceOf e.1 e.2 ∈ F ∨ N.faceOf e.2 e.1 ∉ F

theorem supportDarts_cover (P : Finset (Fin n × Fin n)) (F : Finset (Tri n))
    (hsym : ∀ u v, (u,v) ∈ P ↔ (v,u) ∈ P) (a b : Fin n) :
    (a,b) ∈ supportDarts N P F ∨ (b,a) ∈ supportDarts N P F ↔ (a,b) ∈ P := by
  simp only [supportDarts,Finset.mem_filter]
  have h := hsym a b
  tauto

theorem supportDarts_current (P : Finset (Fin n × Fin n)) (F : Finset (Tri n))
    (hsym : ∀ u v, (u,v) ∈ P ↔ (v,u) ∈ P)
    (he : ∀ e ∈ P, e ∈ dirEdges N.faces)
    (hcol : ∀ a b, (a,b) ∈ dirEdges N.faces → (a,b) ∉ P →
      (N.faceOf a b ∈ F ↔ N.faceOf b a ∈ F)) (a b : Fin n) :
    (if (a,b) ∈ supportDarts N P F then (1 : ℤ) else 0) -
      (if (b,a) ∈ supportDarts N P F then 1 else 0) =
      ∑ f ∈ N.faces.toFinset, (if f ∈ F then (1 : ℤ) else 0) * f.bdry (a,b) := by
  by_cases hab : (a,b) ∈ dirEdges N.faces
  · rw [R180.boundary_edge N _ hab]
    by_cases hp : (a,b) ∈ P
    · have hp' := (hsym a b).mp hp
      by_cases h1 : N.faceOf a b ∈ F <;> by_cases h2 : N.faceOf b a ∈ F <;>
        simp [supportDarts,hp,hp',h1,h2]
    · have hp' : (b,a) ∉ P := fun h => hp ((hsym a b).mpr h)
      have hc := hcol a b hab hp
      by_cases h1 : N.faceOf a b ∈ F
      · have h2 := hc.mp h1
        simp [supportDarts,hp,hp',h1,h2]
      · have h2 : N.faceOf b a ∉ F := fun h => h1 (hc.mpr h)
        simp [supportDarts,hp,hp',h1,h2]
  · have hba : (b,a) ∉ dirEdges N.faces := fun h => hab (N.dirEdges_symm _ h)
    have hp : (a,b) ∉ P := fun h => hab (he _ h)
    have hp' : (b,a) ∉ P := fun h => hba (he _ h)
    have hz : ∀ f ∈ N.faces.toFinset, f.bdry (a,b) = 0 := by
      intro f hf
      have hf' := List.mem_toFinset.mp hf
      rw [R180.bdry_membership (N.distinct f hf')]
      simp only [if_neg (fun h => hab (N.mem_dirEdges_of_mem_face hf' h)),
        if_neg (fun h => hba (N.mem_dirEdges_of_mem_face hf' h)),sub_self]
    rw [Finset.sum_eq_zero (fun f hf => by rw [hz f hf,mul_zero])]
    simp [supportDarts,hp,hp']

theorem realize_support (P : Finset (Fin n × Fin n)) (F : Finset (Tri n))
    (hF : ∀ f ∈ F, f ∈ N.faces) (hne : P.Nonempty)
    (hsym : ∀ u v, (u,v) ∈ P ↔ (v,u) ∈ P)
    (he : ∀ e ∈ P, e ∈ dirEdges N.faces)
    (hcol : ∀ a b, (a,b) ∈ dirEdges N.faces → (a,b) ∉ P →
      (N.faceOf a b ∈ F ↔ N.faceOf b a ∈ F))
    (hconn : ∀ e ∈ P, ∀ e' ∈ P,
      Relation.ReflTransGen (fun a b => (a,b) ∈ P) e.1 e'.1) :
    ∃ (d : ℕ) (s : Fin d → Fin n), R229o.PairRow N s F ∧
      (∀ a b, Net.SuppEdge s a b ↔ (a,b) ∈ P) ∧
      Net.rowLen s = (supportDarts N P F).card := by
  let D := supportDarts N P F
  have hc := supportDarts_cover (N := N) P F hsym
  obtain ⟨p,hp⟩ := hne
  obtain ⟨seed⟩ : Nonempty {p // p ∈ D} := by
    rcases (hc p.1 p.2).mpr hp with h | h
    · exact ⟨⟨_,h⟩⟩
    · exact ⟨⟨_,h⟩⟩
  have hDsub : D ⊆ P := Finset.filter_subset _ _
  obtain ⟨d,s,hs,hsup,hlen⟩ := realize_dart_set D F hF seed
    (fun e he' => he e (hDsub he')) (supportDarts_current P F hsym he hcol) (by
      intro e he' e' he''
      exact Relation.ReflTransGen.mono (fun a b h => (hc a b).mpr h)
        (hconn e (hDsub he') e' (hDsub he'')))
  exact ⟨d,s,hs,fun a b => (hsup a b).trans (hc a b),hlen⟩

end Chambers.R232s
