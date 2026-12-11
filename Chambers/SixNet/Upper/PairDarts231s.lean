import Chambers.SixNet.Upper.Region231s

namespace Chambers.R231s
open Classical R205 R206 R229s R230s
variable {n c : ℕ} {N : Net n}

/-- All support darts except those with X on the left and F on the right. -/
noncomputable def pairDarts (N : Net n) (r : Fin c → Fin n) (F : Finset (Tri n)) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => Net.SuppEdge r e.1 e.2 ∧ (N.faceOf e.1 e.2 ∈ F ∨ N.faceOf e.2 e.1 ∉ F)

theorem pairDarts_cover (r : Fin c → Fin n) (F : Finset (Tri n)) (a b : Fin n) :
    (a,b) ∈ pairDarts N r F ∨ (b,a) ∈ pairDarts N r F ↔ Net.SuppEdge r a b := by
  simp only [pairDarts,Finset.mem_filter,Finset.mem_univ,true_and]
  have hsym := R185.supp_symm r a b
  tauto

/-- The new dart set carries exactly the indicator boundary. -/
theorem pairDarts_current (r : Fin c → Fin n) (hr : N.IsRow r) (F : Finset (Tri n))
    (hF : ∀ f g, N.RegionAdj r f g → (f ∈ F ↔ g ∈ F)) (a b : Fin n) :
    (if (a,b) ∈ pairDarts N r F then (1 : ℤ) else 0) -
      (if (b,a) ∈ pairDarts N r F then 1 else 0) =
    ∑ f ∈ N.faces.toFinset, (if f ∈ F then (1 : ℤ) else 0) * f.bdry (a,b) := by
  by_cases he : (a,b) ∈ dirEdges N.faces
  · rw [R180.boundary_edge N _ he]
    by_cases hs : Net.SuppEdge r a b
    · have hs' := (R185.supp_symm r a b).mp hs
      by_cases h1 : N.faceOf a b ∈ F <;> by_cases h2 : N.faceOf b a ∈ F <;>
        simp [pairDarts,hs,hs',h1,h2]
    · have hs' : ¬ Net.SuppEdge r b a := fun h => hs ((R185.supp_symm r b a).mp h)
      have hg := N.faceOf_spec he
      have hg' := N.faceOf_spec (N.dirEdges_symm _ he)
      have hc := hF _ _ ⟨hg.1,hg'.1,(a,b),hg.2,hg'.2,hs⟩
      by_cases h1 : N.faceOf a b ∈ F
      · have h2 := hc.mp h1
        simp [pairDarts,hs,hs',h1,h2]
      · have h2 : N.faceOf b a ∉ F := fun h => h1 (hc.mpr h)
        simp [pairDarts,hs,hs',h1,h2]
  · have he' : (b,a) ∉ dirEdges N.faces := fun h => he (N.dirEdges_symm _ h)
    have hs : ¬ Net.SuppEdge r a b := fun h => he (suppEdge_dir hr h)
    have hs' : ¬ Net.SuppEdge r b a := fun h => he' (suppEdge_dir hr h)
    have hz : ∀ f ∈ N.faces.toFinset, f.bdry (a,b) = 0 := by
      intro f hf
      have hf' := List.mem_toFinset.mp hf
      rw [R180.bdry_membership (N.distinct f hf')]
      simp only [if_neg (fun h => he (N.mem_dirEdges_of_mem_face hf' h)),
        if_neg (fun h => he' (N.mem_dirEdges_of_mem_face hf' h)),sub_self]
    have hzsum : (∑ f ∈ N.faces.toFinset, (if f ∈ F then (1 : ℤ) else 0) * f.bdry (a,b)) = 0 :=
      Finset.sum_eq_zero (fun f hf => by rw [hz f hf,mul_zero])
    rw [hzsum]
    simp [pairDarts,hs,hs']

/-- A triangle boundary has zero divergence, also for degenerate triples. -/
theorem bdry_sum_at (f : Tri n) (v : Fin n) : ∑ b : Fin n, f.bdry (v,b) = 0 := by
  obtain ⟨a,b,c⟩ := f
  simp [Tri.bdry,Tri.dirEdges,edgeVec,Prod.mk.injEq,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,ite_and]

/-- Count source occurrences in an explicit finite dart set. -/
theorem source_card (D : Finset (Fin n × Fin n)) (v : Fin n) :
    (Finset.univ.filter fun e : {p // p ∈ D} => e.val.1 = v).card =
      (Finset.univ.filter fun b => (v,b) ∈ D).card := by
  apply Finset.card_bij (fun e _ => e.val.2)
  · intro e he
    have hv := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv ▸ e.property⟩
  · intro e he e' he' hh
    apply Subtype.ext
    exact Prod.ext ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp he').2.symm) hh
  · intro b hb
    exact ⟨⟨(v,b),(Finset.mem_filter.mp hb).2⟩,by simp,rfl⟩

theorem target_card (D : Finset (Fin n × Fin n)) (v : Fin n) :
    (Finset.univ.filter fun e : {p // p ∈ D} => e.val.2 = v).card =
      (Finset.univ.filter fun b => (b,v) ∈ D).card := by
  apply Finset.card_bij (fun e _ => e.val.1)
  · intro e he
    have hv := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv ▸ e.property⟩
  · intro e he e' he' hh
    apply Subtype.ext
    exact Prod.ext hh ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp he').2.symm)
  · intro b hb
    exact ⟨⟨(b,v),(Finset.mem_filter.mp hb).2⟩,by simp,rfl⟩

/-- The pair darts are balanced because the indicator boundary has zero divergence. -/
theorem pairDarts_balanced (r : Fin c → Fin n) (hr : N.IsRow r) (F : Finset (Tri n))
    (hF : ∀ f g, N.RegionAdj r f g → (f ∈ F ↔ g ∈ F)) (v : Fin n) :
    (Finset.univ.filter fun e : {p // p ∈ pairDarts N r F} => e.val.1 = v).card =
    (Finset.univ.filter fun e : {p // p ∈ pairDarts N r F} => e.val.2 = v).card := by
  have hz : (∑ b : Fin n, ((if (v,b) ∈ pairDarts N r F then (1 : ℤ) else 0) -
      (if (b,v) ∈ pairDarts N r F then 1 else 0))) = 0 := by
    simp_rw [pairDarts_current r hr F hF]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,bdry_sum_at,mul_zero]
    simp
  rw [Finset.sum_sub_distrib,Finset.sum_boole,Finset.sum_boole] at hz
  rw [source_card,target_card]
  omega

end Chambers.R231s
