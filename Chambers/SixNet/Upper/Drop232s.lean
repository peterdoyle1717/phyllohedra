import Chambers.SixNet.Upper.Graph232s

namespace Chambers.R232s
open Classical R205 R206 R229s R230s R231s
variable {n c d : ℕ} {N : Net n}

noncomputable def rowDarts (r : Fin c → Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.image fun i => (r i,r (next i))

theorem rowDarts_mem (r : Fin c → Fin n) (a b : Fin n) :
    (a,b) ∈ rowDarts r ↔ ∃ i, r i = a ∧ r (next i) = b := by
  simp only [rowDarts,Finset.mem_image,Finset.mem_univ,true_and,Prod.mk.injEq]

theorem rowDarts_cover (r : Fin c → Fin n) (hm : ∀ i, r i ≠ r (next i)) (a b : Fin n) :
    (a,b) ∈ rowDarts r ∨ (b,a) ∈ rowDarts r ↔ Net.SuppEdge r a b := by
  simp only [rowDarts_mem,Net.SuppEdge]
  constructor
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
    · exact ⟨i,hm i,Or.inl hi⟩
    · exact ⟨i,hm i,Or.inr hi⟩
  · rintro ⟨i,_,h | h⟩
    · exact Or.inl ⟨i,h⟩
    · exact Or.inr ⟨i,h⟩

theorem rowDarts_current (r : Fin c → Fin n)
    (hinj : Function.Injective (fun i => (r i,r (next i)))) (a b : Fin n) :
    (if (a,b) ∈ rowDarts r then (1 : ℤ) else 0) -
      (if (b,a) ∈ rowDarts r then 1 else 0) = Net.walkChain r (a,b) := by
  rw [← dart_set_current]
  rw [← Finset.sum_subtype (rowDarts r) (fun _ => Iff.rfl)
    (fun e : Fin n × Fin n => edgeVec e.1 e.2 (a,b))]
  unfold rowDarts
  rw [Finset.sum_image (fun i _ j _ h => hinj h)]
  rfl

theorem rowDarts_card (r : Fin c → Fin n) (hm : ∀ i, r i ≠ r (next i))
    (hinj : Function.Injective (fun i => (r i,r (next i)))) :
    (rowDarts r).card = Net.rowLen r := by
  rw [rowDarts,Finset.card_image_of_injective _ hinj]
  simp [Net.rowLen,hm]

def dropSupport (r : Fin c → Fin n) (a b u v : Fin n) : Prop :=
  Net.SuppEdge r u v ∧ (u,v) ≠ (a,b) ∧ (v,u) ≠ (a,b)

theorem dropSupport_symm (r : Fin c → Fin n) (a b : Fin n) :
    Symmetric (dropSupport r a b) := by
  intro u v h
  exact ⟨(R185.supp_symm r _ _).mp h.1,h.2.2,h.2.1⟩

theorem different_regions_alternate (r : Fin c → Fin n) (hr : N.IsRow r)
    (a b : Fin n) (hab : Net.SuppEdge r a b)
    (hne : R188.regionFaces N r (N.faceOf a b) ≠ R188.regionFaces N r (N.faceOf b a)) :
    Relation.ReflTransGen (dropSupport r a b) a b := by
  let f := N.faceOf b a
  have he := suppEdge_dir hr hab
  have hf : f ∈ N.faces := (N.faceOf_spec (N.dirEdges_symm _ he)).1
  have hnot : N.faceOf a b ∉ R188.regionFaces N r f := by
    intro ht
    exact hne (R194o.regionFaces_eq_of_mem r ht)
  let seed : Dart N r (N.faces.toFinset \ R188.regionFaces N r f) :=
    ⟨(a,b),hab,fun ht => (Finset.mem_sdiff.mp ht).2 (R188.mem_regionFaces_self N r hf)⟩
  obtain ⟨d,s,_,_,hd,hi,_,himage⟩ := regional_orbit_row r hr f seed
  obtain ⟨j,hja,hjb⟩ := (himage a b).mpr ⟨0,rfl⟩
  have hsym := dropSupport_symm r a b
  let E := Relation.ReflTransGen (dropSupport r a b)
  have hE : Equivalence E :=
    ⟨fun _ => .refl, fun h => Relation.ReflTransGen.symmetric hsym h, fun h k => h.trans k⟩
  have hh : E (s j) (s (next j)) := cycle_one_exception s E hE j (by
    intro i hij
    apply Relation.ReflTransGen.single
    refine ⟨(hd i).1,?_,?_⟩
    · intro ht
      exact hij (hi (ht.trans (Prod.ext hja hjb).symm))
    · intro ht
      have ht' : s i = b ∧ s (next i) = a := by
        exact ⟨congrArg Prod.snd ht,congrArg Prod.fst ht⟩
      have hn := (hd i).2
      rw [ht'.1,ht'.2] at hn
      exact hn (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (N.faceOf_spec he).1,hnot⟩))
  simpa only [hja,hjb] using hh

theorem erase_pair_current (D : Finset (Fin n × Fin n)) (a b : Fin n)
    (hab : (a,b) ∈ D) (hba : (b,a) ∈ D) (u v : Fin n) :
    (if (u,v) ∈ (D.erase (a,b)).erase (b,a) then (1 : ℤ) else 0) -
      (if (v,u) ∈ (D.erase (a,b)).erase (b,a) then 1 else 0) =
    (if (u,v) ∈ D then 1 else 0) - (if (v,u) ∈ D then 1 else 0) := by
  by_cases h1 : u=a <;> by_cases h2 : v=b <;>
    by_cases h3 : u=b <;> by_cases h4 : v=a <;>
    simp_all [Finset.mem_erase,Prod.mk.injEq]

end Chambers.R232s
