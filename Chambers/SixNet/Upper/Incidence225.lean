import Chambers.SixNet.Upper.Targets224

namespace Chambers.R225
open Classical PC
variable {n c d : ℕ} {N : Net n}

/-- Distinct corners of a triangle form one of its two edge directions. -/
theorem corners_edge {f : Tri n} {a b : Fin n} (ha : a ∈ f.verts) (hb : b ∈ f.verts)
    (hab : a ≠ b) : (a,b) ∈ f.dirEdges ∨ (b,a) ∈ f.dirEdges := by
  rcases f with ⟨x,y,z⟩
  simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all [Tri.dirEdges]

/-- A set of supplied faces has exactly three directed edges per face. -/
theorem face_darts_card (F : Finset (Tri n)) (hF : ∀ f ∈ F, f ∈ N.faces) :
    (F.biUnion fun f => f.dirEdges.toFinset).card = 3*F.card := by
  rw [Finset.card_biUnion]
  · calc
      _ = ∑ f ∈ F, 3 := by
        apply Finset.sum_congr rfl
        intro f hf
        rcases f with ⟨a,b,c⟩
        obtain ⟨hab,hbc,hca⟩ := N.distinct _ (hF _ hf)
        simp [Tri.dirEdges,hab,hbc,hca,Ne.symm hab,Ne.symm hca]
      _ = _ := by simp [Nat.mul_comm]
  · intro f hf g hg hfg
    apply Finset.disjoint_left.mpr
    intro e he hg'
    have hf' := N.faceOf_eq_of_mem (hF f hf) (List.mem_toFinset.mp he)
    have hg'' := N.faceOf_eq_of_mem (hF g hg) (List.mem_toFinset.mp hg')
    exact hfg (hf'.symm.trans hg'')

/-- Partition directed complex edges into face darts and reversed contour darts. -/
theorem contour_incidence : R224.ContourIncidenceTarget N := by
  intro c d r F s hr hC hA
  let E := R224.contourEdges r F
  let A := F.biUnion fun f => f.dirEdges.toFinset
  let B := Finset.univ.image (fun i : Fin d => (s (next i),s i))
  have hAcard : A.card = 3*F.card := face_darts_card F hC.1
  have hBcard : B.card = d := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      apply R222.actual_pair_injective r F s hA
      exact Prod.ext (congrArg Prod.snd hij) (congrArg Prod.fst hij)
  have hab (a b : Fin n) : (a,b) ∈ A ↔
      (a,b) ∈ dirEdges N.faces ∧ N.faceOf a b ∈ F := by
    simp only [A,Finset.mem_biUnion,List.mem_toFinset]
    constructor
    · rintro ⟨f,hf,he⟩
      exact ⟨N.mem_dirEdges_of_mem_face (hC.1 f hf) he,
        (N.faceOf_eq_of_mem (hC.1 f hf) he).symm ▸ hf⟩
    · rintro ⟨he,hf⟩
      exact ⟨_,hf,(N.faceOf_spec he).2⟩
  have hbb (a b : Fin n) : (a,b) ∈ B ↔ R205.ContourDart N r F b a := by
    simp only [B,Finset.mem_image,Finset.mem_univ,true_and,Prod.mk.injEq]
    constructor
    · rintro ⟨i,h1,h2⟩
      simpa only [h1,h2] using R205.dart_of_count hA.1 i
    · intro h
      obtain ⟨i,h1,h2⟩ := R205.exists_of_dart hA.1 h
      exact ⟨i,h2,h1⟩
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    rintro ⟨a,b⟩ ha hb
    exact ((hbb a b).mp hb).2 ((hab a b).mp ha).2
  have hE (a b : Fin n) (hne : a ≠ b) :
      (Net.SuppEdge r a b ∨ ∃ f ∈ F, a ∈ f.verts ∧ b ∈ f.verts) ↔ (a,b) ∈ A ∪ B := by
    rw [Finset.mem_union,hab,hbb]
    constructor
    · rintro (hs | ⟨f,hf,hva,hvb⟩)
      · have he := R205.suppEdge_dir hr hs
        by_cases hf : N.faceOf a b ∈ F
        · exact Or.inl ⟨he,hf⟩
        · exact Or.inr ⟨(R185.supp_symm r _ _).mp hs,hf⟩
      · rcases corners_edge hva hvb hne with hd | hd
        · exact Or.inl ⟨N.mem_dirEdges_of_mem_face (hC.1 f hf) hd,
            (N.faceOf_eq_of_mem (hC.1 f hf) hd).symm ▸ hf⟩
        · have he := N.mem_dirEdges_of_mem_face (hC.1 f hf) hd
          by_cases hleft : N.faceOf a b ∈ F
          · exact Or.inl ⟨N.dirEdges_symm _ he,hleft⟩
          · have hright : N.faceOf b a ∈ F := (N.faceOf_eq_of_mem (hC.1 f hf) hd).symm ▸ hf
            exact Or.inr ⟨R206.supp_of_frontier hC.2.2.1 he hright hleft,hleft⟩
    · rintro (⟨he,hf⟩ | ⟨hs,_⟩)
      · exact Or.inr ⟨_,hf,Tri.mem_verts_of_mem_dirEdges (N.faceOf_spec he).2⟩
      · exact Or.inl ((R185.supp_symm r _ _).mp hs)
  have hswap : (A ∪ B) = E ∪ E.image Prod.swap := by
    ext ⟨a,b⟩
    have hne : (a,b) ∈ A ∪ B → a ≠ b := by
      intro hh
      rcases Finset.mem_union.mp hh with ha | hb
      · exact N.dirEdge_ne ((hab a b).mp ha).1
      · exact (N.dirEdge_ne (R205.suppEdge_dir hr ((hbb a b).mp hb).1)).symm
    simp only [Finset.mem_union,Finset.mem_image]
    constructor
    · intro hh
      have hh' : (a,b) ∈ A ∪ B := Finset.mem_union.mpr hh
      have hc := (hE a b (hne hh')).mpr hh'
      rcases lt_or_gt_of_ne (hne hh') with hlt | hlt
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt,hc⟩)
      · right
        refine ⟨(b,a),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt,?_⟩,rfl⟩
        rcases hc with hs | ⟨f,hf,ha,hb⟩
        · exact Or.inl ((R185.supp_symm r _ _).mp hs)
        · exact Or.inr ⟨f,hf,hb,ha⟩
    · rintro (hh | ⟨⟨x,y⟩,hh,hxy⟩)
      · have hh' := (Finset.mem_filter.mp hh).2
        exact Finset.mem_union.mp ((hE a b (ne_of_lt hh'.1)).mp hh'.2)
      · cases hxy
        have hh' := (Finset.mem_filter.mp hh).2
        apply Finset.mem_union.mp
        apply (hE y x (ne_of_gt hh'.1)).mp
        rcases hh'.2 with hs | ⟨f,hf,hb,ha⟩
        · exact Or.inl ((R185.supp_symm r _ _).mp hs)
        · exact Or.inr ⟨f,hf,ha,hb⟩
  have hdisE : Disjoint E (E.image Prod.swap) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨a,b⟩ he hh
    obtain ⟨⟨x,y⟩,hx,hxy⟩ := Finset.mem_image.mp hh
    have h1 := (Finset.mem_filter.mp he).2.1
    have h2 := (Finset.mem_filter.mp hx).2.1
    cases hxy
    exact lt_asymm h1 h2
  have hc := congrArg Finset.card hswap
  rw [Finset.card_union_of_disjoint hdis,Finset.card_union_of_disjoint hdisE,
    Finset.card_image_of_injective _ Prod.swap_injective,hAcard,hBcard] at hc
  change 2*(E.card : ℤ) = _
  omega
end Chambers.R225
