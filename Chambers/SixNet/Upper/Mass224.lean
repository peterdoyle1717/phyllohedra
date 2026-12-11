import Chambers.SixNet.Upper.Fibre224
import Chambers.SixNet.Upper.First224

namespace Chambers.R224
open PC Classical
open R223 (prev next_prev prev_next firstSpoke secondSpoke)
variable {n d : ℕ} {N : Net n} {s : Fin d → Fin n} {G C : Finset (Tri n)}
  {σ : Equiv.Perm (Fin d)} {k : Fin d → ℕ}

theorem screw_collar_vertex (H : R223o.SectorState N s G σ k) (hC : C ⊆ G)
    (hcnt : ∀ f ∈ N.faces, cov f (stepTris s (R182.screwRow N s) (fun _ => false)) =
      if f ∈ C then 1 else 0) {f : Tri n} (hf : f ∈ C) {v : Fin n} (hv : v ∈ f.verts) :
    (∃ i, s i = v) ∨ ∃ i, R182.screwRow N s i = v := by
  have hh := hcnt f (H.2.2.1 f (hC hf))
  rw [if_pos hf] at hh
  have hn : ((stepTris s (R182.screwRow N s) (fun _ => false)).filter
      fun x => faceMatch x f ≠ 0) ≠ [] := by
    intro hz
    change (_ : List (Tri n)).length = 1 at hh
    rw [hz] at hh
    norm_num at hh
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨hx,hxf⟩ := List.mem_filter.mp hx
  have hverts := Tri.verts_of_faceMatch (of_decide_eq_true hxf)
  rw [← hverts] at hv
  obtain ⟨i,_,hxi⟩ := List.mem_flatMap.mp hx
  simp only [squareTriangles,Bool.false_eq_true,if_false,List.mem_cons,List.not_mem_nil,or_false] at hxi
  rcases hxi with rfl | rfl
  · simp only [Tri.verts,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with h | h | h
    · exact Or.inl ⟨i,h.symm⟩
    · exact Or.inl ⟨next i,h.symm⟩
    · exact Or.inr ⟨next i,h.symm⟩
  · simp only [Tri.verts,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with h | h | h
    · exact Or.inl ⟨i,h.symm⟩
    · exact Or.inr ⟨next i,h.symm⟩
    · exact Or.inr ⟨i,h.symm⟩

theorem screw_new_interior (H : R223o.SectorState N s G σ k)
    (hσ : σ = 1) (hk : ∀ i, k i = 3) :
    Finset.univ.image (R182.screwRow N s) ⊆ R223.sideInterior s G := by
  intro v hv
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,fun j => (no_chord H hσ hk i j).2.symm,?_⟩
  let f := N.faceOf (s i) (firstSpoke N s i)
  have hf : f ∈ G := state_corner H i 1 (by rw [hk]; omega)
  refine ⟨f,hf,?_⟩
  have hm := R182.link_face_match (N.succAt_mem (R223o.dart_mem (state_row H) (state_moving H) i))
  have hv := Tri.verts_of_faceMatch (by rw [hm]; norm_num)
  change R182.screwRow N s i ∈ (N.faceOf (s i) (N.succAt (s i) (s (next i)))).verts
  rw [← hv]
  simp [Tri.verts,R182.screwRow,Function.iterate_succ_apply']

/-- Exact residual interior labels: old interior labels less the new row labels. -/
theorem screw_interior_partition (H : R223o.SectorState N s G σ k)
    (hσ : σ = 1) (hk : ∀ i, k i = 3) (hC : C ⊆ G)
    (hcnt : ∀ f ∈ N.faces, cov f (stepTris s (R182.screwRow N s) (fun _ => false)) =
      if f ∈ C then 1 else 0) :
    R223.sideInterior (R182.screwRow N s) (G \ C) =
      R223.sideInterior s G \ Finset.univ.image (R182.screwRow N s) := by
  ext v
  simp only [R223.sideInterior,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_image,not_exists]
  constructor
  · rintro ⟨hoff,f,⟨hfG,hfC⟩,hvf⟩
    refine ⟨⟨?_,f,hfG,hvf⟩,?_⟩
    · intro j hj
      exact hfC (screw_old_corner_erased H hσ hk hcnt hfG j (hj.symm ▸ hvf))
    · intro j hj
      exact hoff j hj
  · rintro ⟨⟨hoff,f,hfG,hvf⟩,hnew⟩
    refine ⟨fun j hj => hnew j hj,f,⟨hfG,?_⟩,hvf⟩
    intro hfC
    rcases screw_collar_vertex H hC hcnt hfC hvf with ⟨j,hj⟩ | ⟨j,hj⟩
    · exact hoff j hj
    · exact hnew j hj

/-- The exact mass change, with a repeated new label subtracted once. -/
theorem screw_mass_identity (H : R223o.SectorState N s G σ k)
    (hσ : σ = 1) (hk : ∀ i, k i = 3) (hC : C ⊆ G)
    (hcnt : ∀ f ∈ N.faces, cov f (stepTris s (R182.screwRow N s) (fun _ => false)) =
      if f ∈ C then 1 else 0) :
    R223o.offMass N (R182.screwRow N s) (G \ C) +
      ∑ v ∈ Finset.univ.image (R182.screwRow N s), N.deficit v = R223o.offMass N s G := by
  rw [offMass_eq_sideMass _ _ (fun f hf => H.2.2.1 f (Finset.mem_sdiff.mp hf).1),
    offMass_eq_sideMass _ _ H.2.2.1]
  unfold R223.sideMass
  rw [screw_interior_partition H hσ hk hC hcnt]
  have hh := Finset.sum_sdiff (f := N.deficit) (screw_new_interior H hσ hk)
  omega

end Chambers.R224
