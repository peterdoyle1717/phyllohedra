import Chambers.SixNet.Upper.Collar224

namespace Chambers.R224
open PC Classical
open R223 (prev next_prev prev_next)
variable {n d : ℕ} {N : Net n} {s : Fin d → Fin n} {G C : Finset (Tri n)}
  {σ : Equiv.Perm (Fin d)} {k : Fin d → ℕ}

theorem screw_new_face_mem (H : R223o.SectorState N s G σ k)
    (hσ : σ = 1) (hk : ∀ i, k i = 3) (i : Fin d) (z : Fin n)
    (he : (R182.screwRow N s i,z) ∈ dirEdges N.faces) :
    N.faceOf (R182.screwRow N s i) z ∈ G := by
  have hv := screw_new_interior H hσ hk (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  rw [R223.sideInterior_eq_bucket s G (fun f hf => List.mem_toFinset.mpr (H.2.2.1 f hf))
    H.2.2.2.2.2.2.2.2.2.2.1] at hv
  have hall := (Finset.mem_filter.mp hv).2.2
  have hh := hall _ (N.faceOf_spec he).1 (Tri.mem_verts_of_mem_dirEdges (N.faceOf_spec he).2).1
  by_contra hn
  simp [hn] at hh

theorem cyclic_complement_three {α : Type*} (f : α → α) (D : ℕ) (x b z : α)
    (hinj : Set.InjOn (fun a => f^[a] x) (Set.Iio D))
    (hreach : ∃ r < D, f^[r] x = z) (hb : f^[3] x = b) :
    (¬∃ a : Fin 3, f^[a.val] x = z) ↔ ∃ t < D-3, f^[t] b = z := by
  constructor
  · intro hn
    obtain ⟨r,hr,hrz⟩ := hreach
    have h3 : 3 ≤ r := by
      by_contra hh
      exact hn ⟨⟨r,by omega⟩,hrz⟩
    refine ⟨r-3,by omega,?_⟩
    rw [← hb,← Function.iterate_add_apply,Nat.sub_add_cancel h3]
    exact hrz
  · rintro ⟨t,ht,htz⟩ ⟨a,ha⟩
    have ht3 : t+3 < D := by omega
    have heq : f^[t+3] x = f^[a.val] x := by
      rw [Function.iterate_add_apply,hb,htz,ha]
    have hh := hinj (show t+3 ∈ Set.Iio D from ht3)
      (show a.val ∈ Set.Iio D from by change a.val < D; have := a.isLt; omega) heq
    have := a.isLt
    omega

theorem screw_double_corner_mem (H : R223o.SectorState N s G σ k) (h6 : N.SixNet)
    (hσ : σ = 1) (hk : ∀ i, k i = 3)
    (hcnt : ∀ f ∈ N.faces, cov f (stepTris s (R182.screwRow N s) (fun _ => false)) =
      if f ∈ C then 1 else 0) (i j : Fin d) (hne : i ≠ j)
    (hv : R182.screwRow N s i = R182.screwRow N s j) (z : Fin n)
    (he : (R182.screwRow N s i,z) ∈ dirEdges N.faces) :
    N.faceOf (R182.screwRow N s i) z ∈ C := by
  let W := R182.screwRow N s
  have he0 := screw_wedge_neighbour H hσ hk i 0
  have ho := orbit_spec (N.linkSupport_nodup _) (N.mem_linkSupport_iff.mpr he0)
    (fun z hz => N.succAt_mem_linkSupport hz)
    (fun z hz w hw => N.exists_iterate_of_reflTransGen ((N.link _).2 z hz w hw))
  have hdeg := screw_fibre_double_degree H h6 hσ hk i j hne hv
  obtain ⟨r,hr,hrz⟩ := ho.2.2 z (N.mem_linkSupport_iff.mpr he)
  have hr6 : r < 6 := by simpa only [linkSupport,List.length_map,hdeg] using hr
  change (N.succAt (W i))^[r] (W (prev i)) = z at hrz
  by_cases h3 : r < 3
  · have hh := screw_wedge_face_mem H hσ hk hcnt i ⟨r,h3⟩
    have hsp := screw_wedge_iterate H hσ hk i ⟨r,h3⟩
    rw [← hsp,hrz] at hh
    exact hh
  · have hstart : (N.succAt (W i))^[3] (W (prev i)) = W (prev j) :=
      (screw_wedge_end H hσ hk i).trans (screw_double_endpoint H h6 hσ hk i j hne hv)
    have hvW : W i = W j := hv
    have hjz : (N.succAt (W j))^[r-3] (W (prev j)) = z := by
      rw [← hvW,← hstart,← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)]
      exact hrz
    have hh := screw_wedge_face_mem H hσ hk hcnt j ⟨r-3,by omega⟩
    have hsp := screw_wedge_iterate H hσ hk j ⟨r-3,by omega⟩
    rw [← hsp,hjz,← hv] at hh
    exact hh

/-- The complete residual corner set at each new label is its concrete complementary fan. -/
theorem screw_residual_corner_iff (H : R223o.SectorState N s G σ k) (h6 : N.SixNet)
    (hσ : σ = 1) (hk : ∀ i, k i = 3) (hC : C ⊆ G)
    (hcnt : ∀ f ∈ N.faces, cov f (stepTris s (R182.screwRow N s) (fun _ => false)) =
      if f ∈ C then 1 else 0) (i : Fin d) (z : Fin n)
    (he : (R182.screwRow N s i,z) ∈ dirEdges N.faces) :
    N.faceOf (R182.screwRow N s i) z ∈ G \ C ↔
      ∃ t < screwResidualK N s i,
        (N.succAt (R182.screwRow N s i))^[t] (R182.screwRow N s (next i)) = z := by
  let W := R182.screwRow N s
  by_cases h : ∃ j, j ≠ i ∧ W j = W i
  · obtain ⟨j,hji,hj⟩ := h
    have hc := screw_double_corner_mem H h6 hσ hk hcnt i j hji.symm hj.symm z he
    have hki : screwResidualK N s i = 0 := if_pos ⟨j,hji,hj⟩
    simp [Finset.mem_sdiff,hc,hki]
  · have he0 := screw_wedge_neighbour H hσ hk i 0
    have ho := orbit_spec (N.linkSupport_nodup _) (N.mem_linkSupport_iff.mpr he0)
      (fun z hz => N.succAt_mem_linkSupport hz)
      (fun z hz w hw => N.exists_iterate_of_reflTransGen ((N.link _).2 z hz w hw))
    have hlen : (linkSupport N.faces (W i)).length = (linkOf N.faces (W i)).length := by simp [linkSupport]
    have hreach := ho.2.2 z (N.mem_linkSupport_iff.mpr he)
    have hcomp := cyclic_complement_three (N.succAt (W i)) (linkOf N.faces (W i)).length
      (W (prev i)) (W (next i)) z (by simpa only [W,screwWedgeSpoke,Fin.val_zero,ite_true,linkSupport,List.length_map] using ho.2.1)
      (by simpa only [W,screwWedgeSpoke,Fin.val_zero,ite_true,linkSupport,List.length_map] using hreach) (screw_wedge_end H hσ hk i)
    have hcoll := screw_collar_corner_iff H hσ hk hC hcnt i z he
    have hremoved : N.faceOf (W i) z ∈ C ↔ ∃ a : Fin 3,
        (N.succAt (W i))^[a.val] (W (prev i)) = z := by
      rw [hcoll]
      constructor
      · rintro ⟨j,a,hj,hz⟩
        have hji : j=i := by by_contra hh; exact h ⟨j,hh,hj⟩
        subst j
        exact ⟨a,(screw_wedge_iterate H hσ hk i a).trans hz⟩
      · rintro ⟨a,ha⟩
        exact ⟨i,a,rfl,(screw_wedge_iterate H hσ hk i a).symm.trans ha⟩
    have hki : screwResidualK N s i = (linkOf N.faces (W i)).length-3 := if_neg h
    change (N.faceOf (W i) z ∈ G \ C) ↔ ∃ t < screwResidualK N s i, (N.succAt (W i))^[t] (W (next i)) = z
    have hG : N.faceOf (W i) z ∈ G := screw_new_face_mem H hσ hk i z he
    simp only [Finset.mem_sdiff,hG,true_and,hremoved,hki]
    exact hcomp

end Chambers.R224
