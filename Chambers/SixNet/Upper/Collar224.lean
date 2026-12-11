import Chambers.SixNet.Upper.Residual224

namespace Chambers.R224
open PC Classical
open R223 (prev next_prev prev_next firstSpoke secondSpoke)
variable {n d : ℕ} {N : Net n} {s : Fin d → Fin n} {G C : Finset (Tri n)}
  {σ : Equiv.Perm (Fin d)} {k : Fin d → ℕ}

theorem faceMatch_spoke {x f : Tri n} (hf : f ∈ N.faces) (hm : faceMatch x f = 1)
    {v z y : Fin n} (he : (v,z) ∈ dirEdges N.faces) (hzy : (v,y) ∈ x.dirEdges)
    (hface : N.faceOf v z = f) : z=y := by
  have hyf := (EdgeSweep.scJ_dirEdges_of_faceMatch hzy).1 hm
  exact R222.face_spoke_injective v z y he (N.mem_dirEdges_of_mem_face hf hyf)
    (hface.trans (N.faceOf_eq_of_mem hf hyf).symm)

/-- The three erased faces of a new occurrence are actual collar faces. -/
theorem screw_wedge_face_mem (H : R223o.SectorState N s G σ k)
    (hσ : σ = 1) (hk : ∀ i, k i = 3)
    (hcnt : ∀ f ∈ N.faces, cov f (stepTris s (R182.screwRow N s) (fun _ => false)) =
      if f ∈ C then 1 else 0) (i : Fin d) (a : Fin 3) :
    N.faceOf (R182.screwRow N s i) (screwWedgeSpoke N s i a) ∈ C := by
  have he (j : Fin d) := R223o.dart_mem (state_row H) (state_moving H) j
  have hc : firstSpoke N s (prev i) = R182.screwRow N s i := by
    simpa only [next_prev] using three_compat H hσ hk (prev i)
  fin_cases a
  · have hew := screw_wedge_neighbour H hσ hk i 0
    have hh := N.faceOf_succAt hew
    change N.faceOf (N.succAt (R182.screwRow N s i) (R182.screwRow N s (prev i)))
      (R182.screwRow N s i) = N.faceOf (R182.screwRow N s i) (R182.screwRow N s (prev i)) at hh
    rw [(screw_wedge_rotations H hσ hk i).1] at hh
    have hmem := screw_middle_mem H hσ hk hcnt (prev i)
    simpa only [hc,hh] using hmem
  · have hh := N.faceOf_succAt (he (prev i))
    change N.faceOf (firstSpoke N s (prev i)) (s (prev i)) =
      N.faceOf (s (prev i)) (s (next (prev i))) at hh
    rw [hc,next_prev] at hh
    have hmem := screw_first_mem H hσ hk hcnt (prev i)
    simpa only [next_prev,← hh] using hmem
  · have hh := N.faceOf_succAt (N.succAt_mem (he i))
    change N.faceOf (R182.screwRow N s i) (s i) = N.faceOf (s i) (firstSpoke N s i) at hh
    change N.faceOf (R182.screwRow N s i) (s i) ∈ C
    rw [hh]
    exact screw_middle_mem H hσ hk hcnt i

/-- At a new row label, a collar corner belongs to one of the displayed three-face wedges. -/
theorem screw_collar_corner_iff (H : R223o.SectorState N s G σ k)
    (hσ : σ = 1) (hk : ∀ i, k i = 3) (_hC : C ⊆ G)
    (hcnt : ∀ f ∈ N.faces, cov f (stepTris s (R182.screwRow N s) (fun _ => false)) =
      if f ∈ C then 1 else 0) (i : Fin d) (z : Fin n)
    (he : (R182.screwRow N s i,z) ∈ dirEdges N.faces) :
    N.faceOf (R182.screwRow N s i) z ∈ C ↔
      ∃ j, ∃ a : Fin 3, R182.screwRow N s j = R182.screwRow N s i ∧
        screwWedgeSpoke N s j a = z := by
  let W := R182.screwRow N s
  constructor
  · intro hf
    let f := N.faceOf (W i) z
    have hfN : f ∈ N.faces := (N.faceOf_spec he).1
    have hh := hcnt f hfN
    rw [if_pos hf] at hh
    have hn : ((stepTris s W (fun _ => false)).filter fun x => faceMatch x f ≠ 0) ≠ [] := by
      intro hz
      change (_ : List (Tri n)).length = 1 at hh
      rw [hz] at hh
      norm_num at hh
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hn
    obtain ⟨hx,hxf⟩ := List.mem_filter.mp hx
    have hp := R182.screw_faces_in_region G s
      (fun j => R223o.dart_mem (state_row H) (state_moving H) j) (state_three H hσ hk)
      (fun j t ht => state_corner H j t (by rw [hk]; exact ht))
    obtain ⟨g,hg,hmg⟩ := hp x hx
    have hind := R183.positive_match_indicator (H.2.2.1 g hg) hmg f hfN
    have hfg : f=g := by
      by_contra hfg
      rw [if_neg hfg] at hind
      exact of_decide_eq_true hxf hind
    have hm : faceMatch x f = 1 := by simpa only [hfg] using hmg
    have hv : W i ∈ x.verts := by
      rw [Tri.verts_of_faceMatch (by rw [hm]; norm_num)]
      exact (Tri.mem_verts_of_mem_dirEdges (N.faceOf_spec he).2).1
    obtain ⟨l,_,hxl⟩ := List.mem_flatMap.mp hx
    simp only [squareTriangles,Bool.false_eq_true,if_false,List.mem_cons,List.not_mem_nil,or_false] at hxl
    rcases hxl with rfl | rfl
    · have hwi : W i = W (next l) := by
        simp only [Tri.verts,Finset.mem_insert,Finset.mem_singleton] at hv
        exact hv.resolve_left ((no_chord H hσ hk i l).2) |>.resolve_left ((no_chord H hσ hk i (next l)).2)
      refine ⟨next l,1,hwi.symm,?_⟩
      change s (prev (next l)) = z
      rw [prev_next]
      symm
      apply faceMatch_spoke hfN hm he (y := s l) _ rfl
      change (W i,s l) ∈ Tri.dirEdges (s l,s (next l),W (next l))
      simp [Tri.dirEdges,hwi]
    · simp only [Tri.verts,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv.resolve_left ((no_chord H hσ hk i l).2) with hwi | hwi
      · refine ⟨next l,0,hwi.symm,?_⟩
        change W (prev (next l)) = z
        rw [prev_next]
        symm
        apply faceMatch_spoke hfN hm he (y := W l) _ rfl
        change (W i,W l) ∈ Tri.dirEdges (s l,W (next l),W l)
        simp [Tri.dirEdges,hwi]
      · refine ⟨l,2,hwi.symm,?_⟩
        change s l = z
        symm
        apply faceMatch_spoke hfN hm he (y := s l) _ rfl
        change (W i,s l) ∈ Tri.dirEdges (s l,W (next l),W l)
        simp [Tri.dirEdges,hwi]
  · rintro ⟨j,a,hv,hz⟩
    have hh := screw_wedge_face_mem H hσ hk hcnt j a
    simpa only [hv,hz] using hh

end Chambers.R224
