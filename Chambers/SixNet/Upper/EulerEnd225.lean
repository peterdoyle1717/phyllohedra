import Chambers.SixNet.Upper.Exact225
import Chambers.SixNet.Upper.First225

namespace Chambers.R225
open Classical PC Matrix
variable {n c : ℕ} {N : Net n}

/-- Zero extension also reflects the vertex boundary equation. -/
theorem contour_cycle_local (r : Fin c → Fin n) (F : Finset (Tri n)) (hr : N.IsRow r)
    (hF : ∀ f∈F,f∈N.faces) (z : {e // e∈R224.contourEdges r F} → ℚ)
    (hz : R209.d1Q N *ᵥ (fun e : N.UEdge => if h : e.val∈R224.contourEdges r F then z ⟨e.val,h⟩ else 0)=0) :
    contourD1 r F *ᵥ z=0 := by
  let j : {e // e∈R224.contourEdges r F} → N.UEdge := fun e =>
    ⟨e.val,(contour_edge_facts r F hr hF e.property).1,(contour_edge_facts r F hr hF e.property).2.1⟩
  have hji : Function.Injective j := fun a b h => Subtype.ext (congrArg (fun e : N.UEdge => e.val) h)
  funext v
  calc
    _ = (R209.d1Q N *ᵥ (fun e : N.UEdge => if h : e.val∈R224.contourEdges r F then z ⟨e.val,h⟩ else 0)) v.val := by
      apply Fintype.sum_of_injective j hji
      · intro e he
        have hn : e.val∉R224.contourEdges r F := by
          intro h
          exact he ⟨⟨e.val,h⟩,Subtype.ext rfl⟩
        simp [hn]
      · intro e
        dsimp only [j,R209.d1Q,contourD1]
        rw [dif_pos e.property]
    _ = _ := congrFun hz v.val

/-- Boundaries of selected faces are cycles of the same finite complex. -/
theorem contourD2_cycles (r : Fin c → Fin n) (F : Finset (Tri n)) (hr : N.IsRow r)
    (hC : R203.ContourData N r F) :
    LinearMap.range (contourD2 r F).mulVecLin ≤ LinearMap.ker (contourD1 r F).mulVecLin := by
  rintro z ⟨q,rfl⟩
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply]
  let A : Fin N.faces.length → ℚ := fun i => if h : N.faces[i]∈F then q ⟨N.faces[i],h⟩ else 0
  have hAz (i) (hi : N.faces[i]∉F) : A i=0 := dif_neg hi
  have hAq (f : {f // f∈F}) (i : Fin N.faces.length) (hi : N.faces[i]=f.val) : A i=q f := by
    dsimp only [A]
    rw [dif_pos (hi ▸ f.property)]
    congr 1
    exact Subtype.ext hi
  apply contour_cycle_local r F hr hC.1
  have hext : (fun e : N.UEdge => if h : e.val∈R224.contourEdges r F then
      (contourD2 r F *ᵥ q) ⟨e.val,h⟩ else 0) = R209.d2Q N *ᵥ A := by
    funext e
    by_cases he : e.val∈R224.contourEdges r F
    · rw [dif_pos he]
      exact contourD2_global r F hC.1 A q hAq hAz ⟨e.val,he⟩ e rfl
    · rw [dif_neg he]
      obtain ⟨i,hi⟩ := N.exists_face_index (N.faceOf_spec e.property.2).1
      obtain ⟨j,hj⟩ := N.exists_face_index (N.faceOf_spec (N.dirEdges_symm _ e.property.2)).1
      rw [R209.d2Q_apply N A e i j hi hj]
      have hn := outside_edge_faces r F e he
      rw [hAz i (hi ▸ hn.1),hAz j (hj ▸ hn.2)]
      simp
  change R209.d1Q N *ᵥ (fun e : N.UEdge => if h : e.val∈R224.contourEdges r F then
    (contourD2 r F *ᵥ q) ⟨e.val,h⟩ else 0)=0
  rw [hext,Matrix.mulVec_mulVec,R209.d1Q_mul_d2Q,Matrix.zero_mulVec]

/-- Euler one for the actual support-and-face complex, by signed incidence rank-nullity. -/
theorem contour_euler : R224.ContourEulerTarget N := by
  intro c r F hr hm hC
  obtain ⟨i0,_⟩ := hm
  let V := R224.contourVertices r F
  let E := R224.contourEdges r F
  have hi : r i0∈V := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i0,Finset.mem_univ _,rfl⟩)
  have hV : 0<V.card := Finset.card_pos.mpr ⟨r i0,hi⟩
  have h1 : (contourD1 r F).rank=V.card-1 := by
    rw [← Matrix.rank_transpose]
    have h := LinearMap.finrank_range_add_finrank_ker (contourD1 r F)ᵀ.mulVecLin
    have hne : (1 : {v // v∈V} → ℚ)≠0 := by
      intro h
      have hh := congrFun h ⟨r i0,hi⟩
      simp at hh
    rw [ker_contourD1_transpose r F hr hC i0,finrank_span_singleton hne,
      Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at h
    change Module.finrank ℚ (LinearMap.range (contourD1 r F)ᵀ.mulVecLin) + 1 = V.card at h
    unfold Matrix.rank
    omega
  have h2 : Module.finrank ℚ (LinearMap.range (contourD2 r F).mulVecLin)=F.card := by
    have h := LinearMap.finrank_range_add_finrank_ker (contourD2 r F).mulVecLin
    rw [(LinearMap.ker_eq_bot).mpr (contourD2_injective r F hC),finrank_bot,
      Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at h
    omega
  have heq : LinearMap.range (contourD2 r F).mulVecLin=LinearMap.ker (contourD1 r F).mulVecLin :=
    le_antisymm (contourD2_cycles r F hr hC) (range_contourD2 r F hr hC)
  have hn := LinearMap.finrank_range_add_finrank_ker (contourD1 r F).mulVecLin
  have h1' : Module.finrank ℚ (LinearMap.range (contourD1 r F).mulVecLin)=V.card-1 := h1
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,← heq,h2,h1'] at hn
  change (V.card-1)+F.card=E.card at hn
  change (V.card : ℤ)-(E.card : ℤ)+(F.card : ℤ)=1
  omega

/-- Only the endpoint cycle target remains for FirstStates. -/
theorem firstStates_of_cycles (hCycles : R224.FirstInsideCyclesTarget N) : R224o.FirstStates N :=
  firstStates_of_euler_cycles contour_euler hCycles
end Chambers.R225
