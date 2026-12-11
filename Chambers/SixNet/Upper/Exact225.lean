import Chambers.SixNet.Upper.Euler225

namespace Chambers.R225
open Classical PC Matrix
variable {n c : ℕ} {N : Net n}

/-- Summation of face coefficients commutes with inclusion into the supplied face list. -/
theorem contourD2_global (r : Fin c → Fin n) (F : Finset (Tri n))
    (hF : ∀ f∈F,f∈N.faces) (A : Fin N.faces.length → ℚ) (q : {f // f∈F} → ℚ)
    (hq : ∀ f : {f // f∈F},∀ i : Fin N.faces.length,N.faces[i]=f.val → A i=q f)
    (hz : ∀ i : Fin N.faces.length,N.faces[i]∉F → A i=0)
    (e : {e // e∈R224.contourEdges r F}) (E : N.UEdge) (hE : E.val=e.val) :
    (contourD2 r F *ᵥ q) e = (R209.d2Q N *ᵥ A) E := by
  let j : {f // f∈F} → Fin N.faces.length := fun f => (N.exists_face_index (hF f.val f.property)).choose
  have hj (f) : N.faces[j f]=f.val := (N.exists_face_index (hF f.val f.property)).choose_spec
  have hji : Function.Injective j := fun f g h => Subtype.ext ((hj f).symm.trans ((congrArg (fun i => N.faces[i]) h).trans (hj g)))
  apply Fintype.sum_of_injective j hji
  · intro i hi
    have hn : N.faces[i]∉F := by
      intro hf
      apply hi
      exact ⟨⟨N.faces[i],hf⟩,N.face_index_inj (hj _)⟩
    simp [hz i hn]
  · intro f
    change (f.val.bdry e.val : ℚ)*q f = (N.faces[j f].bdry E.val : ℚ)*A (j f)
    rw [hj,hE,hq f (j f) (hj f)]

/-- No face touches an edge outside the complex if that face is selected. -/
theorem outside_edge_faces (r : Fin c → Fin n) (F : Finset (Tri n)) (e : N.UEdge)
    (he : e.val∉R224.contourEdges r F) : N.faceOf e.val.1 e.val.2∉F ∧ N.faceOf e.val.2 e.val.1∉F := by
  have h : (min e.val.1 e.val.2,max e.val.1 e.val.2)=e.val := by
    ext <;> simp [min_eq_left e.property.1.le,max_eq_right e.property.1.le]
  exact ⟨fun hf => he (h ▸ contour_edge_of_face r F e.property.2 (Or.inl hf)),
    fun hf => he (h ▸ contour_edge_of_face r F e.property.2 (Or.inr hf))⟩

/-- Signed face boundaries of a proper supplied face set are independent in the complex. -/
theorem contourD2_injective (r : Fin c → Fin n) (F : Finset (Tri n))
    (hC : R203.ContourData N r F) :
    Function.Injective (contourD2 r F).mulVecLin := by
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm ?_ bot_le
  intro q hq
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply] at hq
  let A : Fin N.faces.length → ℚ := fun i => if h : N.faces[i]∈F then q ⟨N.faces[i],h⟩ else 0
  have hAz (i) (hi : N.faces[i]∉F) : A i=0 := dif_neg hi
  have hAq (f : {f // f∈F}) (i : Fin N.faces.length) (hi : N.faces[i]=f.val) : A i=q f := by
    have hh : N.faces[i]∈F := hi ▸ f.property
    dsimp only [A]
    rw [dif_pos hh]
    congr 1
    exact Subtype.ext hi
  have hA : A∈LinearMap.ker (R209.d2Q N).mulVecLin := by
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply]
    funext e
    by_cases he : e.val∈R224.contourEdges r F
    · have hh := contourD2_global r F hC.1 A q hAq hAz ⟨e.val,he⟩ e rfl
      rw [← hh,hq]
      rfl
    · obtain ⟨i,hi⟩ := N.exists_face_index (N.faceOf_spec e.property.2).1
      obtain ⟨j,hj⟩ := N.exists_face_index (N.faceOf_spec (N.dirEdges_symm _ e.property.2)).1
      rw [R209.d2Q_apply N A e i j hi hj]
      have hn := outside_edge_faces r F e he
      rw [hAz i (hi ▸ hn.1),hAz j (hj ▸ hn.2)]
      simp
  rw [R209.ker_d2Q,Submodule.mem_span_singleton] at hA
  obtain ⟨a,ha⟩ := hA
  obtain ⟨g,hg,hgF⟩ := hC.2.1
  obtain ⟨j,hj⟩ := N.exists_face_index hg
  have hz : a=0 := by
    have hh := congrFun ha j
    simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] at hh
    rw [hAz j (hj ▸ hgF)] at hh
    exact hh
  change q=0
  funext f
  obtain ⟨i,hi⟩ := N.exists_face_index (hC.1 f.val f.property)
  have hh := congrFun ha i
  simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,hz,hAq f i hi] at hh
  exact hh.symm

/-- Extending a local edge cycle by zero gives a global signed cycle. -/
theorem contour_cycle_global (r : Fin c → Fin n) (F : Finset (Tri n)) (hr : N.IsRow r)
    (hF : ∀ f∈F,f∈N.faces) (z : {e // e∈R224.contourEdges r F} → ℚ)
    (hz : contourD1 r F *ᵥ z=0) :
    R209.d1Q N *ᵥ (fun e : N.UEdge => if h : e.val∈R224.contourEdges r F then z ⟨e.val,h⟩ else 0)=0 := by
  let j : {e // e∈R224.contourEdges r F} → N.UEdge := fun e =>
    ⟨e.val,(contour_edge_facts r F hr hF e.property).1,(contour_edge_facts r F hr hF e.property).2.1⟩
  have hji : Function.Injective j := fun a b h => Subtype.ext (congrArg (fun e : N.UEdge => e.val) h)
  funext v
  have hs : (∑ e : {e // e∈R224.contourEdges r F},
      ((if v=e.val.1 then (1:ℚ) else 0)-(if v=e.val.2 then 1 else 0))*z e) =
      (R209.d1Q N *ᵥ (fun e : N.UEdge => if h : e.val∈R224.contourEdges r F then z ⟨e.val,h⟩ else 0)) v := by
    apply Fintype.sum_of_injective j hji
    · intro e he
      have hn : e.val∉R224.contourEdges r F := by
        intro h
        apply he
        exact ⟨⟨e.val,h⟩,Subtype.ext rfl⟩
      simp [hn]
    · intro e
      dsimp only [j,R209.d1Q]
      rw [dif_pos e.property]
  rw [← hs]
  by_cases hv : v∈R224.contourVertices r F
  · exact congrFun hz ⟨v,hv⟩
  · apply Finset.sum_eq_zero
    intro e _
    have he := contour_edge_facts r F hr hF e.property
    have ha : v≠e.val.1 := fun h => hv (h ▸ he.2.2.1)
    have hb : v≠e.val.2 := fun h => hv (h ▸ he.2.2.2)
    simp [ha,hb]

/-- Every signed cycle of the complex is a boundary of its actual selected faces. -/
theorem range_contourD2 (r : Fin c → Fin n) (F : Finset (Tri n)) (hr : N.IsRow r)
    (hC : R203.ContourData N r F) :
    LinearMap.ker (contourD1 r F).mulVecLin ≤ LinearMap.range (contourD2 r F).mulVecLin := by
  intro z hz
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply] at hz
  let Z : N.UEdge → ℚ := fun e => if h : e.val∈R224.contourEdges r F then z ⟨e.val,h⟩ else 0
  have hZ : Z∈LinearMap.ker (R209.d1Q N).mulVecLin := contour_cycle_global r F hr hC.1 z hz
  rw [← R209.range_d2Q] at hZ
  obtain ⟨A,hA⟩ := hZ
  have hdiff (a b : Fin n) (he : (a,b)∈dirEdges N.faces)
      (i j : Fin N.faces.length) (hi : N.faces[i]=N.faceOf a b) (hj : N.faces[j]=N.faceOf b a) :
      A i-A j=(if h : (min a b,max a b)∈R224.contourEdges r F then
        z ⟨(min a b,max a b),h⟩ else 0) ∨
      A j-A i=(if h : (min a b,max a b)∈R224.contourEdges r F then
        z ⟨(min a b,max a b),h⟩ else 0) := by
    have hh := congrFun hA (N.edgeOfDir he)
    change (R209.d2Q N *ᵥ A) (N.edgeOfDir he)=Z (N.edgeOfDir he) at hh
    rcases N.edgeOfDir_ends he with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · left
      rw [R209.d2Q_apply N A _ i j (by simpa [h1,h2] using hi) (by simpa [h1,h2] using hj)] at hh
      exact hh
    · right
      rw [R209.d2Q_apply N A _ j i (by simpa [h1,h2] using hj) (by simpa [h1,h2] using hi)] at hh
      exact hh
  obtain ⟨g,hg,hgF⟩ := hC.2.1
  obtain ⟨j0,hj0⟩ := N.exists_face_index hg
  have hout : ∀ i : Fin N.faces.length,N.faces[i]∉F → A i=A j0 := by
    intro i hi
    have hp := R222.outside_connected r F hC g N.faces[i] hg (List.getElem_mem _) hgF hi
    have go : ∀ f,Relation.ReflTransGen (fun a b => N.RegionAdj r a b ∧ a∉F ∧ b∉F) g f →
        ∀ j : Fin N.faces.length,N.faces[j]=f → A j=A j0 := by
      intro f hp
      induction hp with
      | refl => intro j hj; rw [N.face_index_inj (hj.trans hj0.symm)]
      | @tail a b _ hab ih =>
        intro j hj
        obtain ⟨⟨ha,hb,e,hea,heb,hs⟩,haF,hbF⟩ := hab
        obtain ⟨l,hl⟩ := N.exists_face_index ha
        have he := N.mem_dirEdges_of_mem_face ha hea
        have heK : (min e.1 e.2,max e.1 e.2)∉R224.contourEdges r F := by
          intro h
          obtain ⟨_,_,hS | ⟨f,hf,hv1,hv2⟩⟩ := Finset.mem_filter.mp h
          · rcases le_total e.1 e.2 with hle | hle
            · exact hs (by simpa [min_eq_left hle,max_eq_right hle] using hS)
            · exact hs ((R185.supp_symm r _ _).mp (by simpa [min_eq_right hle,max_eq_left hle] using hS))
          · have hv : e.1∈f.verts ∧ e.2∈f.verts := by
              rcases le_total e.1 e.2 with hle | hle
              · simpa only [min_eq_left hle,max_eq_right hle] using And.intro hv1 hv2
              · simpa only [min_eq_right hle,max_eq_left hle] using And.intro hv2 hv1
            rcases corners_edge hv.1 hv.2 (N.dirEdge_ne he) with hd | hd
            · have hh := N.faceOf_eq_of_mem (hC.1 f hf) hd
              have hh' := N.faceOf_eq_of_mem ha hea
              exact haF (hh.symm.trans hh' ▸ hf)
            · have hh := N.faceOf_eq_of_mem (hC.1 f hf) hd
              have hh' := N.faceOf_eq_of_mem hb heb
              exact hbF (hh.symm.trans hh' ▸ hf)
        have hi1 : N.faces[l]=N.faceOf e.1 e.2 := hl.trans (N.faceOf_eq_of_mem ha hea).symm
        have hi2 : N.faces[j]=N.faceOf e.2 e.1 := hj.trans (N.faceOf_eq_of_mem hb heb).symm
        have hd := hdiff e.1 e.2 he l j hi1 hi2
        simp only [dif_neg heK] at hd
        have hh : A j=A l := by rcases hd with hd | hd <;> linarith
        exact hh.trans (ih l hl)
    exact go _ hp i rfl
  let B : Fin N.faces.length → ℚ := fun i => A i-A j0
  let q : {f // f∈F} → ℚ := fun f => B (N.exists_face_index (hC.1 f.val f.property)).choose
  have hq (f : {f // f∈F}) (i : Fin N.faces.length) (hi : N.faces[i]=f.val) : B i=q f := by
    have hh := (N.exists_face_index (hC.1 f.val f.property)).choose_spec
    have hij := N.face_index_inj (hi.trans hh.symm)
    exact congrArg B hij
  have hBz (i) (hi : N.faces[i]∉F) : B i=0 := sub_eq_zero.mpr (hout i hi)
  refine ⟨q,?_⟩
  funext e
  let E : N.UEdge := ⟨e.val,(contour_edge_facts r F hr hC.1 e.property).1,
    (contour_edge_facts r F hr hC.1 e.property).2.1⟩
  rw [Matrix.mulVecLin_apply,contourD2_global r F hC.1 B q hq hBz e E rfl]
  obtain ⟨i,hi⟩ := N.exists_face_index (N.faceOf_spec E.property.2).1
  obtain ⟨j,hj⟩ := N.exists_face_index (N.faceOf_spec (N.dirEdges_symm _ E.property.2)).1
  rw [R209.d2Q_apply N B E i j hi hj]
  have hh := congrFun hA E
  change (R209.d2Q N *ᵥ A) E=Z E at hh
  rw [R209.d2Q_apply N A E i j hi hj] at hh
  dsimp only [Z,E] at hh
  rw [dif_pos e.property] at hh
  dsimp only [B]
  linarith
end Chambers.R225
