import Chambers.Homology
import Chambers.SixNet.Upper.Length208

/-! Integer winding on every net. Signed rational incidence provides a potential;
connected dual incidence makes its normalization integral. No sphere realization premise. -/
namespace Chambers.R209
open Matrix PC Classical
variable {n : ℕ} (N : Net n)

/-- Signed vertex boundary of the edge oriented by its smaller endpoint. -/
def d1Q : Matrix (Fin n) N.UEdge ℚ := fun v e =>
  (if v=e.1.1 then 1 else 0)-(if v=e.1.2 then 1 else 0)

/-- Signed face boundary in the supplied face order. -/
def d2Q : Matrix N.UEdge (Fin N.faces.length) ℚ := fun e i => (N.faces[i].bdry e.1:ℚ)

/-- Signed transpose incidence is endpoint difference. -/
theorem d1Q_transpose (W : Fin n → ℚ) (e : N.UEdge) :
    ((d1Q N)ᵀ *ᵥ W) e=W e.1.1-W e.1.2 := by
  simp [Matrix.mulVec,dotProduct,d1Q,sub_mul,Finset.sum_sub_distrib]

/-- Signed face incidence is the left coefficient minus the right coefficient. -/
theorem d2Q_apply (A : Fin N.faces.length → ℚ) (e : N.UEdge)
    (i j : Fin N.faces.length) (hi : N.faces[i]=N.faceOf e.1.1 e.1.2)
    (hj : N.faces[j]=N.faceOf e.1.2 e.1.1) :
    (d2Q N *ᵥ A) e=A i-A j := by
  have hv : ∀ k : Fin N.faces.length,d2Q N e k=
      (if k=i then 1 else 0)-(if k=j then 1 else 0) := by
    intro k
    change (N.faces[k].bdry (e.1.1,e.1.2):ℚ)=_
    rw [R180.bdry_face_indicator (N := N) (f := N.faces[k])
      (s := e.1.1) (t := e.1.2) (List.getElem_mem _) e.2.2]
    simp only [Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero]
    have hi' : N.faces[k]=N.faceOf e.1.1 e.1.2 ↔ k=i :=
      ⟨fun h => N.face_index_inj (h.trans hi.symm),fun h => h ▸ hi⟩
    have hj' : N.faces[k]=N.faceOf e.1.2 e.1.1 ↔ k=j :=
      ⟨fun h => N.face_index_inj (h.trans hj.symm),fun h => h ▸ hj⟩
    simp only [hi',hj']
  simp [Matrix.mulVec,dotProduct,hv,sub_mul,Finset.sum_sub_distrib]

/-- The signed incidence transpose has only constant vertex functions in its kernel. -/
theorem ker_d1Q_transpose :
    LinearMap.ker (d1Q N)ᵀ.mulVecLin=Submodule.span ℚ {1} := by
  ext W
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,Submodule.mem_span_singleton]
  constructor
  · intro hW
    refine ⟨W N.v0,funext fun v => ?_⟩
    simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    have step : ∀ a b,N.graph.Adj a b → W a=W b := by
      intro a b h
      have he := N.mem_dirEdges_of_adj h
      have h0 := congrFun hW (N.edgeOfDir he)
      rw [d1Q_transpose,Pi.zero_apply,sub_eq_zero] at h0
      rcases N.edgeOfDir_ends he with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2] at h0
      · exact h0
      · exact h0.symm
    have reach := (SimpleGraph.reachable_iff_reflTransGen _ _).mp
      (N.connected.preconnected N.v0 v)
    exact reflTransGen_closed (s := fun x => W N.v0=W x)
      (fun a b hab ha => ha.trans (step a b hab)) reach rfl
  · rintro ⟨a,rfl⟩
    funext e
    rw [d1Q_transpose]
    simp

/-- The signed face incidence has precisely constant face functions in its kernel. -/
theorem ker_d2Q : LinearMap.ker (d2Q N).mulVecLin=Submodule.span ℚ {1} := by
  ext A
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,Submodule.mem_span_singleton]
  constructor
  · intro hA
    let i₀ : Fin N.faces.length := ⟨0,List.length_pos_of_ne_nil N.faces_ne_nil⟩
    refine ⟨A i₀,funext fun j => ?_⟩
    simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    have step : ∀ f g,N.DualAdj f g → ∀ k l : Fin N.faces.length,
        N.faces[k]=f → N.faces[l]=g → A k=A l := by
      rintro f g ⟨hf,hg,e,he,he'⟩ k l hk hl
      have hd := N.mem_dirEdges_of_mem_face hf he
      have hk' := hk.trans (N.faceOf_eq_of_mem hf he).symm
      have hl' := hl.trans (N.faceOf_eq_of_mem hg he').symm
      have h0 := congrFun hA (N.edgeOfDir hd)
      rcases N.edgeOfDir_ends hd with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · rw [d2Q_apply N A _ k l (by simpa [h1,h2] using hk')
          (by simpa [h1,h2] using hl'),Pi.zero_apply,sub_eq_zero] at h0
        exact h0
      · rw [d2Q_apply N A _ l k (by simpa [h1,h2] using hl')
          (by simpa [h1,h2] using hk'),Pi.zero_apply,sub_eq_zero] at h0
        exact h0.symm
    have reach := N.dual_connected (List.getElem_mem _ : N.faces[i₀]∈N.faces)
      (List.getElem_mem _ : N.faces[j]∈N.faces)
    refine reflTransGen_closed (s := fun f => ∀ k : Fin N.faces.length,N.faces[k]=f → A i₀=A k)
      ?_ reach ?_ j rfl
    · intro f g hfg hf k hk
      obtain ⟨l,hl⟩ := N.exists_face_index hfg.1
      exact (hf l hl).trans (step f g hfg l k hl hk)
    · intro k hk
      rw [N.face_index_inj hk]
  · rintro ⟨a,rfl⟩
    funext e
    obtain ⟨i,hi⟩ := N.exists_face_index (N.faceOf_spec e.2.2).1
    obtain ⟨j,hj⟩ := N.exists_face_index (N.faceOf_spec (N.dirEdges_symm _ e.2.2)).1
    rw [d2Q_apply N _ e i j hi hj]
    simp

/-- One directed edge has exactly its signed endpoint flux. -/
theorem edge_flux (v a b : Fin n) (he : (a,b)∈dirEdges N.faces) :
    (∑ e : N.UEdge,d1Q N v e*(edgeVec a b e.1:ℚ))=
      (if v=a then 1 else 0)-(if v=b then 1 else 0) := by
  let e₀ := N.edgeOfDir he
  rw [Finset.sum_eq_single e₀]
  · rcases N.edgeOfDir_ends he with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · simp [d1Q,edgeVec,e₀,h1,h2,N.dirEdge_ne he,Prod.ext_iff]
    · simp [d1Q,edgeVec,e₀,h1,h2,N.dirEdge_ne he,(N.dirEdge_ne he).symm,Prod.ext_iff]
  · intro e _ hne
    have hz : edgeVec a b e.1=0 := by
      have h1 : e.1≠(a,b) := fun h => hne (N.eq_edgeOfDir he (Or.inl h))
      have h2 : e.1≠(b,a) := fun h => hne (N.eq_edgeOfDir he (Or.inr h))
      simp [edgeVec,h1,h2]
    rw [hz,Int.cast_zero,mul_zero]
  · simp

/-- Boundary of a supplied triangle has zero vertex boundary. -/
theorem d1Q_mul_d2Q : d1Q N*d2Q N=0 := by
  ext v i
  rw [Matrix.mul_apply,Matrix.zero_apply]
  rcases hf : N.faces[i] with ⟨a,b,c⟩
  have hab : (a,b)∈dirEdges N.faces := N.mem_dirEdges_of_mem_face
    (show (a,b,c)∈N.faces by rw [← hf]; exact List.getElem_mem _) (by simp [Tri.dirEdges])
  have hbc : (b,c)∈dirEdges N.faces := N.mem_dirEdges_of_mem_face
    (show (a,b,c)∈N.faces by rw [← hf]; exact List.getElem_mem _) (by simp [Tri.dirEdges])
  have hca : (c,a)∈dirEdges N.faces := N.mem_dirEdges_of_mem_face
    (show (a,b,c)∈N.faces by rw [← hf]; exact List.getElem_mem _) (by simp [Tri.dirEdges])
  simp only [d2Q,hf,R179.bdry_mk,Int.cast_add,mul_add,Finset.sum_add_distrib]
  rw [edge_flux N v a b hab,edge_flux N v b c hbc,edge_flux N v c a hca]
  ring

/-- Rational exactness follows from signed kernels and Euler characteristic two. -/
theorem range_d2Q : LinearMap.range (d2Q N).mulVecLin=LinearMap.ker (d1Q N).mulVecLin := by
  have rank₁ : (d1Q N).rank=n-1 := by
    rw [← Matrix.rank_transpose]
    have h := LinearMap.finrank_range_add_finrank_ker (d1Q N)ᵀ.mulVecLin
    have hne : (1:Fin n→ℚ)≠0 := by intro h; have := congrFun h N.v0; simp at this
    rw [ker_d1Q_transpose,finrank_span_singleton hne,Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at h
    unfold Matrix.rank
    omega
  have rank₂ : (d2Q N).rank=N.faces.length-1 := by
    have h := LinearMap.finrank_range_add_finrank_ker (d2Q N).mulVecLin
    have hne : (1:Fin N.faces.length→ℚ)≠0 := by
      intro h
      have := congrFun h ⟨0,List.length_pos_of_ne_nil N.faces_ne_nil⟩
      simp at this
    rw [ker_d2Q,finrank_span_singleton hne,Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at h
    unfold Matrix.rank
    omega
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [LinearMap.range_le_ker_iff,← Matrix.mulVecLin_mul,d1Q_mul_d2Q,Matrix.mulVecLin_zero]
  · have h := LinearMap.finrank_range_add_finrank_ker (d1Q N).mulVecLin
    have h₁ : Module.finrank ℚ (LinearMap.range (d1Q N).mulVecLin)=n-1 := rank₁
    have h₂ : Module.finrank ℚ (LinearMap.range (d2Q N).mulVecLin)=N.faces.length-1 := rank₂
    rw [Module.finrank_fintype_fun_eq_card] at h
    have := N.two_mul_card_uedge
    have := N.faces_add_four
    have := N.four_le
    omega

/-- The signed chain of a closed row has zero vertex boundary, including pauses and repeats. -/
theorem row_cycle {c : ℕ} (r : Fin c → Fin n) (hr : N.IsRow r) :
    d1Q N *ᵥ (fun e => (Net.walkChain r e.1:ℚ))=0 := by
  funext v
  simp only [Matrix.mulVec,dotProduct,Net.walkChain,Int.cast_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  have hslot : ∀ i : Fin c,(∑ e : N.UEdge,d1Q N v e*(edgeVec (r i) (r (next i)) e.1:ℚ))=
      (if v=r i then 1 else 0)-(if v=r (next i) then 1 else 0) := by
    intro i
    rcases hr i with h | h
    · rw [h]
      simp [R179.edgeVec_self]
    · exact edge_flux N v _ _ h
  simp only [hslot,Finset.sum_sub_distrib,Pi.zero_apply]
  exact sub_eq_zero.mpr (R179.sum_next (fun i => (if v=r i then (1:ℚ) else 0))).symm

/-- Every rational row cycle is a signed rational face boundary, with actual directed differences. -/
theorem rational_winding_differences {c : ℕ} (r : Fin c → Fin n) (hr : N.IsRow r) :
    ∃ P : Tri n → ℚ,∀ a b,(a,b)∈dirEdges N.faces →
      P (N.faceOf a b)-P (N.faceOf b a)=(Net.walkChain r (a,b):ℚ) := by
  have hc : (fun e : N.UEdge => (Net.walkChain r e.1:ℚ)) ∈
      LinearMap.ker (d1Q N).mulVecLin := row_cycle N r hr
  rw [← range_d2Q] at hc
  obtain ⟨A,hA⟩ := hc
  let P : Tri n → ℚ := fun f => if h : ∃ i : Fin N.faces.length,N.faces[i]=f then A h.choose else 0
  have hP : ∀ i : Fin N.faces.length,P N.faces[i]=A i := by
    intro i
    have hex : ∃ j : Fin N.faces.length,N.faces[j]=N.faces[i] := ⟨i,rfl⟩
    simp only [P,dif_pos hex]
    congr 1
    exact N.face_index_inj hex.choose_spec
  have hsmall : ∀ e : N.UEdge,P (N.faceOf e.1.1 e.1.2)-P (N.faceOf e.1.2 e.1.1)=
      (Net.walkChain r e.1:ℚ) := by
    intro e
    obtain ⟨i,hi⟩ := N.exists_face_index (N.faceOf_spec e.2.2).1
    obtain ⟨j,hj⟩ := N.exists_face_index (N.faceOf_spec (N.dirEdges_symm _ e.2.2)).1
    have he := congrFun hA e
    change (d2Q N *ᵥ A) e=_ at he
    rw [d2Q_apply N A e i j hi hj] at he
    rw [← hi,← hj,hP,hP]
    exact he
  refine ⟨P,fun a b he => ?_⟩
  have hh := hsmall (N.edgeOfDir he)
  rcases N.edgeOfDir_ends he with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · simpa [show (N.edgeOfDir he).val=(a,b) from Prod.ext h1 h2] using hh
  · have hswap : Net.walkChain r (b,a)= -Net.walkChain r (a,b) := by
      simp only [Net.walkChain,edgeVec,Prod.mk.injEq,and_comm,Finset.sum_sub_distrib]
      ring
    simp only [show ((N.edgeOfDir he).val)=(b,a) from Prod.ext h1 h2,hswap,Int.cast_neg] at hh
    linarith

/-- On the connected dual graph, integral differences make one normalization integral. -/
theorem integral_normalization {c : ℕ} (r : Fin c → Fin n) (P : Tri n → ℚ)
    (hP : ∀ a b,(a,b)∈dirEdges N.faces →
      P (N.faceOf a b)-P (N.faceOf b a)=(Net.walkChain r (a,b):ℚ))
    (f₀ : Tri n) (hf₀ : f₀∈N.faces) :
    ∀ f∈N.faces,∃ z : ℤ,P f-P f₀=(z:ℚ) := by
  intro f hf
  have reach := N.dual_connected hf₀ hf
  induction reach with
  | refl => exact ⟨0,by simp⟩
  | @tail a b _ hadj ih =>
    obtain ⟨ha,hb,e,he,he'⟩ := hadj
    obtain ⟨z,hz⟩ := ih ha
    have hd := hP e.1 e.2 (N.mem_dirEdges_of_mem_face ha he)
    rw [N.faceOf_eq_of_mem ha he,N.faceOf_eq_of_mem hb he'] at hd
    refine ⟨z-Net.walkChain r e,?_⟩
    push_cast
    linarith

/-- Integer winding exists for every closed valid row on every net, with arbitrary pauses,
self-intersections and signed multiplicities. No degree or embeddedness hypothesis. -/
theorem integer_winding {c : ℕ} (r : Fin c → Fin n) (hr : N.IsRow r) :
    ∃ Q : Tri n → ℤ,N.IsWinding r Q := by
  obtain ⟨P,hP⟩ := rational_winding_differences N r hr
  obtain ⟨f₀,hf₀⟩ := List.exists_mem_of_ne_nil _ N.faces_ne_nil
  have hi := integral_normalization N r P hP f₀ hf₀
  let Q : Tri n → ℤ := fun f => if h : f∈N.faces then (hi f h).choose else 0
  have hQ : ∀ f∈N.faces,(Q f:ℚ)=P f-P f₀ := by
    intro f hf
    simp only [Q,dif_pos hf]
    exact (hi f hf).choose_spec.symm
  refine ⟨Q,R180.winding_of_differences hr (fun a b hab => ?_)⟩
  apply Rat.intCast_injective
  push_cast
  rw [hQ _ (N.faceOf_spec hab).1,hQ _ (N.faceOf_spec (N.dirEdges_symm _ hab)).1]
  have hh := hP a b hab
  linarith

end Chambers.R209
