import Chambers.SixNet.Upper.Count225
import Chambers.SixNet.Upper.Winding209

namespace Chambers.R225
open Classical PC Matrix
variable {n c : ℕ} {N : Net n}

/-- Each complex edge is a supplied edge with both endpoints in the complex. -/
theorem contour_edge_facts (r : Fin c → Fin n) (F : Finset (Tri n)) (hr : N.IsRow r)
    (hF : ∀ f ∈ F,f∈N.faces) {e : Fin n × Fin n} (he : e ∈ R224.contourEdges r F) :
    e.1<e.2 ∧ e∈dirEdges N.faces ∧ e.1∈R224.contourVertices r F ∧ e.2∈R224.contourVertices r F := by
  obtain ⟨_,hlt,hs | ⟨f,hf,ha,hb⟩⟩ := Finset.mem_filter.mp he
  · have hv : e.1∈Finset.univ.image r ∧ e.2∈Finset.univ.image r := by
      obtain ⟨i,_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ := hs
      · exact ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h1⟩,Finset.mem_image.mpr ⟨next i,Finset.mem_univ _,h2⟩⟩
      · exact ⟨Finset.mem_image.mpr ⟨next i,Finset.mem_univ _,h2⟩,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h1⟩⟩
    exact ⟨hlt,R205.suppEdge_dir hr hs,Finset.mem_union_left _ hv.1,Finset.mem_union_left _ hv.2⟩
  · rcases corners_edge ha hb (ne_of_lt hlt) with hd | hd
    · exact ⟨hlt,N.mem_dirEdges_of_mem_face (hF f hf) hd,
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f,hf,ha⟩),
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f,hf,hb⟩)⟩
    · exact ⟨hlt,N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face (hF f hf) hd),
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f,hf,ha⟩),
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f,hf,hb⟩)⟩

/-- A supplied directed edge contributes a complex edge if either incident face is selected. -/
theorem contour_edge_of_face (r : Fin c → Fin n) (F : Finset (Tri n))
    {a b : Fin n} (he : (a,b)∈dirEdges N.faces)
    (hf : N.faceOf a b∈F ∨ N.faceOf b a∈F) :
    (min a b,max a b)∈R224.contourEdges r F := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,min_lt_max.mpr (N.dirEdge_ne he),Or.inr ?_⟩
  rcases hf with hf | hf
  · have hv := Tri.mem_verts_of_mem_dirEdges (N.faceOf_spec he).2
    refine ⟨_,hf,?_⟩
    rcases le_total a b with h | h <;> simp only [min_eq_left h,max_eq_right h,min_eq_right h,max_eq_left h]
    · exact hv
    · exact hv.symm
  · have hv := Tri.mem_verts_of_mem_dirEdges (N.faceOf_spec (N.dirEdges_symm _ he)).2
    refine ⟨_,hf,?_⟩
    rcases le_total a b with h | h <;> simp only [min_eq_left h,max_eq_right h,min_eq_right h,max_eq_left h]
    · exact hv.symm
    · exact hv

/-- Edge-constant potentials on the complex are constant on every complex vertex.
The row joins the support; a dual path from a missing face attaches each selected face to it. -/
theorem contour_potential_constant (r : Fin c → Fin n) (F : Finset (Tri n))
    (hC : R203.ContourData N r F) (i0 : Fin c)
    (W : Fin n → ℚ) (hW : ∀ e∈R224.contourEdges r F,W e.1=W e.2) :
    ∀ v∈R224.contourVertices r F,W v=W (r i0) := by
  have hedge (a b : Fin n)
      (h : Net.SuppEdge r a b ∨ ∃ f∈F,a∈f.verts ∧ b∈f.verts) : W a=W b := by
    by_cases hab : a=b
    · rw [hab]
    · have he := hW (min a b,max a b) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,min_lt_max.mpr hab,by
          rcases le_total a b with hle | hle
          · simpa only [min_eq_left hle,max_eq_right hle] using h
          · simp only [min_eq_right hle,max_eq_left hle]
            rcases h with hs | ⟨f,hf,ha,hb⟩
            · exact Or.inl ((R185.supp_symm r _ _).mp hs)
            · exact Or.inr ⟨f,hf,hb,ha⟩⟩)
      rcases le_total a b with hle | hle
      · simpa only [min_eq_left hle,max_eq_right hle] using he
      · exact (by simpa only [min_eq_right hle,max_eq_left hle] using he.symm)
  have hrow : ∀ i,W (r i)=W (r i0) := by
    apply R223o.closed_next_univ (fun i => W (r i)=W (r i0)) ?_ i0 rfl
    intro i hi
    by_cases hh : r i=r (next i)
    · rw [← hh]; exact hi
    · exact (hedge _ _ (Or.inl ⟨i,hh,Or.inl ⟨rfl,rfl⟩⟩)).symm.trans hi
  have hsupp (a b : Fin n) (h : Net.SuppEdge r a b) : W a=W (r i0) := by
    obtain ⟨i,_,⟨h1,_⟩ | ⟨_,h1⟩⟩ := h
    · rw [← h1]; exact hrow i
    · rw [← h1]; exact hrow (next i)
  have hface (f : Tri n) (hf : f∈F) (a b : Fin n) (ha : a∈f.verts) (hb : b∈f.verts) : W a=W b :=
    hedge a b (Or.inr ⟨f,hf,ha,hb⟩)
  obtain ⟨g,hg,hgF⟩ := hC.2.1
  have allface : ∀ f∈N.faces,f∈F → ∀ v∈f.verts,W v=W (r i0) := by
    intro f hf hfF
    have hp := N.dual_connected hg hf
    have go : ∀ f,Relation.ReflTransGen N.DualAdj g f → f∈F → ∀ v∈f.verts,W v=W (r i0) := by
      intro f hp
      induction hp with
      | refl => exact fun h => False.elim (hgF h)
      | @tail a b _ hab ih =>
        intro hb v hv
        obtain ⟨haN,hbN,e,hea,heb⟩ := hab
        have hve := (Tri.mem_verts_of_mem_dirEdges heb).2
        have heval : W e.1=W (r i0) := by
          by_cases ha : a∈F
          · exact ih ha e.1 (Tri.mem_verts_of_mem_dirEdges hea).1
          · have he := N.mem_dirEdges_of_mem_face hbN heb
            have hleft : N.faceOf e.2 e.1∈F := (N.faceOf_eq_of_mem hbN heb).symm ▸ hb
            have hright : N.faceOf e.1 e.2∉F := by rw [N.faceOf_eq_of_mem haN hea]; exact ha
            exact hsupp _ _ ((R185.supp_symm r _ _).mp (R206.supp_of_frontier hC.2.2.1 he hleft hright))
        exact (hface b hb v e.1 hv hve).trans heval
    exact go f hp hfF
  intro v hv
  rcases Finset.mem_union.mp hv with hv | hv
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact hrow i
  · obtain ⟨f,hf,hvf⟩ := Finset.mem_biUnion.mp hv
    exact allface f (hC.1 f hf) hf v hvf

/-- Signed vertex-edge matrix for the actual finite complex. -/
def contourD1 (r : Fin c → Fin n) (F : Finset (Tri n)) :
    Matrix {v // v∈R224.contourVertices r F} {e // e∈R224.contourEdges r F} ℚ := fun v e =>
  (if v.val=e.val.1 then 1 else 0)-(if v.val=e.val.2 then 1 else 0)

/-- Signed edge-face matrix using supplied face windings. -/
def contourD2 (r : Fin c → Fin n) (F : Finset (Tri n)) :
    Matrix {e // e∈R224.contourEdges r F} {f // f∈F} ℚ := fun e f => (f.val.bdry e.val : ℚ)

/-- Transposed complex incidence is the difference of the endpoint potentials. -/
theorem contourD1_transpose (r : Fin c → Fin n) (F : Finset (Tri n)) (hr : N.IsRow r)
    (hF : ∀ f∈F,f∈N.faces) (W : {v // v∈R224.contourVertices r F} → ℚ)
    (e : {e // e∈R224.contourEdges r F}) :
    ((contourD1 r F)ᵀ *ᵥ W) e =
      W ⟨e.val.1,(contour_edge_facts r F hr hF e.property).2.2.1⟩ -
      W ⟨e.val.2,(contour_edge_facts r F hr hF e.property).2.2.2⟩ := by
  let a : {v // v∈R224.contourVertices r F} := ⟨e.val.1,(contour_edge_facts r F hr hF e.property).2.2.1⟩
  let b : {v // v∈R224.contourVertices r F} := ⟨e.val.2,(contour_edge_facts r F hr hF e.property).2.2.2⟩
  have ha : ∀ v : {v // v∈R224.contourVertices r F},(v.val=e.val.1 ↔ v=a) := fun v => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  have hb : ∀ v : {v // v∈R224.contourVertices r F},(v.val=e.val.2 ↔ v=b) := fun v => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  simp [Matrix.mulVec,dotProduct,contourD1,ha,hb,sub_mul,Finset.sum_sub_distrib,a,b]

/-- The exact connectedness kernel needed for the cycle-rank count. -/
theorem ker_contourD1_transpose (r : Fin c → Fin n) (F : Finset (Tri n))
    (hr : N.IsRow r) (hC : R203.ContourData N r F) (i0 : Fin c) :
    LinearMap.ker (contourD1 r F)ᵀ.mulVecLin=Submodule.span ℚ {1} := by
  ext W
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,Submodule.mem_span_singleton]
  constructor
  · intro hW
    let P : Fin n → ℚ := fun v => if h : v∈R224.contourVertices r F then W ⟨v,h⟩ else 0
    have hP (v) (hv : v∈R224.contourVertices r F) : P v=W ⟨v,hv⟩ := dif_pos hv
    have hi : r i0∈R224.contourVertices r F := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i0,Finset.mem_univ _,rfl⟩)
    refine ⟨P (r i0),funext fun v => ?_⟩
    simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    symm
    rw [← hP v.val v.property]
    apply contour_potential_constant r F hC i0 P ?_ v.val v.property
    intro e he
    have hh := congrFun hW ⟨e,he⟩
    rw [contourD1_transpose r F hr hC.1,Pi.zero_apply,sub_eq_zero] at hh
    rw [hP _ (contour_edge_facts r F hr hC.1 he).2.2.1,hP _ (contour_edge_facts r F hr hC.1 he).2.2.2]
    exact hh
  · rintro ⟨a,rfl⟩
    funext e
    rw [contourD1_transpose r F hr hC.1]
    simp
end Chambers.R225
