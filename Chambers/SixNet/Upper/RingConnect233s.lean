import Chambers.SixNet.Upper.RingVertex233s

namespace Chambers.R233s
open Classical R205 R206 R229s R230s R231s R232s
variable {n c : ℕ} {N : Net n}

theorem push_connected_of_distinct_outside (r : Fin c → Fin n) (F : Finset (Tri n))
    (hr : R229o.PairRow N r F) (x y : Fin n) (hxy : Net.SuppEdge r x y)
    (k : ℕ) (hk : 1 ≤ k) (hkD : k < (linkOf N.faces x).length)
    (hfan : pushFan N x y k ⊆ F)
    (hX : N.faceOf y x ∉ F)
    (hne : R188.regionFaces N r (N.faceOf y x) ≠
      R188.regionFaces N r (N.faceOf x ((N.succAt x)^[k] y))) :
    ∀ e ∈ pushEdges N r F x y k, ∀ e' ∈ pushEdges N r F x y k,
      Relation.ReflTransGen (fun a b => (a,b) ∈ pushEdges N r F x y k) e.1 e'.1 := by
  let P := pushEdges N r F x y k
  let t := fun j => (N.succAt x)^[j] y
  let E := Relation.ReflTransGen (fun a b => (a,b) ∈ P)
  have hsym : Symmetric (fun a b => (a,b) ∈ P) := by
    intro a b h
    exact (pushEdges_symm r F x y k a b).mp h
  have hE : Equivalence E :=
    ⟨fun _ => .refl,fun h => Relation.ReflTransGen.symmetric hsym h,fun h h' => h.trans h'⟩
  have hpath : ∀ m, m ≤ k → E y (t m) := by
    intro m
    induction m with
    | zero => intro _; exact .refl
    | succ m ih =>
      intro hm
      exact (ih (by omega)).tail (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Or.inr ⟨m,by omega,Or.inl rfl⟩⟩)
  have he := suppEdge_dir hr.1 hxy
  obtain ⟨hstart,_,hend,_⟩ := fan_radial_sides x y k he hk hkD
  let f := N.faceOf y x
  have hf : f ∈ N.faces := (N.faceOf_spec (N.dirEdges_symm _ he)).1
  have hnotEnd : N.faceOf x (t k) ∉ R188.regionFaces N r f := by
    intro h
    exact hne (R194o.regionFaces_eq_of_mem r h).symm
  let seed : Dart N r (N.faces.toFinset \ R188.regionFaces N r f) :=
    ⟨(x,y),hxy,fun h => (Finset.mem_sdiff.mp h).2 (R188.mem_regionFaces_self N r hf)⟩
  obtain ⟨d,s,_,_,hd,hi,_,himage⟩ := regional_orbit_row r hr.1 f seed
  obtain ⟨j,hjx,hjy⟩ := (himage x y).mpr ⟨0,rfl⟩
  have hright : ∀ i, N.faceOf (s (next i)) (s i) ∈ R188.regionFaces N r f := by
    intro i
    have hdir := suppEdge_dir hr.1 (hd i).1
    simpa only [Finset.mem_sdiff,List.mem_toFinset,
      (N.faceOf_spec (N.dirEdges_symm _ hdir)).1,true_and,not_not] using (hd i).2
  have hrightX : ∀ i, N.faceOf (s (next i)) (s i) ∉ F :=
    fun i => region_X r F hr.2.2.2.1 hX (hright i)
  have hxyE : E x y := by
    have hh : E (s j) (s (next j)) := cycle_one_exception s E hE j (by
      intro i hij
      apply Relation.ReflTransGen.single
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,Or.inl ⟨(hd i).1,?_⟩⟩
      rintro (⟨h | h,_⟩ | ⟨h | h,_⟩)
      · exact hij (hi (h.trans (Prod.ext hjx hjy).symm))
      · have hh := hrightX i
        have hp := Prod.mk.inj h
        rw [hp.1,hp.2] at hh
        exact hh (hfan hstart)
      · have hh := hrightX i
        have hp := Prod.mk.inj h
        rw [hp.1,hp.2] at hh
        exact hh (hfan hend)
      · have hh := hright i
        have hp := Prod.mk.inj h
        rw [hp.1,hp.2] at hh
        exact hnotEnd hh)
    simpa only [hjx,hjy] using hh
  have hxtE : E x (t k) := hxyE.trans (hpath k le_rfl)
  have hold : ∀ a b, Net.SuppEdge r a b → E a b := by
    intro a b hab
    by_cases h1 : (a,b)=(x,y)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h1; exact hxyE
    by_cases h2 : (a,b)=(y,x)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h2; exact hE.symm hxyE
    by_cases h3 : (a,b)=(x,t k)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h3; exact hxtE
    by_cases h4 : (a,b)=(t k,x)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h4; exact hE.symm hxtE
    exact .single (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ⟨hab,by
      dsimp only [t] at h3 h4
      simp only [h1,h2,h3,h4,false_or,false_and,not_false_eq_true]⟩⟩)
  obtain ⟨ix,hix⟩ := (support_endpoints r hxy).1
  have hrow : ∀ i, E x (r i) := by
    intro i
    rw [← hix]
    exact row_reach_of_steps r E hE (fun l =>
      hold _ _ ⟨l,hr.2.1 l,Or.inl ⟨rfl,rfl⟩⟩) ix i
  have hsource : ∀ e ∈ P, E x e.1 := by
    intro e heP
    rcases (Finset.mem_filter.mp heP).2 with ⟨hold',_⟩ | ⟨m,hm,h | h⟩
    · obtain ⟨i,hi⟩ := (support_endpoints r hold').1
      rw [← hi]; exact hrow i
    · rw [h]
      exact hxyE.trans (hpath m (by omega))
    · rw [h]
      exact hxyE.trans (hpath (m+1) (by omega))
  intro e heP e' heP'
  exact (hE.symm (hsource e heP)).trans (hsource e' heP')

end Chambers.R233s
