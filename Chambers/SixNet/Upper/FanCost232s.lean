import Chambers.SixNet.Upper.FanColor232s

namespace Chambers.R232s
open Classical R205 R206 R229s R230s R231s
variable {n c : ℕ} {N : Net n}

theorem rowDarts_eq_pairDarts (r : Fin c → Fin n) (F : Finset (Tri n))
    (hr : R229o.PairRow N r F) : rowDarts r = pairDarts N r F := by
  ext e
  obtain ⟨a,b⟩ := e
  have hcover := rowDarts_cover r hr.2.1 a b
  have hi : Function.Injective (fun i => (r i,r (next i))) := by
    intro i j hij
    exact hr.2.2.2.2 i j (congrArg Prod.fst hij) (congrArg Prod.snd hij)
  have hw := (rowDarts_current r hi a b).trans (hr.2.2.2.1 (a,b)).symm
  by_cases hs : Net.SuppEdge r a b
  · rw [R180.boundary_edge N _ (suppEdge_dir hr.1 hs)] at hw
    have hcov := hcover.mpr hs
    simp only [pairDarts,Finset.mem_filter,Finset.mem_univ,true_and,hs,true_and]
    by_cases h1 : (a,b) ∈ rowDarts r <;> by_cases h2 : (b,a) ∈ rowDarts r <;>
      by_cases h3 : N.faceOf a b ∈ F <;> by_cases h4 : N.faceOf b a ∈ F <;> simp_all
  · have hn : (a,b) ∉ rowDarts r := fun h => hs (hcover.mp (Or.inl h))
    simp [pairDarts,hs,hn]

noncomputable def reverseFanPath (N : Net n) (x y : Fin n) (k : ℕ) :
    Finset (Fin n × Fin n) :=
  (Finset.range k).image fun j => ((N.succAt x)^[j+1] y,(N.succAt x)^[j] y)

theorem fan_path_nonneg (x y : Fin n) (k : ℕ) (e : Fin n × Fin n)
    (he : e ∉ reverseFanPath N x y k) (j : ℕ) (hj : j < k) :
    0 ≤ edgeVec ((N.succAt x)^[j] y) ((N.succAt x)^[j+1] y) e := by
  have hh : e ≠ ((N.succAt x)^[j+1] y,(N.succAt x)^[j] y) := by
    intro h
    exact he (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,h.symm⟩)
  simp only [edgeVec,if_neg hh,sub_zero]
  split_ifs <;> omega

theorem fan_boundary_nonneg (x y : Fin n) (k : ℕ) (he : (x,y) ∈ dirEdges N.faces)
    (hkD : k < (linkOf N.faces x).length) (a b : Fin n) (hab : (a,b) ∈ dirEdges N.faces)
    (hpath : (a,b) ∉ reverseFanPath N x y k)
    (hstart : (a,b) ≠ (y,x)) (hend : (a,b) ≠ (x,(N.succAt x)^[k] y)) :
    0 ≤ (if N.faceOf a b ∈ pushFan N x y k then (1 : ℤ) else 0) -
      (if N.faceOf b a ∈ pushFan N x y k then 1 else 0) := by
  have hb := pushFan_boundary x y k he hkD (a,b)
  rw [R180.boundary_edge N _ hab] at hb
  have hpsum : 0 ≤ ∑ j ∈ Finset.range k,
      edgeVec ((N.succAt x)^[j] y) ((N.succAt x)^[j+1] y) (a,b) :=
    Finset.sum_nonneg (fun j hj => fan_path_nonneg x y k (a,b) hpath j (Finset.mem_range.mp hj))
  have hrad : 0 ≤ edgeVec x y (a,b) - edgeVec x ((N.succAt x)^[k] y) (a,b) := by
    simp only [edgeVec,if_neg hstart,if_neg hend]
    split_ifs <;> omega
  omega

theorem iterate_ne_centre (x y : Fin n) (he : (x,y) ∈ dirEdges N.faces) (j : ℕ) :
    (N.succAt x)^[j] y ≠ x := (N.dirEdge_ne (R182.iterate_neighbour he j)).symm

theorem push_reverse_radials (r : Fin c → Fin n) (hr : N.IsRow r)
    (F : Finset (Tri n)) (x y : Fin n) (k : ℕ) (hxy : Net.SuppEdge r x y) :
    ((y,x) ∈ pushEdges N r F x y k → N.faceOf y x ∈ F) ∧
      ((x,(N.succAt x)^[k] y) ∈ pushEdges N r F x y k →
        N.faceOf x ((N.succAt x)^[k] y) ∈ F) := by
  have he := suppEdge_dir hr hxy
  constructor
  · intro hh
    rcases (Finset.mem_filter.mp hh).2 with ⟨_,h⟩ | ⟨j,_,h | h⟩
    · by_contra hn
      exact h (Or.inl ⟨Or.inr rfl,hn⟩)
    · exact (iterate_ne_centre x y he (j+1) (congrArg Prod.snd h).symm).elim
    · exact (iterate_ne_centre x y he j (congrArg Prod.snd h).symm).elim
  · intro hh
    rcases (Finset.mem_filter.mp hh).2 with ⟨_,h⟩ | ⟨j,_,h | h⟩
    · by_contra hn
      exact h (Or.inr ⟨Or.inl rfl,hn⟩)
    · exact (iterate_ne_centre x y he j (congrArg Prod.fst h).symm).elim
    · exact (iterate_ne_centre x y he (j+1) (congrArg Prod.fst h).symm).elim

theorem fan_boundary_pos_on_path (x y : Fin n) (k : ℕ) (he : (x,y) ∈ dirEdges N.faces)
    (hkD : k < (linkOf N.faces x).length) (j : ℕ) (hj : j < k)
    (hpath : ((N.succAt x)^[j] y,(N.succAt x)^[j+1] y) ∉ reverseFanPath N x y k) :
    1 ≤ (if N.faceOf ((N.succAt x)^[j] y) ((N.succAt x)^[j+1] y) ∈ pushFan N x y k then (1 : ℤ) else 0) -
      (if N.faceOf ((N.succAt x)^[j+1] y) ((N.succAt x)^[j] y) ∈ pushFan N x y k then 1 else 0) := by
  let a := (N.succAt x)^[j] y
  let b := (N.succAt x)^[j+1] y
  have ha : a ≠ x := iterate_ne_centre x y he j
  have hb : b ≠ x := iterate_ne_centre x y he (j+1)
  have hab : a ≠ b := by
    simpa only [a,b,Function.iterate_succ_apply'] using
      (R229o.succAt_ne (R182.iterate_neighbour he j)).symm
  have hedge : (a,b) ∈ dirEdges N.faces := by
    simpa only [a,b,Function.iterate_succ_apply'] using R229o.succAt_edge (R182.iterate_neighbour he j)
  have hbound := Finset.single_le_sum
    (fun i hi => fan_path_nonneg x y k (a,b) hpath i (Finset.mem_range.mp hi))
    (Finset.mem_range.mpr hj)
  have hself : edgeVec a b (a,b) = 1 := by simp [edgeVec,Prod.mk.injEq,hab]
  change edgeVec a b (a,b) ≤ _ at hbound
  rw [hself] at hbound
  have h1 : edgeVec x y (a,b) = 0 := by simp [edgeVec,Prod.mk.injEq,ha,hb]
  have h2 : edgeVec x ((N.succAt x)^[k] y) (a,b) = 0 := by
    simp [edgeVec,Prod.mk.injEq,ha,hb]
  have hh := pushFan_boundary x y k he hkD (a,b)
  rw [R180.boundary_edge N _ hedge,h1,h2] at hh
  change 1 ≤ (if N.faceOf a b ∈ pushFan N x y k then (1 : ℤ) else 0) -
    (if N.faceOf b a ∈ pushFan N x y k then 1 else 0)
  omega

theorem push_darts_subset_union (r : Fin c → Fin n) (F : Finset (Tri n))
    (hr : R229o.PairRow N r F) (x y : Fin n) (k : ℕ)
    (hkD : k < (linkOf N.faces x).length) (hxy : Net.SuppEdge r x y)
    (hfan : pushFan N x y k ⊆ F) :
    supportDarts N (pushEdges N r F x y k) (F \ pushFan N x y k) ⊆
      rowDarts r ∪ reverseFanPath N x y k := by
  intro e heD
  obtain ⟨a,b⟩ := e
  have hp := (Finset.mem_filter.mp heD).1
  have hcol := (Finset.mem_filter.mp heD).2
  by_cases hold : (a,b) ∈ rowDarts r
  · exact Finset.mem_union_left _ hold
  by_cases hpath : (a,b) ∈ reverseFanPath N x y k
  · exact Finset.mem_union_right _ hpath
  exfalso
  have he := suppEdge_dir hr.1 hxy
  have hnewL : N.faceOf a b ∉ F \ pushFan N x y k →
      N.faceOf b a ∉ F \ pushFan N x y k := fun h => hcol.resolve_left h
  by_cases hs : Net.SuppEdge r a b
  · rw [rowDarts_eq_pairDarts r F hr] at hold
    have hLF : N.faceOf a b ∉ F := by
      intro hf
      exact hold (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,Or.inl hf⟩)
    have hRF : N.faceOf b a ∈ F := by
      by_contra hn
      exact hold (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,Or.inr hn⟩)
    have hLA : N.faceOf a b ∉ pushFan N x y k := fun h => hLF (hfan h)
    have hRA : N.faceOf b a ∈ pushFan N x y k := by
      by_contra hn
      exact hnewL (fun h => hLF (Finset.mem_sdiff.mp h).1) (Finset.mem_sdiff.mpr ⟨hRF,hn⟩)
    have hrad := push_reverse_radials r hr.1 F x y k hxy
    have hstart : (a,b) ≠ (y,x) := by
      intro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact hLF (hrad.1 hp)
    have hend : (a,b) ≠ (x,(N.succAt x)^[k] y) := by
      intro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact hLF (hrad.2 hp)
    have hh := fan_boundary_nonneg x y k he hkD a b (suppEdge_dir hr.1 hs) hpath hstart hend
    simp only [if_neg hLA,if_pos hRA] at hh
    omega
  · have hc := pair_colour_adj r F hr.2.2.2.1 _ _
      ⟨(N.faceOf_spec (pushEdges_dir r hr.1 F x y k hxy (a,b) hp)).1,
        (N.faceOf_spec (N.dirEdges_symm _ (pushEdges_dir r hr.1 F x y k hxy (a,b) hp))).1,
        (a,b),(N.faceOf_spec (pushEdges_dir r hr.1 F x y k hxy (a,b) hp)).2,
        (N.faceOf_spec (N.dirEdges_symm _ (pushEdges_dir r hr.1 F x y k hxy (a,b) hp))).2,hs⟩
    rcases (Finset.mem_filter.mp hp).2 with h | ⟨j,hj,h | h⟩
    · exact hs h.1
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      have hh := fan_boundary_pos_on_path x y k he hkD j hj hpath
      have hLA : N.faceOf ((N.succAt x)^[j] y) ((N.succAt x)^[j+1] y) ∈ pushFan N x y k := by
        by_contra hn
        simp only [if_neg hn] at hh
        split_ifs at hh <;> omega
      have hLF := hfan hLA
      have hRF := hc.mp hLF
      have hRA : N.faceOf ((N.succAt x)^[j+1] y) ((N.succAt x)^[j] y) ∈ pushFan N x y k := by
        by_contra hn
        exact hnewL (fun h => (Finset.mem_sdiff.mp h).2 hLA) (Finset.mem_sdiff.mpr ⟨hRF,hn⟩)
      simp only [if_pos hLA,if_pos hRA,sub_self] at hh
      omega
    · exact hpath (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,h.symm⟩)

end Chambers.R232s
