import Chambers.SixNet.Upper.FanCost232s

set_option linter.unusedSimpArgs false

namespace Chambers.R232s
open Classical R205 R206 R229s R230s R231s
variable {n c : ℕ} {N : Net n}

theorem fan_radial_sides (x y : Fin n) (k : ℕ) (he : (x,y) ∈ dirEdges N.faces)
    (hk : 1 ≤ k) (hkD : k < (linkOf N.faces x).length) :
    N.faceOf x y ∈ pushFan N x y k ∧ N.faceOf y x ∉ pushFan N x y k ∧
    N.faceOf ((N.succAt x)^[k] y) x ∈ pushFan N x y k ∧
    N.faceOf x ((N.succAt x)^[k] y) ∉ pushFan N x y k := by
  have hxy := N.dirEdge_ne he
  have ht := R182.iterate_neighbour he k
  have hxt := N.dirEdge_ne ht
  have hty : (N.succAt x)^[k] y ≠ y := by
    intro h
    have hh := fan_iterate_inj x y he hkD (show 0 < (linkOf N.faces x).length by omega)
      (by simpa only [Function.iterate_zero,Function.id_def] using h)
    omega
  have hpath : ∀ j ∈ Finset.range k,
      edgeVec ((N.succAt x)^[j] y) ((N.succAt x)^[j+1] y) (x,y) = 0 ∧
      edgeVec ((N.succAt x)^[j] y) ((N.succAt x)^[j+1] y) ((N.succAt x)^[k] y,x) = 0 := by
    intro j _
    have h1 := iterate_ne_centre x y he j
    have h2 := iterate_ne_centre x y he (j+1)
    constructor <;> simp only [edgeVec,Prod.mk.injEq,h1,h2,h1.symm,h2.symm,
      false_and,and_false,if_false,sub_self]
  have hs := pushFan_boundary x y k he hkD (x,y)
  rw [R180.boundary_edge N _ he,Finset.sum_eq_zero (fun j hj => (hpath j hj).1)] at hs
  have hfirst : edgeVec x y (x,y) = 1 := by simp [edgeVec,Prod.mk.injEq,hxy]
  have hlast : edgeVec x ((N.succAt x)^[k] y) (x,y) = 0 := by
    simp [edgeVec,Prod.mk.injEq,hxy,hty.symm,hxt]
  rw [hfirst,hlast] at hs
  have he' := N.dirEdges_symm _ ht
  have hz := pushFan_boundary x y k he hkD ((N.succAt x)^[k] y,x)
  rw [R180.boundary_edge N _ he',Finset.sum_eq_zero (fun j hj => (hpath j hj).2)] at hz
  have hfirst' : edgeVec x y ((N.succAt x)^[k] y,x) = 0 := by
    simp [edgeVec,Prod.mk.injEq,hxt.symm,hty,hxy]
  have hlast' : edgeVec x ((N.succAt x)^[k] y) ((N.succAt x)^[k] y,x) = -1 := by
    simp [edgeVec,Prod.mk.injEq,hxt.symm]
  rw [hfirst',hlast'] at hz
  by_cases h1 : N.faceOf x y ∈ pushFan N x y k <;>
    by_cases h2 : N.faceOf y x ∈ pushFan N x y k <;>
    by_cases h3 : N.faceOf ((N.succAt x)^[k] y) x ∈ pushFan N x y k <;>
    by_cases h4 : N.faceOf x ((N.succAt x)^[k] y) ∈ pushFan N x y k <;> simp_all

theorem push_darts_omit_radials (r : Fin c → Fin n) (F : Finset (Tri n))
    (hr : R229o.PairRow N r F) (x y : Fin n) (k : ℕ) (hk : 1 ≤ k)
    (hkD : k < (linkOf N.faces x).length) (hxy : Net.SuppEdge r x y) :
    (x,y) ∉ supportDarts N (pushEdges N r F x y k) (F \ pushFan N x y k) ∧
    ((N.succAt x)^[k] y,x) ∉ supportDarts N (pushEdges N r F x y k) (F \ pushFan N x y k) := by
  obtain ⟨h1,h2,h3,h4⟩ := fan_radial_sides x y k (suppEdge_dir hr.1 hxy) hk hkD
  constructor
  · intro hd
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hd
    have ho := (push_reverse_radials r hr.1 F x y k hxy).1
      ((pushEdges_symm r F x y k x y).mp hp)
    rcases hc with hc | hc
    · exact (Finset.mem_sdiff.mp hc).2 h1
    · exact hc (Finset.mem_sdiff.mpr ⟨ho,h2⟩)
  · intro hd
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hd
    have ho := (push_reverse_radials r hr.1 F x y k hxy).2
      ((pushEdges_symm r F x y k _ x).mp hp)
    rcases hc with hc | hc
    · exact (Finset.mem_sdiff.mp hc).2 h3
    · exact hc (Finset.mem_sdiff.mpr ⟨ho,h4⟩)

theorem push_darts_card (r : Fin c → Fin n) (F : Finset (Tri n))
    (hr : R229o.PairRow N r F) (x y : Fin n) (k : ℕ) (hk : 1 ≤ k) (hk2 : k ≤ 2)
    (hkD : k < (linkOf N.faces x).length) (hxy : Net.SuppEdge r x y)
    (hxt : Net.SuppEdge r x ((N.succAt x)^[k] y)) (hfan : pushFan N x y k ⊆ F) :
    (supportDarts N (pushEdges N r F x y k) (F \ pushFan N x y k)).card ≤ Net.rowLen r := by
  let D := supportDarts N (pushEdges N r F x y k) (F \ pushFan N x y k)
  let O := ((rowDarts r).erase (x,y)).erase ((N.succAt x)^[k] y,x)
  let P := reverseFanPath N x y k
  have hsub : D ⊆ O ∪ P := by
    intro e he
    rcases Finset.mem_union.mp (push_darts_subset_union r F hr x y k hkD hxy hfan he) with h | h
    · apply Finset.mem_union_left
      have hrad := push_darts_omit_radials r F hr x y k hk hkD hxy
      exact Finset.mem_erase.mpr ⟨fun ht => hrad.2 (ht ▸ he),
        Finset.mem_erase.mpr ⟨fun ht => hrad.1 (ht ▸ he),h⟩⟩
    · exact Finset.mem_union_right _ h
  have hDle := (Finset.card_le_card hsub).trans (Finset.card_union_le O P)
  have hP : P.card ≤ k := (Finset.card_image_le).trans (by simp)
  have hrad := fan_radial_sides x y k (suppEdge_dir hr.1 hxy) hk hkD
  have hO1 : (x,y) ∈ rowDarts r := by
    rw [rowDarts_eq_pairDarts r F hr]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxy,Or.inl (hfan hrad.1)⟩
  have hO2 : ((N.succAt x)^[k] y,x) ∈ rowDarts r := by
    rw [rowDarts_eq_pairDarts r F hr]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(R185.supp_symm r _ _).mp hxt,
      Or.inl (hfan hrad.2.2.1)⟩
  have hneq : ((N.succAt x)^[k] y,x) ≠ (x,y) := by
    intro ht
    exact iterate_ne_centre x y (suppEdge_dir hr.1 hxy) k (congrArg Prod.fst ht)
  have hO2' := Finset.mem_erase.mpr ⟨hneq,hO2⟩
  have hcount1 := Finset.card_erase_add_one hO1
  have hcount2 := Finset.card_erase_add_one hO2'
  have hi : Function.Injective (fun i => (r i,r (next i))) := by
    intro i j hij
    exact hr.2.2.2.2 i j (congrArg Prod.fst hij) (congrArg Prod.snd hij)
  have hOld := rowDarts_card r hr.2.1 hi
  dsimp [O] at hDle
  dsimp [D] at hDle
  omega

theorem fanPushRealization (N : Net n) : FanPushRealization N := by
  intro c r F hr x y hxy k hk hk2 hkD hxt _ hfan hkeep hconn
  obtain ⟨d,s,hs,hsup,hlen⟩ := fanPush_pair_exact_cost r F hr x y k hk hkD hxy hxt hkeep hconn
  exact ⟨d,s,hs,hsup,hlen.trans_le (push_darts_card r F hr x y k hk hk2 hkD hxy hxt hfan)⟩

end Chambers.R232s
