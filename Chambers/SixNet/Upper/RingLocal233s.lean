import Chambers.SixNet.Upper.RingConnect233s
import Chambers.SixNet.Upper.RingWord233s

namespace Chambers.R233s
open Classical R205 R206 R229s R230s R231s R232s
variable {n c : ℕ} {N : Net n}

theorem short_ring_word {D : ℕ} (hD3 : 3 ≤ D) (hD6 : D ≤ 6) [NeZero D]
    {α : Type*} (F : Fin D → Bool) (C : Fin D → α)
    (h0 : F 0 = false)
    (hXX : ∀ i, F i = false → F (next i) = false → C i = C (next i))
    (hmix : ∃ j, F j = false ∧ C j ≠ C 0) :
    ∃ (i : Fin D) (k : ℕ), 1 ≤ k ∧ k ≤ 2 ∧ k < D ∧
      (∀ j, j < k → F ((next^[j]) i) = true) ∧
      F (R223.prev i) = false ∧ F ((next^[k]) i) = false ∧
      C (R223.prev i) ≠ C ((next^[k]) i) ∧
      ∃ t : Fin D, t ≠ i ∧ t ≠ (next^[k]) i ∧ F (R223.prev t) ≠ F t := by
  interval_cases D
  · exact short_ring_word_3 F C h0 hXX hmix
  · exact short_ring_word_4 F C h0 hXX hmix
  · exact short_ring_word_5 F C h0 hXX hmix
  · exact short_ring_word_6 F C h0 hXX hmix

theorem across_off_support (r : Fin c → Fin n) {a b : Fin n}
    (he : (a,b) ∈ dirEdges N.faces) (hn : ¬ Net.SuppEdge r a b) :
    N.RegionAdj r (N.faceOf a b) (N.faceOf b a) := by
  have h1 := N.faceOf_spec he
  have h2 := N.faceOf_spec (N.dirEdges_symm _ he)
  exact ⟨h1.1,h2.1,(a,b),h1.2,h2.2,hn⟩

theorem XX_across_same (r : Fin c → Fin n) (F : Finset (Tri n))
    (hr : R229o.PairRow N r F) (hb : N.Balanced r)
    (hl : (Net.rowLen r : ℕ∞) = N.balLen) {a b : Fin n}
    (he : (a,b) ∈ dirEdges N.faces) (hX : N.faceOf a b ∉ F) (hX' : N.faceOf b a ∉ F) :
    R188.regionFaces N r (N.faceOf a b) = R188.regionFaces N r (N.faceOf b a) := by
  by_cases hs : Net.SuppEdge r a b
  · exact shortest_pair_no_distinct_XX r F hr hb hl a b hs hX hX'
  · exact R194.regionFaces_eq_of_reach r (.single (across_off_support r he hs))

theorem ring_local_site (h6 : N.SixNet) (r : Fin c → Fin n) (F : Finset (Tri n))
    (hr : R229o.PairRow N r F) (hb : N.Balanced r)
    (hl : (Net.rowLen r : ℕ∞) = N.balLen)
    (hnoFF : ∀ a b, Net.SuppEdge r a b → N.faceOf a b ∉ F ∨ N.faceOf b a ∉ F)
    (x : Fin n) (f g : Tri n) (hf : f ∈ N.faces) (hg : g ∈ N.faces)
    (hxf : x ∈ f.verts) (hxg : x ∈ g.verts) (hfX : f ∉ F) (hgX : g ∉ F)
    (hfg : R188.regionFaces N r f ≠ R188.regionFaces N r g) :
    PushSite N r F := by
  obtain ⟨y0,hy0⟩ := Tri.exists_mem_dirEdges_of_mem_verts hxf
  have he0 : (x,y0) ∈ dirEdges N.faces := N.mem_dirEdges_of_mem_face hf hy0
  let D := (linkOf N.faces x).length
  have hD3 : 3 ≤ D := (N.link x).1
  have hD6 : D ≤ 6 := h6 x
  letI : NeZero D := ⟨by omega⟩
  let t : Fin D → Fin n := fun i => (N.succAt x)^[i.val] y0
  let A : Fin D → Tri n := fun i => N.faceOf x (t i)
  let B : Fin D → Bool := fun i => decide (A i ∈ F)
  let C : Fin D → Finset (Tri n) := fun i => R188.regionFaces N r (A i)
  have ht : ∀ i, (x,t i) ∈ dirEdges N.faces := fun i => R182.iterate_neighbour he0 i.val
  have htNext : ∀ i, t (next i) = N.succAt x (t i) := by
    intro i
    change (N.succAt x)^[(i.val+1)%D] y0 = N.succAt x ((N.succAt x)^[i.val] y0)
    rw [Function.IsPeriodicPt.iterate_mod_apply (link_period he0),Function.iterate_succ_apply']
  have htIter : ∀ i j, t ((next^[j]) i) = (N.succAt x)^[j] (t i) := by
    intro i j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',htNext,ih,Function.iterate_succ_apply']
  have htInj : Function.Injective t := by
    intro i j hij
    exact Fin.ext (fan_iterate_inj x y0 he0 i.isLt j.isLt hij)
  have hprev : ∀ i, N.faceOf (t i) x = A (R223.prev i) := by
    intro i
    have hh := N.faceOf_succAt (ht (R223.prev i))
    rw [← htNext,R223.next_prev] at hh
    exact hh
  have hB : ∀ i, B i = true ↔ A i ∈ F := fun i => decide_eq_true_iff
  have hBX : ∀ i, B i = false ↔ A i ∉ F := fun i => decide_eq_false_iff_not
  have htransition : ∀ i, B (R223.prev i) ≠ B i → Net.SuppEdge r x (t i) := by
    intro i hne
    by_contra hs
    have hcol := pair_colour_adj r F hr.2.2.2.1 _ _ (across_off_support r (ht i) hs)
    rw [hprev i] at hcol
    apply hne
    by_cases hp : A (R223.prev i) ∈ F
    · have hi : A i ∈ F := hcol.mpr hp
      rw [(hB _).mpr hp,(hB _).mpr hi]
    · have hi : A i ∉ F := fun h => hp (hcol.mp h)
      rw [(hBX _).mpr hp,(hBX _).mpr hi]
  have hXX : ∀ i, B i = false → B (next i) = false → C i = C (next i) := by
    intro i hi hj
    have hX : N.faceOf x (t (next i)) ∉ F := (hBX _).mp hj
    have hX' : N.faceOf (t (next i)) x ∉ F := by
      rw [hprev,R223.prev_next]; exact (hBX _).mp hi
    have hh := XX_across_same r F hr hb hl (ht (next i)) hX hX'
    rw [hprev,R223.prev_next] at hh
    exact hh.symm
  have hA0 : A 0 = f := N.faceOf_eq_of_mem hf hy0
  have hB0 : B 0 = false := (hBX _).mpr (hA0 ▸ hfX)
  have hmix : ∃ j, B j = false ∧ C j ≠ C 0 := by
    obtain ⟨z,hz⟩ := Tri.exists_mem_dirEdges_of_mem_verts hxg
    have hez := N.mem_dirEdges_of_mem_face hg hz
    have ho := orbit_spec (N.linkSupport_nodup x) (N.mem_linkSupport_iff.mpr he0)
      (fun z hz => N.succAt_mem_linkSupport hz)
      (fun a ha b hb => N.exists_iterate_of_reflTransGen ((N.link x).2 a ha b hb))
    obtain ⟨j,hj,hjz⟩ := ho.2.2 z (N.mem_linkSupport_iff.mpr hez)
    have hjD : j < D := by simpa only [D,linkSupport,List.length_map] using hj
    let q : Fin D := ⟨j,hjD⟩
    have hAq : A q = g := by
      change N.faceOf x ((N.succAt x)^[j] y0) = g
      rw [hjz]; exact N.faceOf_eq_of_mem hg hz
    refine ⟨q,(hBX _).mpr (hAq ▸ hgX),?_⟩
    change R188.regionFaces N r (A q) ≠ R188.regionFaces N r (A 0)
    rw [hAq,hA0]
    exact hfg.symm
  obtain ⟨i,k,hk,hk2,hkD,hrun,hbefore,hafter,hregions,j,hji,hje,htrans⟩ :=
    short_ring_word hD3 hD6 B C hB0 hXX hmix
  have hstart : Net.SuppEdge r x (t i) := htransition i (by have h0 : B i = true := hrun 0 hk; rw [hbefore,h0]; decide)
  have hlast : B (R223.prev ((next^[k]) i)) = true := by
    have hk' : k = (k-1)+1 := by omega
    rw [hk',Function.iterate_succ_apply',R223.prev_next]
    exact hrun (k-1) (by omega)
  have hend : Net.SuppEdge r x (t ((next^[k]) i)) :=
    htransition _ (by rw [hlast,hafter]; decide)
  have hfan : pushFan N x (t i) k ⊆ F := by
    intro q hq
    obtain ⟨m,hm,hmq⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_range] at hm
    rw [← hmq,← htIter]
    exact (hB _).mp (hrun m hm)
  have hinner : ∀ m, 0 < m → m < k → ¬ Net.SuppEdge r x ((N.succAt x)^[m] (t i)) := by
    intro m hm hmk hs
    have hleft : N.faceOf x ((N.succAt x)^[m] (t i)) ∈ F := by
      rw [← htIter]; exact (hB _).mp (hrun m hmk)
    have hright : N.faceOf ((N.succAt x)^[m] (t i)) x ∈ F := by
      have hface := N.faceOf_succAt (R182.iterate_neighbour (ht i) (m-1))
      rw [← Function.iterate_succ_apply' (f := N.succAt x),show (m-1).succ=m by omega] at hface
      rw [hface,← htIter]
      exact (hB _).mp (hrun (m-1) (by omega))
    rcases hnoFF _ _ hs with h | h
    · exact h hleft
    · exact h hright
  have hkeep : ∃ z, Net.SuppEdge r x z ∧ z ≠ t i ∧ z ≠ (N.succAt x)^[k] (t i) := by
    refine ⟨t j,htransition j htrans,fun h => hji (htInj h),?_⟩
    rw [← htIter]
    exact fun h => hje (htInj h)
  have hXstart : N.faceOf (t i) x ∉ F := by rw [hprev]; exact (hBX _).mp hbefore
  have hne : R188.regionFaces N r (N.faceOf (t i) x) ≠
      R188.regionFaces N r (N.faceOf x ((N.succAt x)^[k] (t i))) := by
    rw [hprev,← htIter]
    exact hregions
  exact ⟨x,t i,hstart,k,hk,hk2,hkD,by rw [← htIter]; exact hend,hinner,hfan,hkeep,
    push_connected_of_distinct_outside r F hr x (t i) hstart k hk hkD hfan hXstart hne⟩

end Chambers.R233s
