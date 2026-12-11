import Chambers.SixNet.Upper.Glue207
import Chambers.SixNet.Upper.Length208
import Chambers.SixNet.Upper.List206
import Mathlib.Data.List.ChainOfFn
import Mathlib.Topology.LocallyFinite
import Chambers.SixNet.Upper.Orbit220
import Chambers.SixNet.Upper.Orbit221o
import Chambers.SixNet.Upper.Proof206
import Chambers.SixNet.Upper.Winding209

namespace Chambers.R222
open PC R205 R206 Classical
variable {n c d : ℕ} {N : Net n}

/-- The existing dart counts distinguish material occurrences even when vertex labels repeat. -/
theorem actual_pair_injective (R : Fin c → Fin n) (F : Finset (Tri n))
    (S : Fin d → Fin n) (hA : ActualContour N R F S) :
    Function.Injective (fun i => (S i,S (next i))) := by
  intro i j hij
  have hd := dart_of_count hA.1 i
  have hc := hA.1.2 (S i) (S (next i))
  rw [if_pos hd] at hc
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hc
  have hi : i∈Finset.univ.filter (fun k => S k=S i ∧ S (next k)=S (next i)) := by simp
  have hj : j∈Finset.univ.filter (fun k => S k=S i ∧ S (next k)=S (next i)) := by
    have hh := Prod.mk.inj hij
    simp [hh.1,hh.2]
  rw [ha,Finset.mem_singleton] at hi hj
  exact hi.trans hj.symm

/-- A boundary occurrence determines its whole exterior fan, including the first face.
The fan ends at the next support spoke, and its open spokes are uncut. -/
theorem exterior_corner (R : Fin c → Fin n) (F : Finset (Tri n))
    (hR : N.IsRow R) (hC : R203.ContourData N R F)
    (a b : Fin n) (hd : ContourDart N R F a b) :
    ∃ k : ℕ,0<k ∧ k≤(linkOf N.faces b).length ∧
      contourSucc N R a b=(N.succAt b)^[k] a ∧
      (∀ j,0<j → j<k → ¬Net.SuppEdge R b ((N.succAt b)^[j] a)) ∧
      (∀ j,j<k → N.faceOf b ((N.succAt b)^[j] a)∉F) := by
  obtain ⟨k,hk,hD,heq,_,hskip⟩ := forward_rules_agree R F hR hC a b hd
  refine ⟨k,hk,hD,heq,fun j hj hjk hs => hskip j hj hjk (Or.inl hs),?_⟩
  intro j hj hF
  by_cases hz : j=0
  · subst j; exact hd.2 hF
  · have he : (b,(N.succAt b)^[j] a)∈dirEdges N.faces :=
      R182.iterate_neighbour (N.dirEdges_symm _ (suppEdge_dir hR hd.1)) j
    exact hskip j (by omega) hj (Or.inr ⟨_,hF,(N.faceOf_spec he).2⟩)

/-- The outside fans are constructed simultaneously, using only the frozen successor. -/
theorem outside_sectors (R : Fin c → Fin n) (F : Finset (Tri n))
    (S : Fin d → Fin n) (hR : N.IsRow R) (hC : R203.ContourData N R F)
    (hA : ActualContour N R F S) :
    ∃ K : Fin d → ℕ,∀ i,0<K i ∧ K i≤(linkOf N.faces (S (next i))).length ∧
      S (next (next i))=(N.succAt (S (next i)))^[K i] (S i) ∧
      (∀ j,0<j → j<K i → ¬Net.SuppEdge R (S (next i))
        ((N.succAt (S (next i)))^[j] (S i))) ∧
      (∀ j,j<K i → N.faceOf (S (next i))
        ((N.succAt (S (next i)))^[j] (S i))∉F) := by
  have hex := fun i => exterior_corner R F hR hC (S i) (S (next i)) (dart_of_count hA.1 i)
  choose K hk hD heq hskip hout using hex
  exact ⟨K,fun i => ⟨hk i,hD i,(hA.2 i).trans (heq i),hskip i,hout i⟩⟩

/-- Two first-return intervals of a periodic scan cannot overlap before their end
unless their starting selected points agree. Zero is an allowed interval index. -/
theorem first_gap_start_eq {α : Type*} (f : α → α) (P : α → Prop)
    (D : ℕ) (a b : α) (ha : P a) (hb : P b)
    (hpa : f^[D] a=a) (hpb : f^[D] b=b)
    (k l : ℕ) (hkD : k≤D) (hlD : l≤D)
    (hka : ∀ j,0<j → j<k → ¬P (f^[j] a))
    (hlb : ∀ j,0<j → j<l → ¬P (f^[j] b))
    (j m : ℕ) (hj : j<k) (hm : m<l) (heq : f^[j] a=f^[m] b) : a=b := by
  have step : ∀ (a b : α) (j m l : ℕ),P a → f^[D] a=a → f^[D] b=b →
      j≤D → j≤m → m<l →
      (∀ r,0<r → r<l → ¬P (f^[r] b)) →
      f^[j] a=f^[m] b → a=b := by
    intro a b j m l ha hpa hpb hjD hjm hml hskip heq
    have h : a=f^[m-j] b := by
      calc a = f^[D] a := hpa.symm
           _ = f^[D-j] (f^[j] a) := by rw [← Function.iterate_add_apply]; congr 1; omega
           _ = f^[D-j] (f^[m] b) := congrArg (f^[D-j]) heq
           _ = f^[m-j] b := by
             rw [← Function.iterate_add_apply,show D-j+m=(m-j)+D by omega,
               Function.iterate_add_apply,hpb]
    by_cases he : j=m
    · simpa [he] using h
    · exact False.elim (hskip (m-j) (by omega) (by omega) (h ▸ ha))
  rcases le_total j m with h | h
  · exact step a b j m l ha hpa hpb (by omega) h hm hlb heq
  · exact (step b a m j k hb hpb hpa (by omega) h hj hka heq.symm).symm

/-- Exterior corner copies at a repeated original vertex are disjoint.
The copy is the actual sector index, not only its projected vertex label. -/
theorem outside_sector_injective (R : Fin c → Fin n) (F : Finset (Tri n))
    (S : Fin d → Fin n) (hR : N.IsRow R) (hA : ActualContour N R F S)
    (K : Fin d → ℕ)
    (hK : ∀ i,0<K i ∧ K i≤(linkOf N.faces (S (next i))).length ∧
      ∀ j,0<j → j<K i → ¬Net.SuppEdge R (S (next i))
        ((N.succAt (S (next i)))^[j] (S i)))
    (i i' : Fin d) (j j' : ℕ) (hj : j<K i) (hj' : j'<K i')
    (hb : S (next i)=S (next i'))
    (heq : (N.succAt (S (next i)))^[j] (S i)=
      (N.succAt (S (next i')))^[j'] (S i')) : i=i' ∧ j=j' := by
  have ha := (R185.supp_symm R _ _).mp (dart_of_count hA.1 i).1
  have ha' := (R185.supp_symm R _ _).mp (dart_of_count hA.1 i').1
  rw [← hb] at ha'
  have he := suppEdge_dir hR ha
  have he' := suppEdge_dir hR ha'
  have hpa := R206.link_period he
  have hpb := R206.link_period he'
  have hKi := hK i
  have hKi' := hK i'
  rw [← hb] at heq hKi'
  have hstart : S i=S i' := first_gap_start_eq (N.succAt (S (next i)))
    (Net.SuppEdge R (S (next i))) _ _ _ ha ha' hpa hpb
    (K i) (K i') hKi.2.1 hKi'.2.1 hKi.2.2 hKi'.2.2 j j' hj hj' heq
  have hii' : i=i' := actual_pair_injective R F S hA (Prod.ext hstart hb)
  subst i'
  have ho := orbit_spec (N.linkSupport_nodup (S (next i))) (N.mem_linkSupport_iff.mpr he)
    (fun z hz => N.succAt_mem_linkSupport hz)
    (fun z hz w hw => N.exists_iterate_of_reflTransGen ((N.link (S (next i))).2 z hz w hw))
  have hlen : (linkSupport N.faces (S (next i))).length=
      (linkOf N.faces (S (next i))).length := by simp [linkSupport]
  exact ⟨rfl,ho.2.1 (by rw [hlen]; exact lt_of_lt_of_le hj (hK i).2.1)
    (by rw [hlen]; exact lt_of_lt_of_le hj' (hK i).2.1) heq⟩

/-- Exterior dual paths can be kept entirely in the exterior. This supplies the
connected face-adjacency graph used when the support sides are cut apart. -/
theorem outside_connected (R : Fin c → Fin n) (F : Finset (Tri n))
    (hC : R203.ContourData N R F) (f g : Tri n)
    (hf : f∈N.faces) (hg : g∈N.faces) (hfF : f∉F) (hgF : g∉F) :
    Relation.ReflTransGen (fun a b => N.RegionAdj R a b ∧ a∉F ∧ b∉F) f g := by
  have hp := hC.2.2.2.1 f hf g hg hfF hgF
  have go : ∀ g,Relation.ReflTransGen (N.RegionAdj R) f g →
      Relation.ReflTransGen (fun a b => N.RegionAdj R a b ∧ a∉F ∧ b∉F) f g ∧ g∉F := by
    intro g hp
    induction hp with
    | refl => exact ⟨.refl,hfF⟩
    | @tail a b _ hab ih =>
      have hs := R184.winding_region_adj hC.2.2.1 hab
      have hb : b∉F := by
        intro hb
        rw [if_neg ih.2,if_pos hb] at hs
        norm_num at hs
      exact ⟨ih.1.tail ⟨hab,ih.2,hb⟩,hb⟩
  exact (go g hp).1

/-- The exterior interior labels are exactly the zero bucket, after deleting
boundary labels. In particular, wire endpoints remain boundary labels. -/
theorem outside_interior_eq_bucket (S : Fin d → Fin n) (F : Finset (Tri n)) :
    (Finset.univ.filter fun v => (∀ i,S i≠v) ∧
      ∀ f∈N.faces,v∈f.verts → f∉F)=N.levelSet S (fun f => if f∈F then 1 else 0) 0 := by
  ext v
  simp only [Net.levelSet,Finset.mem_filter,Finset.mem_univ,true_and]
  apply and_congr_right
  intro _
  apply forall_congr'; intro f
  apply forall_congr'; intro _
  apply forall_congr'; intro _
  simp

/-- Balance supplies the precise interior deficit budget for the copied exterior.
No deficit is counted once per boundary occurrence. -/
theorem outside_interior_mass (R : Fin c → Fin n) (F : Finset (Tri n))
    (S : Fin d → Fin n) (hb : N.Balanced R) (hC : R203.ContourData N R F)
    (hA : ActualContour N R F S) :
    (∑ v∈Finset.univ.filter (fun v => (∀ i,S i≠v) ∧
      ∀ f∈N.faces,v∈f.verts → f∉F),N.deficit v)≤6 := by
  obtain ⟨_,hchain,_,_,_,_,hbal⟩ := dartCounts_facts hb.1 (exists_move_of_balanced hb) hC hA.1
  have hW : N.IsWinding S (fun f => if f∈F then 1 else 0) := by
    intro e
    rw [hC.2.2.1 e,congrFun hchain e]
  rw [outside_interior_eq_bucket S F]
  exact ((R180.balanced_iff_given_winding hW).mp (hbal hb)).2 0

/-- A finite prefix of a cyclic scan has a last selected point. -/
theorem last_selected {α : Type*} (f : α → α) (P : α → Prop)
    (a : α) (ha : P a) (m : ℕ) :
    ∃ l,l≤m ∧ P (f^[l] a) ∧ ∀ r,l<r → r≤m → ¬P (f^[r] a) := by
  induction m with
  | zero => exact ⟨0,le_rfl,ha,fun r hr hm => by omega⟩
  | succ m ih =>
    by_cases h : P (f^[m+1] a)
    · exact ⟨m+1,le_rfl,h,fun r hr hm => by omega⟩
    · obtain ⟨l,hl,hP,hs⟩ := ih
      refine ⟨l,by omega,hP,fun r hr hm => ?_⟩
      by_cases he : r=m+1
      · simpa only [he] using h
      · exact hs r hr (by omega)

/-- Every exterior face sector at a visited original vertex belongs to one
of the constructed boundary copies. This is a covering assertion, not a premise. -/
theorem outside_sector_cover (R : Fin c → Fin n) (F : Finset (Tri n))
    (S : Fin d → Fin n) (hR : N.IsRow R) (hC : R203.ContourData N R F)
    (hA : ActualContour N R F S) (K : Fin d → ℕ)
    (hK : ∀ i,0<K i ∧ K i≤(linkOf N.faces (S (next i))).length ∧
      S (next (next i))=(N.succAt (S (next i)))^[K i] (S i))
    (v z : Fin n) (he : (v,z)∈dirEdges N.faces)
    (hv : ∃ i,S (next i)=v) (hout : N.faceOf v z∉F) :
    ∃ i : Fin d,∃ j : ℕ,j<K i ∧ S (next i)=v ∧
      (N.succAt v)^[j] (S i)=z := by
  obtain ⟨i0,hi0⟩ := hv
  let a0 := S i0
  have ha0 : Net.SuppEdge R v a0 := by
    rw [← hi0]
    exact (R185.supp_symm R _ _).mp (dart_of_count hA.1 i0).1
  have hea0 := suppEdge_dir hR ha0
  have ho := orbit_spec (N.linkSupport_nodup v) (N.mem_linkSupport_iff.mpr hea0)
    (fun z hz => N.succAt_mem_linkSupport hz)
    (fun z hz w hw => N.exists_iterate_of_reflTransGen ((N.link v).2 z hz w hw))
  obtain ⟨m,hm,hmz⟩ := ho.2.2 z (N.mem_linkSupport_iff.mpr he)
  obtain ⟨l,hl,hla,hskip⟩ := last_selected (N.succAt v) (Net.SuppEdge R v) a0 ha0 m
  let a := (N.succAt v)^[l] a0
  have hadd : ∀ r,(N.succAt v)^[r] a=(N.succAt v)^[r+l] a0 := by
    intro r
    exact (Function.iterate_add_apply (N.succAt v) r l a0).symm
  have hjz : (N.succAt v)^[m-l] a=z := by
    rw [hadd,show m-l+l=m by omega,hmz]
  have hja : ∀ r,0<r → r≤m-l → ¬Net.SuppEdge R v ((N.succAt v)^[r] a) := by
    intro r hr hrm
    rw [hadd]
    exact hskip (r+l) (by omega) (by omega)
  have hea : (v,a)∈dirEdges N.faces := suppEdge_dir hR hla
  have same : ∀ r,r≤m-l →
      (N.faceOf v ((N.succAt v)^[r] a)∈F ↔ N.faceOf v a∈F) := by
    intro r
    induction r with
    | zero => intro _; exact Iff.rfl
    | succ r ih =>
      intro hr
      have hd := R182.iterate_neighbour hea (r+1)
      have hs := R221o.same_status hC hd (hja (r+1) (by omega) hr)
      have hf := N.faceOf_succAt (R182.iterate_neighbour hea r)
      rw [← Function.iterate_succ_apply' (f := N.succAt v)] at hf
      rw [hf] at hs
      exact hs.trans (ih (by omega))
  have haF : N.faceOf v a∉F := by
    intro h
    have hh := (same (m-l) le_rfl).mpr h
    rw [hjz] at hh
    exact hout hh
  have hd : ContourDart N R F a v := ⟨(R185.supp_symm R _ _).mp hla,haF⟩
  obtain ⟨i,hia,hiv⟩ := exists_of_dart hA.1 hd
  have hki := hK i
  rw [hiv] at hki
  have hhit : Net.SuppEdge R v ((N.succAt v)^[K i] a) := by
    rw [← hia,← hki.2.2]
    have hh := (dart_of_count hA.1 (next i)).1
    simpa only [hiv] using hh
  have hj : m-l<K i := by
    by_contra hn
    exact hja (K i) hki.1 (by omega) hhit
  exact ⟨i,m-l,hj,hiv,by rw [hia]; exact hjz⟩

/-- The canonical exterior fans form a bijective occurrence atlas of all
exterior face corners at visited vertices. No quotient or disk theorem is assumed. -/
theorem outside_copy_atlas (R : Fin c → Fin n) (F : Finset (Tri n))
    (S : Fin d → Fin n) (hR : N.IsRow R) (hC : R203.ContourData N R F)
    (hA : ActualContour N R F S) :
    ∃ K : Fin d → ℕ,
      (∀ i,0<K i ∧ K i≤(linkOf N.faces (S (next i))).length) ∧
      (∀ i,S (next (next i))=(N.succAt (S (next i)))^[K i] (S i)) ∧
      (∀ v z,(v,z)∈dirEdges N.faces → (∃ i,S (next i)=v) → N.faceOf v z∉F →
        ∃! p : Σ i : Fin d,Fin (K i),S (next p.1)=v ∧
          (N.succAt v)^[p.2.val] (S p.1)=z) ∧
      (∀ (p : Σ i : Fin d,Fin (K i)),N.faceOf (S (next p.1))
        ((N.succAt (S (next p.1)))^[p.2.val] (S p.1))∉F) := by
  obtain ⟨K,hK⟩ := outside_sectors R F S hR hC hA
  refine ⟨K,fun i => ⟨(hK i).1,(hK i).2.1⟩,fun i => (hK i).2.2.1,?_,?_⟩
  · intro v z he hv hout
    obtain ⟨i,j,hj,hiv,hjz⟩ := outside_sector_cover R F S hR hC hA K
      (fun i => ⟨(hK i).1,(hK i).2.1,(hK i).2.2.1⟩) v z he hv hout
    refine ⟨⟨i,⟨j,hj⟩⟩,⟨hiv,hjz⟩,?_⟩
    rintro ⟨i',j'⟩ ⟨hiv',hjz'⟩
    have hh := outside_sector_injective R F S hR hA K
      (fun i => ⟨(hK i).1,(hK i).2.1,(hK i).2.2.2.1⟩) i' i j'.val j j'.isLt hj
      (hiv'.trans hiv.symm) (by rw [hiv',hiv,hjz',hjz])
    obtain ⟨hii,hjj⟩ := hh
    cases hii
    have hhj : j'=⟨j,hj⟩ := Fin.ext hjj
    cases hhj
    rfl
  · intro p
    exact (hK p.1).2.2.2.2 p.2.val p.2.isLt

/-- At one original vertex a supplied face determines its outgoing link spoke. -/
theorem face_spoke_injective (v a b : Fin n)
    (ha : (v,a)∈dirEdges N.faces) (hb : (v,b)∈dirEdges N.faces)
    (heq : N.faceOf v a=N.faceOf v b) : a=b := by
  have hfa := N.faceOf_spec ha
  have hfb := N.faceOf_spec hb
  rw [← heq] at hfb
  obtain ⟨i,hi⟩ := R207o.dirEdge_corner _ _ hfa.2
  obtain ⟨j,hj⟩ := R207o.dirEdge_corner _ _ hfb.2
  have hc := R208.corner_injective _ hfa.1
  have hij : i=j := hc ((congrArg Prod.fst hi).symm.trans (congrArg Prod.fst hj))
  rw [hij] at hi
  exact (congrArg Prod.snd hi).trans (congrArg Prod.snd hj).symm

end Chambers.R222
