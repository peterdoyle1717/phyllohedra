import Chambers.SixNet.Upper.Connect231s

namespace Chambers.R231s
open Classical R205 R206 R229s R230s
variable {n c : ℕ} {N : Net n}

/-- The cardinality of the explicit pair darts is the existing item cost. -/
theorem pairDarts_card (r : Fin c → Fin n) (hr : N.IsRow r) (F : Finset (Tri n))
    (hF : ∀ f g, N.RegionAdj r f g → (f ∈ F ↔ g ∈ F)) :
    (pairDarts N r F).card = pairCost N r F := by
  rw [pairCost_by_darts r F hr hF]
  simp only [pairDarts,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hs : Net.SuppEdge r e.1 e.2 <;> by_cases h1 : N.faceOf e.1 e.2 ∈ F <;>
    by_cases h2 : N.faceOf e.2 e.1 ∈ F <;> simp [hs,h1,h2]

/-- The signed current of any finite dart set is forward count minus reverse count. -/
theorem dart_set_current (D : Finset (Fin n × Fin n)) (a b : Fin n) :
    (∑ e : {p // p ∈ D}, edgeVec e.val.1 e.val.2 (a,b)) =
      (if (a,b) ∈ D then (1 : ℤ) else 0) - (if (b,a) ∈ D then 1 else 0) := by
  rw [← Finset.sum_subtype D (fun _ => Iff.rfl) (fun e : Fin n × Fin n => edgeVec e.1 e.2 (a,b))]
  have hrev (e : Fin n × Fin n) : ((a,b) = (e.2,e.1)) ↔ ((b,a) = e) := by
    constructor
    · intro h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  simp only [edgeVec,Prod.mk.eta,hrev,Finset.sum_sub_distrib]
  simp

/-- An exact Euler enumeration gives 0/1 directed traversal counts. -/
theorem counts_of_equiv {d : ℕ} (D : Finset (Fin n × Fin n)) (s : Fin d → Fin n)
    (e : Fin d ≃ {p // p ∈ D}) (hp : ∀ i, (s i,s (next i)) = (e i).val) :
    ∀ a b, (Finset.univ.filter fun i => s i = a ∧ s (next i) = b).card =
      if (a,b) ∈ D then 1 else 0 := by
  have hi : Function.Injective (fun i => (s i,s (next i))) := by
    intro i j h
    exact e.injective (Subtype.ext ((hp i).symm.trans (h.trans (hp j))))
  intro a b
  by_cases h : (a,b) ∈ D
  · let i := e.symm ⟨(a,b),h⟩
    have hie : (s i,s (next i)) = (a,b) :=
      (hp i).trans (congrArg Subtype.val (e.apply_symm_apply _))
    have hs : (Finset.univ.filter fun j => s j=a ∧ s (next j)=b)={i} := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨fun hj => hi ((Prod.ext hj.1 hj.2).trans hie.symm),
        fun hj => by subst j; exact Prod.mk.inj hie⟩
    rw [hs,Finset.card_singleton,if_pos h]
  · rw [if_neg h]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    have he : (e i).val=(a,b) := (hp i).symm.trans (Prod.ext
      (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2)
    exact h (he ▸ (e i).property)

/-- Item 386(b)(6): Euler reconstruction of the concrete unsigned pair darts. -/
theorem pairRealization (N : Net n) : PairRealization N := by
  intro c r F hr hm hF hcol
  let D := pairDarts N r F
  obtain ⟨j,hj⟩ := hm
  have hsupp : Net.SuppEdge r (r j) (r (next j)) := ⟨j,hj,Or.inl ⟨rfl,rfl⟩⟩
  obtain ⟨seed⟩ : Nonempty {p // p ∈ D} := by
    rcases (pairDarts_cover r F _ _).mpr hsupp with h | h
    · exact ⟨⟨_,h⟩⟩
    · exact ⟨⟨_,h⟩⟩
  have hbal := pairDarts_balanced r hr F hcol
  obtain ⟨d,s,e,hdpos,hs,hmov,hp,hlen,hchain⟩ := euler_row N
    (fun e : {p // p ∈ D} => e.val.1) (fun e => e.val.2) seed
    (fun e => suppEdge_dir hr (Finset.mem_filter.mp e.property).2.1) hbal
    (darts_connected_of_row r D (pairDarts_cover r F) hbal)
  have hpair : ∀ i, (s i,s (next i))=(e i).val := fun i => Prod.ext (hp i).1 (hp i).2
  have hcounts := counts_of_equiv D s e hpair
  have hsup : ∀ a b, Net.SuppEdge s a b ↔ Net.SuppEdge r a b := by
    intro a b
    constructor
    · rintro ⟨i,hne,h | h⟩
      · have ht := (Finset.mem_filter.mp (e i).property).2.1
        rw [← hpair i,h.1,h.2] at ht
        exact ht
      · have ht := (Finset.mem_filter.mp (e i).property).2.1
        rw [← hpair i,h.1,h.2] at ht
        exact (R185.supp_symm r _ _).mp ht
    · intro hab
      have hne : a ≠ b := N.dirEdge_ne (suppEdge_dir hr hab)
      rcases (pairDarts_cover r F a b).mpr hab with h | h
      · have hc : 0 < (Finset.univ.filter fun i => s i=a ∧ s (next i)=b).card := by
          rw [hcounts,if_pos h]; omega
        obtain ⟨i,hi⟩ := (R221o.pp_iff_card s a b).mpr hc
        exact ⟨i,by rw [hi.1,hi.2]; exact hne,Or.inl hi⟩
      · have hc : 0 < (Finset.univ.filter fun i => s i=b ∧ s (next i)=a).card := by
          rw [hcounts,if_pos h]; omega
        obtain ⟨i,hi⟩ := (R221o.pp_iff_card s b a).mpr hc
        exact ⟨i,by rw [hi.1,hi.2]; exact hne.symm,Or.inr hi⟩
  refine ⟨d,s,⟨hs,hmov,fun f hf => List.mem_toFinset.mp (hF hf),?_,?_⟩,hsup,?_⟩
  · intro ab
    obtain ⟨a,b⟩ := ab
    rw [hchain]
    change _ = ∑ i : {p // p ∈ D}, edgeVec i.val.1 i.val.2 (a,b)
    rw [dart_set_current D a b]
    exact (pairDarts_current r hr F hcol a b).symm
  · intro i j hi hj
    apply e.injective
    exact Subtype.ext ((hpair i).symm.trans ((Prod.ext hi hj).trans (hpair j)))
  · rw [hlen,Fintype.card_coe]
    exact pairDarts_card r hr F hcol

end Chambers.R231s
