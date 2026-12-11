import Chambers.SixNet.Upper.Merge232s

namespace Chambers.R232s
open Classical R205 R206 R229s R230s R231s
variable {n c d : ℕ} {N : Net n}

theorem pair_FF_darts (r : Fin c → Fin n) (F : Finset (Tri n))
    (hr : R229o.PairRow N r F) (a b : Fin n) (hab : Net.SuppEdge r a b)
    (hF : N.faceOf a b ∈ F) (hF' : N.faceOf b a ∈ F) :
    (a,b) ∈ rowDarts r ∧ (b,a) ∈ rowDarts r := by
  have hw := R180.winding_differences hr.2.2.2.1 (suppEdge_dir hr.1 hab)
  rw [R194.chain_counts] at hw
  simp only [if_pos hF,if_pos hF',sub_self] at hw
  have hc := (R196.support_count r a b).mp hab
  constructor
  · exact (rowDarts_mem r a b).mpr ((R221o.pp_iff_card r a b).mpr (by omega))
  · exact (rowDarts_mem r b a).mpr ((R221o.pp_iff_card r b a).mpr (by omega))

theorem row_reach_of_steps {α : Type*} (r : Fin c → α) (E : α → α → Prop)
    (hE : Equivalence E) (hstep : ∀ i, E (r i) (r (next i))) (i j : Fin c) : E (r i) (r j) := by
  obtain ⟨m,hm⟩ := R194.next_reaches i j
  have hh : ∀ m, E (r i) (r (next^[m] i)) := by
    intro m
    induction m with
    | zero => exact hE.refl _
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hE.trans ih (hstep _)
  simpa only [hm] using hh m

theorem edgeDrop_support (r : Fin c → Fin n) (F : Finset (Tri n))
    (hr : R229o.PairRow N r F) (a b : Fin n) (hab : Net.SuppEdge r a b)
    (hF : N.faceOf a b ∈ F) (hF' : N.faceOf b a ∈ F)
    (hne : R188.regionFaces N r (N.faceOf a b) ≠ R188.regionFaces N r (N.faceOf b a)) :
    ∃ (d : ℕ) (s : Fin d → Fin n), R229o.PairRow N s F ∧
      (∀ u v, Net.SuppEdge s u v ↔ dropSupport r a b u v) ∧
      Net.rowLen s + 2 = Net.rowLen r ∧
      (∀ v, (∃ i, s i = v) ↔ ∃ i, r i = v) := by
  have hm := hr.2.1
  have hi : Function.Injective (fun i => (r i,r (next i))) := by
    intro i j hij
    exact hr.2.2.2.2 i j (congrArg Prod.fst hij) (congrArg Prod.snd hij)
  have habne : a ≠ b := N.dirEdge_ne (suppEdge_dir hr.1 hab)
  obtain ⟨hDab,hDba⟩ := pair_FF_darts r F hr a b hab hF hF'
  let D := ((rowDarts r).erase (a,b)).erase (b,a)
  have hcover : ∀ u v, (u,v) ∈ D ∨ (v,u) ∈ D ↔ dropSupport r a b u v := by
    intro u v
    have hc := rowDarts_cover r hm u v
    simp only [D,Finset.mem_erase,Prod.mk.injEq,dropSupport,ne_eq] at *
    tauto
  have hAlt := different_regions_alternate r hr.1 a b hab hne
  let S := fun u v => (u,v) ∈ D ∨ (v,u) ∈ D
  let E := Relation.ReflTransGen S
  have hsym : Symmetric S := fun _ _ h => h.symm
  have hE : Equivalence E :=
    ⟨fun _ => .refl,fun h => Relation.ReflTransGen.symmetric hsym h,fun h k => h.trans k⟩
  have hAltE : E a b := Relation.ReflTransGen.mono (fun u v h => (hcover u v).mpr h) hAlt
  have hold : ∀ u v, Net.SuppEdge r u v → E u v := by
    intro u v huv
    by_cases h1 : (u,v)=(a,b)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h1
      exact hAltE
    by_cases h2 : (v,u)=(a,b)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h2
      exact hE.symm hAltE
    exact .single ((hcover u v).mpr ⟨huv,h1,h2⟩)
  have hsteps : ∀ i, E (r i) (r (next i)) := fun i => hold _ _ ⟨i,hm i,Or.inl ⟨rfl,rfl⟩⟩
  have hconn : ∀ e ∈ D, ∀ e' ∈ D, E e.1 e'.1 := by
    intro e he e' he'
    have hs := ((hcover e.1 e.2).mp (Or.inl he)).1
    have hs' := ((hcover e'.1 e'.2).mp (Or.inl he')).1
    obtain ⟨i,hi⟩ := (support_endpoints r hs).1
    obtain ⟨j,hj⟩ := (support_endpoints r hs').1
    simpa only [hi,hj] using row_reach_of_steps r E hE hsteps i j
  have hend : ∀ v, v=a ∨ v=b → ∃ z, dropSupport r a b v z := by
    intro v hv
    have hp : ∃ z, dropSupport r a b a z := by
      rcases hAlt.cases_head with h | ⟨z,hz,_⟩
      · exact (habne h).elim
      · exact ⟨z,hz⟩
    have hq : ∃ z, dropSupport r a b b z := by
      rcases (Relation.ReflTransGen.symmetric (dropSupport_symm r a b) hAlt).cases_head with h | ⟨z,hz,_⟩
      · exact (habne h.symm).elim
      · exact ⟨z,hz⟩
    rcases hv with rfl | rfl
    · exact hp
    · exact hq
  obtain ⟨z,hz⟩ := hend a (Or.inl rfl)
  obtain ⟨seed⟩ : Nonempty {p // p ∈ D} := by
    rcases (hcover a z).mpr hz with h | h
    · exact ⟨⟨_,h⟩⟩
    · exact ⟨⟨_,h⟩⟩
  have hcur : ∀ u v, (if (u,v) ∈ D then (1 : ℤ) else 0) -
      (if (v,u) ∈ D then 1 else 0) =
      ∑ f ∈ N.faces.toFinset, (if f ∈ F then (1 : ℤ) else 0) * f.bdry (u,v) := by
    intro u v
    exact (erase_pair_current (rowDarts r) a b hDab hDba u v).trans
      ((rowDarts_current r hi u v).trans (hr.2.2.2.1 (u,v)).symm)
  obtain ⟨d,s,hs,hsup,hlen⟩ := realize_dart_set D F hr.2.2.1 seed
    (fun e he => suppEdge_dir hr.1 ((hcover e.1 e.2).mp (Or.inl he)).1) hcur hconn
  have hsupp : ∀ u v, Net.SuppEdge s u v ↔ dropSupport r a b u v :=
    fun u v => (hsup u v).trans (hcover u v)
  refine ⟨d,s,hs,hsupp,?_,?_⟩
  · rw [hlen]
    have hmem : (b,a) ∈ (rowDarts r).erase (a,b) :=
      Finset.mem_erase.mpr ⟨fun h => habne (congrArg Prod.snd h),hDba⟩
    have h1 := Finset.card_erase_add_one hDab
    have h2 := Finset.card_erase_add_one hmem
    have hcard := rowDarts_card r hm hi
    dsimp [D]
    omega
  · intro v
    constructor
    · rintro ⟨i,hi⟩
      have h := (hsupp (s i) (s (next i))).mp ⟨i,hs.2.1 i,Or.inl ⟨rfl,rfl⟩⟩
      obtain ⟨j,hj⟩ := (support_endpoints r h.1).1
      exact ⟨j,hj.trans hi⟩
    · rintro ⟨i,rfl⟩
      have hv : ∃ z, dropSupport r a b (r i) z := by
        by_cases h1 : r i=a ∨ r i=b
        · exact hend _ h1
        · refine ⟨r (next i),⟨i,hm i,Or.inl ⟨rfl,rfl⟩⟩,?_,?_⟩
          · intro ht; exact h1 (Or.inl (congrArg Prod.fst ht))
          · intro ht; exact h1 (Or.inr (congrArg Prod.snd ht))
      obtain ⟨z,hz⟩ := hv
      exact (support_endpoints s ((hsupp _ _).mpr hz)).1

theorem edgeDrop (N : Net n) : R231o.EdgeDrop N := by
  intro c r F hr a b hab hF hF' hne
  obtain ⟨d,s,hs,hsup,hlen,hvis⟩ := edgeDrop_support r F hr a b hab hF hF' hne
  exact ⟨d,s,hs,hlen,hvis,fun f _ => drop_regionVerts r s a b hsup f⟩

end Chambers.R232s
