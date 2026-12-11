import Chambers.SixNet.Upper.EulerEnd225

namespace Chambers.R225
open Classical PC
variable {n c d : ℕ} {N : Net n}

/-- A first-return map reaches every selected point reached by the underlying scan. -/
theorem first_return_reach {α β : Type*} (f : α → α) (σ : Equiv.Perm β) (out : β → α)
    (L : β → ℕ) (hpos : ∀ i,0<L i) (hstep : ∀ i,f^[L i] (out i)=out (σ i))
    (hinj : Function.Injective out)
    (hskip : ∀ i t,0<t → t<L i → ∀ j,f^[t] (out i)≠out j) :
    ∀ m i j,f^[m] (out i)=out j → σ.SameCycle i j := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i j hm
    by_cases h0 : m=0
    · have hij : i=j := hinj (by simpa [h0] using hm)
      exact hij.sameCycle σ
    · by_cases hmL : m<L i
      · exact False.elim (hskip i m (by omega) hmL j hm)
      · have hmi : m-L i<m := by have := hpos i; omega
        have hh : f^[m-L i] (out (σ i))=out j := by
          rw [← hstep i,← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)]
          exact hm
        exact (ih (m-L i) hmi (σ i) j hh).of_apply_left

/-- A permutation whose cycles are exactly the label fibres has one cycle per visited label. -/
theorem numCycles_eq_labels (s : Fin d → Fin n) (σ : Equiv.Perm (Fin d))
    (hlabel : ∀ i,s (σ i)=s i) (hreach : ∀ i j,s i=s j → σ.SameCycle i j) :
    R223o.numCycles σ=(Finset.univ.image s).card := by
  let X := Finset.univ.filter fun i => σ i=i
  let M := σ.support.image s
  let B := X.image s
  have hfixed (i j : Fin d) (hi : i∈X) (hs : s i=s j) : i=j :=
    (hreach i j hs).eq_of_left (Finset.mem_filter.mp hi).2
  have hB : B.card=X.card := Finset.card_image_of_injOn (fun i hi j _ hs => hfixed i j hi hs)
  let rep : {p // p∈σ.cycleFactorsFinset} → Fin d := fun p =>
    (Equiv.Perm.IsCycle.nonempty_support (Equiv.Perm.mem_cycleFactorsFinset_iff.mp p.property).1).choose
  have hrep (p) : rep p∈p.val.support :=
    (Equiv.Perm.IsCycle.nonempty_support (Equiv.Perm.mem_cycleFactorsFinset_iff.mp p.property).1).choose_spec
  have hrepσ (p) : rep p∈σ.support := Equiv.Perm.mem_cycleFactorsFinset_support_le p.property (hrep p)
  have hM : σ.cycleFactorsFinset.card=M.card := by
    have hh : (Finset.univ : Finset {p // p∈σ.cycleFactorsFinset}).card=M.card := by
      apply Finset.card_bij (fun p _ => s (rep p))
      · intro p _
        exact Finset.mem_image.mpr ⟨rep p,hrepσ p,rfl⟩
      · intro p _ q _ hpq
        apply Subtype.ext
        rw [Equiv.Perm.cycle_is_cycleOf (hrep p) p.property,
          Equiv.Perm.cycle_is_cycleOf (hrep q) q.property]
        exact (hreach _ _ hpq).cycleOf_eq
      · intro v hv
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
        let p : {p // p∈σ.cycleFactorsFinset} := ⟨σ.cycleOf i,Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hi⟩
        refine ⟨p,Finset.mem_univ _,?_⟩
        have hr : σ.SameCycle i (rep p) := (Equiv.Perm.mem_support_cycleOf_iff' (Equiv.Perm.mem_support.mp hi)).mp (hrep p)
        obtain ⟨m,hm⟩ := hr.exists_nat_pow_eq
        have hl : ∀ m i,s ((σ^m) i)=s i := by
          intro m i
          induction m with
          | zero => rfl
          | succ m ih => simpa only [pow_succ',Equiv.Perm.mul_apply,hlabel] using ih
        rw [← hm,hl]
    simpa using hh
  have hdis : Disjoint B M := by
    apply Finset.disjoint_left.mpr
    intro v hv hm
    obtain ⟨i,hi,hiv⟩ := Finset.mem_image.mp hv
    obtain ⟨j,hj,hjv⟩ := Finset.mem_image.mp hm
    have hij := hfixed i j hi (hiv.trans hjv.symm)
    subst j
    exact (Equiv.Perm.mem_support.mp hj) (Finset.mem_filter.mp hi).2
  have hu : B∪M=Finset.univ.image s := by
    ext v
    simp only [B,M,X,Finset.mem_union,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro (⟨i,_,h⟩ | ⟨i,_,h⟩) <;> exact ⟨i,h⟩
    · rintro ⟨i,rfl⟩
      by_cases h : σ i=i
      · exact Or.inl ⟨i,h,rfl⟩
      · exact Or.inr ⟨i,Equiv.Perm.mem_support.mpr h,rfl⟩
  have hc := congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint hdis,hB,← hM] at hc
  simpa only [R223o.numCycles,Equiv.Perm.cycleType,Multiset.card_map,Nat.add_comm,X] using hc

/-- The inside endpoint permutation is the first-return map of outgoing contour spokes in a link. -/
theorem first_inside_sameCycle (r : Fin c → Fin n) (F : Finset (Tri n)) (s : Fin d → Fin n)
    (hr : N.IsRow r) (hC : R203.ContourData N r F) (hA : R205.ActualContour N r F s)
    (k : Fin d → ℕ) (σ : Equiv.Perm (Fin d))
    (hmem : ∀ i t,t<k i → N.faceOf (s i) ((N.succAt (s i))^[t] (s (next i)))∈F)
    (hlabel : ∀ i,s (σ i)=s i)
    (hend : ∀ i,(N.succAt (s i))^[k i] (s (next i))=s (R223.prev (σ i))) :
    ∀ i j,s i=s j → σ.SameCycle i j := by
  obtain ⟨K,hK⟩ := R222.outside_sectors r F s hr hC hA
  intro i0 j0 hv0
  let v := s i0
  let I := {i : Fin d // s i=v}
  let τ : Equiv.Perm I := σ.subtypePerm (by intro i; simp only [hlabel])
  let out : I → Fin n := fun i => s (next i.val)
  let L : I → ℕ := fun i => k i.val + K (R223.prev (σ i.val))
  have hpos : ∀ i,0<L i := by
    intro i
    have := (hK (R223.prev (σ i.val))).1
    dsimp only [L]
    omega
  have hstep : ∀ i,(N.succAt v)^[L i] (out i)=out (τ i) := by
    intro i
    have hh := (hK (R223.prev (σ i.val))).2.2.1
    rw [R223.next_prev] at hh
    dsimp only [L,out,τ]
    change (N.succAt v)^[k i.val+K (R223.prev (σ i.val))] (s (next i.val))=s (next (σ i.val))
    have he := hend i.val
    rw [i.property] at he
    rw [Nat.add_comm,Function.iterate_add_apply,he]
    rw [hlabel,i.property] at hh
    exact hh.symm
  have hinj : Function.Injective out := by
    intro i j hh
    apply Subtype.ext
    apply R222.actual_pair_injective r F s hA
    exact Prod.ext (i.property.trans j.property.symm) hh
  have hskip : ∀ i t,0<t → t<L i → ∀ j,(N.succAt v)^[t] (out i)≠out j := by
    intro i t ht htl j hz
    have hiv := i.property
    have hjv := j.property
    have hdj := R205.dart_of_count hA.1 j.val
    by_cases htk : t<k i.val
    · have hn := R224.first_inside_inner_not_support r F s hr hC hA k hmem i.val t ht htk
      apply hn
      rw [hiv,hz]
      simpa only [hjv] using hdj.1
    · by_cases hte : t=k i.val
      · have he := R182.iterate_neighbour (R205.suppEdge_dir hr (R205.dart_of_count hA.1 i.val).1) (t-1)
        have hf := hmem i.val (t-1) (by omega)
        have hrot := N.faceOf_succAt he
        rw [← Function.iterate_succ_apply' (N.succAt (s i.val)) (t-1),show (t-1).succ=t by omega] at hrot
        rw [← hrot,hiv,hz,← hjv] at hf
        exact hdj.2 hf
      · have hskip := (hK (R223.prev (σ i.val))).2.2.2.1
        have hn := hskip (t-k i.val) (by omega) (by dsimp only [L] at htl; omega)
        apply hn
        rw [R223.next_prev,hlabel,hiv]
        have heq : (N.succAt v)^[t-k i.val] (s (R223.prev (σ i.val)))=out j := by
          rw [← hend i.val,i.property,← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)]
          exact hz
        rw [heq]
        simpa only [out,hjv] using hdj.1
  have he0 := R205.suppEdge_dir hr (R205.dart_of_count hA.1 i0).1
  have hej := R205.suppEdge_dir hr (R205.dart_of_count hA.1 j0).1
  rw [← hv0] at hej
  obtain ⟨m,hm⟩ := N.exists_iterate_of_reflTransGen ((N.link (s i0)).2 _
    (N.mem_linkSupport_iff.mpr he0) _ (N.mem_linkSupport_iff.mpr hej))
  have hcyc := first_return_reach (N.succAt v) τ out L hpos hstep hinj hskip m
    (⟨i0,rfl⟩ : I) (⟨j0,hv0.symm⟩ : I) hm
  obtain ⟨l,hl⟩ := hcyc.exists_nat_pow_eq
  have hp : ∀ m (i : I),((τ^m) i).val=(σ^m) i.val := by
    intro m i
    induction m with
    | zero => rfl
    | succ m ih => simpa only [pow_succ',Equiv.Perm.mul_apply] using congrArg σ ih
  refine ⟨(l : ℤ),?_⟩
  rw [zpow_natCast]
  exact (hp l ⟨i0,rfl⟩).symm.trans (congrArg Subtype.val hl)

/-- The initial endpoint cycles target is now unconditional. -/
theorem first_inside_cycles : R224.FirstInsideCyclesTarget N := by
  intro c d r F s hr hC hA k σ _ hmem _ hlabel hend
  exact numCycles_eq_labels s σ hlabel (first_inside_sameCycle r F s hr hC hA k σ hmem hlabel hend)

/-- Both first-contour states required by the peeling assembly. -/
theorem firstStates : R224o.FirstStates N := firstStates_of_cycles first_inside_cycles

end Chambers.R225
