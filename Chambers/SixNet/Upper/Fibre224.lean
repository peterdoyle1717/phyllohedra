import Chambers.SixNet.Upper.ScrewSectors224

namespace Chambers.R224
open PC Classical
variable {n d : ℕ}

/-- Another occurrence of the label, if there is one (an arbitrary one, if several); otherwise the slot itself. -/
noncomputable def fibreMate (W : Fin d → Fin n) (i : Fin d) : Fin d :=
  if h : ∃ j, j ≠ i ∧ W j = W i then Classical.choose h else i

theorem fibreMate_of_other (W : Fin d → Fin n) (i : Fin d)
    (h : ∃ j, j ≠ i ∧ W j = W i) : fibreMate W i ≠ i ∧ W (fibreMate W i) = W i := by
  simpa only [fibreMate,dif_pos h] using Classical.choose_spec h

theorem fibreMate_label (W : Fin d → Fin n) (i : Fin d) : W (fibreMate W i) = W i := by
  by_cases h : ∃ j, j ≠ i ∧ W j = W i
  · exact (fibreMate_of_other W i h).2
  · simp [fibreMate,h]

theorem fibre_other_unique (W : Fin d → Fin n)
    (hcard : ∀ v, (Finset.univ.filter fun i => W i = v).card ≤ 2)
    (i j l : Fin d) (hji : j ≠ i) (hli : l ≠ i) (hj : W j = W i) (hl : W l = W i) : j=l := by
  by_contra hjl
  have hsub : ({i,j,l} : Finset (Fin d)) ⊆ Finset.univ.filter (fun a => W a = W i) := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [hj,hl]
  have hh := Finset.card_le_card hsub
  have h3 : ({i,j,l} : Finset (Fin d)).card = 3 := by
    simp [Ne.symm hji,Ne.symm hli,hjl]
  rw [h3] at hh
  have := hcard (W i)
  omega

theorem fibreMate_involutive (W : Fin d → Fin n)
    (hcard : ∀ v, (Finset.univ.filter fun i => W i = v).card ≤ 2) :
    Function.Involutive (fibreMate W) := by
  intro i
  by_cases h : ∃ j, j ≠ i ∧ W j = W i
  · have hi := fibreMate_of_other W i h
    have hj := fibreMate_of_other W (fibreMate W i) ⟨i,hi.1.symm,hi.2.symm⟩
    exact fibre_other_unique W hcard (fibreMate W i) (fibreMate W (fibreMate W i)) i
      hj.1 hi.1.symm hj.2 hi.2.symm
  · simp [fibreMate,h]

/-- A concrete residual permutation on fibres of size at most two. -/
noncomputable def fibrePerm (W : Fin d → Fin n)
    (hcard : ∀ v, (Finset.univ.filter fun i => W i = v).card ≤ 2) : Equiv.Perm (Fin d) :=
  Equiv.ofBijective (fibreMate W) (fibreMate_involutive W hcard).bijective

theorem fibrePerm_label (W : Fin d → Fin n)
    (hcard : ∀ v, (Finset.univ.filter fun i => W i = v).card ≤ 2) (i : Fin d) :
    W (fibrePerm W hcard i) = W i := fibreMate_label W i

theorem screw_fibre_double_degree {N : Net n} {s : Fin d → Fin n} {G : Finset (Tri n)}
    {σ : Equiv.Perm (Fin d)} {k : Fin d → ℕ}
    (H : R223o.SectorState N s G σ k) (h6 : N.SixNet) (hσ : σ = 1) (hk : ∀ i, k i = 3)
    (i j : Fin d) (hne : i ≠ j) (hv : R182.screwRow N s i = R182.screwRow N s j) :
    (linkOf N.faces (R182.screwRow N s i)).length = 6 := by
  let v := R182.screwRow N s i
  let A := Finset.univ.filter fun l => R182.screwRow N s l = v
  have hAi : i ∈ A := by simp [A,v]
  have hAj : j ∈ A := by simp [A,v,hv]
  have hAle : A.card ≤ 2 := screw_fibre_le_two H h6 hσ hk v
  have hAcard : A.card = 2 := by
    have hh := Finset.card_le_card (show ({i,j} : Finset (Fin d)) ⊆ A from by
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hAi
      · exact hAj)
    rw [Finset.card_pair hne] at hh
    omega
  let B := (linkSupport N.faces v).toFinset
  let f : A × Fin 3 → B := fun p => ⟨screwWedgeSpoke N s p.1.val p.2,by
    apply List.mem_toFinset.mpr
    apply N.mem_linkSupport_iff.mpr
    have hh := screw_wedge_neighbour H hσ hk p.1.val p.2
    simpa only [(Finset.mem_filter.mp p.1.property).2] using hh⟩
  have hf : Function.Injective f := by
    intro a b hh
    have hva := (Finset.mem_filter.mp a.1.property).2
    have hvb := (Finset.mem_filter.mp b.1.property).2
    have hij := screw_wedge_injective H hσ hk a.1.val b.1.val a.2 b.2
      (hva.trans hvb.symm) (congrArg Subtype.val hh)
    exact Prod.ext (Subtype.ext hij.1) hij.2
  have hcard := Fintype.card_le_of_injective f hf
  have hB : B.card = (linkOf N.faces v).length := by
    rw [List.toFinset_card_of_nodup (N.linkSupport_nodup v)]
    simp [linkSupport]
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,hAcard,hB] at hcard
  have := h6 v
  change (linkOf N.faces v).length = 6
  omega

/-- The proposed residual length: the complementary fan of one wedge, or zero for two wedges. -/
noncomputable def screwResidualK (N : Net n) (s : Fin d → Fin n) (i : Fin d) : ℕ :=
  if ∃ j, j ≠ i ∧ R182.screwRow N s j = R182.screwRow N s i then 0
  else (linkOf N.faces (R182.screwRow N s i)).length - 3

theorem screw_wedge_iterate {N : Net n} {s : Fin d → Fin n} {G : Finset (Tri n)}
    {σ : Equiv.Perm (Fin d)} {k : Fin d → ℕ}
    (H : R223o.SectorState N s G σ k) (hσ : σ = 1) (hk : ∀ i, k i = 3)
    (i : Fin d) (a : Fin 3) :
    (N.succAt (R182.screwRow N s i))^[a.val] (R182.screwRow N s (R223.prev i)) =
      screwWedgeSpoke N s i a := by
  have hrot := screw_wedge_rotations H hσ hk i
  fin_cases a <;> simp [screwWedgeSpoke,Function.iterate_succ_apply',hrot.1,hrot.2.1]

theorem screw_wedge_end {N : Net n} {s : Fin d → Fin n} {G : Finset (Tri n)}
    {σ : Equiv.Perm (Fin d)} {k : Fin d → ℕ}
    (H : R223o.SectorState N s G σ k) (hσ : σ = 1) (hk : ∀ i, k i = 3) (i : Fin d) :
    (N.succAt (R182.screwRow N s i))^[3] (R182.screwRow N s (R223.prev i)) =
      R182.screwRow N s (next i) := by
  have hrot := screw_wedge_rotations H hσ hk i
  simp [Function.iterate_succ_apply',hrot.1,hrot.2.1,hrot.2.2]

/-- Two disjoint length-three intervals fill a six-cycle in opposite halves. -/
theorem two_three_intervals {α : Type*} (f : α → α) (x y : α)
    (hp : f^[6] x = x) (hr : ∃ m < 6, f^[m] x = y)
    (hd : ∀ a b : Fin 3, f^[a.val] x ≠ f^[b.val] y) : f^[3] x = y := by
  obtain ⟨m,hm,hmy⟩ := hr
  interval_cases m
  · exact False.elim (hd 0 0 (by simpa using hmy))
  · exact False.elim (hd 1 0 (by simpa using hmy))
  · exact False.elim (hd 2 0 (by simpa using hmy))
  · exact hmy
  · apply False.elim
    apply hd 0 2
    simp only [Fin.val_zero,Function.iterate_zero,Function.id_def]
    rw [← hmy,← Function.iterate_add_apply]
    exact hp.symm
  · apply False.elim
    apply hd 0 1
    simp only [Fin.val_zero,Fin.val_one,Function.iterate_zero,Function.id_def]
    rw [← hmy,← Function.iterate_add_apply]
    exact hp.symm

/-- With a repeated new label, its two wedges meet exactly at their endpoints. -/
theorem screw_double_endpoint {N : Net n} {s : Fin d → Fin n} {G : Finset (Tri n)}
    {σ : Equiv.Perm (Fin d)} {k : Fin d → ℕ}
    (H : R223o.SectorState N s G σ k) (h6 : N.SixNet) (hσ : σ = 1) (hk : ∀ i, k i = 3)
    (i j : Fin d) (hne : i ≠ j) (hv : R182.screwRow N s i = R182.screwRow N s j) :
    R182.screwRow N s (next i) = R182.screwRow N s (R223.prev j) := by
  have hdeg := screw_fibre_double_degree H h6 hσ hk i j hne hv
  have he := screw_wedge_neighbour H hσ hk i 0
  have hej := screw_wedge_neighbour H hσ hk j 0
  change (R182.screwRow N s i,R182.screwRow N s (R223.prev i)) ∈ dirEdges N.faces at he
  change (R182.screwRow N s j,R182.screwRow N s (R223.prev j)) ∈ dirEdges N.faces at hej
  rw [← hv] at hej
  have ho := orbit_spec (N.linkSupport_nodup _) (N.mem_linkSupport_iff.mpr he)
    (fun z hz => N.succAt_mem_linkSupport hz)
    (fun z hz w hw => N.exists_iterate_of_reflTransGen ((N.link _).2 z hz w hw))
  have hlen : (linkSupport N.faces (R182.screwRow N s i)).length = 6 := by
    simpa only [linkSupport,List.length_map] using hdeg
  obtain ⟨m,hm,hmy⟩ := ho.2.2 _ (N.mem_linkSupport_iff.mpr hej)
  have hgap := two_three_intervals (N.succAt (R182.screwRow N s i)) _ _
    (by simpa only [hlen] using ho.1) ⟨m,by simpa only [hlen] using hm,hmy⟩ (fun a b hh => by
      have hi := screw_wedge_iterate H hσ hk i a
      have hj := screw_wedge_iterate H hσ hk j b
      rw [← hv] at hj
      have heq := hi.symm.trans (hh.trans hj)
      exact hne (screw_wedge_injective H hσ hk i j a b hv heq).1)
  exact (screw_wedge_end H hσ hk i).symm.trans hgap

/-- The concrete residual permutation and lengths have the required endpoints. -/
theorem screw_residual_endpoint {N : Net n} {s : Fin d → Fin n} {G : Finset (Tri n)}
    {σ : Equiv.Perm (Fin d)} {k : Fin d → ℕ}
    (H : R223o.SectorState N s G σ k) (h6 : N.SixNet) (hσ : σ = 1) (hk : ∀ i, k i = 3)
    (i : Fin d) :
    let W := R182.screwRow N s
    (N.succAt (W i))^[screwResidualK N s i] (W (next i)) =
      W (R223.prev (fibrePerm W (screw_fibre_le_two H h6 hσ hk) i)) := by
  dsimp only
  let W := R182.screwRow N s
  change (N.succAt (W i))^[screwResidualK N s i] (W (next i)) = W (R223.prev (fibreMate W i))
  by_cases h : ∃ j, j ≠ i ∧ W j = W i
  · have hj := fibreMate_of_other W i h
    have he := screw_double_endpoint H h6 hσ hk i (fibreMate W i) hj.1.symm hj.2.symm
    have hki : screwResidualK N s i = 0 := if_pos h
    rw [hki]
    exact he
  · have hmate : fibreMate W i = i := by simp [fibreMate,h]
    have he := screw_wedge_neighbour H hσ hk i 0
    have hp : (N.succAt (W i))^[(linkOf N.faces (W i)).length] (W (R223.prev i)) = W (R223.prev i) :=
      R206.link_period he
    have hdeg := (N.link (W i)).1
    have hend : (N.succAt (W i))^[3] (W (R223.prev i)) = W (next i) :=
      screw_wedge_end H hσ hk i
    have hki : screwResidualK N s i = (linkOf N.faces (W i)).length - 3 := if_neg h
    rw [hki,hmate,← hend,← Function.iterate_add_apply,Nat.sub_add_cancel hdeg]
    exact hp

end Chambers.R224
