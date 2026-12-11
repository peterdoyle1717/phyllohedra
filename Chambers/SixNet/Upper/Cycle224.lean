import Chambers.SixNet.Upper.Mass224

namespace Chambers.R224
open PC Classical
variable {n d : ℕ}

theorem fibre_single (W : Fin d → Fin n) (i : Fin d)
    (h : ¬∃ j, j ≠ i ∧ W j = W i) :
    (Finset.univ.filter fun j => W j = W i) = {i} := by
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  exact ⟨fun hj => by by_contra hh; exact h ⟨j,hh,hj⟩,fun hj => hj ▸ rfl⟩

theorem fibre_double (W : Fin d → Fin n)
    (hcard : ∀ v, (Finset.univ.filter fun i => W i = v).card ≤ 2) (i j : Fin d)
    (hj : j ≠ i ∧ W j = W i) : (Finset.univ.filter fun l => W l = W i) = {i,j} := by
  ext l
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hl
    by_cases hi : l = i
    · exact Or.inl hi
    · exact Or.inr (fibre_other_unique W hcard i l j hi hj.1 hl hj.2)
  · rintro (rfl | rfl)
    · rfl
    · exact hj.2

/-- Counting singleton and double fibres gives the number of concrete residual cycles. -/
theorem fibrePerm_numCycles (W : Fin d → Fin n)
    (hcard : ∀ v, (Finset.univ.filter fun i => W i = v).card ≤ 2) :
    R223o.numCycles (fibrePerm W hcard) = (Finset.univ.image W).card := by
  let ρ := fibrePerm W hcard
  let Fx := Finset.univ.filter fun i => ρ i = i
  let B := Finset.univ.image W
  have hpow : ρ^2 = 1 := by
    apply Equiv.ext
    intro i
    change fibreMate W (fibreMate W i) = i
    exact fibreMate_involutive W hcard i
  have htype := Equiv.Perm.cycleType_of_pow_prime_eq_one hpow
  have hsupp := Equiv.Perm.sum_cycleType ρ
  rw [htype,Multiset.sum_replicate] at hsupp
  have hpart : ρ.support.card + Fx.card = d := by
    have hh := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i => ρ i = i)
    have heq : Finset.univ.filter (fun i => ¬ρ i = i) = ρ.support := by ext i; simp
    rw [heq] at hh
    simpa only [Finset.card_univ,Fintype.card_fin,Fx,Nat.add_comm] using hh
  have htot : d = ∑ v ∈ B, (Finset.univ.filter fun i => W i = v).card := by
    simpa only [Finset.card_univ,Fintype.card_fin,B] using Finset.card_eq_sum_card_image W Finset.univ
  have hfixed : Fx.card = ∑ v ∈ B, (Fx.filter fun i => W i = v).card :=
    Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have htwo : d + Fx.card = 2*B.card := by
    conv_lhs => lhs; rw [htot]
    rw [hfixed,← Finset.sum_add_distrib]
    calc
      _ = ∑ v ∈ B, (2 : ℕ) := by
        apply Finset.sum_congr rfl
        intro v hv
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
        by_cases h : ∃ j, j ≠ i ∧ W j = W i
        · let j := fibreMate W i
          have hj : j ≠ i ∧ W j = W i := fibreMate_of_other W i h
          have hfib := fibre_double W hcard i j hj
          have hnoti : ρ i ≠ i := hj.1
          have hnotj : ρ j ≠ j :=
            (fibreMate_of_other W j ⟨i,hj.1.symm,hj.2.symm⟩).1
          have hz : Fx.filter (fun l => W l = W i) = ∅ := by
            ext l
            simp only [Finset.mem_filter,Finset.notMem_empty,Fx,Finset.mem_univ,true_and,iff_false]
            rintro ⟨hl,hwl⟩
            have hmem : l ∈ ({i,j} : Finset (Fin d)) := hfib ▸ (by simp [hwl])
            rcases Finset.mem_insert.mp hmem with rfl | hmem
            · exact hnoti hl
            · have hl' := Finset.mem_singleton.mp hmem
              subst l
              exact hnotj hl
          rw [hfib,hz,Finset.card_pair hj.1.symm]
          simp
        · have hfib := fibre_single W i h
          have hfix : ρ i = i := by dsimp only [ρ,fibrePerm,Equiv.ofBijective_apply]; simp [fibreMate,h]
          have hz : Fx.filter (fun l => W l = W i) = {i} := by
            ext l
            simp only [Finset.mem_filter,Finset.mem_singleton,Fx,Finset.mem_univ,true_and]
            constructor
            · rintro ⟨_,hwl⟩
              exact Finset.mem_singleton.mp (hfib ▸ (by simp [hwl]))
            · rintro rfl
              exact ⟨hfix,rfl⟩
          rw [hfib,hz]
          simp
      _ = _ := by simp [Nat.mul_comm]
  dsimp only [R223o.numCycles]
  change ρ.cycleType.card + Fx.card = B.card
  simp only [nsmul_eq_mul,Nat.cast_id] at hsupp
  omega

theorem screw_residual_degree_count {N : Net n} {s : Fin d → Fin n} {G : Finset (Tri n)}
    {σ : Equiv.Perm (Fin d)} {k : Fin d → ℕ}
    (H : R223o.SectorState N s G σ k) (h6 : N.SixNet) (hσ : σ = 1) (hk : ∀ i, k i = 3)
    (v : Fin n) (hv : v ∈ Finset.univ.image (R182.screwRow N s)) :
    ∑ i ∈ Finset.univ.filter (fun i => R182.screwRow N s i = v),
      (3 + (screwResidualK N s i : ℤ)) = (linkOf N.faces v).length := by
  let W := R182.screwRow N s
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
  by_cases h : ∃ j, j ≠ i ∧ W j = W i
  · let j := fibreMate W i
    have hj : j ≠ i ∧ W j = W i := fibreMate_of_other W i h
    have hfib := fibre_double W (screw_fibre_le_two H h6 hσ hk) i j hj
    have hiK : screwResidualK N s i = 0 := if_pos h
    have hjK : screwResidualK N s j = 0 := if_pos ⟨i,hj.1.symm,hj.2.symm⟩
    have hdeg := screw_fibre_double_degree H h6 hσ hk i j hj.1.symm hj.2.symm
    change ∑ l ∈ Finset.univ.filter (fun l => W l = W i), _ = _
    rw [hfib,Finset.sum_pair hj.1.symm,hiK,hjK,hdeg]
    norm_num
  · have hfib := fibre_single W i h
    have hiK : screwResidualK N s i = (linkOf N.faces (W i)).length - 3 := if_neg h
    have hdeg := (N.link (W i)).1
    change ∑ l ∈ Finset.univ.filter (fun l => W l = W i), _ = _
    rw [hfib,Finset.sum_singleton,hiK]
    change (3 : ℤ) + (((linkOf N.faces (W i)).length - 3 : ℕ) : ℤ) = (linkOf N.faces (W i)).length
    omega

/-- The concrete screw residual satisfies the original GB equation. -/
theorem screw_residual_GB {N : Net n} {s : Fin d → Fin n} {G C : Finset (Tri n)}
    {σ : Equiv.Perm (Fin d)} {k : Fin d → ℕ}
    (H : R223o.SectorState N s G σ k) (h6 : N.SixNet) (hσ : σ = 1) (hk : ∀ i, k i = 3)
    (hC : C ⊆ G)
    (hcnt : ∀ f ∈ N.faces, cov f (stepTris s (R182.screwRow N s) (fun _ => false)) =
      if f ∈ C then 1 else 0) :
    let W := R182.screwRow N s
    R223o.offMass N W (G \ C) +
      6*(R223o.numCycles (fibrePerm W (screw_fibre_le_two H h6 hσ hk)) : ℤ) =
        6 + ∑ i, (3 + (screwResidualK N s i : ℤ)) := by
  dsimp only
  let W := R182.screwRow N s
  let B := Finset.univ.image W
  have hsum : ∑ i, (3 + (screwResidualK N s i : ℤ)) =
      ∑ v ∈ B, ((linkOf N.faces v).length : ℤ) := by
    symm
    calc
      _ = ∑ v ∈ B, ∑ i ∈ Finset.univ.filter (fun i => W i = v),
          (3 + (screwResidualK N s i : ℤ)) :=
        Finset.sum_congr rfl (fun v hv => (screw_residual_degree_count H h6 hσ hk v hv).symm)
      _ = _ := Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
        (fun i => (3 + (screwResidualK N s i : ℤ)))
  have hmass := screw_mass_identity H hσ hk hC hcnt
  have hD : R223o.offMass N s G = 6 := by
    have h5 := H.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hσ,numCycles_one] at h5
    simp only [hk] at h5
    simp at h5
    linarith
  have hdelta : ∑ v ∈ B, N.deficit v = 6*(B.card : ℤ) - ∑ v ∈ B, ((linkOf N.faces v).length : ℤ) := by
    simp only [Net.deficit,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    ring
  rw [fibrePerm_numCycles,hsum]
  change R223o.offMass N W (G \ C) + 6*(B.card : ℤ) = _
  change R223o.offMass N W (G \ C) + ∑ v ∈ B, N.deficit v = _ at hmass
  rw [hD,hdelta] at hmass
  linarith

end Chambers.R224
