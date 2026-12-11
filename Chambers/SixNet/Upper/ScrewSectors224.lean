import Chambers.SixNet.Upper.Card224
import Chambers.SixNet.Upper.State224

namespace Chambers.R224
open PC Classical
open R223 (prev next_prev prev_next firstSpoke secondSpoke)
variable {n d : ℕ} {N : Net n} {s : Fin d → Fin n} {G : Finset (Tri n)}
  {σ : Equiv.Perm (Fin d)} {k : Fin d → ℕ}

/-- The three removed link spokes at a new screw occurrence. -/
def screwWedgeSpoke (N : Net n) (s : Fin d → Fin n) (i : Fin d) (a : Fin 3) : Fin n :=
  if a.val = 0 then R182.screwRow N s (prev i) else if a.val = 1 then s (prev i) else s i

/-- The removed wedge at the new row turns through exactly three link faces. -/
theorem screw_wedge_rotations (H : R223o.SectorState N s G σ k)
    (hσ : σ = 1) (hk : ∀ i, k i = 3) (i : Fin d) :
    N.succAt (R182.screwRow N s i) (R182.screwRow N s (prev i)) = s (prev i) ∧
    N.succAt (R182.screwRow N s i) (s (prev i)) = s i ∧
    N.succAt (R182.screwRow N s i) (s i) = R182.screwRow N s (next i) := by
  have he (j : Fin d) := R223o.dart_mem (state_row H) (state_moving H) j
  have hcompat : firstSpoke N s (prev i) = R182.screwRow N s i := by
    simpa only [next_prev] using three_compat H hσ hk (prev i)
  have hmid (j : Fin d) := N.mem_linkOf_succAt (N.mem_linkSupport_iff.mpr (N.succAt_mem (he j)))
  refine ⟨?_,?_,?_⟩
  · have hh := N.succAt_eq_of_mem (R182.link_rotate (hmid (prev i)))
    change N.succAt (firstSpoke N s (prev i)) (R182.screwRow N s (prev i)) = s (prev i) at hh
    rwa [hcompat] at hh
  · have hh := first_rotation H (prev i)
    simpa only [hcompat,next_prev] using hh
  · have hh := N.succAt_eq_of_mem (R182.link_rotate (R182.link_rotate (hmid i)))
    change N.succAt (R182.screwRow N s i) (s i) = firstSpoke N s i at hh
    exact hh.trans (three_compat H hσ hk i)

theorem screw_wedge_neighbour (H : R223o.SectorState N s G σ k)
    (hσ : σ = 1) (hk : ∀ i, k i = 3) (i : Fin d) (a : Fin 3) :
    (R182.screwRow N s i,screwWedgeSpoke N s i a) ∈ dirEdges N.faces := by
  have hrot := screw_wedge_rotations H hσ hk i
  have he := R223o.dart_mem (state_row H) (state_moving H) (prev i)
  have hc : firstSpoke N s (prev i) = R182.screwRow N s i := by
    simpa only [next_prev] using three_compat H hσ hk (prev i)
  have hl := N.mem_linkOf_succAt (N.mem_linkSupport_iff.mpr (N.succAt_mem he))
  have hz : (R182.screwRow N s i,R182.screwRow N s (prev i)) ∈ dirEdges N.faces := by
    have hh := N.exists_face_of_mem_linkOf (R182.link_rotate hl)
    obtain ⟨f,hf,h1,-,-⟩ := hh
    change (firstSpoke N s (prev i),R182.screwRow N s (prev i)) ∈ f.dirEdges at h1
    rw [hc] at h1
    exact N.mem_dirEdges_of_mem_face hf h1
  fin_cases a
  · exact hz
  · simpa only [hrot.1] using N.succAt_mem hz
  · have hh := N.succAt_mem (N.succAt_mem hz)
    simpa only [hrot.1,hrot.2.1] using hh

/-- Removed wedges at the same new label are disjoint, even with repeated old labels. -/
theorem screw_wedge_injective (H : R223o.SectorState N s G σ k)
    (hσ : σ = 1) (hk : ∀ i, k i = 3) (i j : Fin d) (a b : Fin 3)
    (hv : R182.screwRow N s i = R182.screwRow N s j)
    (hz : screwWedgeSpoke N s i a = screwWedgeSpoke N s j b) : i=j ∧ a=b := by
  have huniq := H.2.2.2.2.2.2.1
  have hc (l : Fin d) : firstSpoke N s (prev l) = R182.screwRow N s l := by
    simpa only [next_prev] using three_compat H hσ hk (prev l)
  have h11 : s (prev i) = s (prev j) → i=j := by
    intro hh
    have heq : (N.succAt (s (prev i)))^[1] (s (next (prev i))) =
        (N.succAt (s (prev j)))^[1] (s (next (prev j))) := by
      change firstSpoke N s (prev i) = firstSpoke N s (prev j)
      rw [hc,hc,hv]
    have hi := (huniq (prev i) (prev j) 1 1 (by rw [hk]; omega) (by rw [hk]; omega) hh heq).1
    simpa only [next_prev] using congrArg next hi
  have h22 : s i = s j → i=j := by
    intro hh
    exact (huniq i j 2 2 (by rw [hk]; omega) (by rw [hk]; omega) hh hv).1
  have h12 : s (prev i) ≠ s j := by
    intro hh
    have heq : (N.succAt (s (prev i)))^[1] (s (next (prev i))) =
        (N.succAt (s j))^[2] (s (next j)) := by
      change firstSpoke N s (prev i) = R182.screwRow N s j
      rw [hc,hv]
    have := (huniq (prev i) j 1 2 (by rw [hk]; omega) (by rw [hk]; omega) hh heq).2
    omega
  have h21 : s i ≠ s (prev j) := by
    intro hh
    have heq : (N.succAt (s i))^[2] (s (next i)) =
        (N.succAt (s (prev j)))^[1] (s (next (prev j))) := by
      change R182.screwRow N s i = firstSpoke N s (prev j)
      rw [hc,hv]
    have := (huniq i (prev j) 2 1 (by rw [hk]; omega) (by rw [hk]; omega) hh heq).2
    omega
  have hoff (l m : Fin d) := (no_chord H hσ hk l m).2
  fin_cases a <;> fin_cases b <;> simp only [screwWedgeSpoke,Fin.reduceFinMk,ite_true] at hz ⊢
  · have hh := congrArg (N.succAt (R182.screwRow N s i)) hz
    rw [(screw_wedge_rotations H hσ hk i).1,hv,(screw_wedge_rotations H hσ hk j).1] at hh
    exact ⟨h11 hh,True.intro⟩
  · exact False.elim (hoff (prev i) (prev j) hz)
  · exact False.elim (hoff (prev i) j hz)
  · exact False.elim (hoff (prev j) (prev i) hz.symm)
  · exact ⟨h11 hz,True.intro⟩
  · exact False.elim (h12 hz)
  · exact False.elim (hoff (prev j) i hz.symm)
  · exact False.elim (h21 hz)
  · exact ⟨h22 hz,True.intro⟩

/-- On a six-net each new screw label is visited at most twice. -/
theorem screw_fibre_le_two (H : R223o.SectorState N s G σ k) (h6 : N.SixNet)
    (hσ : σ = 1) (hk : ∀ i, k i = 3) (v : Fin n) :
    (Finset.univ.filter fun i => R182.screwRow N s i = v).card ≤ 2 := by
  let A := Finset.univ.filter fun i => R182.screwRow N s i = v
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
    have hval := congrArg Subtype.val hh
    have hij := screw_wedge_injective H hσ hk a.1.val b.1.val a.2 b.2 (hva.trans hvb.symm) hval
    exact Prod.ext (Subtype.ext hij.1) hij.2
  have hcard := Fintype.card_le_of_injective f hf
  have hB : B.card = (linkOf N.faces v).length := by
    rw [List.toFinset_card_of_nodup (N.linkSupport_nodup v)]
    simp [linkSupport]
  have hbound := h6 v
  simp only [Fintype.card_prod,Fintype.card_coe, Fintype.card_fin] at hcard
  rw [hB] at hcard
  change A.card ≤ 2
  omega

end Chambers.R224
