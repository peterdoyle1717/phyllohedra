import Chambers.SixNet.Upper.Compose231o
import Chambers.SixNet.Upper.EulerEnd225

/-! Round 231, Opus seat: `PieceState` (11c). Sol's initial outside state (`R225.first_outside_of_euler`) uses the
balance of the contour row only through its row property, a move and the outside mass bound; the three proofs are
restated here with those as hypotheses (`first_inside_count_row`, `outside_count_row`, `first_outside_row`). -/

namespace Chambers.R231o
open Classical PC R225
open R223 (prev next_prev prev_next)
variable {n c d : ℕ} {N : Net n}

theorem first_inside_count_row (r : Fin c → Fin n) (F : Finset (Tri n)) (s : Fin d → Fin n)
    (hr : N.IsRow r) (hm : ∃ i, r i ≠ r (next i)) (hC : R203.ContourData N r F) (hA : R205.ActualContour N r F s) :
    2*((R223.sideInterior s F).card : ℤ) + 2*((Finset.univ.image s).card : ℤ) - F.card - d = 2 := by
  have hE := @R225.contour_euler n N c
  have he := hE r F hr hm hC
  have hi := contour_incidence r F s hr hC hA
  have hp := contour_vertices_partition r F s hr hm hC hA
  have hd : Disjoint (R223.sideInterior s F) (Finset.univ.image s) := by
    apply Finset.disjoint_left.mpr
    intro v hv hs
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hs
    exact (Finset.mem_filter.mp hv).2.1 i hi
  rw [hp,Finset.card_union_of_disjoint hd] at he
  push_cast at he
  omega

theorem outside_count_row
    (r : Fin c → Fin n) (F : Finset (Tri n)) (s : Fin d → Fin n)
    (hr : N.IsRow r) (hm : ∃ i, r i ≠ r (next i)) (hC : R203.ContourData N r F) (hA : R205.ActualContour N r F s) :
    2*((R223.sideInterior (s ∘ Fin.rev) (N.faces.toFinset \ F)).card : ℤ) + d -
      ((N.faces.toFinset \ F).card : ℤ) = 2 := by
  obtain ⟨hs,-,-,-,hCs,-,-⟩ := R205.dartCounts_facts hr hm hC hA.1
  have hp := side_interiors_card s F hC.1 hs hCs.2.2.1
  have hi := first_inside_count_row r F s hr hm hC hA
  have hf : (N.faces.toFinset \ F).card + F.card = N.faces.length := by
    rw [Finset.card_sdiff_add_card_eq_card (by intro f hf; exact List.mem_toFinset.mpr (hC.1 f hf)),
      List.toFinset_card_of_nodup N.nodup_faces]
  have ht := N.faces_add_four
  omega

theorem first_outside_row (r : Fin c → Fin n) (F : Finset (Tri n)) (s : Fin d → Fin n)
    (hr : N.IsRow r) (hmv : ∃ i, r i ≠ r (next i)) (hC : R203.ContourData N r F) (hA : R205.ActualContour N r F s)
    (hmass6 : R223.sideMass N (s ∘ Fin.rev) (N.faces.toFinset \ F) ≤ 6) :
    ∃ k : Fin d → ℕ, (∀ i, 0 < k i ∧ k i ≤ (linkOf N.faces ((s ∘ Fin.rev) i)).length) ∧
      R223o.SectorState N (s ∘ Fin.rev) (N.faces.toFinset \ F) 1 k := by
  let t := s ∘ Fin.rev
  let G := N.faces.toFinset \ F
  have hG : ∀ f ∈ G,f ∈ N.faces := fun f hf => List.mem_toFinset.mp (Finset.mem_sdiff.mp hf).1
  obtain ⟨hs,-,-,-,hCs,-,-⟩ := R205.dartCounts_facts hr hmv hC hA.1
  have hrow := R205.isRow_rev hs
  have hmov : ∀ i,t i≠t (next i) := by
    intro i hh
    apply hA.1.1 (Fin.rev (next i))
    simpa only [t,Function.comp_apply,R205.next_rev_next] using hh.symm
  obtain ⟨k,hk,hend,hcover,hmem⟩ := R223.first_outside_atlas r F s hr hC hA
  have huniq : ∀ i j a b,a<k i → b<k j → t i=t j →
      (N.succAt (t i))^[a] (t (next i))=(N.succAt (t j))^[b] (t (next j)) → i=j ∧ a=b := by
    intro i j a b ha hb hij hz
    have he := R182.iterate_neighbour (R223o.dart_mem hrow hmov i) a
    obtain ⟨p,_,hu⟩ := hcover (t i) _ he ⟨i,rfl⟩ (hmem ⟨i,⟨a,ha⟩⟩)
    have h1 : (⟨i,⟨a,ha⟩⟩ : Σ i,Fin (k i))=p := hu _ ⟨rfl,rfl⟩
    have h2 : (⟨j,⟨b,hb⟩⟩ : Σ i,Fin (k i))=p := by
      apply hu
      exact ⟨hij.symm,by simpa only [← hij] using hz.symm⟩
    have hh := h1.trans h2.symm
    exact ⟨congrArg Sigma.fst hh,congrArg (fun q : Σ i,Fin (k i) => q.2.val) hh⟩
  have hmemG : ∀ i a,a<k i → N.faceOf (t i) ((N.succAt (t i))^[a] (t (next i)))∈G := by
    intro i a ha
    have he := R182.iterate_neighbour (R223o.dart_mem hrow hmov i) a
    exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (N.faceOf_spec he).1,hmem ⟨i,⟨a,ha⟩⟩⟩
  have hcovG : ∀ v x,(v,x)∈dirEdges N.faces → (∃ i,t i=v) → N.faceOf v x∈G →
      ∃ i a,a<k i ∧ t i=v ∧ (N.succAt v)^[a] (t (next i))=x := by
    intro v x he hv hf
    obtain ⟨p,hp,-⟩ := hcover v x he hv (Finset.mem_sdiff.mp hf).2
    exact ⟨p.1,p.2.val,p.2.isLt,hp⟩
  have hplan := R224.positive_identity_planar t k hrow hmov (fun i => (hk i).1) hend huniq
  have hwind := R223.winding_complement_rev s F hs hCs.2.2.1
  have hmass : R223o.offMass N t G≤6 := by
    rw [R224.offMass_eq_sideMass t G hG]
    exact hmass6
  have hsum := atlas_corner_sum t G k hrow hmov hG hmemG huniq hcovG
  have hm := side_mass_corner_identity t G k hG hwind hsum
  have hc := outside_count_row r F s hr hmv hC hA
  have h5 : R223o.offMass N t G + 6*(R223o.numCycles (1 : Equiv.Perm (Fin d)) : ℤ) =
      6+∑ i,(3+(k i : ℤ)) := by
    rw [R224.numCycles_one,Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change 2*((R223.sideInterior t G).card : ℤ) + d - (G.card : ℤ)=2 at hc
    linarith
  refine ⟨k,hk,hrow,hmov,hG,fun _ => rfl,?_,hmemG,huniq,hcovG,hplan,?_,hwind,hmass,h5⟩
  · intro i j hj
    have hp : j=prev i := by apply SixNetLower.next_injective; simpa using hj.trans (next_prev i).symm
    simpa only [hp] using hend i
  · intro i hi
    have := (hk i).1
    omega

end Chambers.R231o
