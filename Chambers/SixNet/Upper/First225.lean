import Chambers.SixNet.Upper.Count225
import Chambers.SixNet.Upper.Occupied224o

namespace Chambers.R225
open Classical PC
open R223 (prev next_prev prev_next)
variable {n c d : ℕ} {N : Net n}

/-- The two side-interior sets and the visited labels partition all supplied vertices. -/
theorem side_interiors_card (s : Fin d → Fin n) (F : Finset (Tri n))
    (hF : ∀ f ∈ F, f ∈ N.faces) (hs : N.IsRow s)
    (hw : N.IsWinding s (fun f => if f∈F then 1 else 0)) :
    (R223.sideInterior s F).card +
      (R223.sideInterior (s ∘ Fin.rev) (N.faces.toFinset \ F)).card +
      (Finset.univ.image s).card = n := by
  let G := N.faces.toFinset \ F
  have hG : ∀ f ∈ G, f ∈ N.faces := fun f hf => List.mem_toFinset.mp (Finset.mem_sdiff.mp hf).1
  have hi := R223.sideInterior_eq_bucket s F (fun f hf => List.mem_toFinset.mpr (hF f hf)) hw
  have ho := R223.sideInterior_eq_bucket (s ∘ Fin.rev) G
    (fun f hf => List.mem_toFinset.mpr (hG f hf)) (R223.winding_complement_rev s F hs hw)
  have ho' : R223.sideInterior (s ∘ Fin.rev) G = N.levelSet s (fun f => if f∈F then 1 else 0) 0 := by
    rw [ho]
    ext v
    simp only [Net.levelSet,Finset.mem_filter,Finset.mem_univ,true_and]
    have hr : (∀ i,(s ∘ Fin.rev) i ≠ v) ↔ ∀ i,s i ≠ v :=
      ⟨fun h i => by simpa using h (Fin.rev i),fun h i => h (Fin.rev i)⟩
    rw [hr]
    apply and_congr_right
    intro _
    apply forall_congr'; intro f
    apply forall_congr'; intro hf
    apply forall_congr'; intro _
    simp only [G,Finset.mem_sdiff,List.mem_toFinset,hf,true_and]
    by_cases h : f ∈ F <;> simp [h]
  obtain ⟨hd,hu⟩ := R186.two_level_partition s (fun f => if f∈F then 1 else 0) hw 1 0
    (by norm_num) (fun f _ => by dsimp only; split_ifs <;> simp)
  have hc := congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint hd,Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ,Fintype.card_fin] at hc
  rw [hi,ho']
  have hb : (Finset.univ.image s).card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ (Finset.univ.image s))
  omega

/-- The complementary copied count follows from the inside count and sphere Euler. -/
theorem outside_count_of_inside (hI : R224.FirstInsideCountTarget N)
    (r : Fin c → Fin n) (F : Finset (Tri n)) (s : Fin d → Fin n)
    (hb : N.Balanced r) (hC : R203.ContourData N r F) (hA : R205.ActualContour N r F s) :
    2*((R223.sideInterior (s ∘ Fin.rev) (N.faces.toFinset \ F)).card : ℤ) + d -
      ((N.faces.toFinset \ F).card : ℤ) = 2 := by
  obtain ⟨hs,-,-,-,hCs,-,-⟩ := R205.dartCounts_facts hb.1 (R205.exists_move_of_balanced hb) hC hA.1
  have hp := side_interiors_card s F hC.1 hs hCs.2.2.1
  have hi := hI r F s hb hC hA
  have hf : (N.faces.toFinset \ F).card + F.card = N.faces.length := by
    rw [Finset.card_sdiff_add_card_eq_card (by intro f hf; exact List.mem_toFinset.mpr (hC.1 f hf)),
      List.toFinset_card_of_nodup N.nodup_faces]
  have ht := N.faces_add_four
  omega

/-- Any admissible initial inside runs obey GB once Euler and their cycle count are supplied. -/
theorem inside_GB (hI : R224.FirstInsideCountTarget N) (hCycles : R224.FirstInsideCyclesTarget N)
    (r : Fin c → Fin n) (F : Finset (Tri n)) (s : Fin d → Fin n)
    (hb : N.Balanced r) (hC : R203.ContourData N r F) (hA : R205.ActualContour N r F s)
    (k : Fin d → ℕ) (σ : Equiv.Perm (Fin d))
    (hk : ∀ i,k i < (linkOf N.faces (s i)).length)
    (hmem : ∀ i t,t<k i → N.faceOf (s i) ((N.succAt (s i))^[t] (s (next i)))∈F)
    (hout : ∀ i,N.faceOf (s i) ((N.succAt (s i))^[k i] (s (next i)))∉F)
    (hlabel : ∀ i,s (σ i)=s i)
    (hend : ∀ i,(N.succAt (s i))^[k i] (s (next i))=s (prev (σ i)))
    (huniq : ∀ i j a b,a<k i → b<k j → s i=s j →
      (N.succAt (s i))^[a] (s (next i))=(N.succAt (s j))^[b] (s (next j)) → i=j ∧ a=b) :
    R223o.offMass N s F + 6*(R223o.numCycles σ : ℤ) = 6+∑ i,(3+(k i : ℤ)) := by
  obtain ⟨hs,-,-,-,hCs,-,-⟩ := R205.dartCounts_facts hb.1 (R205.exists_move_of_balanced hb) hC hA.1
  have hc := R224.first_inside_cover r F s hb.1 hC hA k hout
  have hsum := atlas_corner_sum s F k hs hA.1.1 hC.1 hmem huniq hc
  have hm := side_mass_corner_identity s F k hC.1 hCs.2.2.1 hsum
  have hn := hCycles r F s hb.1 hC hA k σ hk hmem hout hlabel hend
  have hi := hI r F s hb hC hA
  rw [hn,Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

/-- The full first inside state, reduced to precisely Euler one and the endpoint cycle count. -/
theorem first_inside_of_euler_cycles (hE : R224.ContourEulerTarget N)
    (hCycles : R224.FirstInsideCyclesTarget N) : R224.FirstInsideTarget N := by
  intro c d r F s hb hC hA
  obtain ⟨k,σ,hk,hmem,hout,hlabel,hend,huniq⟩ := R224.first_inside_permutation r F s hb.1 hC hA
  obtain ⟨hrow,-,-,-,hCs,-,-⟩ := R205.dartCounts_facts hb.1 (R205.exists_move_of_balanced hb) hC hA.1
  have hmov := hA.1.1
  have hcover := R224.first_inside_cover r F s hb.1 hC hA k hout
  have hplan : ∀ i t,0<t → t<k i → ∀ j,s j=s i →
      (N.succAt (s i))^[t] (s (next i))≠s (next j) ∧
      ∀ j',next j'=j → (N.succAt (s i))^[t] (s (next i))≠s j' := by
    intro i t ht htk j hv
    have hn := R224.first_inside_inner_not_support r F s hb.1 hC hA k hmem i t ht htk
    constructor
    · intro hz
      have hh := (R205.dart_of_count hA.1 j).1
      rw [hv,← hz] at hh
      exact hn hh
    · intro j' hj' hz
      have hh := (R185.supp_symm r _ _).mp (R205.dart_of_count hA.1 j').1
      rw [hj',hv,← hz] at hh
      exact hn hh
  have hinv : ∀ i,k i=0 → ∀ j,next j=σ i → k j=0 ∧ ∀ j',next j'=σ j → j'=i := by
    intro i hi j hj
    have hp : j=prev (σ i) := by apply SixNetLower.next_injective; rw [hj,next_prev]
    have hfwd : s (next i)=s j := by simpa only [hi,Function.iterate_zero,Function.id_def,← hp] using hend i
    have hback : s (next j)=s i := by rw [hj,hlabel]
    have hj0 : k j=0 := by
      by_contra hn
      have hh := hmem j 0 (by omega)
      simp only [Function.iterate_zero,Function.id_def] at hh
      rw [← hfwd,hback] at hh
      exact (R205.dart_of_count hA.1 i).2 hh
    refine ⟨hj0,?_⟩
    intro j' hj'
    have hp' : j'=prev (σ j) := by apply SixNetLower.next_injective; rw [hj',next_prev]
    have hh := hend j
    rw [hj0] at hh
    change s (next j)=s (prev (σ j)) at hh
    rw [← hp'] at hh
    exact R222.actual_pair_injective r F s hA (Prod.ext (hh.symm.trans hback)
      (by change s (next j')=s (next i); rw [hj',hlabel,← hfwd]))
  have hmass : R223o.offMass N s F ≤ 6 := by
    rw [R224.offMass_eq_sideMass _ _ hC.1]
    exact R223.first_inside_mass r F s hb hC hA
  refine ⟨σ,k,hrow,hmov,hC.1,hlabel,?_,hmem,huniq,hcover,hplan,hinv,hCs.2.2.1,hmass,?_⟩
  · intro i j hj
    have hp : j=prev (σ i) := by apply SixNetLower.next_injective; rw [hj,next_prev]
    simpa only [hp] using hend i
  · exact inside_GB (first_inside_count_of_euler hE) hCycles r F s hb hC hA k σ hk hmem hout hlabel hend huniq

/-- The full outside state needs Euler one only; its permutation remains the identity. -/
theorem first_outside_of_euler (hE : R224.ContourEulerTarget N) : R224.FirstOutsideTarget N := by
  intro c d r F s hb hC hA
  let t := s ∘ Fin.rev
  let G := N.faces.toFinset \ F
  have hG : ∀ f ∈ G,f ∈ N.faces := fun f hf => List.mem_toFinset.mp (Finset.mem_sdiff.mp hf).1
  obtain ⟨hs,-,-,-,hCs,-,-⟩ := R205.dartCounts_facts hb.1 (R205.exists_move_of_balanced hb) hC hA.1
  have hrow := R205.isRow_rev hs
  have hmov : ∀ i,t i≠t (next i) := by
    intro i hh
    apply hA.1.1 (Fin.rev (next i))
    simpa only [t,Function.comp_apply,R205.next_rev_next] using hh.symm
  obtain ⟨k,hk,hend,hcover,hmem⟩ := R223.first_outside_atlas r F s hb.1 hC hA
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
    exact R223.first_outside_mass r F s hb hC hA
  have hsum := atlas_corner_sum t G k hrow hmov hG hmemG huniq hcovG
  have hm := side_mass_corner_identity t G k hG hwind hsum
  have hc := outside_count_of_inside (first_inside_count_of_euler hE) r F s hb hC hA
  have h5 : R223o.offMass N t G + 6*(R223o.numCycles (1 : Equiv.Perm (Fin d)) : ℤ) =
      6+∑ i,(3+(k i : ℤ)) := by
    rw [R224.numCycles_one,Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change 2*((R223.sideInterior t G).card : ℤ) + d - (G.card : ℤ)=2 at hc
    linarith
  refine ⟨k,hrow,hmov,hG,fun _ => rfl,?_,hmemG,huniq,hcovG,hplan,?_,hwind,hmass,h5⟩
  · intro i j hj
    have hp : j=prev i := by apply SixNetLower.next_injective; simpa using hj.trans (next_prev i).symm
    simpa only [hp] using hend i
  · intro i hi
    have := (hk i).1
    omega

/-- These two remaining initial-contour targets imply exactly the FirstStates used in the assembly. -/
theorem firstStates_of_euler_cycles (hE : R224.ContourEulerTarget N)
    (hCycles : R224.FirstInsideCyclesTarget N) : R224o.FirstStates N := by
  intro _ c d r F s hb _ hC hA
  have hbal := (R205.dartCounts_facts hb.1 (R205.exists_move_of_balanced hb) hC hA.1).2.2.2.2.2.2 hb
  obtain ⟨i,_⟩ := R205.exists_move_of_balanced hbal
  refine ⟨Nat.zero_lt_of_lt i.isLt,first_inside_of_euler_cycles hE hCycles r F s hb hC hA,?_⟩
  obtain ⟨k,hk⟩ := first_outside_of_euler hE r F s hb hC hA
  exact ⟨1,k,hk⟩
end Chambers.R225
