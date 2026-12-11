import Chambers.SixNet.Upper.Glue207
import Chambers.SixNet.Upper.Length208
import Chambers.SixNet.Upper.List206
import Mathlib.Data.List.ChainOfFn
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Topology.LocallyFinite
import Chambers.SixNet.Upper.Proof206
import Chambers.SixNet.Upper.Winding209

namespace Chambers.R220
open PC R205 R206 Classical
variable {n c d : ℕ} {N : Net n}

/-- A subrow of the old support has constant winding throughout the old exterior. -/
theorem subrow_exterior_constant (R : Fin c → Fin n) (F : Finset (Tri n))
    (hC : R203.ContourData N R F) (S : Fin d → Fin n)
    (hsub : ∀ a b,Net.SuppEdge S a b → Net.SuppEdge R a b)
    (P : Tri n → ℤ) (hP : N.IsWinding S P)
    (f g : Tri n) (hf : f∈N.faces) (hg : g∈N.faces)
    (hfF : f∉F) (hgF : g∉F) : P f=P g := by
  apply R184.winding_region hP
  apply Relation.ReflTransGen.mono ?_ (hC.2.2.2.1 f hf g hg hfF hgF)
  rintro a b ⟨ha,hb,e,he,he',hn⟩
  exact ⟨ha,hb,e,he,he',fun hs => hn (hsub _ _ hs)⟩

/-- Each seed dart gives an actual closed orbit row, without assuming that it contains every dart.
Pairs are distinct, the seed is its first pair, and its image is exactly the seed orbit. -/
theorem dart_orbit_row (R : Fin c → Fin n) (F : Finset (Tri n))
    (hR : N.IsRow R) (hC : R203.ContourData N R F) (e : Dart N R F) :
    ∃ k,∃ S : Fin k → Fin n,0<k ∧ N.IsRow S ∧
      (∀ i,ContourDart N R F (S i) (S (next i))) ∧
      Function.Injective (fun i => (S i,S (next i))) ∧
      (∀ i,S (next (next i))=contourSucc N R (S i) (S (next i))) ∧
      (∀ a b,(∃ i,S i=a ∧ S (next i)=b) ↔
        ∃ j,((dartSucc hR hC)^[j] e).val=(a,b)) := by
  let f := dartSucc hR hC
  let k := Function.minimalPeriod f e
  have hkp : 0<k := Function.minimalPeriod_pos_of_mem_periodicPts
    ((dartSucc_bijective hR hC).1.mem_periodicPts e)
  let T : Fin k → Dart N R F := fun i => f^[i.val] e
  have hnext : ∀ i,T (next i)=f (T i) := by
    intro i
    change f^[(i.val+1)%k] e=f (f^[i.val] e)
    by_cases hi : i.val+1<k
    · rw [Nat.mod_eq_of_lt hi,Function.iterate_succ_apply']
    · have he : i.val+1=k := by omega
      rw [he,Nat.mod_self]
      rw [← Function.iterate_succ_apply' (f := f),show i.val.succ=k by omega]
      exact (Function.iterate_minimalPeriod (f := f) (x := e)).symm
  have hTi : Function.Injective T := by
    intro i j h
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt h)
  let S : Fin k → Fin n := fun i => (T i).val.1
  have hp : ∀ i,(S i,S (next i))=(T i).val := by
    intro i
    change ((T i).val.1,(T (next i)).val.1)=(T i).val
    rw [hnext]
    rfl
  have hd : ∀ i,ContourDart N R F (S i) (S (next i)) := by
    intro i
    have ht := (T i).property
    change ContourDart N R F (S i,S (next i)).1 (S i,S (next i)).2
    rw [hp]
    exact ht
  refine ⟨k,S,hkp,fun i => Or.inr (suppEdge_dir hR (hd i).1),hd,?_,?_,?_⟩
  · intro i j hij
    apply hTi
    exact Subtype.ext ((hp i).symm.trans (hij.trans (hp j)))
  · intro i
    have hh := congrArg (fun z : Dart N R F => z.val.2) (hnext i)
    change (T (next i)).val.2=contourSucc N R (T i).val.1 (T i).val.2 at hh
    have hi1 := congrArg Prod.fst (hp i)
    have hi2 := congrArg Prod.snd (hp i)
    have hj2 := congrArg Prod.snd (hp (next i))
    exact hj2.trans (hh.trans (by rw [← hi1,← hi2]))
  · intro a b
    constructor
    · rintro ⟨i,hi,hj⟩
      exact ⟨i.val,(hp i).symm.trans (Prod.ext hi hj)⟩
    · rintro ⟨j,hj⟩
      let i : Fin k := ⟨j%k,Nat.mod_lt _ hkp⟩
      have he : (T i).val=(a,b) := by
        change (f^[j%k] e).val=(a,b)
        rw [Function.iterate_mod_minimalPeriod_eq]
        exact hj
      exact ⟨i,Prod.mk.inj ((hp i).trans he)⟩

/-- For a closed subrow made of contour darts, the normalized inside potential at
any frontier edge is exactly that edge's forward traversal count. -/
theorem frontier_subrow_difference (R : Fin c → Fin n) (F : Finset (Tri n))
    (hC : R203.ContourData N R F) (S : Fin d → Fin n)
    (hd : ∀ i,ContourDart N R F (S i) (S (next i)))
    (P : Tri n → ℤ) (hP : N.IsWinding S P)
    (g : Tri n) (hg : g∈N.faces) (hgF : g∉F)
    (a b : Fin n) (he : (a,b)∈dirEdges N.faces)
    (hin : N.faceOf a b∈F) (hout : N.faceOf b a∉F) :
    P (N.faceOf a b)-P g=
      ((Finset.univ.filter fun i => S i=a ∧ S (next i)=b).card:ℤ) := by
  have hsub : ∀ x y,Net.SuppEdge S x y → Net.SuppEdge R x y := by
    rintro x y ⟨i,_,⟨h1,h2⟩ | ⟨h2,h1⟩⟩
    · simpa only [h1,h2] using (hd i).1
    · exact (R185.supp_symm R y x).mp (by simpa only [h1,h2] using (hd i).1)
  have hright := subrow_exterior_constant R F hC S hsub P hP
    (N.faceOf b a) g (N.faceOf_spec (N.dirEdges_symm _ he)).1 hg hout hgF
  have hzero : (Finset.univ.filter fun i => S i=b ∧ S (next i)=a).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hb,ha⟩ := (Finset.mem_filter.mp hi).2
    exact (hd i).2 (by simpa only [hb,ha] using hin)
  have h := R180.winding_differences hP he
  rw [hright,R194.chain_counts,hzero,Nat.cast_zero,sub_zero] at h
  exact h

end Chambers.R220
