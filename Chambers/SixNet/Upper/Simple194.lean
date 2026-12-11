import Chambers.SixNet.Upper.Balance186
import Chambers.Examples.Nets
import Chambers.SixNet.Upper.Diamond183
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Chambers.SixNet.Upper.Patch191
import Chambers.SixNet.Upper.Peel186
import Chambers.SixNet.Upper.Peel188
import Chambers.SixNet.Upper.Peel191
import Chambers.SixNet.Upper.Step188

namespace Chambers.R194

variable {n c : ℕ} {N : Net n}

/-- Symmetric reachability through non-support edges of the given row. -/
theorem region_symm (R : Fin c → Fin n) {f g : Tri n}
    (h : Relation.ReflTransGen (N.RegionAdj R) f g) :
    Relation.ReflTransGen (N.RegionAdj R) g f := by
  apply Relation.ReflTransGen.symmetric _ h
  rintro f g ⟨hf,hg,⟨a,b⟩,ha,hb,hn⟩
  exact ⟨hg,hf,(b,a),hb,ha,fun hh => hn ((R185.supp_symm R a b).mpr hh)⟩

/-- Iterating the cyclic successor by a natural number reaches any slot. -/
theorem next_reaches (i j : Fin c) : ∃ k : ℕ, next^[k] i=j := by
  have hc : 0<c := Nat.zero_lt_of_lt i.isLt
  have hv : ∀ k : ℕ, (next^[k] i).val=(i.val+k)%c := by
    intro k
    induction k with
    | zero => simp [Nat.mod_eq_of_lt i.isLt]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change (((next^[k] i).val+1)%c)=_
      rw [ih,Nat.mod_add_mod]
      congr 1
  refine ⟨j.val+c-i.val,Fin.ext ?_⟩
  rw [hv,show i.val+(j.val+c-i.val)=j.val+c by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt j.isLt]

end Chambers.R194

namespace Chambers.R194

variable {n c : ℕ} {N : Net n}

/-- Faces connected within one support region have identical reachable face sets. -/
theorem regionFaces_eq_of_reach (R : Fin c → Fin n) {f g : Tri n}
    (h : Relation.ReflTransGen (N.RegionAdj R) f g) :
    R188.regionFaces N R f=R188.regionFaces N R g := by
  classical
  ext t
  simp only [R188.regionFaces,Finset.mem_filter]
  exact and_congr_right (fun _ => ⟨fun ht => (region_symm R h).trans ht,fun ht => h.trans ht⟩)

/-- The chain coordinate is forward traversal count minus reverse traversal count. -/
theorem chain_counts (R : Fin c → Fin n) (a b : Fin n) :
    Net.walkChain R (a,b)=
      ((Finset.univ.filter fun i => R i=a ∧ R (next i)=b).card : ℤ) -
      ((Finset.univ.filter fun i => R i=b ∧ R (next i)=a).card : ℤ) := by
  classical
  simp [Net.walkChain,edgeVec,Prod.mk.injEq,Finset.sum_sub_distrib,Finset.sum_boole,eq_comm,and_comm]

end Chambers.R194
