import Chambers.SixNet.Upper.Chain203
import Chambers.SixNet.Upper.Proof204

namespace Chambers.R205
open PC
variable {n c : ℕ} {N : Net n}

/-- The first positive forward link return to the complex's edges is an outgoing boundary dart.
Face-edge closure keeps every skipped sector outside the selected face set. -/
theorem boundary_forward_successor (F : Finset (Tri n)) (E : Finset (Fin n × Fin n))
    (hFE : ∀ f ∈ F, ∀ e ∈ f.dirEdges, e ∈ E)
    (a b : Fin n) (he : (b,a) ∈ dirEdges N.faces) (hE : (b,a) ∈ E)
    (hout : N.faceOf b a ∉ F) :
    ∃ k : ℕ, 0 < k ∧ k ≤ (linkOf N.faces b).length ∧
      (b,(N.succAt b)^[k] a) ∈ E ∧
      N.faceOf ((N.succAt b)^[k] a) b ∉ F ∧
      ∀ j, 0 < j → j < k → (b,(N.succAt b)^[j] a) ∉ E := by
  classical
  have ha := N.mem_linkSupport_iff.mpr he
  have ho := orbit_spec (N.linkSupport_nodup b) ha
    (fun z hz => N.succAt_mem_linkSupport hz)
    (fun z hz u hu => N.exists_iterate_of_reflTransGen ((N.link b).2 z hz u hu))
  have hperiod : (N.succAt b)^[(linkOf N.faces b).length] a = a := by
    simpa only [linkSupport,List.length_map] using ho.1
  have hL : 0 < (linkOf N.faces b).length := lt_of_lt_of_le (by omega) (N.link b).1
  have hex : ∃ k : ℕ, 0 < k ∧ (b,(N.succAt b)^[k] a) ∈ E :=
    ⟨_,hL,by rwa [hperiod]⟩
  let k := Nat.find hex
  obtain ⟨hk,hkE⟩ := Nat.find_spec hex
  have hkL : k ≤ (linkOf N.faces b).length :=
    Nat.find_min' hex ⟨hL,by rwa [hperiod]⟩
  have hskip : ∀ j, 0 < j → j < k → (b,(N.succAt b)^[j] a) ∉ E := by
    intro j hj hjk hjE
    exact Nat.find_min hex hjk ⟨hj,hjE⟩
  have hiter : N.succAt b ((N.succAt b)^[k-1] a) = (N.succAt b)^[k] a := by
    rw [← Function.iterate_succ_apply' (f := N.succAt b),show (k-1).succ = k by omega]
  have hface := N.faceOf_succAt (R182.iterate_neighbour he (k-1))
  have hright : N.faceOf ((N.succAt b)^[k] a) b ∉ F := by
    rw [← hiter,hface]
    by_cases hk1 : k = 1
    · simpa only [hk1,Nat.sub_self,Function.iterate_zero,id_eq] using hout
    · intro hf
      exact hskip (k-1) (by omega) (by omega)
        (hFE _ hf _ (N.faceOf_spec (R182.iterate_neighbour he (k-1))).2)
  exact ⟨k,hk,hkL,hkE,hright,hskip⟩

end Chambers.R205
