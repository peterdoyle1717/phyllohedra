import Chambers.SixNet.Upper.Runs224

namespace Chambers.R224
open PC Classical
open R223 (prev next_prev prev_next)
variable {n c d : ℕ} {N : Net n}

/-- Any inside run data with first outside endpoints cover every inside corner. -/
theorem first_inside_cover (r : Fin c → Fin n) (F : Finset (Tri n)) (s : Fin d → Fin n)
    (hr : N.IsRow r) (hC : R203.ContourData N r F) (hA : R205.ActualContour N r F s)
    (k : Fin d → ℕ)
    (hout : ∀ i, N.faceOf (s i) ((N.succAt (s i))^[k i] (s (next i))) ∉ F)
    (v z : Fin n) (he : (v,z) ∈ dirEdges N.faces) (hv : ∃ i, s i = v) (hf : N.faceOf v z ∈ F) :
    ∃ i t, t < k i ∧ s i = v ∧ (N.succAt v)^[t] (s (next i)) = z := by
  obtain ⟨i0,hi0⟩ := hv
  have hd := R205.dart_of_count hA.1 i0
  have he0 := R205.suppEdge_dir hr hd.1
  rw [hi0] at he0
  let D := (linkOf N.faces v).length
  have hD : 3 ≤ D := (N.link v).1
  let a0 := (N.succAt v)^[D-1] (s (next i0))
  have hea0 := R182.iterate_neighbour he0 (D-1)
  have hsucc0 : N.succAt v a0 = s (next i0) := by
    rw [← Function.iterate_succ_apply' (N.succAt v) (D-1) (s (next i0)),
      show (D-1).succ=D by omega]
    exact R206.link_period he0
  have hface0 := N.faceOf_succAt hea0
  change N.faceOf (N.succAt v a0) v = N.faceOf v a0 at hface0
  rw [hsucc0] at hface0
  have ha0 : N.faceOf v a0 ∉ F := by rw [← hface0,← hi0]; exact hd.2
  have ho := orbit_spec (N.linkSupport_nodup v) (N.mem_linkSupport_iff.mpr hea0)
    (fun z hz => N.succAt_mem_linkSupport hz)
    (fun z hz w hw => N.exists_iterate_of_reflTransGen ((N.link v).2 z hz w hw))
  obtain ⟨m,hm,hmz⟩ := ho.2.2 z (N.mem_linkSupport_iff.mpr he)
  obtain ⟨l,hl,hla,hskip⟩ := R222.last_selected (N.succAt v) (fun x => N.faceOf v x ∉ F) a0 ha0 m
  have hlm : l < m := by
    by_contra hn
    have hle : l=m := by omega
    rw [hle,hmz] at hla
    exact hla hf
  let a := (N.succAt v)^[l+1] a0
  have hea := R182.iterate_neighbour hea0 (l+1)
  have hright : N.faceOf a v ∉ F := by
    have hh := N.faceOf_succAt (R182.iterate_neighbour hea0 l)
    rw [← Function.iterate_succ_apply' (N.succAt v) l a0] at hh
    exact hh.symm ▸ hla
  have hfirst : N.faceOf v a ∈ F := by
    by_contra hn
    exact hskip (l+1) (by omega) (by omega) hn
  have hsupp := R206.supp_of_frontier hC.2.2.1 hea hfirst hright
  have hda : R205.ContourDart N r F v a := ⟨hsupp,hright⟩
  obtain ⟨i,hiv,hia⟩ := R205.exists_of_dart hA.1 hda
  have hrun : ∀ t, t ≤ m-l-1 → N.faceOf v ((N.succAt v)^[t] a) ∈ F := by
    intro t ht
    have heq : (N.succAt v)^[t] a = (N.succAt v)^[t+(l+1)] a0 :=
      (Function.iterate_add_apply _ _ _ _).symm
    rw [heq]
    by_contra hn
    exact hskip (t+(l+1)) (by omega) (by omega) hn
  have ht : m-l-1 < k i := by
    by_contra hn
    have hmem := hrun (k i) (by omega)
    have hnot := hout i
    rw [hiv,hia] at hnot
    exact hnot hmem
  refine ⟨i,m-l-1,ht,hiv,?_⟩
  rw [hia]
  change (N.succAt v)^[m-l-1] ((N.succAt v)^[l+1] a0) = z
  rw [← Function.iterate_add_apply,show m-l-1+(l+1)=m by omega]
  exact hmz

end Chambers.R224
