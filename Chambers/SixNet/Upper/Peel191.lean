import Chambers.SixNet.Upper.Patch191
import Chambers.SixNet.Upper.Peel188

namespace Chambers.R191
open PC
variable {n c : ℕ} {N : Net n}

/-- An actual one-face corner peel removes exactly its supplied face, with
positive signed and unsigned count one, a residual indicator winding and
an exact one-face decrease. A contraction of this exact residual composes
to a contraction of F at the same slots. -/
theorem ear_peel_exact_one (R : Fin c → Fin n) (i : Fin c)
    (hr : N.IsRow R) (hne : next (next i)≠next i)
    (he : (R (next i),R (next (next i)))∈dirEdges N.faces)
    (hs : N.succAt (R (next i)) (R (next (next i)))=R i)
    (F : Finset (Tri n))
    (hQ : N.IsWinding R (fun f => if f∈F then 1 else 0))
    (hf : N.faceOf (R (next i)) (R (next (next i)))∈F) :
    let f := N.faceOf (R (next i)) (R (next (next i)))
    let S := Function.update R (next i) (R (next (next i)))
    let dg := fun j => if next j=next i then false else true
    GStep N R S dg ∧ (F.erase f).card+1=F.card ∧
      N.IsWinding S (fun t => if t∈F.erase f then 1 else 0) ∧
      (∀ t∈N.faces,sgn t (stepTris R S dg)=(if t=f then 1 else 0) ∧
        cov t (stepTris R S dg)=(if t=f then 1 else 0)) ∧
      ∀ a,R188.Peels N (F.erase f) S a → R188.Peels N F R a := by
  classical
  dsimp only
  let v := R (next i)
  let b := R (next (next i))
  let f := N.faceOf v b
  let S := Function.update R (next i) b
  let dg : Fin c → Bool := fun j => if next j=next i then false else true
  have hf' : f∈F := hf
  have hfm : faceMatch (R i,v,b) f=1 := by
    have hh := R182.link_face_match he
    rw [hs] at hh
    change faceMatch (v,b,R i) f=1 at hh
    exact (PC.faceMatch_rot (R i) v b f).symm.trans hh
  have hface : f∈N.faces := (N.faceOf_spec he).1
  have hspan : N.Spans (R i) v b := Or.inr (Or.inr (Or.inr ⟨f,hface,by rw [hfm]; decide⟩))
  have hst : GStep N R S dg := R182.corner_strip R i b hr hne hspan
    (Or.inr (Or.inl ⟨rfl,near_symm (hr (next i))⟩))
  have hcnt : ∀ t∈N.faces,sgn t (stepTris R S dg)=(if t=f then 1 else 0) ∧
      cov t (stepTris R S dg)=(if t=f then 1 else 0) := by
    intro t ht
    have hc := R183.corner_strip_counts (N := N) R i b hne t ht
    have hm := R183.positive_match_indicator hface hfm t ht
    have hz := PC.faceMatch_degen ht (Or.inr (Or.inl rfl) : v=b ∨ b=b ∨ b=v)
    rw [hc.1,hc.2]
    change sgn t [(R i,v,b),(v,b,b)]=_ ∧ cov t [(R i,v,b),(v,b,b)]=_
    simp only [sgn,cov,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      List.filter_cons,List.filter_nil,hm,hz]
    split_ifs <;> norm_num at *
  have hw : N.IsWinding S (fun t => if t∈F.erase f then 1 else 0) := by
    apply R183.winding_congr_on_faces (R183.strip_residual_winding hst hQ)
    intro t ht
    change (if t∈F then (1 : ℤ) else 0)-sgn t (stepTris R S dg)=_
    rw [(hcnt t ht).1]
    by_cases htf : t=f
    · subst t; simp [hf']
    · simp [htf]
  refine ⟨hst,Finset.card_erase_add_one hf,hw,hcnt,?_⟩
  intro a ih
  have hh : ∀ t∈N.faces,sgn t (stepTris R S dg)=(if t∈({f} : Finset (Tri n)) then 1 else 0) ∧
      cov t (stepTris R S dg)=(if t∈({f} : Finset (Tri n)) then 1 else 0) := by
    simpa only [Finset.mem_singleton] using hcnt
  apply R186.peel_cons F {f} (by simpa only [Finset.singleton_subset_iff] using hf) hst hh
  simpa only [Finset.sdiff_singleton_eq_erase] using ih

end Chambers.R191
