import Chambers.SixNet.Upper.Diamond183

namespace Chambers.R183
open PC
variable {n c : ℕ} {N : Net n}

/-- Changing a potential away from the supplied face list does not change its
winding equations. -/
theorem winding_congr_on_faces {R : Fin c → Fin n} {Q P : Tri n → ℤ}
    (hQ : N.IsWinding R Q) (h : ∀ f∈N.faces,Q f=P f) : N.IsWinding R P := by
  intro e
  calc
    _ = ∑ f∈N.faces.toFinset,Q f*f.bdry e := Finset.sum_congr rfl
      (fun f hf => by rw [h f (List.mem_toFinset.mp hf)])
    _ = _ := hQ e

/-- One fan-two diamond, including a visited apex: compute its row, both
supplied faces, face-once counts, and the residual finite face set. The
residual potential is precisely the indicator of the set with those two
faces erased, and its face count strictly decreases. Contour orbit and
incidence preservation are separate from this algebraic induction step. -/
theorem diamond_residual (R : Fin c → Fin n) (i : Fin c)
    (hr : N.IsRow R) (hne : next (next i)≠next i)
    (he : (R (next i),R (next (next i)))∈dirEdges N.faces)
    (hs : (N.succAt (R (next i)))^[2] (R (next (next i)))=R i)
    (F : Finset (Tri n))
    (hQ : N.IsWinding R (fun t => if t∈F then 1 else 0))
    (hf : N.faceOf (R (next i)) (N.succAt (R (next i)) (R (next (next i))))∈F)
    (hg : N.faceOf (R (next i)) (R (next (next i)))∈F) :
    let w := N.succAt (R (next i)) (R (next (next i)))
    let f := N.faceOf (R (next i)) w
    let g := N.faceOf (R (next i)) (R (next (next i)))
    let R' := Function.update R (next i) w
    let dg := fun j => if next j=next i then false else true
    GStep N R R' dg ∧
    N.IsWinding R' (fun t => if t∈(F.erase f).erase g then 1 else 0) ∧
    ((F.erase f).erase g).card<F.card ∧
    ∀ t∈N.faces,
      sgn t (stepTris R R' dg)=(if t∈({f,g} : Finset (Tri n)) then 1 else 0) ∧
      cov t (stepTris R R' dg)=(if t∈({f,g} : Finset (Tri n)) then 1 else 0) := by
  dsimp only
  let w := N.succAt (R (next i)) (R (next (next i)))
  let f := N.faceOf (R (next i)) w
  let g := N.faceOf (R (next i)) (R (next (next i)))
  let R' := Function.update R (next i) w
  let dg : Fin c → Bool := fun j => if next j=next i then false else true
  change GStep N R R' dg ∧
    N.IsWinding R' (fun t => if t∈(F.erase f).erase g then 1 else 0) ∧
    ((F.erase f).erase g).card<F.card ∧
    ∀ t∈N.faces,
      sgn t (stepTris R R' dg)=(if t∈({f,g} : Finset (Tri n)) then 1 else 0) ∧
      cov t (stepTris R R' dg)=(if t∈({f,g} : Finset (Tri n)) then 1 else 0)
  have hf' : f∈F := hf
  have hg' : g∈F := hg
  have hst : GStep N R R' dg := R182.diamond_from_link R i hr hne he hs
  obtain ⟨_,_,hnefg,hcnt⟩ := diamond_face_counts R i hne he hs
  have hcnt' : ∀ t∈N.faces,
      sgn t (stepTris R R' dg)=(if t=f then 1 else 0)+(if t=g then 1 else 0) ∧
      cov t (stepTris R R' dg)=(if t=f then 1 else 0)+(if t=g then 1 else 0) := hcnt
  have hfg : f≠g := hnefg
  have hwind := strip_residual_winding hst hQ
  have hw : N.IsWinding R' (fun t => if t∈(F.erase f).erase g then 1 else 0) := by
    apply winding_congr_on_faces hwind
    intro t ht
    change (if t∈F then (1 : ℤ) else 0)-sgn t (stepTris R R' dg)=_
    rw [(hcnt' t ht).1]
    by_cases htf : t=f
    · subst t
      simp [hf',hfg]
    · by_cases htg : t=g
      · subst t
        simp [hg',Ne.symm hfg]
      · simp [htf,htg]
  have hc₁ := Finset.card_erase_add_one hf'
  have hc₂ := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨Ne.symm hfg,hg'⟩)
  refine ⟨hst,hw,by omega,fun t ht => ?_⟩
  obtain ⟨hsg,hcv⟩ := hcnt' t ht
  rw [hsg,hcv]
  by_cases htf : t=f
  · subst t
    simp [hfg]
  · by_cases htg : t=g
    · subst t
      simp [Ne.symm hfg]
    · simp [htf,htg]
end Chambers.R183
