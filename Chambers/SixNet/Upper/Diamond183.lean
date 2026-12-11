import Chambers.SixNet.Upper.Residual183

namespace Chambers.R183
open PC
variable {n c : ℕ} {N : Net n}

/-- Every actual corner strip has exactly the two active triangle counts.
The apex may already occur anywhere else on the row; stationary squares have
zero counts. This supplies the signed and cover part of a diamond induction
step, beyond strip admissibility. -/
theorem corner_strip_counts (R : Fin c → Fin n) (i : Fin c) (w : Fin n)
    (hne : next (next i)≠next i) :
    Equiv N (stepTris R (Function.update R (next i) w)
      (fun j => if next j=next i then false else true))
      [(R i,R (next i),w),(R (next i),R (next (next i)),w)] := by
  have hi : i≠next i := by intro h; exact hne (congrArg next h).symm
  let A : Tri n := (R i,R (next i),w)
  let B : Tri n := (R (next i),R (next (next i)),w)
  let e : Fin c → List (Tri n) := fun j =>
    (if j=i then [A] else []) ++ (if j=next i then [B] else [])
  have hl : ∀ j,Equiv N
      (squareTriangles (R j) (R (next j))
        ((Function.update R (next i) w) (next j))
        ((Function.update R (next i) w) j)
        (if next j=next i then false else true)) (e j) := by
    intro j
    by_cases hj : j=i
    · subst j
      simp only [Function.update_self,Function.update_of_ne hi,
        squareTriangles,e,if_neg hi,List.append_nil]
      change Equiv N ([A] ++ [(R i,w,R i)]) [A]
      have hd : Equiv N [(R i,w,R i)] [] := equiv_nil_of_degen (by simp)
      simpa using (PC.Equiv.refl [A]).append hd
    · by_cases hj' : j=next i
      · subst j
        have hn : ¬next (next i)=next i := hne
        simp only [Function.update_self,Function.update_of_ne hne,if_neg hn,
          squareTriangles,if_true,e,if_neg (Ne.symm hi),List.nil_append]
        change Equiv N ([B] ++ [(R (next (next i)),R (next (next i)),w)]) [B]
        have hd : Equiv N [(R (next (next i)),R (next (next i)),w)] [] :=
          equiv_nil_of_degen (by simp)
        simpa using (PC.Equiv.refl [B]).append hd
      · have hk : next j≠next i := fun h => hj (EdgeSweep.scJ_next_inj h)
        simp only [Function.update_of_ne hk,Function.update_of_ne hj',if_neg hk,
          squareTriangles,if_true,e,if_neg hj,if_neg hj',List.nil_append]
        exact equiv_nil_of_degen (by simp)
  have hflat := equiv_stepTris e hl
  have heq : Equiv N ((List.finRange c).flatMap e) ([A]++[B]) := by
    have hh := equiv_flatMap_append (N := N) (List.finRange c)
      (fun j => if j=i then [A] else []) (fun j => if j=next i then [B] else [])
    simpa only [flatMap_single] using hh
  exact hflat.trans heq

/-- A triangle matching one supplied face with sign plus one matches every
other supplied face zero, by face uniqueness from its three vertices. -/
theorem positive_match_indicator {x f : Tri n} (hf : f∈N.faces)
    (hx : faceMatch x f=1) :
    ∀ g∈N.faces,faceMatch x g=(if g=f then 1 else 0) := by
  intro g hg
  by_cases h : g=f
  · simpa [h] using hx
  · rw [if_neg h]
    by_contra hne
    apply h
    exact N.face_eq_of_verts hg hf
      ((Tri.verts_of_faceMatch hne).symm.trans (Tri.verts_of_faceMatch (by omega : faceMatch x f≠0)))

/-- The link-computed diamond consumes two distinct supplied faces, even when
its apex is elsewhere on the old contour. The conclusion identifies their
actual face keys and their complete signed and cover tables. -/
theorem diamond_face_counts (R : Fin c → Fin n) (i : Fin c)
    (hne : next (next i)≠next i)
    (he : (R (next i),R (next (next i)))∈dirEdges N.faces)
    (hs : (N.succAt (R (next i)))^[2] (R (next (next i)))=R i) :
    let v := R (next i)
    let b := R (next (next i))
    let w := N.succAt v b
    let f := N.faceOf v w
    let g := N.faceOf v b
    f∈N.faces ∧ g∈N.faces ∧ f≠g ∧
    ∀ t∈N.faces,
      sgn t (stepTris R (Function.update R (next i) w)
        (fun j => if next j=next i then false else true))=
        (if t=f then 1 else 0)+(if t=g then 1 else 0) ∧
      cov t (stepTris R (Function.update R (next i) w)
        (fun j => if next j=next i then false else true))=
        (if t=f then 1 else 0)+(if t=g then 1 else 0) := by
  dsimp only
  let v := R (next i)
  let b := R (next (next i))
  let w := N.succAt v b
  let f := N.faceOf v w
  let g := N.faceOf v b
  have hw : (v,w)∈dirEdges N.faces := N.succAt_mem he
  have hf : f∈N.faces := (N.faceOf_spec hw).1
  have hg : g∈N.faces := (N.faceOf_spec he).1
  have hfg : f≠g := by
    intro h
    apply N.faceOf_ne_swap hw
    exact h.trans (N.faceOf_succAt he).symm
  have hm₁ : faceMatch (R i,v,w) f=1 := by
    have hh := R182.link_face_match hw
    have heq : N.succAt v w=R i := hs
    rw [heq] at hh
    rw [faceMatch_rot] at hh
    exact hh
  have hm₂ : faceMatch (v,b,w) g=1 := R182.link_face_match he
  have h₁ := positive_match_indicator hf hm₁
  have h₂ := positive_match_indicator hg hm₂
  refine ⟨hf,hg,hfg,fun t ht => ?_⟩
  have hh := corner_strip_counts (N := N) R i w hne t ht
  rw [hh.1,hh.2]
  have h₁' : faceMatch (R i,R (next i),w) t=(if t=f then 1 else 0) := h₁ t ht
  have h₂' : faceMatch (R (next i),R (next (next i)),w) t=(if t=g then 1 else 0) := h₂ t ht
  simp only [sgn,cov,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    List.filter_cons,List.filter_nil]
  rw [h₁',h₂']
  split_ifs <;> norm_num at *
end Chambers.R183
