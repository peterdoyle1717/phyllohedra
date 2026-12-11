import Chambers.Hex.Lower.StarRowsSol244
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R244Sol
open Lat R237 R238 R239 R240Sol R242Sol R242O R243O R243Sol
variable {n : ℕ} {N : Net n}

theorem two_to_one_zero {d : ℕ} {f F : Tri n} (hf : f∈N.faces) (hF : F∈N.faces)
    (a b : Fin n) (ha : Corner F a) (hb : Corner F b) :
    Relation.ReflTransGen (ZStep N d f) [a,b] [a] := by
  refine .head (.pause [] [b] a) ?_
  refine .head (.rot _ 1) ?_
  change Relation.ReflTransGen (ZStep N d f) [a,b,a] [a]
  have hl : loopLen [a,a,a]≤d := by simp [loopLen,cyc]
  refine .head (.change a b a a [] ⟨F,hF,ha,hb,ha⟩ ⟨F,hF,hb,ha,ha⟩ hl ?_) ?_
  · simp [fm_zero hf]
  refine .head (.unpause [] [a] a) ?_
  exact .single (.unpause [] [] a)

theorem cancel_front_qjoin {c d : ℕ} (hd : 0<d) (hcd : c≤d)
    (L L' : CarriedLoop N c) (p q0 : Cross n) (B : List (Cross n)) (a b : Fin n) (EB : List (Fin n))
    (hret : IsRet p q0) (hX : L.X=p::q0::B) (hX' : L'.X=B)
    (hE : L.E=a::b::EB) (hE' : L'.E=EB) (lam : Fin n→ℤ) (hp : IsPot N L.X lam) :
    QJoin d L L' lam lam := by
  have hB : Carried B EB := by simpa only [hX',hE'] using L'.ends
  have hS : Carried [p,q0] [a,b] := by
    have hh := L.ends
    rw [hX,hE] at hh
    cases hh with
    | cons ha hh => cases hh with
      | cons hb _ => exact .cons ha (.cons hb .nil)
  have hs : ∀ t∈[p,q0], p.e.1=t.e.1 ∨ p.e.1=t.e.2 := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · exact Or.inl rfl
    · right; rw [hret]; rfl
  obtain ⟨f,hf,hoff⟩ := exists_face_off N p.e.1
  have hp' : IsPot N L'.X lam := by
    rw [hX']
    apply isPot_red (Relation.ReflTransGen.single (RedStep.cancel p q0 B hret))
    simpa only [hX] using hp
  have hcal : q L lam f=q L' lam f := by
    have hrot := H_rotate (N:=N) L.ends 2 f f.1
    rw [hX,hE] at hrot
    change H N (([p,q0]++B).rotate [p,q0].length) (([a,b]++EB).rotate [a,b].length) f f.1 = _ at hrot
    rw [List.rotate_append_length_eq,List.rotate_append_length_eq] at hrot
    have hA : CycAdj N (B++[p,q0]) := by
      have hh := L.adj
      rw [hX] at hh
      intro t ht
      apply hh t
      apply mem_cyc_rotate.1
      have he : (p::q0::B).rotate 2=B++[p,q0] := List.rotate_append_length_eq [p,q0] B
      rwa [he]
    have hh := H_skip_star hA hB hS hs hoff f.1
    simp only [q,hX,hX',hE,hE']
    rw [← hrot,hh]
  apply qjoin_of_zpath hd hcd L L' lam lam hp hp' a hf
  · have hn : L.E≠[] := by simp [hE]
    rw [effective,if_neg hn,hE,hE']
    by_cases hBnil : B=[]
    · have heB : EB=[] := by
        have hh:=hB.length_eq
        rw [hBnil] at hh
        exact List.eq_nil_of_length_eq_zero hh.symm
      rw [heB]
      simp only [effective,if_pos]
      obtain ⟨F,hF,hpF,_⟩ := (hX ▸ L.adj) _ (by simpa only [hBnil] using mem_cyc_front p q0 [])
      have hc := corner_of_mem_dirEdges hpF
      obtain ⟨ha,hb⟩ : (a=p.e.1 ∨ a=p.e.2) ∧ (b=q0.e.1 ∨ b=q0.e.2) := by
        cases hS with
        | cons ha hh => cases hh with
          | cons hb _ => exact ⟨ha,hb⟩
      have hca : Corner F a := by rcases ha with he|he <;> rw [he]; exacts [hc.2,hc.1]
      have hcb : Corner F b := by
        rcases hb with he|he <;> rw [he,hret]
        exacts [hc.1,hc.2]
      exact two_to_one_zero hf hF a b hca hcb
    · have heB : EB≠[] := by intro he; have hh:=hB.length_eq; rw [he] at hh; exact hBnil (List.eq_nil_of_length_eq_zero hh)
      rw [effective,if_neg heB]
      obtain ⟨E',he',_,hpath,_⟩ := return_zero N d hret hBnil (hX ▸ L.adj) (hX ▸ L.ends)
        (L.bound.trans hcd) hf hoff
      rw [hE] at he' hpath
      simpa only [he',List.drop_succ_cons,List.drop_zero] using hpath
  · exact hcal

end Chambers.R244Sol
