import Chambers.Hex.Lower.StarRowsSol244
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R244Sol
open Lat R237 R238 R239 R240Sol R242Sol R242O R243O R243Sol
variable {n : ℕ} {N : Net n}

theorem collapse_star_zero {d : ℕ} {C S : List (Cross n)} {EC : List (Fin n)}
    (hS : S≠[]) (hA : CycAdj N (C++S)) (hA' : CycAdj N C) (hEC : Carried C EC)
    (z : Fin n) (hstar : ∀ p∈S, z=p.e.1 ∨ z=p.e.2)
    (hl : loopLen (EC++List.replicate S.length z)≤d)
    {f : Tri n} (hf : f∈N.faces) (hoff : z∉f.verts) :
    Relation.ReflTransGen (ZStep N d f)
      (effective (EC++List.replicate S.length z) z) (effective EC z) := by
  obtain ⟨p,hp⟩ : ∃ p, S.length=p+1 := ⟨S.length-1,by have:=List.length_pos_of_ne_nil hS; omega⟩
  have hn : EC++List.replicate S.length z≠[] := by simp [hp]
  rw [effective,if_neg hn]
  have hup := unpause_rep_zero N d f EC z p
  rw [← hp] at hup
  by_cases hE : EC=[]
  · simpa [effective,hE] using hup
  · have hC : C≠[] := by intro he; have hh:=hEC.length_eq; rw [he] at hh; exact hE (List.eq_nil_of_length_eq_zero hh.symm)
    obtain ⟨hE',G,hG,hh,ht,hz⟩ := star_drop_face hC hS hA hA' hEC hstar
    have hL : loopLen (EC++[z])≤d := by rw [hp,loopLen_rep] at hl; exact hl
    rw [effective,if_neg hE]
    exact hup.trans (drop_z_zero N d hE hG hh ht hz hL hf hoff)

theorem vertex_zero_path {d : ℕ} {C S S' : List (Cross n)} {EC : List (Fin n)}
    (hA : CycAdj N (C++S)) (hA' : CycAdj N (C++S')) (hEC : Carried C EC)
    (z : Fin n) (hstar : ∀ p∈S++S', z=p.e.1 ∨ z=p.e.2)
    (hl : loopLen (EC++List.replicate S.length z)≤d)
    (hl' : loopLen (EC++List.replicate S'.length z)≤d)
    {f : Tri n} (hf : f∈N.faces) (hoff : z∉f.verts) :
    Relation.ReflTransGen (ZStep N d f)
      (effective (EC++List.replicate S.length z) z) (effective (EC++List.replicate S'.length z) z) := by
  by_cases hS : S=[]
  · subst S
    simp only [List.length_nil,List.replicate_zero,List.append_nil] at hA hl ⊢
    by_cases hS' : S'=[]
    · subst S'; simpa only [List.length_nil,List.replicate_zero,List.append_nil] using (Relation.ReflTransGen.refl (a:=effective EC z) (r:=ZStep N d f))
    · exact zero_symm hf (collapse_star_zero hS' hA' hA hEC z (by simpa using hstar) hl' hf hoff)
        (effective_bound _ z hl')
  · by_cases hS' : S'=[]
    · subst S'
      simp only [List.length_nil,List.replicate_zero,List.append_nil] at hA' hl' ⊢
      exact collapse_star_zero hS hA hA' hEC z (by simpa using hstar) hl hf hoff
    · obtain ⟨p,hp⟩ : ∃ p, S.length=p+1 := ⟨S.length-1,by have:=List.length_pos_of_ne_nil hS; omega⟩
      obtain ⟨p',hp'⟩ : ∃ p', S'.length=p'+1 := ⟨S'.length-1,by have:=List.length_pos_of_ne_nil hS'; omega⟩
      have hn : EC++List.replicate S.length z≠[] := by simp [hp]
      have hn' : EC++List.replicate S'.length z≠[] := by simp [hp']
      rw [effective,if_neg hn,effective,if_neg hn',hp,hp']
      exact (unpause_rep_zero N d f EC z p).trans
        (zero_symm hf (unpause_rep_zero N d f EC z p') (by rwa [← hp']))

/-- The complete vertex constructor, including either empty word, is realizable in d slots. -/
theorem vertex_qjoin {c d : ℕ} (hd : 0<d) (hcd : c≤d) (L L' : CarriedLoop N c) (z : Fin n)
    (C S S' : List (Cross n)) (EC : List (Fin n))
    (hX : L.X=C++S) (hX' : L'.X=C++S')
    (hstar : ∀ p∈S++S', z=p.e.1 ∨ z=p.e.2) (hEC : Carried C EC)
    (hE : L.E=EC++List.replicate S.length z) (hE' : L'.E=EC++List.replicate S'.length z)
    (lam lam' : Fin n→ℤ) (hp : IsPot N L.X lam) (hp' : IsPot N L'.X lam')
    (hofflam : ∀ u, u≠z → lam' u=lam u) : QJoin d L L' lam lam' := by
  obtain ⟨f,hf,hoff⟩ := exists_face_off N z
  apply qjoin_of_zpath hd hcd L L' lam lam' hp hp' z hf
  · rw [hE,hE']
    apply vertex_zero_path (hX ▸ L.adj) (hX' ▸ L'.adj) hEC z hstar
    · rw [← hE]; exact L.bound.trans hcd
    · rw [← hE']; exact L'.bound.trans hcd
    · exact hf
    · exact hoff
  · exact vertex_calibration L L' z C S S' EC hX hX' hstar hEC hE hE' hofflam hoff

end Chambers.R244Sol
