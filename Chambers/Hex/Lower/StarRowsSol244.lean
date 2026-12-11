import Chambers.Hex.Lower.RepJoinSol244
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R244Sol
open Lat R237 R238 R239 R240Sol R242Sol R242O R243O R243Sol
variable {n : ℕ} {N : Net n}

def effective (E : List (Fin n)) (z : Fin n) := if E=[] then [z] else E

theorem effective_bound {c : ℕ} (E : List (Fin n)) (z : Fin n) (h : loopLen E≤c) : loopLen (effective E z)≤c := by
  unfold effective
  split_ifs
  · simp [loopLen,cyc]
  · exact h

theorem qjoin_of_zpath {c d : ℕ} (hd : 0<d) (hcd : c≤d) (L L' : CarriedLoop N c)
    (lam lam' : Fin n→ℤ) (hp : IsPot N L.X lam) (hp' : IsPot N L'.X lam') (z : Fin n)
    {f : Tri n} (hf : f∈N.faces)
    (hpath : Relation.ReflTransGen (ZStep N d f) (effective L.E z) (effective L'.E z))
    (hcal : q L lam f=q L' lam' f) : QJoin d L L' lam lam' := by
  have hex : ∃ r : Fin d→Fin n, N.IsRow r ∧ Carries (effective L.E z) r ∧ Represents L r := by
    by_cases he : L.E=[]
    · refine ⟨fun _=>z,fun _=>Or.inl rfl,?_,?_⟩
      · simpa only [effective,he,if_pos] using constant_carries hd z
      · simp only [Represents,he,if_pos]; exact ⟨z,fun _=>rfl⟩
    · obtain ⟨r,hr,hc⟩ := represents_exists hd hcd L
      exact ⟨r,hr,by simpa only [effective,Represents,if_neg he] using hc,hc⟩
  obtain ⟨r,hr,hc,hrep⟩ := hex
  obtain ⟨P,h0,hT,hzero⟩ := zero_slots hpath (effective_bound L.E z (L.bound.trans hcd)) hf r hr hc
  have hrep' : Represents L' (P.sweep.row (Fin.last P.sweep.T)) := by
    by_cases he : L'.E=[]
    · apply represents_empty_of_singleton L' he
      simpa only [effective,he,if_pos] using hT
    · simpa only [Represents,effective,if_neg he] using hT
  exact qjoin_of_zero L L' lam lam' hp hp' P (h0.symm ▸ hrep) hrep' hf hzero hcal

theorem last_head_mem {α : Type*} {C : List α} (hC : C≠[]) :
    (C.getLast hC,C.head hC)∈cyc C := by
  obtain ⟨D,a,hD⟩ := (List.eq_nil_or_concat C).resolve_left hC
  subst C
  cases D with
  | nil => simp [cyc]
  | cons b D =>
    have hrot : ((b::D)++[a]).rotate (b::D).length=a::b::D := List.rotate_append_length_eq _ _
    have hm := mem_cyc_front a b D
    rw [← hrot] at hm
    simpa using mem_cyc_rotate.1 hm

theorem carried_head_end244 {C : List (Cross n)} {EC : List (Fin n)} (hc : Carried C EC) (hC : C≠[]) (hEC : EC≠[]) :
    EC.head hEC=(C.head hC).e.1 ∨ EC.head hEC=(C.head hC).e.2 := by
  cases hc with
  | nil => contradiction
  | cons h _ => exact h

theorem carried_last_end244 {C : List (Cross n)} {EC : List (Fin n)} (hc : Carried C EC) (hC : C≠[]) (hEC : EC≠[]) :
    EC.getLast hEC=(C.getLast hC).e.1 ∨ EC.getLast hEC=(C.getLast hC).e.2 := by
  obtain ⟨D,p,hD⟩ := (List.eq_nil_or_concat C).resolve_left hC
  simp only [List.concat_eq_append] at hD
  subst C
  obtain ⟨E,v,hE,_,hv⟩ := forall₂_concat hc
  subst EC
  simpa using hv

theorem star_drop_face {C S : List (Cross n)} {EC : List (Fin n)}
    (hC : C≠[]) (hS : S≠[]) (hA : CycAdj N (C++S)) (hA' : CycAdj N C)
    (hEC : Carried C EC) {z : Fin n} (hstar : ∀ p∈S, z=p.e.1 ∨ z=p.e.2) :
    ∃ hE : EC≠[], ∃ F∈N.faces, Corner F (EC.head hE) ∧ Corner F (EC.getLast hE) ∧ Corner F z := by
  have hE : EC≠[] := by intro he; have hh:=hEC.length_eq; rw [he] at hh; exact hC (List.eq_nil_of_length_eq_zero hh)
  obtain ⟨F,hF,hp,hs⟩ := hA _ (last_first_mem hC hS)
  obtain ⟨G,hG,hp',hq⟩ := hA' _ (last_head_mem hC)
  have he : F=G := N.face_unique hF hG hp hp'
  subst G
  have hpc := corner_of_mem_dirEdges hp
  have hqc := corner_of_mem_dirEdges hq
  have hsc := corner_of_mem_dirEdges hs
  refine ⟨hE,F,hF,?_,?_,?_⟩
  · rcases carried_head_end244 hEC hC hE with he|he <;> rw [he]
    exacts [hqc.1,hqc.2]
  · rcases carried_last_end244 hEC hC hE with he|he <;> rw [he]
    exacts [hpc.2,hpc.1]
  · rcases hstar (S.head hS) (List.head_mem hS) with he|he <;> rw [he]
    exacts [hsc.1,hsc.2]

end Chambers.R244Sol
