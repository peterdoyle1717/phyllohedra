import Chambers.Hex.Lower.RepJoinSol244
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R244Sol
open Lat R237 R238 R239 R240Sol R242Sol R242O R243O R243Sol
variable {n : ℕ} {N : Net n}

theorem ofFn_update244 {α : Type*} {m : ℕ} (r : Fin m→α) (i : Fin m) (b : α) :
    List.ofFn (Function.update r i b)=(List.ofFn r).set i.val b := by
  classical
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp only [List.getElem_ofFn,List.getElem_set,Function.update_apply,Fin.ext_iff]
    split_ifs <;> first | rfl | omega

theorem flip_qjoin {c d : ℕ} (hd : 0<d) (hcd : c≤d) (L L' : CarriedLoop N c)
    (A B : List (Fin n)) (a b : Fin n) (hX : L'.X=L.X)
    (hE : L.E=A++a::B) (hE' : L'.E=A++b::B) (lam : Fin n→ℤ) (hp : IsPot N L.X lam) :
    QJoin d L L' lam lam := by
  obtain ⟨r,hr,hends⟩ := R243O.carried_iff.mp L.ends
  have hi : A.length<L.X.length := by
    have hh:=L.ends.length_eq
    rw [hE] at hh
    simp only [List.length_append,List.length_cons] at hh
    omega
  let i : Fin L.X.length := ⟨A.length,hi⟩
  have hnew : L'.E=List.ofFn (Function.update r i b) := by
    rw [ofFn_update244,← hr,hE,hE']
    simp [i,List.set_append_right]
  have hb : b=(L.X.get i).e.1 ∨ b=(L.X.get i).e.2 := by
    have hh:=L'.ends
    rw [hX] at hh
    have hlen:=hh.length_eq
    have heL : A.length<L'.E.length := by rw [hE']; simp
    have he := (List.forall₂_iff_get.mp hh).2 A.length hi heL
    simpa only [hE',List.get_eq_getElem,List.getElem_append_right (le_refl A.length),Nat.sub_self,
      List.getElem_cons_zero,i] using he
  obtain ⟨s,hs,hrep⟩ := represents_exists hd hcd L
  have hn : L.E≠[] := by simp [hE]
  have hn' : L'.E≠[] := by simp [hE']
  have hc : Carries L.E s := by simpa only [Represents,if_neg hn] using hrep
  obtain ⟨P,h0,hT,hcount⟩ := flip_at_strip hcd L L' hX r i b hr hnew hends hb lam hp s hs hc
  refine ⟨P,h0.symm ▸ hrep,?_,hcount⟩
  simpa only [Represents,if_neg hn'] using hT

end Chambers.R244Sol
