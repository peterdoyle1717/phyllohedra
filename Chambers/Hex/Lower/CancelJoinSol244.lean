import Chambers.Hex.Lower.CancelFrontSol244
import Chambers.Hex.Lower.SimpleJoinSol244
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R244Sol
open Lat R237 R238 R239 R240Sol R242Sol R242O R243O R243Sol
variable {n : ℕ} {N : Net n}

theorem cancel_qjoin {c d : ℕ} (hd : 0<d) (hcd : c≤d) (L L' : CarriedLoop N c)
    (A B : List (Cross n)) (p q0 : Cross n) (EA EB : List (Fin n)) (a b : Fin n)
    (hret : IsRet p q0) (hX : L.X=A++[p,q0]++B) (hX' : L'.X=A++B)
    (hEA : Carried A EA) (hEB : Carried B EB)
    (hE : L.E=EA++[a,b]++EB) (hE' : L'.E=EA++EB)
    (lam : Fin n→ℤ) (hp : IsPot N L.X lam) : QJoin d L L' lam lam := by
  let R := rotateLoop L A.length
  let R' := rotateLoop L' A.length
  have hRX : R.X=p::q0::(B++A) := by
    dsimp only [R,rotateLoop]
    rw [hX,List.append_assoc,List.rotate_append_length_eq]
    rfl
  have hRX' : R'.X=B++A := by
    dsimp only [R',rotateLoop]
    rw [hX',List.rotate_append_length_eq]
  have hRE : R.E=a::b::(EB++EA) := by
    dsimp only [R,rotateLoop]
    rw [hE,hEA.length_eq,List.append_assoc,List.rotate_append_length_eq]
    rfl
  have hRE' : R'.E=EB++EA := by
    dsimp only [R',rotateLoop]
    rw [hE',hEA.length_eq,List.rotate_append_length_eq]
  have hpR : IsPot N R.X lam := isPot_red (Relation.ReflTransGen.single (RedStep.rot L.X A.length)) hp
  have hp' : IsPot N L'.X lam := by
    intro e he
    rw [hX']
    have hh:=hp e he
    rw [hX,netX_cancel_middle A B hret] at hh
    exact hh
  have hfront := cancel_front_qjoin hd hcd R R' p q0 (B++A) a b (EB++EA) hret hRX hRX' hRE hRE' lam hpR
  exact ((rotate_qjoin hd hcd L A.length lam hp).trans hfront).trans
    (rotate_qjoin hd hcd L' A.length lam hp').symm

end Chambers.R244Sol
