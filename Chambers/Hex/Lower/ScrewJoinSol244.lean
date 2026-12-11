import Chambers.Hex.Lower.RepJoinSol244
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R244Sol
open Lat R237 R238 R239 R240Sol R242Sol R242O R243O R243Sol
variable {n : ℕ} {N : Net n}

theorem H_cw {m : ℕ} (R : CrossingWord N m) (x : Fin m→Bool) (X : List (Cross n))
    (hX : X.map Cross.e=List.ofFn (fun i=>(R.right i,R.left i))) (f : Tri n) (u : Fin n) :
    H N X (List.ofFn (R.row x)) f u=CrossingWord.passageSum R x f u := by
  unfold H decorated
  rw [hX,zip_ofFn244,cycSum_ofFn244]
  unfold CrossingWord.passageSum
  apply Finset.sum_congr rfl
  intro i _
  have hf : N.faceOf (R.left i) (R.right i)=R.face i := N.faceOf_eq_of_mem (R.face_mem i) (R.enter i)
  simp only [pairH,hf,CrossingWord.passageAt]

theorem screw_qjoin {c d e : ℕ} (he : 0<e) (hec : e≤c) (hcd : c≤d)
    (L L' : CarriedLoop N c) (R : CrossingWord N (2*e)) (x y : Fin (2*e)→Bool)
    (hX : L'.X=L.X) (hcross : L.X.map Cross.e=List.ofFn (fun i=>(R.right i,R.left i)))
    (hE : L.E=List.ofFn (R.row x)) (hE' : L'.E=List.ofFn (R.row y))
    (hx : ∀ i : Fin e, R.row x (evenIx i)=R.row x (oddIx i))
    (hy : ∀ i : Fin e, R.row y (oddIx i)=R.row y (evenIx (next i)))
    (lam : Fin n→ℤ) : QJoin d L L' lam lam := by
  obtain ⟨P,h0,hT,_,hcount⟩ := screw_at_c he (hec.trans hcd) R x y hx hy
  have hn : L.E≠[] := by intro hh; have hlen:=congrArg List.length hh; rw [hE] at hlen; simp at hlen; omega
  have hn' : L'.E≠[] := by intro hh; have hlen:=congrArg List.length hh; rw [hE'] at hlen; simp at hlen; omega
  refine ⟨P,?_,?_,?_⟩
  · rw [Represents,if_neg hn,hE]; exact h0
  · rw [Represents,if_neg hn',hE']; exact hT
  · intro f hf
    rw [hcount f hf f.1]
    simp only [q,hX,hE,hE',H_cw R x L.X hcross,H_cw R y L.X hcross]
    ring

end Chambers.R244Sol
