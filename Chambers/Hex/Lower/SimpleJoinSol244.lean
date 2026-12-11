import Chambers.Hex.Lower.VertexJoinSol244
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R244Sol
open Lat R237 R238 R239 R240Sol R242Sol R242O R243O R243Sol
variable {n : ℕ} {N : Net n}

def rotateLoop {c : ℕ} (L : CarriedLoop N c) (j : ℕ) : CarriedLoop N c where
  X := L.X.rotate j
  E := L.E.rotate j
  adj := fun p hp=>L.adj p (mem_cyc_rotate.1 hp)
  ends := L.ends.rotate j
  bound := by simpa only [R242O.loopLen_rotate'] using L.bound

theorem rotate_q {c : ℕ} (L : CarriedLoop N c) (j : ℕ) (lam : Fin n→ℤ) : q (rotateLoop L j) lam=q L lam := by
  funext f
  simp only [q,rotateLoop,H_rotate L.ends]

theorem rotate_qjoin {c d : ℕ} (hd : 0<d) (hcd : c≤d) (L : CarriedLoop N c) (j : ℕ)
    (lam : Fin n→ℤ) (hp : IsPot N L.X lam) : QJoin d L (rotateLoop L j) lam lam := by
  have hp' := isPot_red (Relation.ReflTransGen.single (RedStep.rot L.X j)) hp
  obtain ⟨z⟩ := N.connected.nonempty
  obtain ⟨f,hf⟩ := List.exists_mem_of_ne_nil _ N.faces_ne_nil
  apply qjoin_of_zpath hd hcd L (rotateLoop L j) lam lam hp hp' z hf
  · by_cases hE : L.E=[]
    · simp only [effective,rotateLoop,hE,List.rotate_nil,if_pos]; exact .refl
    · have hE' : L.E.rotate j≠[] := by simpa using hE
      simp only [effective,rotateLoop,if_neg hE,if_neg hE']
      exact .single (.rot _ j)
  · rw [rotate_q]

theorem letters_qjoin {c d : ℕ} (hd : 0<d) (hcd : c≤d) (L L' : CarriedLoop N c)
    (hX : L'.X.map Cross.e=L.X.map Cross.e) (hE : L'.E=L.E)
    (lam : Fin n→ℤ) : QJoin d L L' lam lam := by
  obtain ⟨r,hr,hrep⟩ := represents_exists hd hcd L
  refine ⟨idleStrip r hr,hrep,?_,?_⟩
  · simpa only [Represents,hE,idleStrip] using hrep
  · intro f hf
    simp only [idleStrip,EdgeSweep.signedCount,EdgeSweep.triangles,List.finRange_zero,List.flatMap_nil,
      List.map_nil,List.sum_nil]
    simp only [q,hE,H_letters hX]
    ring

end Chambers.R244Sol
