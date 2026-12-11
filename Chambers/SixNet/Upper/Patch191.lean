import Chambers.SixNet.Upper.Balance186
import Chambers.SixNet.Upper.Peel186
import Chambers.SixNet.Upper.Step188

namespace Chambers.R191
open PC
variable {n c d : ℕ} {N : Net n}

/-- A boundary edge of a support face region must be an old support edge.
This uses face reachability directly, including regions with repeated boundary vertices. -/
theorem region_boundary_support (R : Fin c → Fin n) (f : Tri n)
    {a b : Fin n} (he : (a,b) ∈ dirEdges N.faces)
    (h : ¬(N.faceOf a b ∈ R188.regionFaces N R f ↔
      N.faceOf b a ∈ R188.regionFaces N R f)) : Net.SuppEdge R a b := by
  classical
  by_contra hs
  have hab := N.faceOf_spec he
  have hba := N.faceOf_spec (N.dirEdges_symm _ he)
  have hstep : N.RegionAdj R (N.faceOf a b) (N.faceOf b a) :=
    ⟨hab.1,hba.1,(a,b),hab.2,hba.2,hs⟩
  have hback : N.RegionAdj R (N.faceOf b a) (N.faceOf a b) :=
    ⟨hba.1,hab.1,(b,a),hba.2,hab.2,fun hh => hs ((R185.supp_symm R _ _).mp hh)⟩
  apply h
  simp only [R188.regionFaces,Finset.mem_filter,List.mem_toFinset,hab.1,hba.1,true_and]
  exact ⟨fun hr => hr.tail hstep,fun hr => hr.tail hback⟩

end Chambers.R191
