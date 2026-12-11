import Chambers.SixNet.Upper.Audit180
import Chambers.Existence
import Chambers.SixNet.Upper.Cut183
import Chambers.SixNet.Upper.Link182
import Chambers.SixNet.Upper.Step188

namespace Chambers.R183
open PC
variable {n c : ℕ} {N : Net n}

/-- Converting the exact recorded triangle list to its face chain commutes
with boundary. Degenerate triangles contribute zero by the existing Spans
calculation. -/
theorem recorded_boundary (xs : List (Tri n))
    (hs : ∀ x∈xs,N.Spans x.1 x.2.1 x.2.2) (e : Fin n × Fin n) :
    (∑ f∈N.faces.toFinset,sgn f xs*f.bdry e) =
      (xs.map fun x => x.bdry e).sum := by
  calc
    _ = ∑ f∈N.faces.toFinset,(xs.map fun x => faceMatch x f*f.bdry e).sum := by
      apply Finset.sum_congr rfl
      intro f _
      exact (List.sum_map_mul_right xs (faceMatch · f) (f.bdry e)).symm
    _ = (xs.map fun x => ∑ f∈N.faces.toFinset,faceMatch x f*f.bdry e).sum :=
      (R179.list_sum_finset_sum _ _ _).symm
    _ = _ := congrArg List.sum (List.map_congr_left fun x hx =>
      (R179.bdry_eq_sum N (hs x hx) e).symm)

/-- The whole computed strip has boundary old row minus new row, including
stationary squares and a repeated diamond apex. -/
theorem strip_boundary {R R' : Fin c → Fin n} {dg : Fin c → Bool}
    (hs : GStep N R R' dg) (e : Fin n × Fin n) :
    (∑ f∈N.faces.toFinset,sgn f (stepTris R R' dg)*f.bdry e) =
      Net.walkChain R e-Net.walkChain R' e := by
  rw [recorded_boundary _ hs.2.2.2 e]
  have hx : ∀ l : List (Fin c),
      ((l.flatMap fun i => squareTriangles (R i) (R (next i)) (R' (next i)) (R' i) (dg i)).map
        fun x => x.bdry e).sum =
      (l.map fun i => ((squareTriangles (R i) (R (next i)) (R' (next i)) (R' i) (dg i)).map
        fun x => x.bdry e).sum).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,
        List.map_cons,List.sum_cons]
  rw [stepTris,hx,← List.ofFn_eq_map,List.sum_ofFn]
  simp only [R179.squareTriangles_bdry]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    R179.sum_next (fun i => edgeVec (R i) (R' i) e),sub_self,add_zero]
  rfl

/-- An actual local strip computes its residual winding without a sign choice
or a supplied boundary identity. -/
theorem strip_residual_winding {R R' : Fin c → Fin n} {dg : Fin c → Bool}
    (hs : GStep N R R' dg) {Q : Tri n → ℤ} (hQ : N.IsWinding R Q) :
    N.IsWinding R' (Q-fun f => sgn f (stepTris R R' dg)) :=
  winding_after_subtraction hQ (strip_boundary hs)

end Chambers.R183
