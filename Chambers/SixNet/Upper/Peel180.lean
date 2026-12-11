import Chambers.SixNet.Upper.Audit180
import Chambers.Seq.PC.Lists

namespace Chambers.R180
open PC
variable {n c : ℕ} {N : Net n}

/-- A grid path can be read backwards with the same cover counts and opposite
signed counts. The returned path uses the complementary square diagonals. -/
theorem reverse_grid_path {R R' : Fin c → Fin n} {xs : List (Tri n)}
    (h : GPath N R R' xs) :
    ∃ ys, GPath N R' R ys ∧ ∀ f ∈ N.faces,
      sgn f ys = -sgn f xs ∧ cov f ys = cov f xs := by
  induction h with
  | refl R hR =>
    exact ⟨[],.refl R hR,fun _ _ => by simp [sgn,cov]⟩
  | cons R R' R'' d xs hs p ih =>
    obtain ⟨ys,hys,hy⟩ := ih
    obtain ⟨hsr,he⟩ := hs.rev
    refine ⟨ys ++ stepTris R' R (fun i => !d i),hys.trans (GPath.single hsr),?_⟩
    intro f hf
    have hh := he f hf
    have hm := sgn_map_revT hf (stepTris R R' d)
    rw [sgn_append,cov_append,sgn_append,cov_append,
      (hy f hf).1,(hy f hf).2,hh.1,hh.2,hm.1,hm.2]
    exact ⟨by ring,by omega⟩

/-- Two already constructed peeling paths, from a common contour to constant
rows, glue into a fold-free sweepout when their signed difference is one and
their combined cover count is one on each actual face. This proves gluing only;
it does not assume or assert that such paths exist for a geometric disc. -/
theorem glue_peeling_paths {R : Fin c → Fin n} {a b : Fin n}
    {xs ys : List (Tri n)} (p : GPath N R (fun _ => a) xs)
    (q : GPath N R (fun _ => b) ys)
    (hs : (∀ f ∈ N.faces, -sgn f xs + sgn f ys = 1) ∨
      (∀ f ∈ N.faces, -sgn f xs + sgn f ys = -1))
    (hc : ∀ f ∈ N.faces, cov f xs + cov f ys = 1) :
    ∃ S : EdgeSweep N c, S.FoldFree := by
  obtain ⟨zs,hz,hcnt⟩ := reverse_grid_path p
  obtain ⟨S,h0,hT,hrow,hnear,hspan,htri⟩ := (hz.trans q).exists_sweep
  have hv : S.ValidFamily := by
    refine ⟨hrow,?_,?_,hnear,hspan⟩
    · intro i j; rw [h0]
    · intro i j; rw [hT]
  have hsig : ∀ f ∈ N.faces, S.signedCount f = -sgn f xs + sgn f ys := by
    intro f hf
    rw [EdgeSweep.signedCount,htri,List.map_append,List.sum_append]
    exact congrArg (fun z => z + sgn f ys) (hcnt f hf).1
  refine ⟨S,⟨hv,?_⟩,?_⟩
  · rcases hs with hs | hs
    · exact Or.inl (fun f hf => (hsig f hf).trans (hs f hf))
    · exact Or.inr (fun f hf => (hsig f hf).trans (hs f hf))
  · intro f hf
    rw [EdgeSweep.coverCount,htri,List.filter_append,List.length_append]
    change cov f zs + cov f ys = 1
    rw [(hcnt f hf).2,hc f hf]

/-- Simultaneously moving each contour vertex v_i to w_i is an admissible screw
strip when its two displayed triangles per slot span. No serialization and no
extra slot is used. Disc topology and unique face coverage are separate duties. -/
theorem screw_step (v w : Fin c → Fin n)
    (h1 : ∀ i, N.Spans (v i) (v (next i)) (w (next i)))
    (h2 : ∀ i, N.Spans (v i) (w (next i)) (w i)) :
    GStep N v w (fun _ => false) := by
  apply gstep_of
  · intro i; exact (spans_near (h1 i)).1
  · intro i; exact near_symm (spans_near (h2 i)).2.1
  · intro i; exact near_symm (spans_near (h2 i)).2.2
  · intro i x hx
    simp only [squareTriangles,Bool.false_eq_true,if_false,List.mem_cons,
      List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact h1 i
    · exact h2 i

/-- The two active squares of a diamond replacement carry exactly its two
triangles. This is a local table, valid also when some corners coincide. -/
theorem diamond_squares (a v b w : Fin n)
    (h1 : N.Spans a v w) (h2 : N.Spans v b w) :
    (∀ x ∈ squareTriangles a v w a false ++ squareTriangles v b b w true,
      N.Spans x.1 x.2.1 x.2.2) ∧
    Equiv N (squareTriangles a v w a false ++ squareTriangles v b b w true)
      [(a,v,w),(v,b,w)] := by
  have hva := spans_near h1
  have hvb := spans_near h2
  constructor
  · intro x hx
    simp only [squareTriangles,Bool.false_eq_true,if_false,if_true,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h1
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,near_symm hva.2.2⟩))
    · exact h2
    · exact Or.inl ⟨rfl,hvb.2.1⟩
  · have e1 : Equiv N [(a,v,w),(a,w,a)] [(a,v,w)] := by
      exact (PC.Equiv.refl [(a,v,w)]).append
        (equiv_nil_of_degen (by simp))
    have e2 : Equiv N [(v,b,w),(b,b,w)] [(v,b,w)] := by
      exact (PC.Equiv.refl [(v,b,w)]).append
        (equiv_nil_of_degen (by simp))
    exact e1.append e2

end Chambers.R180
