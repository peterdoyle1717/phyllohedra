import Chambers.Hex.Lower.VertexZeroSol244
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R244Sol
open Lat R237 R238 R239 R240Sol R242O R243O R243Sol
variable {n : ℕ} {N : Net n}

theorem carried_replicate (S : List (Cross n)) (z : Fin n)
    (h : ∀ p∈S, z=p.e.1 ∨ z=p.e.2) : Carried S (List.replicate S.length z) := by
  induction S with
  | nil => exact .nil
  | cons p S ih =>
    exact .cons (h p List.mem_cons_self) (ih (fun q hq=>h q (List.mem_cons_of_mem _ hq)))

/-- The vertex constructor has the required one-face calibration for q. -/
theorem vertex_calibration {c : ℕ} (L L' : CarriedLoop N c) (z : Fin n)
    (C S S' : List (Cross n)) (EC : List (Fin n))
    (hX : L.X=C++S) (hX' : L'.X=C++S')
    (hstar : ∀ p∈S++S', z=p.e.1 ∨ z=p.e.2) (hEC : Carried C EC)
    (hE : L.E=EC++List.replicate S.length z) (hE' : L'.E=EC++List.replicate S'.length z)
    {lam lam' : Fin n→ℤ} (hofflam : ∀ u, u≠z → lam' u=lam u)
    {f : Tri n} (hoff : z∉f.verts) : q L lam f=q L' lam' f := by
  have hs := carried_replicate S z (fun p hp=>hstar p (List.mem_append_left _ hp))
  have hs' := carried_replicate S' z (fun p hp=>hstar p (List.mem_append_right _ hp))
  have h1 := H_skip_star (hX ▸ L.adj) hEC hs (fun p hp => hstar p (List.mem_append_left _ hp)) hoff f.1
  have h2 := H_skip_star (hX' ▸ L'.adj) hEC hs' (fun p hp => hstar p (List.mem_append_right _ hp)) hoff f.1
  have hfz : f.1≠z := by intro he; apply hoff; simp [← he,Tri.verts]
  simp only [q,hX,hX',hE,hE',h1,h2,hofflam f.1 hfz]

end Chambers.R244Sol
