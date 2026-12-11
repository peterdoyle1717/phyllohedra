import Chambers.SixNet.Upper.FanBoundary232s

namespace Chambers.R232s
open Classical R205 R206 R229s R230s R231s
variable {n c : ℕ} {N : Net n}

theorem fan_boundary_zero_off_support (r : Fin c → Fin n) (hr : N.IsRow r)
    (F : Finset (Tri n)) (x y : Fin n) (k : ℕ) (hxy : Net.SuppEdge r x y)
    (hxt : Net.SuppEdge r x ((N.succAt x)^[k] y))
    (hkD : k < (linkOf N.faces x).length) (a b : Fin n)
    (hOld : ¬ Net.SuppEdge r a b) (hNew : (a,b) ∉ pushEdges N r F x y k) :
    (∑ f ∈ N.faces.toFinset, (if f ∈ pushFan N x y k then (1 : ℤ) else 0) * f.bdry (a,b)) = 0 := by
  rw [pushFan_boundary x y k (suppEdge_dir hr hxy) hkD]
  have hstart : edgeVec x y (a,b) = 0 := by
    have h1 : (a,b) ≠ (x,y) := fun h => hOld (by simpa only [Prod.mk.inj h] using hxy)
    have h2 : (a,b) ≠ (y,x) := by
      intro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact hOld ((R185.supp_symm r _ _).mp hxy)
    simp only [edgeVec,if_neg h1,if_neg h2,sub_self]
  have hend : edgeVec x ((N.succAt x)^[k] y) (a,b) = 0 := by
    have h1 : (a,b) ≠ (x,(N.succAt x)^[k] y) := by
      intro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact hOld hxt
    have h2 : (a,b) ≠ ((N.succAt x)^[k] y,x) := by
      intro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact hOld ((R185.supp_symm r _ _).mp hxt)
    simp only [edgeVec,if_neg h1,if_neg h2,sub_self]
  have hpath : ∀ j ∈ Finset.range k,
      edgeVec ((N.succAt x)^[j] y) ((N.succAt x)^[j+1] y) (a,b) = 0 := by
    intro j hj
    have h1 : (a,b) ≠ ((N.succAt x)^[j] y,(N.succAt x)^[j+1] y) := by
      intro h
      exact hNew (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr
        ⟨j,Finset.mem_range.mp hj,Or.inl h⟩⟩)
    have h2 : (a,b) ≠ ((N.succAt x)^[j+1] y,(N.succAt x)^[j] y) := by
      intro h
      exact hNew (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr
        ⟨j,Finset.mem_range.mp hj,Or.inr h⟩⟩)
    simp only [edgeVec,if_neg h1,if_neg h2,sub_self]
  rw [hstart,hend,Finset.sum_eq_zero hpath]
  ring

theorem push_colour (r : Fin c → Fin n) (F : Finset (Tri n))
    (hr : R229o.PairRow N r F) (x y : Fin n) (k : ℕ) (hk : 1 ≤ k)
    (hkD : k < (linkOf N.faces x).length) (hxy : Net.SuppEdge r x y)
    (hxt : Net.SuppEdge r x ((N.succAt x)^[k] y)) :
    ∀ a b, (a,b) ∈ dirEdges N.faces → (a,b) ∉ pushEdges N r F x y k →
      (N.faceOf a b ∈ F \ pushFan N x y k ↔ N.faceOf b a ∈ F \ pushFan N x y k) := by
  intro a b he hn
  by_cases ho : Net.SuppEdge r a b
  · have hn' : (b,a) ∉ pushEdges N r F x y k :=
      fun h => hn ((pushEdges_symm r F x y k a b).mpr h)
    have h1 : N.faceOf a b ∉ F \ pushFan N x y k :=
      fun h => hn (push_retains_F r hr.1 F x y k hk hxy a b ho h)
    have h2 : N.faceOf b a ∉ F \ pushFan N x y k := fun h => hn'
      (push_retains_F r hr.1 F x y k hk hxy b a ((R185.supp_symm r _ _).mp ho) h)
    simp [h1,h2]
  · have hc := pair_colour_adj r F hr.2.2.2.1 _ _
      ⟨(N.faceOf_spec he).1,(N.faceOf_spec (N.dirEdges_symm _ he)).1,(a,b),
        (N.faceOf_spec he).2,(N.faceOf_spec (N.dirEdges_symm _ he)).2,ho⟩
    have hz := fan_boundary_zero_off_support r hr.1 F x y k hxy hxt hkD a b ho hn
    rw [R180.boundary_edge N _ he] at hz
    have hcFan : N.faceOf a b ∈ pushFan N x y k ↔ N.faceOf b a ∈ pushFan N x y k := by
      by_cases h1 : N.faceOf a b ∈ pushFan N x y k <;>
        by_cases h2 : N.faceOf b a ∈ pushFan N x y k <;> simp_all
    simp only [Finset.mem_sdiff,hc,hcFan]

theorem fanPush_pair_exact_cost (r : Fin c → Fin n) (F : Finset (Tri n))
    (hr : R229o.PairRow N r F) (x y : Fin n) (k : ℕ) (hk : 1 ≤ k)
    (hkD : k < (linkOf N.faces x).length) (hxy : Net.SuppEdge r x y)
    (hxt : Net.SuppEdge r x ((N.succAt x)^[k] y))
    (hkeep : ∃ z, Net.SuppEdge r x z ∧ z ≠ y ∧ z ≠ (N.succAt x)^[k] y)
    (hconn : ∀ e ∈ pushEdges N r F x y k, ∀ e' ∈ pushEdges N r F x y k,
      Relation.ReflTransGen (fun a b => (a,b) ∈ pushEdges N r F x y k) e.1 e'.1) :
    ∃ (d : ℕ) (s : Fin d → Fin n), R229o.PairRow N s (F \ pushFan N x y k) ∧
      (∀ a b, Net.SuppEdge s a b ↔ (a,b) ∈ pushEdges N r F x y k) ∧
      Net.rowLen s = (supportDarts N (pushEdges N r F x y k) (F \ pushFan N x y k)).card := by
  apply realize_support _ _ (fun f hf => hr.2.2.1 f (Finset.mem_sdiff.mp hf).1)
    ?_ (pushEdges_symm r F x y k) (pushEdges_dir r hr.1 F x y k hxy)
    (push_colour r F hr x y k hk hkD hxy hxt) hconn
  obtain ⟨z,hz,hzy,hzt⟩ := hkeep
  have hne := N.dirEdge_ne (suppEdge_dir hr.1 hz)
  refine ⟨(x,z),Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ⟨hz,?_⟩⟩⟩
  simp only [Prod.mk.injEq] at *
  tauto

end Chambers.R232s
