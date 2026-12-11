import Chambers.SixNet.Upper.Drop232s

namespace Chambers.R232s
open Classical R205 R206 R229s R230s R231s
variable {n c d : ℕ} {N : Net n}

theorem merge_reach {α : Type*} (R S : α → α → Prop) (hR : Equivalence R)
    (x y : α) (hS : ∀ u v, S u v → R u v ∨ (u=x ∧ v=y) ∨ (u=y ∧ v=x)) (f : α) :
    (∀ g, Relation.ReflTransGen S f g → R f g) ∨
      (∀ g, Relation.ReflTransGen S f g → R x g ∨ R y g) := by
  by_cases hf : R x f ∨ R y f
  · right
    intro g hg
    induction hg with
    | refl => exact hf
    | @tail u v _ h ih =>
      rcases hS u v h with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ih.imp (fun hu => hR.trans hu h) (fun hu => hR.trans hu h)
      · exact Or.inr (hR.refl _)
      · exact Or.inl (hR.refl _)
  · left
    intro g hg
    induction hg with
    | refl => exact hR.refl f
    | @tail u v _ h ih =>
      rcases hS u v h with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hR.trans ih h
      · exact (hf (Or.inl (hR.symm ih))).elim
      · exact (hf (Or.inr (hR.symm ih))).elim

theorem drop_region_step (r : Fin c → Fin n) (s : Fin d → Fin n)
    (a b : Fin n)
    (hs : ∀ u v, Net.SuppEdge s u v ↔ dropSupport r a b u v)
    (f g : Tri n) (h : N.RegionAdj s f g) :
    Relation.ReflTransGen (N.RegionAdj r) f g ∨
      (f = N.faceOf a b ∧ g = N.faceOf b a) ∨
      (f = N.faceOf b a ∧ g = N.faceOf a b) := by
  obtain ⟨hf,hg,⟨u,v⟩,hu,hv,hn⟩ := h
  by_cases hold : Net.SuppEdge r u v
  · have hrem : (u,v)=(a,b) ∨ (v,u)=(a,b) := by
      by_contra hh
      exact hn ((hs u v).mpr ⟨hold,fun h => hh (Or.inl h),fun h => hh (Or.inr h)⟩)
    rcases hrem with h | h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact Or.inr (Or.inl ⟨(N.faceOf_eq_of_mem hf hu).symm,(N.faceOf_eq_of_mem hg hv).symm⟩)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact Or.inr (Or.inr ⟨(N.faceOf_eq_of_mem hf hu).symm,(N.faceOf_eq_of_mem hg hv).symm⟩)
  · exact Or.inl (.single ⟨hf,hg,(u,v),hu,hv,hold⟩)

theorem drop_regionVerts (r : Fin c → Fin n) (s : Fin d → Fin n) (a b : Fin n)
    (hs : ∀ u v, Net.SuppEdge s u v ↔ dropSupport r a b u v) (f : Tri n) :
    N.regionVerts s f ⊆ N.regionVerts r f ∨
      N.regionVerts s f ⊆ N.regionVerts r (N.faceOf a b) ∪ N.regionVerts r (N.faceOf b a) := by
  let R := Relation.ReflTransGen (N.RegionAdj r)
  have hR : Equivalence R :=
    ⟨fun _ => .refl, fun h => R194.region_symm r h, fun h k => h.trans k⟩
  rcases merge_reach R (N.RegionAdj s) hR (N.faceOf a b) (N.faceOf b a)
    (drop_region_step r s a b hs) f with h | h
  · left
    intro v hv
    obtain ⟨g,hg,hv⟩ := (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,g,h g hg,hv⟩
  · right
    intro v hv
    obtain ⟨g,hg,hv⟩ := (Finset.mem_filter.mp hv).2
    rcases h g hg with hg | hg
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g,hg,hv⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g,hg,hv⟩)

end Chambers.R232s
