import Chambers.SixNet.Upper.DiamondResidual183

namespace Chambers.R184
variable {n c : ℕ} {N : Net n}

/-- An unused undirected pair has zero signed walk-chain coefficient. -/
theorem chain_zero_of_not_support (r : Fin c → Fin n) (a b : Fin n)
    (he : ¬ Net.SuppEdge r a b) : Net.walkChain r (a,b)=0 := by
  by_cases hab : a=b
  · subst b
    apply Finset.sum_eq_zero
    intro i _
    simp [edgeVec,and_comm]
  · apply Finset.sum_eq_zero
    intro i _
    have h₁ : (a,b)≠(r i,r (next i)) := by
      intro hh
      obtain ⟨ha,hb⟩ := Prod.mk.inj hh
      exact he ⟨i,by rw [← ha,← hb]; exact hab,Or.inl ⟨ha.symm,hb.symm⟩⟩
    have h₂ : (a,b)≠(r (next i),r i) := by
      intro hh
      obtain ⟨ha,hb⟩ := Prod.mk.inj hh
      exact he ⟨i,by rw [← hb,← ha]; exact Ne.symm hab,Or.inr ⟨hb.symm,ha.symm⟩⟩
    simp [edgeVec,h₁,h₂]

/-- Winding is constant across every existing support-region adjacency. -/
theorem winding_region_adj {r : Fin c → Fin n} {Q : Tri n → ℤ}
    (hQ : N.IsWinding r Q) {f g : Tri n} (hfg : N.RegionAdj r f g) : Q f=Q g := by
  obtain ⟨hf,hg,⟨a,b⟩,he,he',hnot⟩ := hfg
  have hab := N.mem_dirEdges_of_mem_face hf he
  have h := R180.winding_differences hQ hab
  rw [N.faceOf_eq_of_mem hf he,N.faceOf_eq_of_mem hg he',
    chain_zero_of_not_support r a b hnot] at h
  omega

/-- Winding is constant on a support region, including its initial face. -/
theorem winding_region {r : Fin c → Fin n} {Q : Tri n → ℤ}
    (hQ : N.IsWinding r Q) {f g : Tri n}
    (hfg : Relation.ReflTransGen (N.RegionAdj r) f g) : Q f=Q g := by
  induction hfg with
  | refl => rfl
  | tail _ h ih => exact ih.trans (winding_region_adj hQ h)

end Chambers.R184
