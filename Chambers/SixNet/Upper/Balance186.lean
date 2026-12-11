import Chambers.SixNet.Upper.Region185

namespace Chambers.R186
variable {n c : ℕ} {N : Net n}

/-- A winding with two distinct face values partitions all unvisited
vertices into exactly the two corresponding level sets. -/
theorem two_level_partition (r : Fin c → Fin n) (Q : Tri n → ℤ)
    (hQ : N.IsWinding r Q) (a b : ℤ) (hab : a≠b)
    (hvals : ∀ f∈N.faces,Q f=a ∨ Q f=b) :
    Disjoint (N.levelSet r Q a) (N.levelSet r Q b) ∧
    (N.levelSet r Q a ∪ N.levelSet r Q b)=
      Finset.univ\Finset.univ.image r := by
  classical
  constructor
  · apply Finset.disjoint_left.mpr
    intro v ha hb
    obtain ⟨f,hf,hvf⟩ := N.exists_face_of_vertex v
    have h₁ := (Finset.mem_filter.mp ha).2.2 f hf hvf
    have h₂ := (Finset.mem_filter.mp hb).2.2 f hf hvf
    exact hab (h₁.symm.trans h₂)
  · ext v
    constructor
    · intro hv
      have hoff : ∀ i,r i≠v := by
        rcases Finset.mem_union.mp hv with ha | hb
        · exact (Finset.mem_filter.mp ha).2.1
        · exact (Finset.mem_filter.mp hb).2.1
      simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_image]
      exact fun ⟨i,hi⟩ => hoff i hi
    · intro hv
      have hoff : ∀ i,r i≠v := by
        intro i hi
        exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)
      obtain ⟨f,hf,hvf⟩ := N.exists_face_of_vertex v
      obtain ⟨l,hl,_⟩ := R180.winding_vertex_level hQ v hoff
      have hlf := (Finset.mem_filter.mp hl).2.2 f hf hvf
      rcases hvals f hf with ha | hb
      · exact Finset.mem_union.mpr (Or.inl (by simpa only [← hlf,ha] using hl))
      · exact Finset.mem_union.mpr (Or.inr (by simpa only [← hlf,hb] using hl))

end Chambers.R186
