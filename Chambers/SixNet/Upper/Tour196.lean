import Chambers.SixNet.Upper.Tree196

set_option maxHeartbeats 2000000
namespace Chambers.R196
open EdgeSweep Classical
variable {n c : ℕ} {N : Net n}

/-- An unordered edge is in the support exactly when at least one of its
nonpause directed counts is positive. -/
theorem support_count (R : Fin c → Fin n) (a b : Fin n) :
    Net.SuppEdge R a b ↔ a≠b ∧
      (0 < (Finset.univ.filter fun i => R i=a ∧ R (next i)=b).card ∨
       0 < (Finset.univ.filter fun i => R i=b ∧ R (next i)=a).card) := by
  classical
  simp only [Finset.card_pos, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i,hi,h | h⟩
    · exact ⟨fun he => hi (h.1.trans (he.trans h.2.symm)), Or.inl ⟨i,h⟩⟩
    · exact ⟨fun he => hi (h.1.trans (he.symm.trans h.2.symm)), Or.inr ⟨i,h⟩⟩
  · rintro ⟨hne,⟨i,h⟩ | ⟨i,h⟩⟩
    · exact ⟨i,fun he => hne (h.1.symm.trans (he.trans h.2)),Or.inl h⟩
    · exact ⟨i,fun he => hne (h.2.symm.trans (he.symm.trans h.1)),Or.inr h⟩

end Chambers.R196
