import Chambers.SixNet.Upper.Screw184

namespace Chambers.R185
variable {n c d : ℕ} {N : Net n}

/-- Support pairs are symmetric, including canceled traversals. -/
theorem supp_symm (r : Fin c → Fin n) (a b : Fin n) :
    Net.SuppEdge r a b ↔ Net.SuppEdge r b a := by
  simp only [Net.SuppEdge]
  constructor <;> rintro ⟨i,hi,h | h⟩ <;> exact ⟨i,hi,by tauto⟩

end Chambers.R185
