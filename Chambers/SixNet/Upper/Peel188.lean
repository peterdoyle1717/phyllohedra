import Chambers.SixNet.Upper.Peel186
import Chambers.SixNet.Upper.Screw184

namespace Chambers.R188
open PC
variable {n c : ℕ} {N : Net n}

/-- The concrete peeling goal for a specified face set, row and final
vertex: an actual same-slot grid path records every net face in `F` once
positively and every other net face zero times. -/
def Peels (N : Net n) (F : Finset (Tri n)) (R : Fin c → Fin n) (a : Fin n) : Prop :=
  ∃ xs,GPath N R (fun _ => a) xs ∧ ∀ f∈N.faces,
    sgn f xs=(if f∈F then 1 else 0) ∧ cov f xs=(if f∈F then 1 else 0)

end Chambers.R188
