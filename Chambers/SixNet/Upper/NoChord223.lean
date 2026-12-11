import Chambers.SixNet.Upper.First223

namespace Chambers.R223
open PC Classical
variable {n d : ℕ} {N : Net n} {s : Fin d → Fin n} {G : Finset (Tri n)}

/-- The two internal spokes of a three-face sector. -/
def firstSpoke (N : Net n) (s : Fin d → Fin n) (i : Fin d) := N.succAt (s i) (s (next i))
def secondSpoke (N : Net n) (s : Fin d → Fin n) (i : Fin d) :=
  N.succAt (s i) (firstSpoke N s i)

end Chambers.R223
