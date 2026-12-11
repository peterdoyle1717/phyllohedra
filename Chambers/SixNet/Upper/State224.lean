import Chambers.SixNet.Upper.NoChord224

namespace Chambers.R224
open PC Classical
open R223 (prev next_prev prev_next)
variable {n d : ℕ} {N : Net n} {s : Fin d → Fin n} {G : Finset (Tri n)}
  {σ : Equiv.Perm (Fin d)} {k : Fin d → ℕ}

/-- The atlas bounds a sector by one original link period. -/
theorem state_bound (H : R223o.SectorState N s G σ k) (i : Fin d) :
    k i ≤ (linkOf N.faces (s i)).length := by
  by_contra hn
  have hd := (N.link (s i)).1
  have he := R223o.dart_mem (state_row H) (state_moving H) i
  have hp := R206.link_period he
  have hu := H.2.2.2.2.2.2.1 i i 0 (linkOf N.faces (s i)).length
    (by omega) (by omega) rfl (by simpa using hp.symm)
  omega

end Chambers.R224
