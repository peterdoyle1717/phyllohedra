import Chambers.SixNet.Upper.RingLocal233s

namespace Chambers.R233s
open Classical R205 R206 R229s R230s R231s R232s
variable {n : ℕ}

theorem ringPushSite (N : Net n) : R232s.RingPushSite N := by
  intro h6 _ c r F hr hb hl hnoFF hX
  obtain ⟨i,f,hf,g,hg,hif,hig,hfX,hgX,hfg⟩ :=
    ring_mixed_vertex r F hr (exists_move_of_balanced hb) hnoFF hX
  exact ring_local_site h6 r F hr hb hl hnoFF (r i) f g hf hg hif hig hfX hgX hfg

end Chambers.R233s
