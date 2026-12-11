import Chambers.SixNet.Upper.Balance186
import Chambers.Examples.Nets
import Chambers.Ring
import Chambers.SixNet.Upper.Patch191
import Chambers.SixNet.Upper.Peel186
import Chambers.SixNet.Upper.Peel188
import Chambers.SixNet.Upper.Step188

/-! Round 194 (Opus seat): SimpleShortest. A simple cycle leaves at most two face regions (a combinatorial Jordan
curve theorem, from the `ZMod 2` homology of the net), so SimpleShortest implies SmallShortest. Add-only. -/

namespace Chambers.R194o
open Matrix
variable {n : ℕ} {N : Net n}

/-- Region-adjacency is symmetric. -/
theorem regionAdj_symm {c : ℕ} {r : Fin c → Fin n} {f g : Tri n} (h : N.RegionAdj r f g) : N.RegionAdj r g f := by
  obtain ⟨hf, hg, e, he, he', hs⟩ := h
  exact ⟨hg, hf, (e.2, e.1), he', he, fun h' => hs ((R185.supp_symm r _ _).mp h')⟩

/-- A face of a region determines the region. -/
theorem regionFaces_eq_of_mem {c : ℕ} (r : Fin c → Fin n) {f g : Tri n}
    (hg : g ∈ R188.regionFaces N r f) : R188.regionFaces N r g = R188.regionFaces N r f := by
  classical
  have hfg : Relation.ReflTransGen (N.RegionAdj r) f g := by
    unfold R188.regionFaces at hg; exact (Finset.mem_filter.mp hg).2
  have hgf : Relation.ReflTransGen (N.RegionAdj r) g f :=
    Relation.ReflTransGen.symmetric (fun _ _ h => regionAdj_symm h) hfg
  ext h
  unfold R188.regionFaces
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hfg.trans h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hgf.trans h2⟩⟩

end Chambers.R194o
