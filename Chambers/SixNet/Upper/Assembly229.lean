import Chambers.SixNet.Upper.Targets229

namespace Chambers.R229s
open Classical
variable {n : ℕ} {N : Net n}

/-- The region-construction target supplies the remaining hypotheses of the
proved heavy-region ledger, hence makes every shortest support region light. -/
theorem light_regions_of_regionWalk (hRW : RegionWalk N) (h6 : N.SixNet) (hns : NoSuccess N)
    {c : ℕ} (r : Fin c → Fin n) (hb : N.Balanced r)
    (hl : (Net.rowLen r : ℕ∞) = N.balLen) (f : Tri n) (hf : f ∈ N.faces) :
    (∑ v ∈ N.regionVerts r f, N.deficit v) ≤ 5 := by
  obtain ⟨d, s, -, hs, -, -, hC, him, hlen⟩ :=
    hRW r hb.1 (R205.exists_move_of_balanced hb) f hf
  apply region_closed_light h6 hns r hb hl f hf s hs hC ?_ hlen
  intro v hv ⟨i, hi⟩
  have hmem : v ∈ Finset.univ.image s := by
    rw [him]
    exact Finset.mem_inter.mpr ⟨hv, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩⟩
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
  exact ⟨j, hj⟩

end Chambers.R229s
