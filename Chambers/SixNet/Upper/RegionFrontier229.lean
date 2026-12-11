import Chambers.SixNet.Upper.RegionBalance229
import Chambers.SixNet.Upper.Targets229

namespace Chambers.R229s
open Classical R205 R206
variable {n c : ℕ} {N : Net n}

/-- Every old support region has a dart; zero darts would give a constant
indicator winding and force every face into the region. -/
theorem region_darts_nonempty (r : Fin c → Fin n) (hr : N.IsRow r)
    (hm : ∃ i, r i ≠ r (next i)) (f : Tri n) (hf : f ∈ N.faces) :
    Nonempty (Dart N r (N.faces.toFinset \ R188.regionFaces N r f)) := by
  let F := N.faces.toFinset \ R188.regionFaces N r f
  by_contra hn
  have hnone : ∀ a b, ¬ ContourDart N r F a b := fun a b hd => hn ⟨⟨(a,b),hd⟩⟩
  let s : Fin 0 → Fin n := Fin.elim0
  have hD : DartCounts N r F s := by
    refine ⟨fun i => Fin.elim0 i, fun a b => ?_⟩
    rw [if_neg (hnone a b)]
    simp
  have hW := region_dart_winding r hr f s hD
  have h0 : N.IsWinding s (fun _ => 0) := R180.zero_winding s (fun e => by simp [Net.walkChain])
  obtain ⟨z, hz⟩ := R180.winding_unique hW h0
  have hself : f ∈ R188.regionFaces N r f := R188.mem_regionFaces_self N r hf
  have hnot : f ∉ F := fun h => (Finset.mem_sdiff.mp h).2 hself
  have hz0 : z = 0 := by
    have hh := hz f hf
    simpa only [show f ∉ N.faces.toFinset \ R188.regionFaces N r f from hnot, if_neg, zero_add] using hh.symm
  obtain ⟨i, hi⟩ := hm
  have hs : Net.SuppEdge r (r i) (r (next i)) := ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩
  have he := N.dirEdges_symm _ (suppEdge_dir hr hs)
  have hg := (N.faceOf_spec he).1
  have hnotg : N.faceOf (r (next i)) (r i) ∉ F := by
    intro hgF
    have hh := hz _ hg
    rw [if_pos hgF, hz0] at hh
    norm_num at hh
  exact hnone _ _ ⟨hs, hnotg⟩

/-- Connectivity of the explicit right-region dart graph. This is a
named target, with no proof installed as a field or an assumption on Net. -/
def RegionDartsConnected (N : Net n) : Prop :=
  ∀ {c : ℕ} (r : Fin c → Fin n), N.IsRow r → (∃ i, r i ≠ r (next i)) →
  ∀ f ∈ N.faces,
  ∀ i j : Dart N r (N.faces.toFinset \ R188.regionFaces N r f),
    Relation.EqvGen (fun a b : Dart N r (N.faces.toFinset \ R188.regionFaces N r f) => a.val.2 = b.val.1) i j

/-- Connectivity is now the sole missing premise for the region constructor. -/
theorem regionWalk_of_connected (hconn : RegionDartsConnected N) : RegionWalk N := by
  intro c r hr hm f hf
  obtain ⟨seed⟩ := region_darts_nonempty r hr hm f hf
  obtain ⟨d, s, hd, hs, hD, -⟩ := dart_row_of_balanced_connected r _ hr seed
    (region_darts_balanced r hr f) (hconn r hr hm f hf)
  exact ⟨d, s, hd, hs, hD.1, hD, region_dart_contourData r hr f hf s hD,
    region_dart_image r hr hm f hf s hD, region_dart_length r hr f s hD⟩
end Chambers.R229s
