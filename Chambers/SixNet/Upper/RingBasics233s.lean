import Chambers.SixNet.Upper.Descent232s
import Chambers.SixNet.Upper.Finish229o

namespace Chambers.R233s
open Classical R205 R206 R229s R230s R231s R232s
variable {n c : ℕ} {N : Net n}

theorem moving_rev (r : Fin c → Fin n) (hm : ∀ i, r i ≠ r (next i)) :
    ∀ i, (r ∘ Fin.rev) i ≠ (r ∘ Fin.rev) (next i) := by
  intro i h
  have hh := hm (Fin.rev (next i))
  rw [next_rev_next] at hh
  exact hh h.symm

theorem pairRow_complement_rev (r : Fin c → Fin n) (F : Finset (Tri n))
    (hr : R229o.PairRow N r F) :
    R229o.PairRow N (r ∘ Fin.rev) (N.faces.toFinset \ F) := by
  refine ⟨isRow_rev hr.1, moving_rev r hr.2.1, ?_,
    R223.winding_complement_rev r F hr.1 hr.2.2.2.1, ?_⟩
  · intro f hf; exact List.mem_toFinset.mp (Finset.mem_sdiff.mp hf).1
  · intro i j hi hj
    have heq := hr.2.2.2.2 (Fin.rev (next i)) (Fin.rev (next j)) hj
      (by simpa only [next_rev_next] using hi)
    exact bij_rev_next.1 heq

theorem support_rev (r : Fin c → Fin n) (a b : Fin n) :
    Net.SuppEdge (r ∘ Fin.rev) a b ↔ Net.SuppEdge r a b := by
  have forward : ∀ s : Fin c → Fin n, Net.SuppEdge (s ∘ Fin.rev) a b → Net.SuppEdge s a b := by
    intro s h
    obtain ⟨i,hi,h | h⟩ := h
    · refine ⟨Fin.rev (next i),?_,Or.inr ?_⟩
      · simpa only [next_rev_next] using hi.symm
      · simpa only [next_rev_next] using And.intro h.2 h.1
    · refine ⟨Fin.rev (next i),?_,Or.inl ?_⟩
      · simpa only [next_rev_next] using hi.symm
      · simpa only [next_rev_next] using And.intro h.2 h.1
  refine ⟨forward r,fun h => ?_⟩
  have hh : Net.SuppEdge ((r ∘ Fin.rev) ∘ Fin.rev) a b := by simpa [Function.comp_def] using h
  exact forward _ hh

theorem rowLen_rev (r : Fin c → Fin n) (hm : ∀ i, r i ≠ r (next i)) :
    Net.rowLen (r ∘ Fin.rev) = Net.rowLen r := by
  have hm' := moving_rev r hm
  unfold Net.rowLen
  rw [Finset.filter_eq_self.mpr (fun i _ => hm' i),
    Finset.filter_eq_self.mpr (fun i _ => hm i)]

theorem regionFaces_rev (r : Fin c → Fin n) (f : Tri n) :
    R188.regionFaces N (r ∘ Fin.rev) f = R188.regionFaces N r f := by
  have ha : N.RegionAdj (r ∘ Fin.rev) = N.RegionAdj r := by
    funext a b
    simp only [Net.RegionAdj,support_rev]
  simp only [R188.regionFaces,ha]

theorem shortest_pair_no_distinct_XX (r : Fin c → Fin n) (F : Finset (Tri n))
    (hr : R229o.PairRow N r F) (hb : N.Balanced r)
    (hl : (Net.rowLen r : ℕ∞) = N.balLen) (a b : Fin n) (hab : Net.SuppEdge r a b)
    (hX : N.faceOf a b ∉ F) (hX' : N.faceOf b a ∉ F) :
    R188.regionFaces N r (N.faceOf a b) = R188.regionFaces N r (N.faceOf b a) := by
  have he := suppEdge_dir hr.1 hab
  have hh := shortest_pair_no_distinct_FF (r ∘ Fin.rev) (N.faces.toFinset \ F)
    (pairRow_complement_rev r F hr) (R229o.balanced_rev hb)
    (by rw [rowLen_rev r hr.2.1]; exact hl) a b ((support_rev r a b).mpr hab)
    (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (N.faceOf_spec he).1,hX⟩)
    (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (N.faceOf_spec (N.dirEdges_symm _ he)).1,hX'⟩)
  simpa only [regionFaces_rev] using hh

end Chambers.R233s
