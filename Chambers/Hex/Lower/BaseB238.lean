import Chambers.Hex.Lower.Passage238

namespace Chambers.R238
open R237
variable {n : ℕ} {N : Net n}

@[simp] theorem passage_back (a b r r' u : Fin n) : passage a b b a r r' u = 0 := by
  simp [passage]

/-- The corner difference of a passage is independent of the endpoint choices. -/
theorem passage_corner_difference (a b c d r r' s s' u v : Fin n) :
    passage a b c d s s' u - passage a b c d r r' u =
      passage a b c d s s' v - passage a b c d r r' v := by
  unfold passage
  split_ifs <;> omega

/-- A rounded window passage contributes zero at a different corner. -/
theorem passage_window {f : Tri n} (hf : f ∈ N.faces) {a b c d v u : Fin n}
    (he : (a,b) ∈ f.dirEdges) (he' : (d,c) ∈ f.dirEdges)
    (hv : v = a ∨ v = b) (hv' : v = c ∨ v = d) (huv : u ≠ v) :
    passage a b c d v v u = 0 := by
  have hd := N.distinct f hf
  rcases f with ⟨p,q,t⟩
  obtain ⟨hpq,hqt,htp⟩ := hd
  have hqp := Ne.symm hpq
  have htq := Ne.symm hqt
  have hpt := Ne.symm htp
  simp only [Tri.dirEdges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he he'
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases he' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hv with rfl | rfl <;> rcases hv' with hh | hh <;> simp_all [passage]

/-- The cyclic two-crossing case of tightening: any lazy loop on one crossed
edge contracts to its first vertex in the same slots, with zero signed count. -/
theorem two_crossing_strip {c : ℕ} (r : Fin (c+1) → Fin n)
    {f : Tri n} (hf : f ∈ N.faces) {a b : Fin n}
    (he : (a,b) ∈ f.dirEdges) (hr : ∀ i, r i = a ∨ r i = b) :
    ∃ P : Strip N (c+1), P.sweep.row 0 = r ∧
      P.sweep.row (Fin.last P.sweep.T) = (fun _ => r 0) ∧
      ∀ g ∈ N.faces, P.sweep.signedCount g = 0 := by
  have ha : Corner f a ∧ Corner f b := by
    rcases f with ⟨p,q,t⟩
    simp only [Tri.dirEdges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [Corner]
  have hlocal : ∀ i, Corner f (r i) := by
    intro i
    rcases hr i with h | h <;> rw [h]
    exacts [ha.1,ha.2]
  let P := faceFanStrip r hf hlocal
  refine ⟨P,rfl,rfl,?_⟩
  intro g hg
  rw [faceFan_count r hf hlocal hg]
  apply Finset.sum_eq_zero
  intro i _
  apply faceMatch_deg hg
  rcases hr 0 with h0 | h0 <;> rcases hr i with hi | hi <;>
    rcases hr (next i) with hn | hn <;> simp [h0,hi,hn]
end Chambers.R238
