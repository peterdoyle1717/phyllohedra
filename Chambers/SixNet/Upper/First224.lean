import Chambers.SixNet.Upper.State224

namespace Chambers.R224
open PC Classical
open R223 (prev next_prev prev_next succ_spoke_injective)
variable {n c d : ℕ} {N : Net n}

/-- Positive, disjoint identity sectors exclude all row germs from their interiors. -/
theorem positive_identity_planar (s : Fin d → Fin n) (k : Fin d → ℕ)
    (hrow : N.IsRow s) (hmov : ∀ i, s i ≠ s (next i)) (hpos : ∀ i, 0 < k i)
    (hend : ∀ i, (N.succAt (s i))^[k i] (s (next i)) = s (prev i))
    (huniq : ∀ i j a b, a < k i → b < k j → s i = s j →
      (N.succAt (s i))^[a] (s (next i)) = (N.succAt (s j))^[b] (s (next j)) → i=j ∧ a=b) :
    ∀ i t, 0 < t → t < k i → ∀ j, s j = s i →
      (N.succAt (s i))^[t] (s (next i)) ≠ s (next j) ∧
      ∀ j', next j' = j → (N.succAt (s i))^[t] (s (next i)) ≠ s j' := by
  intro i t ht htk j hv
  constructor
  · intro hz
    have hh := huniq i j t 0 htk (hpos j) hv.symm (by simpa using hz)
    omega
  · intro j' hj' hz
    have hp : j' = prev j := by apply SixNetLower.next_injective; rw [hj',next_prev]
    have hj := hend j
    rw [hv] at hj
    have he := R223o.dart_mem hrow hmov i
    have hej := R223o.dart_mem hrow hmov j
    have heq : (N.succAt (s i))^[t-1] (s (next i)) =
        (N.succAt (s i))^[k j-1] (s (next j)) := by
      apply succ_spoke_injective (R182.iterate_neighbour he (t-1))
        (by simpa only [hv] using R182.iterate_neighbour hej (k j-1))
      rw [← Function.iterate_succ_apply' (N.succAt (s i)) (t-1) (s (next i)),
        ← Function.iterate_succ_apply' (N.succAt (s i)) (k j-1) (s (next j)),
        show (t-1).succ=t by omega,show (k j-1).succ=k j by have := hpos j; omega]
      exact hz.trans (by rw [hp]; exact hj.symm)
    have hh := huniq i j (t-1) (k j-1) (by omega) (by have := hpos j; omega)
      hv.symm (by simpa only [hv] using heq)
    obtain ⟨rfl,hh⟩ := hh
    omega

/-- Off-mass is the existing side-mass when the side is a subset of the net faces. -/
theorem offMass_eq_sideMass (s : Fin d → Fin n) (G : Finset (Tri n))
    (hG : ∀ f ∈ G, f ∈ N.faces) : R223o.offMass N s G = R223.sideMass N s G := by
  unfold R223o.offMass R223.sideMass R223.sideInterior
  congr 1
  ext v
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hoff,f,_,hf,hvf⟩
    exact ⟨hoff,f,hf,hvf⟩
  · rintro ⟨hoff,f,hf,hvf⟩
    exact ⟨hoff,f,hG f hf,hf,hvf⟩

theorem numCycles_one : R223o.numCycles (1 : Equiv.Perm (Fin d)) = d := by
  simp [R223o.numCycles]

end Chambers.R224
