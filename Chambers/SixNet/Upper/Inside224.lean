import Chambers.SixNet.Upper.Preserve224

namespace Chambers.R224
open PC Classical
open R223 (prev next_prev prev_next)
variable {n c d : ℕ} {N : Net n}

/-- The first inside fan ends before one full link turn, at an actual incoming contour dart. -/
theorem first_inside_run (r : Fin c → Fin n) (F : Finset (Tri n)) (s : Fin d → Fin n)
    (hr : N.IsRow r) (hC : R203.ContourData N r F) (hA : R205.ActualContour N r F s) (i : Fin d) :
    ∃ k : ℕ, k < (linkOf N.faces (s i)).length ∧
      (∀ t < k, N.faceOf (s i) ((N.succAt (s i))^[t] (s (next i))) ∈ F) ∧
      N.faceOf (s i) ((N.succAt (s i))^[k] (s (next i))) ∉ F ∧
      ∃ j : Fin d, s j = s i ∧ (N.succAt (s i))^[k] (s (next i)) = s (prev j) := by
  have hd := R205.dart_of_count hA.1 i
  have he := R205.suppEdge_dir hr hd.1
  let D := (linkOf N.faces (s i)).length
  have hD : 3 ≤ D := (N.link (s i)).1
  have hlast := R182.iterate_neighbour he (D-1)
  have hend : N.succAt (s i) ((N.succAt (s i))^[D-1] (s (next i))) = s (next i) := by
    rw [← Function.iterate_succ_apply' (N.succAt (s i)) (D-1) (s (next i)),show (D-1).succ=D by omega]
    exact R206.link_period he
  have hface := N.faceOf_succAt hlast
  rw [hend] at hface
  have hex : ∃ k : ℕ, k < D ∧ N.faceOf (s i) ((N.succAt (s i))^[k] (s (next i))) ∉ F :=
    ⟨D-1,by omega,by rw [← hface]; exact hd.2⟩
  let k := Nat.find hex
  have hk : k < D := (Nat.find_spec hex).1
  have hkF : N.faceOf (s i) ((N.succAt (s i))^[k] (s (next i))) ∉ F := (Nat.find_spec hex).2
  have hbefore : ∀ t < k, N.faceOf (s i) ((N.succAt (s i))^[t] (s (next i))) ∈ F := by
    intro t ht
    by_contra hn
    have hh := Nat.find_min' hex ⟨lt_trans ht hk,hn⟩
    omega
  refine ⟨k,hk,hbefore,hkF,?_⟩
  let z := (N.succAt (s i))^[k] (s (next i))
  have hez := R182.iterate_neighbour he k
  have hsupp : Net.SuppEdge r (s i) z := by
    by_cases hk0 : k = 0
    · simpa only [z,hk0,Function.iterate_zero,Function.id_def] using hd.1
    · have hp : 0 < k := by omega
      have hprev := hbefore (k-1) (by omega)
      have heprev := R182.iterate_neighbour he (k-1)
      have hrot := N.faceOf_succAt heprev
      have heq : N.succAt (s i) ((N.succAt (s i))^[k-1] (s (next i))) = z := by
        rw [← Function.iterate_succ_apply' (N.succAt (s i)) (k-1) (s (next i)),show (k-1).succ=k by omega]
      rw [heq] at hrot
      have hrF : N.faceOf z (s i) ∈ F := hrot.symm ▸ hprev
      exact (R185.supp_symm r _ _).mp
        (R206.supp_of_frontier hC.2.2.1 (N.dirEdges_symm _ hez) hrF hkF)
  have hdin : R205.ContourDart N r F z (s i) := ⟨(R185.supp_symm r _ _).mp hsupp,hkF⟩
  obtain ⟨l,hl,hln⟩ := R205.exists_of_dart hA.1 hdin
  exact ⟨next l,hln,by simpa only [prev_next] using hl.symm⟩

/-- Concrete inside fan lengths and endpoint slots; permutation and atlas are separate obligations. -/
theorem first_inside_runs (r : Fin c → Fin n) (F : Finset (Tri n)) (s : Fin d → Fin n)
    (hr : N.IsRow r) (hC : R203.ContourData N r F) (hA : R205.ActualContour N r F s) :
    ∃ (k : Fin d → ℕ) (τ : Fin d → Fin d),
      (∀ i, k i < (linkOf N.faces (s i)).length) ∧
      (∀ i t, t < k i → N.faceOf (s i) ((N.succAt (s i))^[t] (s (next i))) ∈ F) ∧
      (∀ i, N.faceOf (s i) ((N.succAt (s i))^[k i] (s (next i))) ∉ F) ∧
      (∀ i, s (τ i) = s i) ∧
      ∀ i, (N.succAt (s i))^[k i] (s (next i)) = s (prev (τ i)) := by
  choose k hk hmem hout τ hτ hend using first_inside_run r F s hr hC hA
  exact ⟨k,τ,hk,hmem,hout,hτ,hend⟩

end Chambers.R224
