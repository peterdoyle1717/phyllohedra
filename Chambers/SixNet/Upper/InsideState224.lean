import Chambers.SixNet.Upper.InsideCover224

namespace Chambers.R224
open PC Classical
open R223 (prev next_prev prev_next)
variable {n c d : ℕ} {N : Net n}

theorem first_inside_inner_not_support (r : Fin c → Fin n) (F : Finset (Tri n)) (s : Fin d → Fin n)
    (hr : N.IsRow r) (hC : R203.ContourData N r F) (hA : R205.ActualContour N r F s)
    (k : Fin d → ℕ)
    (hmem : ∀ i t, t < k i → N.faceOf (s i) ((N.succAt (s i))^[t] (s (next i))) ∈ F)
    (i : Fin d) (t : ℕ) (ht : 0 < t) (htk : t < k i) :
    ¬ Net.SuppEdge r (s i) ((N.succAt (s i))^[t] (s (next i))) := by
  intro hs
  have hf := hmem i t htk
  have he := R205.suppEdge_dir hr (R205.dart_of_count hA.1 i).1
  have hrot := N.faceOf_succAt (R182.iterate_neighbour he (t-1))
  rw [← Function.iterate_succ_apply' (N.succAt (s i)) (t-1) (s (next i)),
    show (t-1).succ=t by omega] at hrot
  have hg := hmem i (t-1) (by omega)
  rw [← hrot] at hg
  rcases hC.2.2.2.2 _ _ hs with h | h
  · exact h hf
  · exact h hg

end Chambers.R224
