import Chambers.SixNet.Upper.Targets229o

/-! Round 230, Opus seat, item 385(b)(9): `SweepAtRelease` PROVED. At a vertex `v` the strip releases, the faces
at `v` swept by a fan centred elsewhere are exactly the last fan faces of the slots before a visit to `v`; each is the
first fan face of the visit, which `sweep` omits. -/

namespace Chambers.R230o
open Classical Chambers.R229o
variable {n c : ℕ} {N : Net n}

theorem ne_of_edge {u w : Fin n} (h : (u, w) ∈ dirEdges N.faces) : u ≠ w := by
  obtain ⟨hf, h1, -⟩ := faceOf_link (N := N) h
  exact ne_of_mem_dirEdges (N.distinct _ hf) h1

/-- The per-slot identity: swept faces at `v` of slot `i`, plus the first fan face if `i` visits `v`, equal the
whole fan at `v` of slot `i` plus the last fan face if the next slot visits `v`. -/
theorem slot_sweep {w : Fin c → Fin n} {k : Fin c → ℕ} (hF : Fans N w k) {v : Fin n}
    (hv : ∀ t, strip N w k t ≠ v) {f : Tri n} (hfv : v ∈ f.verts) (i : Fin c) :
    (∑ m ∈ Finset.range (k i - 1), if f = N.faceOf (w (next i)) (fanVert N w i (m + 1)) then (1 : ℤ) else 0) +
      (if w (next i) = v ∧ f = N.faceOf v (w i) then 1 else 0) =
    (∑ m ∈ Finset.range (k i), if w (next i) = v ∧ f = N.faceOf v (fanVert N w i m) then (1 : ℤ) else 0) +
      (if w (next (next i)) = v ∧ f = N.faceOf v (w (next i)) then 1 else 0) := by
  have h2 := hF.two i
  have hk : k i = (k i - 1) + 1 := by omega
  rw [hk, Finset.sum_range_succ']
  simp only [Nat.add_sub_cancel]
  have hf0 : fanVert N w i 0 = w i := rfl
  rw [hf0]
  by_cases hvi : w (next i) = v
  · have hnn : w (next (next i)) ≠ v := by
      rw [← hvi]; exact (ne_of_edge (hF.edge (next i))).symm
    simp only [hvi, true_and, hnn, false_and, if_false, add_zero]
  · simp only [hvi, false_and, if_false, add_zero, Finset.sum_const_zero, zero_add]
    have hk2 : k i - 1 = (k i - 2) + 1 := by omega
    rw [hk2, Finset.sum_range_succ]
    have hzero : ∀ m ∈ Finset.range (k i - 2),
        (if f = N.faceOf (w (next i)) (fanVert N w i (m + 1)) then (1 : ℤ) else 0) = 0 := by
      intro m hm
      rw [Finset.mem_range] at hm
      rw [if_neg]
      intro hfm
      rw [hfm] at hfv
      rcases mem_verts_faceOf (fan_edge hF.edge i (m + 1)) hfv with h | h | h
      · exact hvi h.symm
      · obtain ⟨t, ht⟩ := strip_mem hF i (m := m + 1) (by omega) (by omega)
        exact hv t (ht.trans h.symm)
      · rw [← fan_succ] at h
        obtain ⟨t, ht⟩ := strip_mem hF i (m := m + 1 + 1) (by omega) (by omega)
        exact hv t (ht.trans h.symm)
    rw [Finset.sum_eq_zero hzero, zero_add, show k i - 2 + 1 = k i - 1 by omega]
    have hlast : fanVert N w i (k i - 1 + 1) = w (next (next i)) := by
      rw [show k i - 1 + 1 = k i by omega]; exact hF.last i
    have hface : N.faceOf (w (next i)) (fanVert N w i (k i - 1)) = N.faceOf (w (next (next i))) (w (next i)) := by
      rw [← hlast, fan_succ, N.faceOf_succAt (fan_edge hF.edge i (k i - 1))]
    rw [hface]
    by_cases hfe : f = N.faceOf (w (next (next i))) (w (next i))
    · have hvn : w (next (next i)) = v := by
        rw [hfe] at hfv
        rw [← hface] at hfv
        rcases mem_verts_faceOf (fan_edge hF.edge i (k i - 1)) hfv with h | h | h
        · exact absurd h.symm hvi
        · obtain ⟨t, ht⟩ := strip_mem hF i (m := k i - 1) (by omega) le_rfl
          exact absurd (ht.trans h.symm) (hv t)
        · rw [← fan_succ, hlast] at h; exact h.symm
      rw [if_pos hfe, if_pos ⟨hvn, by rw [hfe, hvn]⟩]
    · rw [if_neg hfe, if_neg]
      rintro ⟨hvn, hf'⟩
      exact hfe (by rw [hf', hvn])

/-- PROVED: item 385(b)(9), `SweepAtRelease`, with the full-degree convention left to the caller's `k`. -/
theorem sweepAtRelease : SweepAtRelease N := by
  intro c w k hF v _ hv f _ hfv
  have hs := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => slot_sweep hF hv hfv i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
  have hre : (∑ i : Fin c, if w (next (next i)) = v ∧ f = N.faceOf v (w (next i)) then (1 : ℤ) else 0) =
      ∑ i : Fin c, if w (next i) = v ∧ f = N.faceOf v (w i) then (1 : ℤ) else 0 :=
    SixNetLower.sum_next (fun i => if w (next i) = v ∧ f = N.faceOf v (w i) then (1 : ℤ) else 0)
  rw [hre] at hs
  unfold sweep
  linarith

end Chambers.R230o
