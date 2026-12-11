import Chambers.SixNet.Upper.Fresh224o

/-! Round 224 (Opus seat). The diamond with an occupied apex: the two faces lie in one sector at the apex,
consecutively and not at its end (PROVED, from (2d) at the moving slot); the residual state is stated exactly
(`DiamondOccupiedState`); `DiamondResidual` follows from it and `diamond_fresh`; and `LeftPeels` follows from
the screw, the ear, the occupied diamond, the spike and the first-contour states. Add-only. -/

namespace Chambers.R224o
open PC Classical R223o
variable {n : ℕ} {N : Net n}

/-- PROVED: at an occupied apex `w`, the face `f = (v, w, a)` sits at corner `t` of one sector `p` at `w` with
`t + 2 ≤ k p`: the face `g = (v, b, w)` follows it in the same sector. If `f` were the last face of `p`, the sector
of `p` would end at the dart `v → w`, an edge of the row at `v` strictly inside the sector of `c`, against (2d). -/
theorem occupied_corner {d : ℕ} {s : Fin d → Fin n} {G : Finset (Tri n)} {σ : Equiv.Perm (Fin d)}
    {k : Fin d → ℕ} (h : SectorState N s G σ k) (i c : Fin d) (hic : next i = c) (hc : σ c = c)
    (hk : k c = 2) (hocc : ∃ x, s x = N.succAt (s c) (s (next c))) :
    ∃ p t, t + 2 ≤ k p ∧ s p = N.succAt (s c) (s (next c)) ∧
      (N.succAt (s p))^[t] (s (next p)) = s i := by
  obtain ⟨hvb, hvw, hsw, hbw, hab, hwa, hic', hnci, hncc, hwa_d, hav_d, hbw_d, hwv_d, hf1, hf2, hg1, hg2,
    hwv, hwa', hav, hbw', hD2, hD1, hσj, hjc, hji, hsj, hki, hkj, hjend⟩ := diamond_setup h i c hic hc hk
  obtain ⟨hrow, hmov, hGf, hσs, hend, hsec, huniq, hcov, hplan, hinv, hwind, h4, h5⟩ := h
  have hfG : N.faceOf (s c) (N.succAt (s c) (s (next c))) ∈ G := by
    have := hsec c 1 (by omega); simpa using this
  obtain ⟨p, t, ht, hsp, hpt⟩ := hcov _ _ hwa_d hocc (by rw [hf1]; exact hfG)
  refine ⟨p, t, ?_, hsp, by rw [hsp]; exact hpt⟩
  by_contra hlt
  have htp : t + 1 = k p := by omega
  obtain ⟨y, hy⟩ := exists_prev (σ p)
  have he := hend p y hy
  rw [← htp, Function.iterate_succ_apply', hsp, hpt, hwa'] at he
  -- `s y = v`, and the dart `y → next y` runs `v → w`
  have hny : s (next y) = N.succAt (s c) (s (next c)) := by rw [hy, hσs, hsp]
  have := (hplan c 1 (by omega) (by omega) y he.symm).1
  exact this (by rw [hny]; rfl)

/-- The residual state of the diamond at an occupied apex. With `p`, `t` as in `occupied_corner`, slot `c`
moves to the apex `w`; the sector of `p` splits into its first `t` faces (kept at `p`, now ending at the dart
`a → w` into `c`) and its last `k p - t - 2` faces (given to `c`); `σ' = σ * swap p c` splices `c` after `p`; the
sectors of `i` and of `σ⁻¹ (next c)` each lose one face. -/
def DiamondOccupiedState (N : Net n) : Prop :=
  N.SixNet → ∀ {d : ℕ} (s : Fin d → Fin n) (G : Finset (Tri n)) (σ : Equiv.Perm (Fin d)) (k : Fin d → ℕ)
    (i c p : Fin d) (t : ℕ), SectorState N s G σ k → next i = c → σ c = c → k c = 2 → t + 2 ≤ k p →
    s p = N.succAt (s c) (s (next c)) → (N.succAt (s p))^[t] (s (next p)) = s i →
    SectorState N (Function.update s c (N.succAt (s c) (s (next c))))
      ((G.erase (N.faceOf (s c) (N.succAt (s c) (s (next c))))).erase (N.faceOf (s c) (s (next c))))
      (σ * Equiv.swap p c)
      (fun x => if x = c then k p - t - 2 else if x = p then t else if x = i then k x - 1
        else if x = σ.symm (next c) then k x - 1 else k x)

/-- Splicing a fixed point into another cycle lowers the
number of cycles by one. -/
def NumCyclesSplice : Prop :=
  ∀ {d : ℕ} (σ : Equiv.Perm (Fin d)) (p c : Fin d), σ c = c → p ≠ c →
    numCycles (σ * Equiv.swap p c) + 1 = numCycles σ

/-- PROVED: `DiamondResidual` from the fresh case (`diamond_fresh`) and the occupied state. -/
theorem diamondResidual_of_occupied (hO : DiamondOccupiedState N) : DiamondResidual N := by
  intro hsix d s G σ k i h hc hk
  by_cases hocc : ∃ x, s x = N.succAt (s (next i)) (s (next (next i)))
  · obtain ⟨p, t, htp, hsp, hpt⟩ := occupied_corner h i (next i) rfl hc hk hocc
    exact ⟨_, _, hO hsix s G σ k i (next i) p t h rfl hc hk htp hsp hpt⟩
  · simp only [not_exists] at hocc
    exact ⟨_, _, diamond_fresh hsix h i (next i) rfl hc hk hocc⟩

/-- PROVED: `LeftPeels` from the screw, the ear, the occupied diamond, the spike and the first-contour states. -/
theorem leftPeels_of_open (hscrew : ScrewDescends N) (hE : EarResidual N) (hO : DiamondOccupiedState N)
    (hS : SpikeResidual N) (hF : FirstStates N) : R205.LeftPeels N :=
  leftPeels_of hscrew hE (diamondResidual_of_occupied hO) hS hF

end Chambers.R224o
