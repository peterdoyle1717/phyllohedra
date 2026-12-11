import Chambers.SixNet.Upper.Audit180
import Chambers.SixNet.Upper.DiamondResidual183
import Chambers.SixNet.Upper.Leaf194
import Chambers.SixNet.Upper.Peel191
import Chambers.SixNet.Upper.Simple194

/-! Round 223 (Opus seat). The sector state of item 378(c), as corrected in the round-223 answer, the choice
(Gauss–Bonnet as a number: either a fixed slot with `k ≤ 2`, or `σ = 1`, every `k = 3` and interior mass `6`), and the
existence of the exact strips of the three local moves at a fixed slot (spike, ear, diamond), read off the state.
Preservation of the state by the moves and the screw are not here. Add-only; no target is assumed. -/

namespace Chambers.R223o
open PC Classical
variable {n : ℕ} {N : Net n}

/-- The deficit mass `D` of the vertices off the row that carry a face of `G`. -/
noncomputable def offMass (N : Net n) {d : ℕ} (s : Fin d → Fin n) (G : Finset (Tri n)) : ℤ :=
  ∑ v ∈ Finset.univ.filter (fun v => (∀ i, s i ≠ v) ∧ ∃ f ∈ N.faces, f ∈ G ∧ v ∈ f.verts), N.deficit v

/-- The number of cycles of a permutation, fixed points included. -/
def numCycles {d : ℕ} (σ : Equiv.Perm (Fin d)) : ℕ :=
  σ.cycleType.card + (Finset.univ.filter fun i => σ i = i).card

/-- The sector state (378(c), corrected). A pause-free cyclic row `s`, a face set `G` (the side being contracted),
a permutation `σ` of the slots and sector sizes `k`. The sector of slot `i` turns at `s i` from the edge to
`s (next i)` through `k i` faces of `G` (`N.succAt (s i)` steps) and ends at the edge from which slot `σ i` arrives.
Clauses: (0) row, no pause, faces of the net, `s (σ i) = s i`, the sector end; (2a) sectors hold faces of `G`;
(2b) no corner in two sectors; (2c) every corner of `G` at a row vertex in a sector; (2d) no edge of the row at a
vertex lies strictly inside a sector there; (3') on slots with `k = 0`, `i ↦ σ i - 1` is an involution onto slots with
`k = 0`; (1) winding; (4) `D ≤ 6`; (5) `D + Σ_cycles (6 - Σ_cycle (3 + k)) = 6`, written with the cycle count. -/
def SectorState (N : Net n) {d : ℕ} (s : Fin d → Fin n) (G : Finset (Tri n)) (σ : Equiv.Perm (Fin d))
    (k : Fin d → ℕ) : Prop :=
  N.IsRow s ∧ (∀ i, s i ≠ s (next i)) ∧ (∀ f ∈ G, f ∈ N.faces) ∧ (∀ i, s (σ i) = s i) ∧
  (∀ i j, next j = σ i → (N.succAt (s i))^[k i] (s (next i)) = s j) ∧
  (∀ i t, t < k i → N.faceOf (s i) ((N.succAt (s i))^[t] (s (next i))) ∈ G) ∧
  (∀ i i' t t', t < k i → t' < k i' → s i = s i' →
      (N.succAt (s i))^[t] (s (next i)) = (N.succAt (s i'))^[t'] (s (next i')) → i = i' ∧ t = t') ∧
  (∀ v x, (v, x) ∈ dirEdges N.faces → (∃ i, s i = v) → N.faceOf v x ∈ G →
      ∃ i t, t < k i ∧ s i = v ∧ (N.succAt v)^[t] (s (next i)) = x) ∧
  (∀ i t, 0 < t → t < k i → ∀ j, s j = s i →
      (N.succAt (s i))^[t] (s (next i)) ≠ s (next j) ∧
      ∀ j', next j' = j → (N.succAt (s i))^[t] (s (next i)) ≠ s j') ∧
  (∀ i, k i = 0 → ∀ j, next j = σ i → k j = 0 ∧ ∀ j', next j' = σ j → j' = i) ∧
  N.IsWinding s (fun f => if f ∈ G then 1 else 0) ∧
  offMass N s G ≤ 6 ∧
  offMass N s G + 6 * (numCycles σ : ℤ) = 6 + ∑ i, (3 + (k i : ℤ))

/-- PROVED: the arithmetic of the choice. If every fixed slot has `k ≥ 3`, then `D = 6`, fixed slots have `k = 3`
and moved slots `k = 0`. -/
theorem choice_arith {d : ℕ} (σ : Equiv.Perm (Fin d)) (k : Fin d → ℕ) (D : ℤ) (hD : D ≤ 6)
    (h5 : D + 6 * (numCycles σ : ℤ) = 6 + ∑ i, (3 + (k i : ℤ)))
    (hfix : ∀ i, σ i = i → 3 ≤ k i) :
    D = 6 ∧ (∀ i, σ i = i → k i = 3) ∧ (∀ i, σ i ≠ i → k i = 0) := by
  set Fx := Finset.univ.filter fun i => σ i = i with hFx
  have hsplit : ∑ i, (3 + (k i : ℤ)) =
      ∑ i ∈ Fx, (3 + (k i : ℤ)) + ∑ i ∈ σ.support, (3 + (k i : ℤ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => σ i = i)]
    congr 1
  have hct : 2 * σ.cycleType.card ≤ σ.support.card := by
    rw [← Equiv.Perm.sum_cycleType]
    have := Multiset.card_nsmul_le_sum (s := σ.cycleType) (a := 2)
      (fun x hx => Equiv.Perm.two_le_of_mem_cycleType hx)
    simpa [mul_comm] using this
  have hF : ∑ i ∈ Fx, (3 + (k i : ℤ)) = 6 * (Fx.card : ℤ) + ∑ i ∈ Fx, ((k i : ℤ) - 3) := by
    rw [show 6 * (Fx.card : ℤ) = ∑ i ∈ Fx, (6 : ℤ) by simp [mul_comm], ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hS : ∑ i ∈ σ.support, (3 + (k i : ℤ)) = 3 * (σ.support.card : ℤ) + ∑ i ∈ σ.support, (k i : ℤ) := by
    rw [show 3 * (σ.support.card : ℤ) = ∑ i ∈ σ.support, (3 : ℤ) by simp [mul_comm],
      ← Finset.sum_add_distrib]
  have hF0 : ∀ i ∈ Fx, (0 : ℤ) ≤ (k i : ℤ) - 3 := by
    intro i hi
    have := hfix i (Finset.mem_filter.mp hi).2
    omega
  have hS0 : ∀ i ∈ σ.support, (0 : ℤ) ≤ (k i : ℤ) := fun _ _ => by positivity
  have hFn := Finset.sum_nonneg hF0
  have hSn := Finset.sum_nonneg hS0
  unfold numCycles at h5
  rw [hsplit, hF, hS] at h5
  have hct' : (2 : ℤ) * σ.cycleType.card ≤ σ.support.card := by exact_mod_cast hct
  push_cast at h5
  have hD6 : D = 6 := by linarith
  have hF00 : ∑ i ∈ Fx, ((k i : ℤ) - 3) = 0 := by linarith
  have hS00 : ∑ i ∈ σ.support, (k i : ℤ) = 0 := by linarith
  refine ⟨hD6, fun i hi => ?_, fun i hi => ?_⟩
  · have := (Finset.sum_eq_zero_iff_of_nonneg hF0).mp hF00 i (by simp [hFx, hi])
    omega
  · have := (Finset.sum_eq_zero_iff_of_nonneg hS0).mp hS00 i (Equiv.Perm.mem_support.mpr hi)
    exact_mod_cast this

/-- The cyclic successor as a permutation. -/
noncomputable def nextE (d : ℕ) : Equiv.Perm (Fin d) :=
  Equiv.ofBijective next (Finite.injective_iff_bijective.mp SixNetLower.next_injective)

theorem nextE_apply {d : ℕ} (i : Fin d) : nextE d i = next i := rfl

/-- PROVED: a row whose slots are paired by a permutation `τ` with each dart reversed has zero chain. -/
theorem walkChain_zero_of_reversal {d : ℕ} (s : Fin d → Fin n) (τ : Equiv.Perm (Fin d))
    (h1 : ∀ i, s (τ i) = s (next i)) (h2 : ∀ i, s (next (τ i)) = s i) (e : Fin n × Fin n) :
    Net.walkChain s e = 0 := by
  have hrev : Net.walkChain s e = -Net.walkChain s e := by
    unfold Net.walkChain
    have hc := Equiv.sum_comp τ (fun i => edgeVec (s i) (s (next i)) e)
    conv_lhs => rw [← hc]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [h1, h2]
    simp only [edgeVec]
    ring
  linarith

/-- PROVED: a set of slots closed under `next` and meeting the row is every slot. -/
theorem closed_next_univ {d : ℕ} (A : Fin d → Prop) (h : ∀ i, A i → A (next i)) (i0 : Fin d) (h0 : A i0) :
    ∀ j, A j := by
  intro j
  obtain ⟨m, rfl⟩ := R194.next_reaches i0 j
  induction m with
  | zero => exact h0
  | succ m ih => rw [Function.iterate_succ_apply']; exact h _ ih

/-- PROVED: the choice. In a sector state on a nonempty row, either some fixed slot has `k ≤ 2` (a spike, an ear or
a diamond), or `σ = 1`, every `k = 3` and the interior mass is `6` (the screw). The case of moved slots only, all
with `k = 0`, is excluded by the winding: the darts then pair with their reversals, the chain is zero, `G` meets no
face, and `D = 0`. -/
theorem choice {d : ℕ} {s : Fin d → Fin n} {G : Finset (Tri n)} {σ : Equiv.Perm (Fin d)} {k : Fin d → ℕ}
    (h : SectorState N s G σ k) (hd : 0 < d) :
    (∃ i, σ i = i ∧ k i ≤ 2) ∨ (σ = 1 ∧ (∀ i, k i = 3) ∧ offMass N s G = 6) := by
  obtain ⟨hrow, hmov, hGf, hσs, hend, hsec, huniq, hcov, hplan, hinv, hwind, h4, h5⟩ := h
  by_cases hex : ∃ i, σ i = i ∧ k i ≤ 2
  · exact Or.inl hex
  right
  have hfix : ∀ i, σ i = i → 3 ≤ k i := fun i hi => by
    by_contra hc; exact hex ⟨i, hi, by omega⟩
  obtain ⟨hD6, hk3, hk0⟩ := choice_arith σ k _ h4 h5 hfix
  -- moved slots are closed under `prev`: `next j` moved implies `j` moved
  have hprev : ∀ j, σ (next j) ≠ next j → σ j ≠ j := by
    intro j hj
    set y := next j
    have hy0 : k y = 0 := hk0 y hj
    -- `y = σ x` with `x = σ⁻¹ y` moved
    set x := σ.symm y with hx
    have hxy : σ x = y := by simp [hx]
    have hxm : σ x ≠ x := by
      intro hc
      apply hj
      have : x = y := hc.symm.trans hxy
      rw [← this, hc]
    have hkx : k x = 0 := hk0 x hxm
    have := (hinv x hkx j (by rw [hxy])).1
    intro hjf
    have := hk3 j hjf
    omega
  -- so the fixed slots are closed under `next`
  have hall : (∀ i, σ i = i) ∨ (∀ i, σ i ≠ i) := by
    by_cases hf : ∃ i0, σ i0 = i0
    · obtain ⟨i0, hi0⟩ := hf
      left
      exact closed_next_univ (fun i => σ i = i)
        (fun i hi => by by_contra hc; exact hprev i hc hi) i0 hi0
    · right; intro i hi; exact hf ⟨i, hi⟩
  rcases hall with hall | hall
  · refine ⟨Equiv.ext hall, fun i => hk3 i (hall i), hD6⟩
  · exfalso
    have hk : ∀ i, k i = 0 := fun i => hk0 i (hall i)
    let τ : Equiv.Perm (Fin d) := σ.trans (nextE d).symm
    have hτ : ∀ i, next (τ i) = σ i := by
      intro i
      change nextE d ((nextE d).symm (σ i)) = σ i
      simp
    have h1 : ∀ i, s (τ i) = s (next i) := by
      intro i
      have := hend i (τ i) (hτ i)
      rw [hk i] at this
      exact this.symm
    have h2 : ∀ i, s (next (τ i)) = s i := by
      intro i; rw [hτ i, hσs i]
    have hz := R180.zero_winding (N := N) s (walkChain_zero_of_reversal s τ h1 h2)
    obtain ⟨c0, hc0⟩ := R180.winding_unique hwind hz
    let i0 : Fin d := ⟨0, hd⟩
    have he : (s i0, s (next i0)) ∈ dirEdges N.faces := by
      rcases hrow i0 with h | h
      · exact absurd h (hmov i0)
      · exact h
    have hf0 := (N.faceOf_spec he).1
    have hnot : N.faceOf (s i0) (s (next i0)) ∉ G := by
      intro hG
      obtain ⟨i, t, ht, -, -⟩ := hcov _ _ he ⟨i0, rfl⟩ hG
      rw [hk i] at ht
      exact absurd ht (Nat.not_lt_zero _)
    have hc : c0 = 0 := by
      have := hc0 _ hf0
      simp [hnot] at this
      omega
    have hempty : ∀ f ∈ N.faces, f ∉ G := by
      intro f hf hfG
      have := hc0 f hf
      simp [hfG, hc] at this
    have hD0 : offMass N s G = 0 := by
      unfold offMass
      apply Finset.sum_eq_zero
      intro v hv
      obtain ⟨-, f, hf, hfG, -⟩ := (Finset.mem_filter.mp hv).2
      exact absurd hfG (hempty f hf)
    rw [hD0] at hD6
    norm_num at hD6

/-- The slot before a given slot. -/
theorem exists_prev {d : ℕ} (c : Fin d) : ∃ i : Fin d, next i = c :=
  (Finite.injective_iff_surjective.mp SixNetLower.next_injective) c

theorem dart_mem {d : ℕ} {s : Fin d → Fin n} (hrow : N.IsRow s) (hmov : ∀ i, s i ≠ s (next i)) (i : Fin d) :
    (s i, s (next i)) ∈ dirEdges N.faces := by
  rcases hrow i with h | h
  · exact absurd h (hmov i)
  · exact h

/-- PROVED: the spike's strip from the state. At a fixed slot `c` with `k c = 0`, the row goes out and back along an
edge; moving the tip back is a grid step recording no face. -/
theorem spike_move {d : ℕ} {s : Fin d → Fin n} {G : Finset (Tri n)} {σ : Equiv.Perm (Fin d)} {k : Fin d → ℕ}
    (h : SectorState N s G σ k) (c : Fin d) (hc : σ c = c) (hk : k c = 0) :
    ∃ (i : Fin d), next i = c ∧ s (next c) = s i ∧
      GStep N s (Function.update s c (s i)) (fun j => if next j = c then false else true) ∧
      ∀ f ∈ N.faces, sgn f (stepTris s (Function.update s c (s i))
        (fun j => if next j = c then false else true)) = 0 ∧
        cov f (stepTris s (Function.update s c (s i))
        (fun j => if next j = c then false else true)) = 0 := by
  obtain ⟨hrow, hmov, -, -, hend, -, -, -, -, -, -, -, -⟩ := h
  obtain ⟨i, rfl⟩ := exists_prev c
  have heq : s (next (next i)) = s i := by
    have := hend (next i) i (by rw [hc]); rwa [hk] at this
  have hne : next (next i) ≠ next i := fun h' => hmov (next i) (by rw [h'])
  obtain ⟨hst, -⟩ := R194.spike_cut_strip s hrow i (hmov i) heq
  have hz : PC.Equiv N (stepTris s (Function.update s (next i) (s i))
      (fun j => if next j = next i then false else true)) [] := by
    apply (R183.corner_strip_counts (N := N) s i (s i) hne).trans
    exact PC.equiv_nil_of_degen (by simp [heq])
  refine ⟨i, rfl, heq, hst, fun f hf => ?_⟩
  have := hz f hf
  simpa [sgn, cov] using this

end Chambers.R223o
