import Chambers.SixNet.Upper.Sector223o

/-! Round 224 (Opus seat). The padding lemma: a peel of a row `S` on `Fin d` lifts to a peel of `S ∘ π` for every
map `π : Fin L → Fin d` that stays or advances by one at each slot and advances from each slot of `Fin d` exactly
once. Rotations are the case `L = d`. Add-only. -/

namespace Chambers.R224o
open PC Classical
variable {n : ℕ} {N : Net n}

/-- `π` winds once around `Fin d`: each step stays or advances by one, and each slot `j` is advanced from exactly
once. For `d = 0` only the empty map qualifies; for `d = 1` only `L = 1` does. -/
def PadMap {L d : ℕ} (π : Fin L → Fin d) : Prop :=
  (∀ l, π (next l) = π l ∨ π (next l) = next (π l)) ∧ (∀ j, ∃! l, π l = j ∧ π (next l) = next j)

/-- Additive counts over the strip: a sum over the triangles of a strip that kills degenerate triangles. -/
theorem strip_sum_pad {M : Type} [AddCommMonoid M] {L d : ℕ} (hd : 2 ≤ d) {π : Fin L → Fin d} (hπ : PadMap π)
    (S S' : Fin d → Fin n) (dg : Fin d → Bool) (h : Tri n → M)
    (h0 : ∀ x y z : Fin n, (x = y ∨ y = z ∨ z = x) → h (x, y, z) = 0) :
    ((stepTris (S ∘ π) (S' ∘ π) (dg ∘ π)).map h).sum = ((stepTris S S' dg).map h).sum := by
  have hfm : ∀ {c : ℕ} (R R' : Fin c → Fin n) (e : Fin c → Bool),
      ((stepTris R R' e).map h).sum =
        ∑ i, ((squareTriangles (R i) (R (next i)) (R' (next i)) (R' i) (e i)).map h).sum := by
    intro c R R' e
    unfold stepTris
    rw [Fin.sum_univ_def]
    generalize List.finRange c = l
    induction l with
    | nil => simp
    | cons a l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
  rw [hfm, hfm]
  have hnn : ∀ j : Fin d, next j ≠ j := R182.next_ne_of_two hd
  -- each lifted square is the square at `π l` when `l` advances, and degenerate when it stays
  have hl : ∀ l : Fin L,
      ((squareTriangles ((S ∘ π) l) ((S ∘ π) (next l)) ((S' ∘ π) (next l)) ((S' ∘ π) l) ((dg ∘ π) l)).map h).sum
        = ∑ j, if π l = j ∧ π (next l) = next j then
            ((squareTriangles (S j) (S (next j)) (S' (next j)) (S' j) (dg j)).map h).sum else 0 := by
    intro l
    rcases hπ.1 l with hs | ha
    · have : ∀ j : Fin d, ¬ (π l = j ∧ π (next l) = next j) := by
        rintro j ⟨rfl, h2⟩; exact hnn _ (h2.symm.trans hs)
      rw [Finset.sum_eq_zero (fun j _ => if_neg (this j))]
      simp only [Function.comp, hs]
      unfold squareTriangles
      split <;> simp [h0 _ _ _ (Or.inl rfl), h0 _ _ _ (Or.inr (Or.inl rfl))]
    · rw [Finset.sum_eq_single (π l)]
      · simp [ha, Function.comp]
      · intro j _ hj; simp [Ne.symm hj]
      · simp
  rw [Finset.sum_congr rfl (fun l _ => hl l), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨l0, hl0, hu⟩ := hπ.2 j
  rw [Finset.sum_eq_single l0]
  · simp [hl0]
  · intro l _ hl; simp only [ite_eq_right_iff]; intro hh; exact absurd (hu l hh) hl
  · simp

/-- The lifted strip counts as the original on every face. -/
theorem stepTris_pad_equiv {L d : ℕ} (hd : 2 ≤ d) {π : Fin L → Fin d} (hπ : PadMap π)
    (S S' : Fin d → Fin n) (dg : Fin d → Bool) :
    PC.Equiv N (stepTris (S ∘ π) (S' ∘ π) (dg ∘ π)) (stepTris S S' dg) := by
  intro f hf
  refine ⟨strip_sum_pad hd hπ S S' dg _ (fun x y z hxyz => faceMatch_degen hf hxyz), ?_⟩
  rw [cov_eq_sum, cov_eq_sum]
  exact strip_sum_pad hd hπ S S' dg _ (fun x y z hxyz => by simp [faceMatch_degen hf hxyz])

theorem isRow_pad {L d : ℕ} {π : Fin L → Fin d} (hπ : PadMap π) {S : Fin d → Fin n} (h : N.IsRow S) :
    N.IsRow (S ∘ π) := by
  intro l
  rcases hπ.1 l with hs | ha
  · simp only [Function.comp, hs]; exact near_refl _
  · simp only [Function.comp, ha]; exact h _

/-- PROVED: a grid step lifts along a padding map. -/
theorem gstep_pad {L d : ℕ} {π : Fin L → Fin d} (hπ : PadMap π)
    {S S' : Fin d → Fin n} {dg : Fin d → Bool} (h : GStep N S S' dg) :
    GStep N (S ∘ π) (S' ∘ π) (dg ∘ π) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨isRow_pad hπ h1, isRow_pad hπ h2, fun l => h3 _, ?_⟩
  intro x hx
  unfold stepTris at hx
  obtain ⟨l, -, hx⟩ := List.mem_flatMap.mp hx
  simp only [Function.comp] at hx
  rcases hπ.1 l with hs | ha
  · rw [hs] at hx
    have hn := h3 (π l)
    unfold squareTriangles at hx
    split at hx <;>
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inl ⟨rfl, hn⟩
      · exact Or.inr (Or.inl ⟨rfl, near_symm hn⟩)
  · rw [ha] at hx
    exact h4 x (List.mem_flatMap.mpr ⟨π l, List.mem_finRange _, hx⟩)

/-- PROVED: a grid path lifts along a padding map, with the same counts on every face. -/
theorem gpath_pad {L d : ℕ} (hd : 2 ≤ d) {π : Fin L → Fin d} (hπ : PadMap π)
    {S T : Fin d → Fin n} {xs : List (Tri n)} (h : GPath N S T xs) :
    ∃ ys, GPath N (S ∘ π) (T ∘ π) ys ∧ PC.Equiv N ys xs := by
  induction h with
  | refl R hR => exact ⟨[], GPath.refl _ (isRow_pad hπ hR), PC.Equiv.refl _⟩
  | cons R R' R'' dg xs hst _ ih =>
    obtain ⟨ys, hys, hEq⟩ := ih
    exact ⟨_, GPath.cons _ _ _ _ _ (gstep_pad hπ hst) hys,
      (stepTris_pad_equiv hd hπ R R' dg).append hEq⟩

/-- PROVED: the padding lemma. A peel of `S` lifts to a peel of `S ∘ π`. -/
theorem peels_pad {L d : ℕ} (hd : 2 ≤ d) {π : Fin L → Fin d} (hπ : PadMap π)
    {F : Finset (Tri n)} {S : Fin d → Fin n} {a : Fin n} (h : R188.Peels N F S a) :
    R188.Peels N F (S ∘ π) a := by
  obtain ⟨xs, hp, hc⟩ := h
  obtain ⟨ys, hys, hEq⟩ := gpath_pad hd hπ hp
  refine ⟨ys, hys, fun f hf => ?_⟩
  rw [(hEq f hf).1, (hEq f hf).2]
  exact hc f hf

end Chambers.R224o
