import Chambers.Seq.Serialization

/-!
# One-slot serialization

A sweepout by edge loops of length `c` changing at most one slot per step gives a sequential sweepout of width at
most `c + 1`. A step changing the slot holding `q` to `q'`, between `p` and `s`, is the lazy path
`p q … → p q' q … → q' q … p → q' s … p → p q' s …` (insertion, rotation, deletion, rotations), within `c + 1`.
-/

namespace Chambers

variable {n : ℕ} {N : Net n}

namespace EdgeSweep

variable {c : ℕ} (S : EdgeSweep N c)

theorem os_rotIdx_inj (hc : 0 < c) (j : ℕ) {a b : ℕ} (ha : a < c) (hb : b < c)
    (h : rotIdx hc j a = rotIdx hc j b) : a = b := by
  have h' : (a + j) % c = (b + j) % c := congrArg Fin.val h
  have := Nat.ModEq.add_right_cancel' j h'
  rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem os_next_ne (hc : 2 ≤ c) (k : Fin c) : next k ≠ k := by
  intro h
  have h2 : (k.val + 1) % c = k.val := congrArg Fin.val h
  have hk := k.isLt
  by_cases h3 : k.val + 1 < c
  · rw [Nat.mod_eq_of_lt h3] at h2; omega
  · rw [show k.val + 1 = c by omega, Nat.mod_self] at h2; omega

theorem os_next_inj {a b : Fin c} (h : next a = next b) : a = b := by
  have h' : (a.val + 1) % c = (b.val + 1) % c := congrArg Fin.val h
  have := Nat.ModEq.add_right_cancel' 1 h'
  rw [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at this
  exact Fin.ext this

/-- A square whose upper side equals its lower side has only degenerate triangles. -/
theorem os_square_zero {t : Fin S.T} {k : Fin c} (h1 : S.row t.succ k = S.row t.castSucc k)
    (h2 : S.row t.succ (next k) = S.row t.castSucc (next k)) {f : Tri n} (hf : f ∈ N.faces) :
    ((S.square t k).map (faceMatch · f)).sum = 0 := by
  unfold square
  rw [h1, h2]
  cases S.diag t k <;> simp [squareTriangles, faceMatch_deg hf]

/-- One strip of a valid family changing at most one slot: for some start slot `j < c`, a lazy path within `c + 1`
from row `t` to row `t + 1`, both listed from slot `j`, recording on every face the strip's signed count. -/
theorem os_strip_lpath (hS : S.ValidFamily) (hc : 2 ≤ c) (hO : S.OneSlot) (t : Fin S.T) :
    ∃ j < c, ∃ xs, LPath N (c + 1) (S.rowL (by omega) t.castSucc j) (S.rowL (by omega) t.succ j) xs ∧
      ∀ f ∈ N.faces, (xs.map (faceMatch · f)).sum =
        (((List.finRange c).flatMap (S.square t)).map (faceMatch · f)).sum := by
  have hc0 : 0 < c := by omega
  have hlen : ∀ r j, (S.rowL hc0 r j).length = c := fun r j => by simp [rowL]
  have hsum : ∀ f, (((List.finRange c).flatMap (S.square t)).map (faceMatch · f)).sum =
      ∑ k, ((S.square t k).map (faceMatch · f)).sum := fun f => by
    rw [sum_map_flatMap, Fin.sum_univ_def]
  by_cases hex : ∃ i, S.row t.castSucc i ≠ S.row t.succ i
  · obtain ⟨i, hi⟩ := hex
    have hsame : ∀ k, k ≠ i → S.row t.succ k = S.row t.castSucc k := fun k hk => by
      by_contra h
      exact hk (hO t k i (Ne.symm h) hi)
    set j := (i.val + c - 1) % c with hj
    have hjc : j < c := Nat.mod_lt _ hc0
    set σ0 := rotIdx hc0 j 0 with hσ0
    have hσ1 : next σ0 = i := by
      rw [hσ0, ← rotIdx_succ]
      apply Fin.ext
      simp only [rotIdx, hj, Nat.add_mod_mod]
      rw [show 0 + 1 + (i.val + c - 1) = i.val + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have hσ0i : σ0 ≠ i := fun h => by rw [← hσ1] at h; exact os_next_ne hc σ0 h.symm
    have hσ2i : next i ≠ i := os_next_ne hc i
    -- the lists
    set p := S.row t.castSucc σ0
    set q := S.row t.castSucc i
    set q' := S.row t.succ i
    set s := S.row t.castSucc (next i)
    have hp' : S.row t.succ σ0 = p := hsame σ0 hσ0i
    have hs' : S.row t.succ (next i) = s := hsame (next i) hσ2i
    have hgetB : ∀ m (hm : m < c), (S.rowL hc0 t.castSucc j)[m]'(by rw [hlen]; exact hm) =
        S.row t.castSucc (rotIdx hc0 j m) := fun m hm => by simp [rowL]
    have hgetU : ∀ m (hm : m < c), (S.rowL hc0 t.succ j)[m]'(by rw [hlen]; exact hm) =
        S.row t.succ (rotIdx hc0 j m) := fun m hm => by simp [rowL]
    have hidx1 : rotIdx hc0 j 1 = i := by rw [show (1 : ℕ) = 0 + 1 from rfl, rotIdx_succ, ← hσ0, hσ1]
    obtain ⟨rest, hB⟩ : ∃ rest, S.rowL hc0 t.castSucc j = p :: q :: rest := by
      rcases hl : S.rowL hc0 t.castSucc j with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · have := hlen t.castSucc j; rw [hl] at this; simp at this; omega
      · have := hlen t.castSucc j; rw [hl] at this; simp at this; omega
      · refine ⟨rest, ?_⟩
        have h0 := hgetB 0 hc0
        have h1 := hgetB 1 (by omega)
        simp only [hl, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
        rw [h0, h1, hidx1]
    have hU : S.rowL hc0 t.succ j = p :: q' :: rest := by
      apply List.ext_getElem (by rw [hlen, ← hlen t.castSucc j, hB]; simp)
      intro m h1 h2
      rw [hgetU m (by rw [hlen] at h1; exact h1)]
      rcases Nat.lt_trichotomy m 1 with hm | rfl | hm
      · obtain rfl : m = 0 := by omega
        simp only [List.getElem_cons_zero]
        rw [show rotIdx hc0 j 0 = σ0 from rfl, hp']
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero, hidx1]; rfl
      · have hne : rotIdx hc0 j m ≠ i := fun h => by
          rw [← hidx1] at h
          exact absurd (os_rotIdx_inj hc0 j (by rw [hlen] at h1; exact h1) (by omega) h) (by omega)
        rw [hsame _ hne, ← hgetB m (by rw [hlen] at h1; exact h1)]
        simp only [hB]
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
        simp
    have hrestlen : rest.length + 2 = c := by have := hlen t.castSucc j; rw [hB] at this; simpa using this
    -- `s` heads `rest ++ [p]`
    have hnext2 : rotIdx hc0 j 2 = next i := by rw [show (2 : ℕ) = 1 + 1 from rfl, rotIdx_succ, hidx1]
    obtain ⟨rest3, hrs⟩ : ∃ rest3, rest ++ [p] = s :: rest3 := by
      rcases rest with _ | ⟨a, rest'⟩
      · refine ⟨[], ?_⟩
        simp only [List.nil_append, List.cons.injEq, and_true]
        have hc2 : c = 2 := by simpa using hrestlen.symm
        have : next i = σ0 := by
          apply Fin.ext
          rw [← hσ1]
          simp only [next]
          rw [Nat.mod_add_mod, show σ0.val + 1 + 1 = σ0.val + c by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt σ0.isLt]
        show S.row t.castSucc σ0 = S.row t.castSucc (next i)
        rw [this]
      · refine ⟨rest' ++ [p], ?_⟩
        simp only [List.cons_append, List.cons.injEq, and_true]
        have := hgetB 2 (by simp at hrestlen; omega)
        simp only [hB, List.getElem_cons_succ, List.getElem_cons_zero] at this
        rw [this, hnext2]
    -- the spans
    have hsq0 : S.square t σ0 = squareTriangles p q q' p (S.diag t σ0) := by
      simp only [square, hσ1, hp']; rfl
    have hsq1 : S.square t i = squareTriangles q s s q' (S.diag t i) := by
      simp only [square, hs']; rfl
    have hsp1 : N.Spans p q q' := by
      cases hd : S.diag t σ0
      · have hx : (p, q, q') ∈ S.square t σ0 := by rw [hsq0, hd]; simp [squareTriangles]
        exact hS.2.2.2.2 _ (S.mem_triangles hx)
      · have hx : (q, q', p) ∈ S.square t σ0 := by rw [hsq0, hd]; simp [squareTriangles]
        exact N.spans_rot (N.spans_rot (hS.2.2.2.2 _ (S.mem_triangles hx)))
    have hsp2 : N.Spans q' q s := by
      have hx : (q, s, q') ∈ S.square t i := by rw [hsq1]; cases S.diag t i <;> simp [squareTriangles]
      exact N.spans_rot (N.spans_rot (hS.2.2.2.2 _ (S.mem_triangles hx)))
    -- the lazy path
    refine ⟨j, hjc, [(p, q, q'), (q', q, s)], ?_, fun f hf => ?_⟩
    · rw [hB, hU]
      refine .ins p q' q rest _ (p, q, q') _ (by simp; omega) hsp1 (fun _ _ => rfl) ?_
      refine .rot _ _ _ (by simp; omega) ?_
      have e1 : (p :: q' :: q :: rest).rotate 1 = q' :: q :: s :: rest3 := by simp [hrs]
      rw [e1]
      have hl3 := congrArg List.length hrs
      simp only [List.length_append, List.length_cons, List.length_nil] at hl3
      refine .del q' q s rest3 _ (q', q, s) [] (by simp; omega) hsp2 (fun _ _ => rfl) ?_
      have e2 : q' :: s :: rest3 = (p :: q' :: rest).rotate 1 := by simp [hrs]
      rw [e2]
      refine LPath.rotN (c - 1) (by simp; omega) ?_
      rw [List.rotate_rotate, show 1 + (c - 1) = (p :: q' :: rest).length by simp; omega, List.rotate_length]
      exact .refl _ (by simp; omega)
    · rw [hsum, Finset.sum_eq_add σ0 i hσ0i]
      · rw [hsq0, hsq1]
        have r2 := faceMatch_rot q s q' f
        have r3 := faceMatch_rot s q' q f
        cases S.diag t σ0 <;> cases S.diag t i <;>
          simp [squareTriangles, faceMatch_deg hf, r2, r3]
        all_goals exact (faceMatch_rot p q q' f).symm
      · intro k _ hk
        have hk1 : k ≠ i := hk.2
        have hk2 : next k ≠ i := fun h => hk.1 (os_next_inj (h.trans hσ1.symm))
        exact S.os_square_zero (hsame k hk1) (hsame _ hk2) hf
      · simp
      · simp
  · push Not at hex
    refine ⟨0, hc0, [], ?_, fun f hf => ?_⟩
    · have : S.rowL hc0 t.succ 0 = S.rowL hc0 t.castSucc 0 := by
        simp only [rowL]
        exact List.map_congr_left fun k _ => (hex _).symm
      rw [this]
      exact .refl _ (by rw [hlen]; omega)
    · rw [hsum]
      symm
      exact Finset.sum_eq_zero fun k _ => S.os_square_zero (hex k).symm (hex _).symm hf

/-- The whole family changing at most one slot per step: a lazy path within `c + 1` from row `0` to the last row,
both listed from slot `0`, recording on every face the signed count of the family. -/
theorem os_sweep_lpath (hS : S.ValidFamily) (hc : 2 ≤ c) (hO : S.OneSlot) :
    ∃ xs, LPath N (c + 1) (S.rowL (by omega) 0 0) (S.rowL (by omega) (Fin.last S.T) 0) xs ∧
      ∀ f ∈ N.faces, (xs.map (faceMatch · f)).sum = S.signedCount f := by
  have hc0 : 0 < c := by omega
  have hlen : ∀ r j, (S.rowL hc0 r j).length ≤ c + 1 := fun r j => by simp [rowL]
  let g : Tri n → ℕ → ℤ := fun f i =>
    if h : i < S.T then (((List.finRange c).flatMap (S.square ⟨i, h⟩)).map (faceMatch · f)).sum else 0
  have key : ∀ k (hk : k ≤ S.T), ∃ xs, LPath N (c + 1) (S.rowL hc0 0 0) (S.rowL hc0 ⟨k, by omega⟩ 0) xs ∧
      ∀ f ∈ N.faces, (xs.map (faceMatch · f)).sum = ∑ i ∈ Finset.range k, g f i := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨[], .refl _ (hlen _ _), fun _ _ => by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨xs, hp, hs⟩ := ih (by omega)
      let t : Fin S.T := ⟨k, by omega⟩
      obtain ⟨j, hj, ys, hq, hqs⟩ := S.os_strip_lpath hS hc hO t
      have h1 : LPath N (c + 1) (S.rowL hc0 t.castSucc 0) (S.rowL hc0 t.castSucc j) [] :=
        LPath.rotN j (hlen _ _) (by rw [S.rowL_rotate, Nat.zero_add]; exact .refl _ (hlen _ _))
      have h2 : LPath N (c + 1) (S.rowL hc0 t.succ j) (S.rowL hc0 t.succ 0) [] := by
        refine LPath.rotN (c - j) (hlen _ _) ?_
        rw [S.rowL_rotate, S.rowL_congr hc0 _ (show (j + (c - j)) % c = 0 % c by
          rw [show j + (c - j) = c by omega, Nat.mod_self, Nat.zero_mod])]
        exact .refl _ (hlen _ _)
      have e1 : (⟨k, by omega⟩ : Fin (S.T + 1)) = t.castSucc := rfl
      have e2 : (⟨k + 1, by omega⟩ : Fin (S.T + 1)) = t.succ := rfl
      refine ⟨xs ++ ([] ++ (ys ++ [])), ?_, fun f hf => ?_⟩
      · rw [e2]
        rw [e1] at hp
        exact hp.trans (h1.trans (hq.trans h2))
      · rw [Finset.sum_range_succ, ← hs f hf]
        simp only [List.nil_append, List.append_nil, List.map_append, List.sum_append, hqs f hf, g,
          dif_pos (show k < S.T by omega)]
        rfl
  obtain ⟨xs, hp, hs⟩ := key S.T le_rfl
  refine ⟨xs, hp, fun f hf => ?_⟩
  rw [hs f hf, signedCount_eq_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [g, t.isLt]

end EdgeSweep

/-- One-slot serialization: a sweepout by edge loops of length `c` changing at most one slot per step gives a
sequential sweepout of width at most `c + 1`. -/
theorem oneSlotSerialization (N : Net n) : OneSlotSerialization N := by
  intro c S hS hO
  have hc : 2 ≤ c := by
    by_contra h
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ N.faces_ne_nil
    have h0 := S.signedCount_eq_zero_of_le_one (by omega) hf
    rcases hS.2 with h1 | h1 <;> rw [h1 f hf] at h0 <;> exact absurd h0 (by decide)
  have hc0 : 0 < c := by omega
  obtain ⟨xs, hp, hs⟩ := S.os_sweep_lpath hS.1 hc hO
  have hconst : ∀ r : Fin (S.T + 1), (∀ i j, S.row r i = S.row r j) →
      red (S.rowL hc0 r 0) = [S.row r (rotIdx hc0 0 0)] := by
    intro r hr
    obtain ⟨rest, hrest, -, -⟩ := S.rowL_cons hc0 r 0
    rw [hrest]
    apply red_const
    intro x hx
    have : x ∈ S.rowL hc0 r 0 := by rw [hrest]; exact List.mem_cons_of_mem _ hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp this
    exact hr _ _
  have h0 := hconst 0 hS.1.2.1
  have hT := hconst (Fin.last S.T) hS.1.2.2.1
  obtain ⟨ys, hq, hqs⟩ := hp.toSeq (by rw [h0]; exact Or.inl rfl)
  rw [h0, hT] at hq
  obtain ⟨Q, hQw, hQ0, hQl, hQs, hQwd, hQt⟩ := hq.exists_movie
  refine ⟨Q, ⟨⟨hQw, by rw [hQ0]; rfl, by rw [hQl]; rfl, hQs⟩, ?_⟩, hQwd⟩
  have hsc : ∀ f ∈ N.faces, Q.signedCount f = S.signedCount f := by
    intro f hf
    rw [SeqMovie.signedCount, hQt, hqs f hf, hs f hf]
  rcases hS.2 with h1 | h1
  · exact Or.inl fun f hf => (hsc f hf).trans (h1 f hf)
  · exact Or.inr fun f hf => (hsc f hf).trans (h1 f hf)

end Chambers
