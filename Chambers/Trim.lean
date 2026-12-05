import Chambers.NoRetreat
import Mathlib.Algebra.BigOperators.Fin

/-!
# Trimming

A sweepout with no retreat, its constant rows read as points, trims to one with no retreat: keep its rows from the
one before the first nonconstant row to the one after the last. The steps dropped join two constant rows and cover
nothing, so the counts and the faces covered so far are unchanged up to the shift of time; the passages are the same,
and the witness shifts with them. The trimmed sweepout has one constant row at each end and keeps both at their
vertices. Hence `cNR = cNRPoint`.
-/

namespace Chambers

variable {n : ℕ}

/-- Sums over the steps: a sum over `Fin T` of terms that vanish off `[d, d + T')` is the sum over `Fin T'` shifted
by `d`. -/
theorem sum_fin_slice {M : Type*} [AddCommMonoid M] {T d T' : ℕ} (h : d + T' ≤ T) (g : Fin T → M)
    (hg : ∀ t : Fin T, ((t : ℕ) < d ∨ d + T' ≤ t) → g t = 0) :
    ∑ t, g t = ∑ k : Fin T', g ⟨d + k, by omega⟩ := by
  classical
  let e : Fin T' ↪ Fin T := ⟨fun k => ⟨d + k, by omega⟩, fun a b hab => Fin.ext (by
    have := congrArg Fin.val hab
    dsimp only at this
    omega)⟩
  have hmap : ∑ k : Fin T', g ⟨d + k, by omega⟩ = ∑ t ∈ Finset.univ.map e, g t := by
    rw [Finset.sum_map]
    rfl
  rw [hmap]
  refine (Finset.sum_subset (Finset.subset_univ _) fun t _ ht => hg t ?_).symm
  by_contra hcon
  apply ht
  refine Finset.mem_map.mpr ⟨⟨(t : ℕ) - d, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
  show d + ((t : ℕ) - d) = t
  omega

theorem sum_map_flatMap {α β M : Type*} [AddCommMonoid M] (l : List α) (g : α → List β) (φ : β → M) :
    ((l.flatMap g).map φ).sum = (l.map fun a => ((g a).map φ).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

namespace EdgeSweep

variable {N : Net n} {c : ℕ}

/-! ## Slices -/

/-- The rows `d, …, d + T'` of a sweep, with their diagonals. -/
def slice (S : EdgeSweep N c) (d T' : ℕ) (h : d + T' ≤ S.T) : EdgeSweep N c where
  T := T'
  row k i := S.row ⟨d + k, by omega⟩ i
  diag k i := S.diag ⟨d + k, by omega⟩ i

variable (S : EdgeSweep N c)

/-! ## Counts as sums over the steps -/

theorem signedCount_eq_sum (f : Tri n) :
    S.signedCount f = ∑ t : Fin S.T, (((List.finRange c).flatMap (S.square t)).map (faceMatch · f)).sum := by
  rw [Fin.sum_univ_def, signedCount, triangles, sum_map_flatMap]

theorem coverCount_eq_sum (f : Tri n) :
    S.coverCount f =
      ∑ t : Fin S.T, (((List.finRange c).flatMap (S.square t)).filter fun x => faceMatch x f ≠ 0).length := by
  rw [Fin.sum_univ_def, coverCount, triangles, List.filter_flatMap, List.length_flatMap]

/-- A step between two constant rows covers nothing. -/
theorem faceMatch_square_of_const {t : Fin S.T} (h0 : ¬ S.Nonconst t.castSucc) (h1 : ¬ S.Nonconst t.succ)
    {f : Tri n} (hf : f ∈ N.faces) (i : Fin c) {x : Tri n} (hx : x ∈ S.square t i) : faceMatch x f = 0 := by
  have e0 : S.row t.castSucc (next i) = S.row t.castSucc i := by
    by_contra hne
    exact h0 ⟨next i, i, hne⟩
  have e1 : S.row t.succ (next i) = S.row t.succ i := by
    by_contra hne
    exact h1 ⟨next i, i, hne⟩
  unfold square squareTriangles at hx
  rw [e0, e1] at hx
  split at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with rfl | rfl <;> exact faceMatch_eq_zero_of_degenerate (N.distinct f hf) (by simp)

theorem stepSigned_eq_zero {t : Fin S.T} (h0 : ¬ S.Nonconst t.castSucc) (h1 : ¬ S.Nonconst t.succ)
    {f : Tri n} (hf : f ∈ N.faces) : (((List.finRange c).flatMap (S.square t)).map (faceMatch · f)).sum = 0 := by
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  obtain ⟨i, -, hxi⟩ := List.mem_flatMap.mp hx
  exact S.faceMatch_square_of_const h0 h1 hf i hxi

theorem stepCover_eq_zero {t : Fin S.T} (h0 : ¬ S.Nonconst t.castSucc) (h1 : ¬ S.Nonconst t.succ)
    {f : Tri n} (hf : f ∈ N.faces) :
    (((List.finRange c).flatMap (S.square t)).filter fun x => faceMatch x f ≠ 0).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro x hx
  obtain ⟨i, -, hxi⟩ := List.mem_flatMap.mp hx
  simpa using S.faceMatch_square_of_const h0 h1 hf i hxi

/-! ## The slice of a sweep whose dropped rows are constant -/

variable {d T' : ℕ} (h : d + T' ≤ S.T)

theorem slice_square (k : Fin T') (i : Fin c) :
    (S.slice d T' h).square k i = S.square ⟨d + k, by omega⟩ i := rfl

theorem slice_row_castSucc (k : Fin T') :
    (S.slice d T' h).row k.castSucc = S.row (⟨d + k, by omega⟩ : Fin S.T).castSucc := rfl

theorem slice_row_succ (k : Fin T') :
    (S.slice d T' h).row k.succ = S.row (⟨d + k, by omega⟩ : Fin S.T).succ := rfl

variable {S h}

theorem slice_signedCount (hc : ∀ t : Fin (S.T + 1), ((t : ℕ) ≤ d ∨ d + T' ≤ t) → ¬ S.Nonconst t)
    {f : Tri n} (hf : f ∈ N.faces) : (S.slice d T' h).signedCount f = S.signedCount f := by
  rw [signedCount_eq_sum, signedCount_eq_sum, sum_fin_slice h]
  · rfl
  · intro t ht
    exact S.stepSigned_eq_zero (hc _ (by simp only [Fin.val_castSucc]; omega))
      (hc _ (by simp only [Fin.val_succ]; omega)) hf

theorem slice_coverCount (hc : ∀ t : Fin (S.T + 1), ((t : ℕ) ≤ d ∨ d + T' ≤ t) → ¬ S.Nonconst t)
    {f : Tri n} (hf : f ∈ N.faces) : (S.slice d T' h).coverCount f = S.coverCount f := by
  rw [coverCount_eq_sum, coverCount_eq_sum, sum_fin_slice h]
  · rfl
  · intro t ht
    exact S.stepCover_eq_zero (hc _ (by simp only [Fin.val_castSucc]; omega))
      (hc _ (by simp only [Fin.val_succ]; omega)) hf

/-! ## Passages of the slice -/

/-- A passage of the slice as a passage of the sweep. -/
def slicePass (p : (S.slice d T' h).Pass) : S.Pass :=
  ⟨(⟨d + p.1.1, by have := p.1.1.isLt; change (p.1.1 : ℕ) < T' + 1 at this; omega⟩, p.1.2), p.2⟩

theorem slicePass_src (p : (S.slice d T' h).Pass) : (slicePass p).src = p.src := rfl

theorem slicePass_dst (p : (S.slice d T' h).Pass) : (slicePass p).dst = p.dst := rfl

theorem slicePass_edge (p : (S.slice d T' h).Pass) : (slicePass p).edge = p.edge := rfl

theorem slicePass_injective : Function.Injective (slicePass (S := S) (h := h)) := by
  intro p q hpq
  have h1 := congrArg (fun r : S.Pass => (r.1.1 : ℕ)) hpq
  have h2 := congrArg (fun r : S.Pass => r.1.2) hpq
  change d + (p.1.1 : ℕ) = d + q.1.1 at h1
  change p.1.2 = q.1.2 at h2
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    omega
  · exact h2

theorem slicePass_surj (hc : ∀ t : Fin (S.T + 1), ((t : ℕ) ≤ d ∨ d + T' ≤ t) → ¬ S.Nonconst t) (q : S.Pass) :
    ∃ p : (S.slice d T' h).Pass, slicePass p = q := by
  have h1 : d < (q.1.1 : ℕ) := by
    by_contra hlt
    exact pass_ne_of_const (hc q.1.1 (Or.inl (by omega))) q rfl
  have h2 : (q.1.1 : ℕ) < d + T' := by
    by_contra hlt
    exact pass_ne_of_const (hc q.1.1 (Or.inr (by omega))) q rfl
  have hrow : (⟨d + ((q.1.1 : ℕ) - d), by omega⟩ : Fin (S.T + 1)) = q.1.1 :=
    Fin.ext (by show d + ((q.1.1 : ℕ) - d) = q.1.1; omega)
  refine ⟨⟨(⟨(q.1.1 : ℕ) - d, by show (q.1.1 : ℕ) - d < T' + 1; omega⟩, q.1.2), ?_⟩, ?_⟩
  · show S.row ⟨d + ((q.1.1 : ℕ) - d), _⟩ q.1.2 ≠ S.row ⟨d + ((q.1.1 : ℕ) - d), _⟩ (next q.1.2)
    rw [hrow]
    exact q.2
  · apply Subtype.ext
    show ((⟨d + ((q.1.1 : ℕ) - d), _⟩ : Fin (S.T + 1)), q.1.2) = q.1
    rw [hrow]

theorem slice_passCount (hc : ∀ t : Fin (S.T + 1), ((t : ℕ) ≤ d ∨ d + T' ≤ t) → ¬ S.Nonconst t) (a b : Fin n) :
    (S.slice d T' h).passCount a b = S.passCount a b := by
  unfold passCount
  apply Finset.card_bij (fun p _ => slicePass p)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · intro p _ q _ hpq
    exact slicePass_injective hpq
  · intro q hq
    obtain ⟨p, rfl⟩ := slicePass_surj (h := h) hc q
    refine ⟨p, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact hq

theorem slicePass_nextPass (p : (S.slice d T' h).Pass) :
    slicePass ((S.slice d T' h).nextPass p) = S.nextPass (slicePass p) := rfl

/-! ## Keys -/

variable (S) in
theorem passCount_le (a b : Fin n) : S.passCount a b ≤ c * (S.T + 1) := by
  unfold passCount
  calc (Finset.univ.filter fun p : S.Pass => p.edge = (a, b)).card ≤ (Finset.univ : Finset S.Pass).card :=
        Finset.card_filter_le _ _
    _ = Fintype.card S.Pass := Finset.card_univ
    _ ≤ Fintype.card (Fin (S.T + 1) × Fin c) := Fintype.card_subtype_le _
    _ = c * (S.T + 1) := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]

end EdgeSweep

/-- Keys of a slice to keys of the sweep: `α M' + β` with `β < M'` goes to `α M + β`. -/
def liftKey (M' M k : ℕ) : ℕ := k / M' * M + k % M'

theorem liftKey_strictMono {M' M : ℕ} (h0 : 0 < M') (hle : M' ≤ M) : StrictMono (liftKey M' M) := by
  intro k k' hk
  unfold liftKey
  have hr : k % M' < M' := Nat.mod_lt _ h0
  have hq : k / M' ≤ k' / M' := Nat.div_le_div_right hk.le
  rcases Nat.lt_or_ge (k / M') (k' / M') with hlt | hge
  · have h1 : k / M' * M + M ≤ k' / M' * M := by
      have := Nat.mul_le_mul_right (k := M) (Nat.succ_le_of_lt hlt)
      rwa [Nat.succ_mul] at this
    omega
  · have hq' : k / M' = k' / M' := le_antisymm hq hge
    have e := Nat.div_add_mod k M'
    have e' := Nat.div_add_mod k' M'
    rw [hq'] at e
    rw [hq']
    omega

theorem liftKey_eq {M' M α β : ℕ} (hβ : β < M') : liftKey M' M (α * M' + β) = α * M + β := by
  have h0 : 0 < M' := by omega
  unfold liftKey
  rw [Nat.add_comm (α * M') β, Nat.add_mul_div_right _ _ h0, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hβ,
    Nat.mod_eq_of_lt hβ, Nat.zero_add]

theorem interleave_iff_of_strictMono {g : ℕ → ℕ} (hg : StrictMono g) (a b x y : ℕ) :
    Interleave (g a) (g b) (g x) (g y) ↔ Interleave a b x y := by
  unfold Interleave
  simp only [← hg.monotone.map_min, ← hg.monotone.map_max, hg.lt_iff_lt]

namespace EdgeSweep

variable {N : Net n} {c : ℕ} {S : EdgeSweep N c} {d T' : ℕ} {h : d + T' ≤ S.T}

theorem slice_portKey (hc : ∀ t : Fin (S.T + 1), ((t : ℕ) ≤ d ∨ d + T' ≤ t) → ¬ S.Nonconst t)
    (lane : S.Pass → ℕ) (hlane : ∀ q, lane q < S.passCount q.edge.1 q.edge.2) (v : Fin n)
    (p : (S.slice d T' h).Pass) :
    S.portKey lane v (slicePass p) =
      liftKey (c * (T' + 1) + 1) (c * (S.T + 1) + 1) ((S.slice d T' h).portKey (lane ∘ slicePass) v p) := by
  have hb : ∀ W : Fin n,
      (if v < W then S.passCount (min v W) (max v W) - 1 - lane (slicePass p) else lane (slicePass p)) <
        c * (T' + 1) + 1 := by
    intro W
    split_ifs
    · have := (S.slice d T' h).passCount_le (min v W) (max v W)
      rw [slice_passCount hc] at this
      change _ ≤ c * (T' + 1) at this
      omega
    · have h1 := hlane (slicePass p)
      have h2 := (S.slice d T' h).passCount_le p.edge.1 p.edge.2
      rw [slice_passCount hc] at h2
      change _ ≤ c * (T' + 1) at h2
      change lane (slicePass p) < S.passCount p.edge.1 p.edge.2 at h1
      omega
  have e1 : S.portKey lane v (slicePass p) =
      N.nbrPos v (if p.src = v then p.dst else p.src) * (c * (S.T + 1) + 1) +
        (if v < (if p.src = v then p.dst else p.src) then
          S.passCount (min v (if p.src = v then p.dst else p.src)) (max v (if p.src = v then p.dst else p.src)) -
            1 - lane (slicePass p)
        else lane (slicePass p)) := rfl
  have e2 : (S.slice d T' h).portKey (lane ∘ slicePass) v p =
      N.nbrPos v (if p.src = v then p.dst else p.src) * (c * (T' + 1) + 1) +
        (if v < (if p.src = v then p.dst else p.src) then
          (S.slice d T' h).passCount (min v (if p.src = v then p.dst else p.src))
              (max v (if p.src = v then p.dst else p.src)) - 1 - lane (slicePass p)
        else lane (slicePass p)) := rfl
  rw [e1, e2, slice_passCount hc]
  generalize (if p.src = v then p.dst else p.src) = W
  exact (liftKey_eq (hb W)).symm

theorem slice_noncross (hc : ∀ t : Fin (S.T + 1), ((t : ℕ) ≤ d ∨ d + T' ≤ t) → ¬ S.Nonconst t)
    (lane : S.Pass → ℕ) (hlane : ∀ q, lane q < S.passCount q.edge.1 q.edge.2) (hnc : S.Noncross lane) :
    (S.slice d T' h).Noncross (lane ∘ slicePass) := by
  intro v p q hpq hp hq
  have hmono : StrictMono (liftKey (c * (T' + 1) + 1) (c * (S.T + 1) + 1)) :=
    liftKey_strictMono (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left c (by omega)) 1)
  have := hnc v (slicePass p) (slicePass q) (fun e => hpq (slicePass_injective e)) hp hq
  rw [← slicePass_nextPass, ← slicePass_nextPass, slice_portKey hc lane hlane, slice_portKey hc lane hlane,
    slice_portKey hc lane hlane, slice_portKey hc lane hlane, interleave_iff_of_strictMono hmono] at this
  exact this

/-! ## Faces covered so far, and the witness -/

theorem slice_coveredBefore (hc : ∀ t : Fin (S.T + 1), ((t : ℕ) ≤ d ∨ d + T' ≤ t) → ¬ S.Nonconst t)
    {f : Tri n} (hf : f ∈ N.faces) (t : ℕ) :
    (S.slice d T' h).coveredBefore t f ↔ S.coveredBefore (d + t) f := by
  constructor
  · rintro ⟨s, hst, i, x, hx, hxf⟩
    have hs := s.isLt
    change (s : ℕ) < T' at hs
    exact ⟨⟨d + s, by omega⟩, by show d + (s : ℕ) < d + t; omega, i, x, hx, hxf⟩
  · rintro ⟨s, hst, i, x, hx, hxf⟩
    have h1 : d ≤ (s : ℕ) := by
      by_contra hlt
      exact hxf (S.faceMatch_square_of_const (hc _ (by simp only [Fin.val_castSucc]; omega))
        (hc _ (by simp only [Fin.val_succ]; omega)) hf i hx)
    have h2 : (s : ℕ) < d + T' := by
      by_contra hlt
      exact hxf (S.faceMatch_square_of_const (hc _ (by simp only [Fin.val_castSucc]; omega))
        (hc _ (by simp only [Fin.val_succ]; omega)) hf i hx)
    have hs : (⟨d + ((s : ℕ) - d), by omega⟩ : Fin S.T) = s :=
      Fin.ext (by show d + ((s : ℕ) - d) = s; omega)
    refine ⟨⟨(s : ℕ) - d, by show (s : ℕ) - d < T'; omega⟩, by show (s : ℕ) - d < t; omega, i, x, ?_, hxf⟩
    show x ∈ S.square ⟨d + ((s : ℕ) - d), _⟩ i
    rw [hs]
    exact hx

/-- The witness of a sweep on a slice whose dropped rows are constant: the same lanes, times shifted by `d`. -/
def NRWitness.slice {σ : ℤ} (w : S.NRWitness σ)
    (hc : ∀ t : Fin (S.T + 1), ((t : ℕ) ≤ d ∨ d + T' ≤ t) → ¬ S.Nonconst t) :
    (S.slice d T' h).NRWitness σ where
  lane := w.lane ∘ slicePass
  tauF f := w.tauF f - d
  tauG a b k := w.tauG a b k - d
  lane_lt p := by
    rw [slice_passCount hc]
    exact w.lane_lt (slicePass p)
  lane_inj p q hpq hl := slicePass_injective (w.lane_inj _ _ hpq hl)
  noncross := slice_noncross hc w.lane w.lane_lt w.noncross
  tau_face f hf t := by
    have ht := t.isLt
    change (t : ℕ) < T' + 1 at ht
    have := w.tau_face f hf ⟨d + t, by omega⟩
    change S.coveredBefore (d + t) f ↔ w.tauF f ≤ d + t at this
    rw [slice_coveredBefore hc hf, this]
    omega
  tau_left f hf a b hab he := by
    show w.tauG a b 0 - d = w.tauF f - d
    rw [w.tau_left f hf a b hab he]
  tau_right f hf a b hab he := by
    show w.tauG a b ((S.slice d T' h).passCount a b) - d = w.tauF f - d
    rw [slice_passCount hc, w.tau_right f hf a b hab he]
  tau_lane p := by
    obtain ⟨h1, h2⟩ := w.tau_lane (slicePass p)
    constructor
    · show w.tauG (slicePass p).edge.1 (slicePass p).edge.2 (inGap σ (slicePass p) (w.lane (slicePass p))) - d =
        (p.1.1 : ℕ)
      rw [h1]
      show d + (p.1.1 : ℕ) - d = p.1.1
      omega
    · show w.tauG (slicePass p).edge.1 (slicePass p).edge.2 (outGap σ (slicePass p) (w.lane (slicePass p))) - d =
        (p.1.1 : ℕ) + 1
      rw [h2]
      show d + (p.1.1 : ℕ) + 1 - d = p.1.1 + 1
      omega

theorem slice_validFamily (hc : ∀ t : Fin (S.T + 1), ((t : ℕ) ≤ d ∨ d + T' ≤ t) → ¬ S.Nonconst t)
    (hS : S.ValidFamily) : (S.slice d T' h).ValidFamily := by
  refine ⟨fun k => hS.1 _, fun i j => ?_, fun i j => ?_, fun k i => ?_, fun x hx => hS.2.2.2.2 x ?_⟩
  · by_contra hne
    exact hc ⟨d + ((0 : Fin (T' + 1)) : ℕ), by simp only [Fin.val_zero]; omega⟩ (Or.inl (by simp)) ⟨i, j, hne⟩
  · by_contra hne
    exact hc ⟨d + T', by omega⟩ (Or.inr le_rfl) ⟨i, j, hne⟩
  · have hk := k.isLt
    change (k : ℕ) < T' at hk
    exact hS.2.2.2.1 ⟨d + k, by omega⟩ i
  · simp only [triangles, List.mem_flatMap, List.mem_finRange, true_and] at hx ⊢
    obtain ⟨k, i, hx⟩ := hx
    have hk := k.isLt
    change (k : ℕ) < T' at hk
    exact ⟨⟨d + k, by omega⟩, i, hx⟩

theorem slice_foldFreeSign (hc : ∀ t : Fin (S.T + 1), ((t : ℕ) ≤ d ∨ d + T' ≤ t) → ¬ S.Nonconst t)
    {σ : ℤ} (hσ : S.FoldFreeSign σ) : (S.slice d T' h).FoldFreeSign σ := by
  obtain ⟨⟨⟨hV, hD⟩, hcov⟩, hsig⟩ := hσ
  refine ⟨⟨⟨slice_validFamily hc hV, ?_⟩, fun f hf => by rw [slice_coverCount hc hf]; exact hcov f hf⟩,
    fun f hf => by rw [slice_signedCount hc hf]; exact hsig f hf⟩
  rcases hD with hD | hD
  · exact Or.inl fun f hf => by rw [slice_signedCount hc hf]; exact hD f hf
  · exact Or.inr fun f hf => by rw [slice_signedCount hc hf]; exact hD f hf

end EdgeSweep

/-! ## The constant rows at the two ends -/

/-- A triangle on a face has its corners among the face's vertices. -/
theorem mem_verts_of_faceMatch_ne_zero {x y z : Fin n} {f : Tri n} (h : faceMatch (x, y, z) f ≠ 0) :
    x ∈ f.verts ∧ y ∈ f.verts ∧ z ∈ f.verts := by
  obtain ⟨p, q, r⟩ := f
  simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton]
  split_ifs at h with h1 h2
  · rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  · rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  · exact absurd rfl h

namespace EdgeSweep

variable {N : Net n} {c : ℕ} (S : EdgeSweep N c)

theorem mem_triangles {t : Fin S.T} {i : Fin c} {x : Tri n} (hx : x ∈ S.square t i) : x ∈ S.triangles :=
  List.mem_flatMap.mpr ⟨t, List.mem_finRange t, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hx⟩⟩

/-- A square whose lower side is a pause has the triangle `(A, C, D')`. -/
theorem mem_square_of_eq_left {t : Fin S.T} {i : Fin c} (hAB : S.row t.castSucc (next i) = S.row t.castSucc i) :
    (S.row t.castSucc i, S.row t.succ (next i), S.row t.succ i) ∈ S.square t i := by
  unfold square squareTriangles
  rw [hAB]
  split <;> simp

/-- A square whose upper side is a pause has the triangle `(A, B, D')`. -/
theorem mem_square_of_eq_right {t : Fin S.T} {i : Fin c} (hCD : S.row t.succ (next i) = S.row t.succ i) :
    (S.row t.castSucc i, S.row t.castSucc (next i), S.row t.succ i) ∈ S.square t i := by
  unfold square squareTriangles
  rw [hCD]
  split <;> simp

/-- Every face covered is covered before the last row. -/
theorem coveredBefore_last (hcov : ∀ f ∈ N.faces, S.coverCount f = 1) {f : Tri n} (hf : f ∈ N.faces) :
    S.coveredBefore S.T f := by
  have h1 := hcov f hf
  unfold coverCount at h1
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (by omega : 0 < (S.triangles.filter fun x => faceMatch x f ≠ 0).length)
  rw [List.mem_filter] at hx
  obtain ⟨hx, hxf⟩ := hx
  simp only [triangles, List.mem_flatMap, List.mem_finRange, true_and] at hx
  obtain ⟨s, i, hxs⟩ := hx
  exact ⟨s, s.isLt, i, x, hxs, by simpa using hxf⟩

/-- A face covered at two different steps has cover count at least 2. -/
theorem two_le_coverCount {f : Tri n} {s₁ s₂ : Fin S.T} (hne : s₁ ≠ s₂)
    (h₁ : ∃ i, ∃ x ∈ S.square s₁ i, faceMatch x f ≠ 0) (h₂ : ∃ i, ∃ x ∈ S.square s₂ i, faceMatch x f ≠ 0) :
    2 ≤ S.coverCount f := by
  have hpos : ∀ s : Fin S.T, (∃ i, ∃ x ∈ S.square s i, faceMatch x f ≠ 0) →
      0 < (((List.finRange c).flatMap (S.square s)).filter fun x => faceMatch x f ≠ 0).length := by
    rintro s ⟨i, x, hx, hxf⟩
    apply List.length_pos_of_mem (a := x)
    rw [List.mem_filter]
    exact ⟨List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hx⟩, by simpa using hxf⟩
  have e1 := hpos s₁ h₁
  have e2 := hpos s₂ h₂
  rw [coverCount_eq_sum]
  calc 2 ≤ (((List.finRange c).flatMap (S.square s₁)).filter fun x => faceMatch x f ≠ 0).length +
        (((List.finRange c).flatMap (S.square s₂)).filter fun x => faceMatch x f ≠ 0).length := by omega
    _ = ∑ t ∈ {s₁, s₂}, (((List.finRange c).flatMap (S.square t)).filter fun x => faceMatch x f ≠ 0).length :=
        (Finset.sum_pair (f := fun t =>
          (((List.finRange c).flatMap (S.square t)).filter fun x => faceMatch x f ≠ 0).length) hne).symm
    _ ≤ ∑ t, (((List.finRange c).flatMap (S.square t)).filter fun x => faceMatch x f ≠ 0).length :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

variable {S}

/-- The one-vertex lemma for a sweep whose only constant rows are its first and last: a witness keeps them at their
vertices. Pairs of nonconstant rows are (V), and every face is covered before the last row. A vertex `v` of the first
row that the second row misses gets a face of its star covered by the first step; the second row does not pass
through `v`, so all faces at `v` have their times on the same side of it. At the last row, the face at `v` covered by
the last step is covered by no earlier step (fold-free), and the same argument applies. -/
theorem NRWitness.keepsVertices {σ : ℤ} (w : S.NRWitness σ) (hσ : S.FoldFreeSign σ)
    (hin : ∀ t : Fin (S.T + 1), 0 < (t : ℕ) → (t : ℕ) < S.T → S.Nonconst t) : S.KeepsVertices := by
  have hS : S.ValidFamily := hσ.1.1.1
  have hcov : ∀ f ∈ N.faces, S.coverCount f = 1 := hσ.1.2
  intro t s hts v
  have hts' : (t : ℕ) < s := hts
  constructor
  · intro hvt hvs f hf hvf
    by_cases hsT : (s : ℕ) = S.T
    · rw [hsT]
      exact S.coveredBefore_last hcov hf
    by_cases ht0 : (t : ℕ) ≠ 0
    · exact (w.nc_V hS t s hts v).1 (hin t (by omega) (by omega)) hvt hvs f hf hvf
    -- the first row is constant at `v`
    have hrow0 : ∀ i, S.row 0 i = v := by
      obtain ⟨i₀, hi₀⟩ := hvt
      have e : t = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      subst e
      intro i
      rw [hS.2.1 i i₀, hi₀]
    obtain ⟨r, hr_def⟩ : ∃ r : Fin (S.T + 1), (r : ℕ) = 1 := ⟨⟨1, by omega⟩, rfl⟩
    have hr : S.Nonconst r := hin r (by omega) (by omega)
    by_cases hvr : S.onRow r v
    · have hrs : r < s := by
        show (r : ℕ) < s
        rcases Nat.lt_or_ge 1 (s : ℕ) with h1 | h1
        · omega
        · exfalso
          have e : s = r := Fin.ext (by omega)
          rw [e] at hvs
          exact hvs hvr
      exact (w.nc_V hS r s hrs v).1 hr hvr hvs f hf hvf
    -- the first step covers a face at `v`
    obtain ⟨p, hp⟩ := NRWitness.exists_pass_of_nonconst hr
    obtain ⟨t0, ht0'⟩ : ∃ t0 : Fin S.T, (t0 : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
    have e0 : t0.castSucc = 0 := Fin.ext (by rw [Fin.val_castSucc, Fin.val_zero]; omega)
    have e1 : t0.succ = r := Fin.ext (by rw [Fin.val_succ]; omega)
    have hx := S.mem_square_of_eq_left (t := t0) (i := p.1.2) (by rw [e0, hrow0, hrow0])
    rw [e0, e1, hrow0] at hx
    have hpass : S.row r p.1.2 ≠ S.row r (next p.1.2) := by rw [← hp]; exact p.2
    have hv1 : v ≠ S.row r (next p.1.2) := fun e => hvr ⟨next p.1.2, e.symm⟩
    have hv2 : v ≠ S.row r p.1.2 := fun e => hvr ⟨p.1.2, e.symm⟩
    have hspan := hS.2.2.2.2 _ (S.mem_triangles hx)
    obtain ⟨f₀, hf₀, hm⟩ : ∃ f₀ ∈ N.faces, faceMatch (v, S.row r (next p.1.2), S.row r p.1.2) f₀ ≠ 0 := by
      rcases hspan with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | hf₀
      · exact absurd e hv1
      · exact absurd e.symm hpass
      · exact absurd e.symm hv2
      · exact hf₀
    have hvf₀ : v ∈ f₀.verts := (mem_verts_of_faceMatch_ne_zero hm).1
    have hcov₀ : S.coveredBefore r f₀ := ⟨t0, by omega, p.1.2, _, hx, hm⟩
    have h1 : w.tauF f₀ ≤ r := (w.tau_face f₀ hf₀ r).mp hcov₀
    have hsame := w.vertex_same (NRWitness.not_end_of_not_onRow hvr) hf₀ hvf₀ hf hvf
    rw [w.tau_face f hf s]
    have := hsame.mp h1
    omega
  · intro hvs hvt f hf hvf
    by_cases ht0 : (t : ℕ) = 0
    · rintro ⟨s', hs', -⟩
      omega
    by_cases hsT : (s : ℕ) ≠ S.T
    · exact (w.nc_V hS t s hts v).2 (hin s (by omega) (by omega)) hvs hvt f hf hvf
    -- the last row is constant at `v`
    have hrowT : ∀ i, S.row (Fin.last S.T) i = v := by
      obtain ⟨i₀, hi₀⟩ := hvs
      have e : s = Fin.last S.T := Fin.ext (by simp only [Fin.val_last]; omega)
      subst e
      intro i
      rw [hS.2.2.1 i i₀, hi₀]
    obtain ⟨r, hr_def⟩ : ∃ r : Fin (S.T + 1), (r : ℕ) = S.T - 1 := ⟨⟨S.T - 1, by omega⟩, rfl⟩
    have hr : S.Nonconst r := hin r (by omega) (by omega)
    by_cases hvr : S.onRow r v
    · have htr : t < r := by
        show (t : ℕ) < r
        rcases Nat.lt_or_ge (t : ℕ) (S.T - 1) with h1 | h1
        · omega
        · exfalso
          have e : t = r := Fin.ext (by omega)
          rw [e] at hvt
          exact hvt hvr
      exact (w.nc_V hS t r htr v).2 hr hvr hvt f hf hvf
    -- the last step covers a face at `v`, which no earlier step covers
    obtain ⟨p, hp⟩ := NRWitness.exists_pass_of_nonconst hr
    obtain ⟨tL, htL⟩ : ∃ tL : Fin S.T, (tL : ℕ) = S.T - 1 := ⟨⟨S.T - 1, by omega⟩, rfl⟩
    have e0 : tL.castSucc = r := Fin.ext (by rw [Fin.val_castSucc]; omega)
    have e1 : tL.succ = Fin.last S.T := Fin.ext (by rw [Fin.val_succ, Fin.val_last]; omega)
    have hx := S.mem_square_of_eq_right (t := tL) (i := p.1.2) (by rw [e1, hrowT, hrowT])
    rw [e0, e1, hrowT] at hx
    have hpass : S.row r p.1.2 ≠ S.row r (next p.1.2) := by rw [← hp]; exact p.2
    have hv1 : S.row r p.1.2 ≠ v := fun e => hvr ⟨p.1.2, e⟩
    have hv2 : S.row r (next p.1.2) ≠ v := fun e => hvr ⟨next p.1.2, e⟩
    have hspan := hS.2.2.2.2 _ (S.mem_triangles hx)
    obtain ⟨f₀, hf₀, hm⟩ : ∃ f₀ ∈ N.faces, faceMatch (S.row r p.1.2, S.row r (next p.1.2), v) f₀ ≠ 0 := by
      rcases hspan with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | hf₀
      · exact absurd e hpass
      · exact absurd e hv2
      · exact absurd e.symm hv1
      · exact hf₀
    have hvf₀ : v ∈ f₀.verts := (mem_verts_of_faceMatch_ne_zero hm).2.2
    have hnot : ¬ S.coveredBefore r f₀ := by
      rintro ⟨s', hs', i', x', hx', hm'⟩
      have hne : s' ≠ tL := fun e => by
        have := congrArg Fin.val e
        omega
      have h2 := S.two_le_coverCount hne ⟨i', x', hx', hm'⟩ ⟨p.1.2, _, hx, hm⟩
      have := hcov f₀ hf₀
      omega
    have h1 : ¬ w.tauF f₀ ≤ r := fun hle => hnot ((w.tau_face f₀ hf₀ r).mpr hle)
    have hsame := w.vertex_same (NRWitness.not_end_of_not_onRow hvr) hf₀ hvf₀ hf hvf
    rw [w.tau_face f hf t]
    have := mt hsame.mpr h1
    omega

/-! ## Trimming -/

/-- Trimming: a sweepout with no retreat, its constant rows read as points, gives one of the same length with no
retreat: its rows from the one before the first nonconstant row to the one after the last. -/
theorem NoRetreatPoint.trim (h : S.NoRetreatPoint) : ∃ S' : EdgeSweep N c, S'.NoRetreat := by
  classical
  obtain ⟨σ, hσ, ⟨w⟩⟩ := h
  have hS : S.ValidFamily := hσ.1.1.1
  have hcov : ∀ f ∈ N.faces, S.coverCount f = 1 := hσ.1.2
  -- some row is not constant
  have hex : ∃ t, ∃ ht : t < S.T + 1, S.Nonconst ⟨t, ht⟩ := by
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ N.faces_ne_nil
    obtain ⟨s, -, i, x, hx, hxf⟩ := S.coveredBefore_last hcov hf
    by_cases h0 : S.Nonconst s.castSucc
    · exact ⟨s.castSucc, s.castSucc.isLt, h0⟩
    by_cases h1 : S.Nonconst s.succ
    · exact ⟨s.succ, s.succ.isLt, h1⟩
    exact absurd (S.faceMatch_square_of_const h0 h1 hf i hx) hxf
  -- the first and the last nonconstant rows
  obtain ⟨t₁, ⟨ht₁, hn₁⟩, hmin⟩ : ∃ t₁, (∃ ht : t₁ < S.T + 1, S.Nonconst ⟨t₁, ht⟩) ∧
      ∀ t < t₁, ¬ ∃ ht : t < S.T + 1, S.Nonconst ⟨t, ht⟩ :=
    ⟨Nat.find hex, Nat.find_spec hex, fun t ht => Nat.find_min hex ht⟩
  obtain ⟨t₀, h10, ⟨ht₀, hn₀⟩, hmax⟩ : ∃ t₀, t₁ ≤ t₀ ∧ (∃ ht : t₀ < S.T + 1, S.Nonconst ⟨t₀, ht⟩) ∧
      ∀ t, t₀ < t → t ≤ S.T → ¬ ∃ ht : t < S.T + 1, S.Nonconst ⟨t, ht⟩ :=
    ⟨Nat.findGreatest (fun t => ∃ ht : t < S.T + 1, S.Nonconst ⟨t, ht⟩) S.T,
      Nat.le_findGreatest (by omega) ⟨ht₁, hn₁⟩,
      Nat.findGreatest_spec (P := fun t => ∃ ht : t < S.T + 1, S.Nonconst ⟨t, ht⟩) (m := t₁) (by omega)
        ⟨ht₁, hn₁⟩,
      fun t ht htT => Nat.findGreatest_is_greatest ht htT⟩
  -- the first and the last rows are constant
  have hc0 : ∀ t : Fin (S.T + 1), (t : ℕ) = 0 → ¬ S.Nonconst t := by
    rintro t ht ⟨i, j, hij⟩
    have e : t = 0 := Fin.ext (by simp [ht])
    rw [e] at hij
    exact hij (hS.2.1 i j)
  have hcT : ∀ t : Fin (S.T + 1), (t : ℕ) = S.T → ¬ S.Nonconst t := by
    rintro t ht ⟨i, j, hij⟩
    have e : t = Fin.last S.T := Fin.ext (by simp [ht])
    rw [e] at hij
    exact hij (hS.2.2.1 i j)
  have h1pos : 1 ≤ t₁ := by
    by_contra hlt
    exact hc0 ⟨t₁, ht₁⟩ (by show t₁ = 0; omega) hn₁
  have h0lt : t₀ < S.T := by
    by_contra hge
    exact hcT ⟨t₀, ht₀⟩ (by show t₀ = S.T; omega) hn₀
  -- (K): the rows from the first nonconstant row to the last are nonconstant
  have hnc : ∀ t : Fin (S.T + 1), t₁ ≤ (t : ℕ) → (t : ℕ) ≤ t₀ → S.Nonconst t := by
    intro t h1 h2
    by_contra hcon
    rcases w.nc_K hS t hcon with ⟨-, hbefore⟩ | ⟨-, hafter⟩
    · rcases Nat.lt_or_ge t₁ t with hlt | hge
      · exact hbefore ⟨t₁, ht₁⟩ hlt hn₁
      · have e : t = ⟨t₁, ht₁⟩ := Fin.ext (by show (t : ℕ) = t₁; omega)
        exact hcon (by rw [e]; exact hn₁)
    · rcases Nat.lt_or_ge (t : ℕ) t₀ with hlt | hge
      · exact hafter ⟨t₀, ht₀⟩ hlt hn₀
      · have e : t = ⟨t₀, ht₀⟩ := Fin.ext (by show (t : ℕ) = t₀; omega)
        exact hcon (by rw [e]; exact hn₀)
  -- the slice: rows `t₁ - 1, …, t₀ + 1`
  have hdT : t₁ - 1 + (t₀ + 2 - t₁) ≤ S.T := by omega
  have hc : ∀ t : Fin (S.T + 1), ((t : ℕ) ≤ t₁ - 1 ∨ t₁ - 1 + (t₀ + 2 - t₁) ≤ t) → ¬ S.Nonconst t := by
    intro t ht hn
    rcases ht with ht | ht
    · exact hmin t (by omega) ⟨t.isLt, hn⟩
    · exact hmax t (by omega) (by omega) ⟨t.isLt, hn⟩
  have hin : ∀ k : Fin ((S.slice (t₁ - 1) (t₀ + 2 - t₁) hdT).T + 1), 0 < (k : ℕ) →
      (k : ℕ) < (S.slice (t₁ - 1) (t₀ + 2 - t₁) hdT).T → (S.slice (t₁ - 1) (t₀ + 2 - t₁) hdT).Nonconst k := by
    intro k hk0 hkT
    change (k : ℕ) < t₀ + 2 - t₁ at hkT
    exact hnc ⟨t₁ - 1 + k, by omega⟩ (by show t₁ ≤ t₁ - 1 + (k : ℕ); omega)
      (by show t₁ - 1 + (k : ℕ) ≤ t₀; omega)
  have hσ' := slice_foldFreeSign (h := hdT) hc hσ
  exact ⟨S.slice (t₁ - 1) (t₀ + 2 - t₁) hdT, ⟨σ, hσ', ⟨w.slice hc⟩⟩, (w.slice (h := hdT) hc).keepsVertices hσ' hin⟩

end EdgeSweep

/-- The least lengths agree: `cNR = cNRPoint`. -/
theorem cNR_eq_cNRPoint (N : Net n) : cNR N = cNRPoint N :=
  le_antisymm (le_iInf₂ fun c ⟨_, hS⟩ => iInf₂_le c hS.trim) (cNRPoint_le_cNR N)

end Chambers
