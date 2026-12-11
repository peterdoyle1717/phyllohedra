import Chambers.SixNet.Upper.Chain203
import Chambers.SixNet.Upper.Contour205
import Chambers.SixNet.Upper.Pad224o
import Chambers.SixNet.Upper.Peel186

/-! Round 224 (Opus seat). The assembly: from `R223o.SectorState` to a peel, by induction on `|G| + d`, with the
screw and the residual states of the three local moves as named hypotheses (exact `Prop`s below), and the reduction
of `R205.LeftPeels` to the assembly and the two first-contour states. Add-only. -/

namespace Chambers.R224o
open PC Classical R223o
variable {n : ℕ} {N : Net n}

/-- One step of the contraction from `s`: either `s` peels `G`, or a state on a row `s'` with smaller `|G| + d`
whose peels give peels of `G` from `s`. -/
def Descends (N : Net n) {d : ℕ} (s : Fin d → Fin n) (G : Finset (Tri n)) : Prop :=
  (∃ a, R188.Peels N G s a) ∨
  ∃ (d' : ℕ) (s' : Fin d' → Fin n) (G' : Finset (Tri n)) (σ' : Equiv.Perm (Fin d')) (k' : Fin d' → ℕ),
    0 < d' ∧ SectorState N s' G' σ' k' ∧ G'.card + d' < G.card + d ∧
    ∀ a, R188.Peels N G' s' a → R188.Peels N G s a

/-- PROVED: the assembly. If every state on a nonempty row descends, every such state peels. -/
theorem assembly
    (h : ∀ {d : ℕ} (s : Fin d → Fin n) (G : Finset (Tri n)) (σ : Equiv.Perm (Fin d)) (k : Fin d → ℕ),
      0 < d → SectorState N s G σ k → Descends N s G) :
    ∀ {d : ℕ} (s : Fin d → Fin n) (G : Finset (Tri n)) (σ : Equiv.Perm (Fin d)) (k : Fin d → ℕ),
      0 < d → SectorState N s G σ k → ∃ a, R188.Peels N G s a := by
  suffices H : ∀ m, ∀ {d : ℕ} (s : Fin d → Fin n) (G : Finset (Tri n)) (σ : Equiv.Perm (Fin d))
      (k : Fin d → ℕ), G.card + d = m → 0 < d → SectorState N s G σ k → ∃ a, R188.Peels N G s a by
    intro d s G σ k hd hs; exact H _ s G σ k rfl hd hs
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro d s G σ k hm hd hs
    rcases h s G σ k hd hs with hp | ⟨d', s', G', σ', k', hd', hs', hlt, hlift⟩
    · exact hp
    · obtain ⟨a, ha⟩ := ih _ (hm ▸ hlt) s' G' σ' k' rfl hd' hs'
      exact ⟨a, hlift a ha⟩

/-! ## The named hypotheses: the screw, and the residual state of each local move -/

/-- The screw descends. -/
def ScrewDescends (N : Net n) : Prop :=
  N.SixNet → ∀ {d : ℕ} (s : Fin d → Fin n) (G : Finset (Tri n)) (σ : Equiv.Perm (Fin d)) (k : Fin d → ℕ),
    0 < d → SectorState N s G σ k → σ = 1 → (∀ i, k i = 3) → Descends N s G

/-- The ear's residual state. At a fixed slot `next i` with `k = 1`, the residual row (slot `next i` deleted)
is a state on `d - 1` slots for the residual face set, and its padding is the ear strip's top row. -/
def EarResidual (N : Net n) : Prop :=
  ∀ {d : ℕ} (s : Fin d → Fin n) (G : Finset (Tri n)) (σ : Equiv.Perm (Fin d)) (k : Fin d → ℕ) (i : Fin d),
    SectorState N s G σ k → σ (next i) = next i → k (next i) = 1 →
    ∃ (d' : ℕ) (s' : Fin d' → Fin n) (σ' : Equiv.Perm (Fin d')) (k' : Fin d' → ℕ) (π : Fin d → Fin d'),
      d' + 1 = d ∧ 2 ≤ d' ∧ PadMap π ∧ s' ∘ π = Function.update s (next i) (s (next (next i))) ∧
      SectorState N s' (G.erase (N.faceOf (s (next i)) (s (next (next i))))) σ' k'

/-- The diamond's residual state (apex new or occupied). Slot `next i` moves to the apex; same slots. -/
def DiamondResidual (N : Net n) : Prop :=
  N.SixNet → ∀ {d : ℕ} (s : Fin d → Fin n) (G : Finset (Tri n)) (σ : Equiv.Perm (Fin d)) (k : Fin d → ℕ)
    (i : Fin d), SectorState N s G σ k → σ (next i) = next i → k (next i) = 2 →
    ∃ (σ' : Equiv.Perm (Fin d)) (k' : Fin d → ℕ),
      SectorState N (Function.update s (next i) (N.succAt (s (next i)) (s (next (next i)))))
        ((G.erase (N.faceOf (s (next i)) (N.succAt (s (next i)) (s (next (next i)))))).erase
          (N.faceOf (s (next i)) (s (next (next i))))) σ' k'

/-- The spike's residual state, `d ≥ 3`. The tip `next i` is pulled back; the residual row has `d - 2` slots
and its padding is the spike strip's top row. -/
def SpikeResidual (N : Net n) : Prop :=
  ∀ {d : ℕ} (s : Fin d → Fin n) (G : Finset (Tri n)) (σ : Equiv.Perm (Fin d)) (k : Fin d → ℕ) (i : Fin d),
    SectorState N s G σ k → σ (next i) = next i → k (next i) = 0 → 3 ≤ d →
    ∃ (d' : ℕ) (s' : Fin d' → Fin n) (σ' : Equiv.Perm (Fin d')) (k' : Fin d' → ℕ) (π : Fin d → Fin d'),
      d' + 2 = d ∧ 2 ≤ d' ∧ PadMap π ∧ s' ∘ π = Function.update s (next i) (s i) ∧ SectorState N s' G σ' k'

/-! ## Each move descends -/

theorem next_next_ne {d : ℕ} {s : Fin d → Fin n} (hmov : ∀ i, s i ≠ s (next i)) (i : Fin d) :
    next (next i) ≠ next i := fun h' => hmov (next i) (by rw [h'])

/-- PROVED: the ear descends, given its residual state. -/
theorem ear_descends (hE : EarResidual N) {d : ℕ} {s : Fin d → Fin n} {G : Finset (Tri n)}
    {σ : Equiv.Perm (Fin d)} {k : Fin d → ℕ} (h : SectorState N s G σ k) (i : Fin d)
    (hc : σ (next i) = next i) (hk : k (next i) = 1) : Descends N s G := by
  obtain ⟨d', s', σ', k', π, hdd, hd2, hπ, hsπ, hs'⟩ := hE s G σ k i h hc hk
  obtain ⟨hrow, hmov, -, -, hend, hsec, -, -, -, -, hwind, -, -⟩ := h
  have hne := next_next_ne hmov i
  have he := dart_mem hrow hmov (next i)
  have hs : N.succAt (s (next i)) (s (next (next i))) = s i := by
    have := hend (next i) i (by rw [hc]); rwa [hk] at this
  have hg : N.faceOf (s (next i)) (s (next (next i))) ∈ G := by
    have := hsec (next i) 0 (by omega); simpa using this
  obtain ⟨-, -, -, -, hlift⟩ := R191.ear_peel_exact_one s i hrow hne he hs G hwind hg
  right
  refine ⟨d', s', _, σ', k', by omega, hs', ?_, fun a ha => hlift a ?_⟩
  · have := Finset.card_erase_le (s := G) (a := N.faceOf (s (next i)) (s (next (next i))))
    omega
  · rw [← hsπ]; exact peels_pad hd2 hπ ha

/-- PROVED: the diamond descends, given its residual state. -/
theorem diamond_descends (hD : DiamondResidual N) (hsix : N.SixNet) {d : ℕ} {s : Fin d → Fin n}
    {G : Finset (Tri n)} {σ : Equiv.Perm (Fin d)} {k : Fin d → ℕ} (h : SectorState N s G σ k) (hd : 0 < d)
    (i : Fin d) (hc : σ (next i) = next i) (hk : k (next i) = 2) : Descends N s G := by
  obtain ⟨σ', k', hs'⟩ := hD hsix s G σ k i h hc hk
  obtain ⟨hrow, hmov, -, -, hend, hsec, -, -, -, -, hwind, -, -⟩ := h
  have hne := next_next_ne hmov i
  have he := dart_mem hrow hmov (next i)
  have hs : (N.succAt (s (next i)))^[2] (s (next (next i))) = s i := by
    have := hend (next i) i (by rw [hc]); rwa [hk] at this
  have hf : N.faceOf (s (next i)) (N.succAt (s (next i)) (s (next (next i)))) ∈ G := by
    have := hsec (next i) 1 (by omega); simpa using this
  have hg : N.faceOf (s (next i)) (s (next (next i))) ∈ G := by
    have := hsec (next i) 0 (by omega); simpa using this
  obtain ⟨hst, -, hcard, hcnt⟩ := R183.diamond_residual s i hrow hne he hs G hwind hf hg
  right
  refine ⟨d, _, _, σ', k', hd, hs', by omega, fun a ha => ?_⟩
  have hEq : G \ ({N.faceOf (s (next i)) (N.succAt (s (next i)) (s (next (next i)))),
      N.faceOf (s (next i)) (s (next (next i)))} : Finset (Tri n)) =
      (G.erase (N.faceOf (s (next i)) (N.succAt (s (next i)) (s (next (next i)))))).erase
        (N.faceOf (s (next i)) (s (next (next i)))) := by
    ext t
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
    tauto
  have hsub : ({N.faceOf (s (next i)) (N.succAt (s (next i)) (s (next (next i)))),
      N.faceOf (s (next i)) (s (next (next i)))} : Finset (Tri n)) ⊆ G := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hf
    · exact hg
  refine R186.peel_cons G _ hsub hst hcnt ?_
  rw [hEq]
  exact ha

/-- PROVED: the spike's strip records nothing, in the form `peel_cons` reads. -/
theorem spike_counts {d : ℕ} {s : Fin d → Fin n} {G : Finset (Tri n)} {σ : Equiv.Perm (Fin d)}
    {k : Fin d → ℕ} (h : SectorState N s G σ k) (i : Fin d) (hc : σ (next i) = next i) (hk : k (next i) = 0) :
    s (next (next i)) = s i ∧
    GStep N s (Function.update s (next i) (s i)) (fun j => if next j = next i then false else true) ∧
    ∀ f ∈ N.faces, sgn f (stepTris s (Function.update s (next i) (s i))
        (fun j => if next j = next i then false else true)) = (if f ∈ (∅ : Finset (Tri n)) then 1 else 0) ∧
      cov f (stepTris s (Function.update s (next i) (s i))
        (fun j => if next j = next i then false else true)) = (if f ∈ (∅ : Finset (Tri n)) then 1 else 0) := by
  obtain ⟨i', hi', heq, hst, hz⟩ := spike_move h (next i) hc hk
  have : i' = i := SixNetLower.next_injective hi'
  subst this
  exact ⟨heq, hst, fun f hf => by simpa using hz f hf⟩

/-- PROVED: the spike descends for `d ≥ 3`, given its residual state. -/
theorem spike_descends (hS : SpikeResidual N) {d : ℕ} {s : Fin d → Fin n} {G : Finset (Tri n)}
    {σ : Equiv.Perm (Fin d)} {k : Fin d → ℕ} (h : SectorState N s G σ k) (hd : 3 ≤ d) (i : Fin d)
    (hc : σ (next i) = next i) (hk : k (next i) = 0) : Descends N s G := by
  obtain ⟨d', s', σ', k', π, hdd, hd2, hπ, hsπ, hs'⟩ := hS s G σ k i h hc hk hd
  obtain ⟨-, hst, hcnt⟩ := spike_counts h i hc hk
  right
  refine ⟨d', s', G, σ', k', by omega, hs', by omega, fun a ha => ?_⟩
  refine R186.peel_cons G ∅ (Finset.empty_subset _) hst hcnt ?_
  rw [Finset.sdiff_empty, ← hsπ]
  exact peels_pad hd2 hπ ha

theorem next_next_two (i : Fin 2) : next (next i) = i := by
  fin_cases i <;> rfl

theorem fin2_other (i j : Fin 2) (h : j ≠ i) : j = next i := by
  have := i.isLt; have := j.isLt
  have hne : j.val ≠ i.val := fun e => h (Fin.ext e)
  apply Fin.ext; simp only [next]; omega

/-- PROVED: the terminal spike. On two slots a fixed slot with `k = 0` forces `G = ∅`, and the row peels by pulling
the tip back. -/
theorem spike_terminal {s : Fin 2 → Fin n} {G : Finset (Tri n)} {σ : Equiv.Perm (Fin 2)} {k : Fin 2 → ℕ}
    (h : SectorState N s G σ k) (i : Fin 2) (hc : σ (next i) = next i) (hk : k (next i) = 0) :
    ∃ a, R188.Peels N G s a := by
  obtain ⟨heq, hst, hcnt⟩ := spike_counts h i hc hk
  obtain ⟨hrow, hmov, hGf, -, -, -, -, hcov, -, hinv, hwind, -, -⟩ := h
  have hki : k i = 0 := (hinv (next i) hk i (by rw [hc])).1
  have hk0 : ∀ j, k j = 0 := by
    intro j
    by_cases hj : j = i
    · rw [hj]; exact hki
    · rw [fin2_other i j hj]; exact hk
  have h2 : ∀ j, s (next (nextE 2 j)) = s j := by
    intro j
    rw [nextE_apply, next_next_two]
  have hz := R180.zero_winding (N := N) s
    (walkChain_zero_of_reversal s (nextE 2) (fun j => rfl) h2)
  obtain ⟨c0, hc0⟩ := R180.winding_unique hwind hz
  have he := dart_mem hrow hmov i
  have hf0 := (N.faceOf_spec he).1
  have hnot : N.faceOf (s i) (s (next i)) ∉ G := by
    intro hG
    obtain ⟨j, t, ht, -, -⟩ := hcov _ _ he ⟨i, rfl⟩ hG
    rw [hk0 j] at ht
    exact absurd ht (Nat.not_lt_zero _)
  have hc0z : c0 = 0 := by
    have := hc0 _ hf0
    simp [hnot] at this
    omega
  have hG : G = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro f hfG
    have := hc0 f (hGf f hfG)
    simp [hfG, hc0z] at this
  subst hG
  refine ⟨s i, R186.peel_cons ∅ ∅ (Finset.empty_subset _) hst hcnt ⟨[], ?_, fun f _ => by simp [sgn, cov]⟩⟩
  have hconst : Function.update s (next i) (s i) = fun _ => s i := by
    funext j
    by_cases hj : j = next i
    · subst hj; simp
    · rw [Function.update_of_ne hj]
      rw [fin2_other (next i) j hj, next_next_two]
  rw [hconst]
  exact GPath.refl _ (fun _ => near_refl _)

/-- PROVED: every state on a nonempty row descends, given the screw and the three residual states. -/
theorem descends_of_moves (hsix : N.SixNet) (hscrew : ScrewDescends N) (hE : EarResidual N)
    (hD : DiamondResidual N) (hS : SpikeResidual N) {d : ℕ} (s : Fin d → Fin n) (G : Finset (Tri n))
    (σ : Equiv.Perm (Fin d)) (k : Fin d → ℕ) (hd : 0 < d) (h : SectorState N s G σ k) : Descends N s G := by
  rcases choice h hd with ⟨c, hc, hk⟩ | ⟨hσ, hk3, -⟩
  · obtain ⟨i, rfl⟩ := exists_prev c
    have hmov := h.2.1
    rcases (show k (next i) = 0 ∨ k (next i) = 1 ∨ k (next i) = 2 by omega) with h0 | h1 | h2
    · by_cases hd3 : 3 ≤ d
      · exact spike_descends hS h hd3 i hc h0
      · -- `d = 1` has a pause; `d = 2` is terminal
        have hd2 : d = 2 := by
          by_contra hne
          have h1 : d = 1 := by omega
          subst h1
          exact hmov i (by congr 1; exact Subsingleton.elim _ _)
        subst hd2
        exact Or.inl (spike_terminal h i hc h0)
    · exact ear_descends hE h i hc h1
    · exact diamond_descends hD hsix h hd i hc h2
  · exact hscrew hsix s G σ k hd h hσ hk3

/-- PROVED: every state on a nonempty row peels, given the screw and the three residual states. -/
theorem state_peels (hsix : N.SixNet) (hscrew : ScrewDescends N) (hE : EarResidual N)
    (hD : DiamondResidual N) (hS : SpikeResidual N) {d : ℕ} (s : Fin d → Fin n) (G : Finset (Tri n))
    (σ : Equiv.Perm (Fin d)) (k : Fin d → ℕ) (hd : 0 < d) (h : SectorState N s G σ k) :
    ∃ a, R188.Peels N G s a :=
  assembly (fun s G σ k hd h => descends_of_moves hsix hscrew hE hD hS s G σ k hd h) s G σ k hd h

/-- The first contours carry states on both sides. -/
def FirstStates (N : Net n) : Prop :=
  N.SixNet → ∀ {c d : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)) (s : Fin d → Fin n), N.Balanced r →
    (∀ i, r i ≠ r (next i)) → R203.ContourData N r F → R205.ActualContour N r F s →
    0 < d ∧ (∃ (σ : Equiv.Perm (Fin d)) (k : Fin d → ℕ), SectorState N s F σ k) ∧
      ∃ (σ : Equiv.Perm (Fin d)) (k : Fin d → ℕ), SectorState N (s ∘ Fin.rev) (N.faces.toFinset \ F) σ k

/-- PROVED: `LeftPeels` from the screw, the three residual states and the first-contour states. -/
theorem leftPeels_of (hscrew : ScrewDescends N) (hE : EarResidual N) (hD : DiamondResidual N)
    (hS : SpikeResidual N) (hF : FirstStates N) : R205.LeftPeels N := by
  intro hsix c d r F s hb hr hC hA
  obtain ⟨hd, ⟨σ, k, hin⟩, ⟨σ', k', hout⟩⟩ := hF hsix r F s hb hr hC hA
  exact ⟨state_peels hsix hscrew hE hD hS s F σ k hd hin,
    state_peels hsix hscrew hE hD hS _ _ σ' k' hd hout⟩

end Chambers.R224o
