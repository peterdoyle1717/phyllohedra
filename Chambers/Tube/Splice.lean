import Chambers.Tube.Weave

/-!
# The splice (spec notes/g1-specs/2026-12-16-splice-r2.md, §3 and §4)

`splice`: the end pieces of two tubes of one period `(a, b)`, each tight and as long as the circumference at least, are
the end pieces of a tube of any length `S > a + b` divisible by `gcd a b`, in a 6-net made from them. -/

namespace Chambers

open Classical Tube Net NetTube

variable {n n' m : ℕ} {N : Net n} {N' : Net n'} {M : Net m} {τ : ℤ × ℤ} {T T' S : ℕ} {ε ε' : ℤ} {K K₁ : Finset (Fin n)}
  {K' K₁' : Finset (Fin n')} {Z : NetTube N τ T ε} {Z' : NetTube N' τ T' ε'} {β : Type*}

/-! ## The name of a vertex seen at a height at most 0 -/

/-- The name of the vertex `v`, seen at a height at most 0: its own in the end piece, that of the point of the open strip
it is folded onto otherwise; `x₀` where neither applies. -/
noncomputable def nameOf (Z : NetTube N τ T ε) (K : Finset (Fin n)) (S : ℕ) (nm : ℤ × ℤ → β) (cap : Fin n → β) (x₀ : β)
    (v : Fin n) : β :=
  if v ∈ K then cap v
  else if h : ∃ z, 0 < height τ z ∧ height τ z < T ∧ height τ z < S ∧ Z.φ z = v then nm h.choose else x₀

theorem side_of {lab nm : ℤ × ℤ → β} {cap : Fin n → β} {x₀ : β} (ends : Z.Ends K K₁) (tight : Z.LowEnd K)
    (three : 3 ≤ hexNorm τ) (le : hexNorm τ ≤ T) (lt : hexNorm τ < S) (per : ∀ z, lab (z + τ) = lab z)
    (nper : ∀ z (k : ℤ), nm (z + k • τ) = nm z)
    (nmid : ∀ z w, 0 < height τ z → height τ z < S → 0 < height τ w → height τ w < S → nm z = nm w → ∃ k : ℤ, z = w + k • τ)
    (inj : Set.InjOn cap K) (off : ∀ v ∈ K, ∀ w, 0 < height τ w → height τ w < S → cap v ≠ nm w)
    (low : ∀ z, height τ z ≤ 0 → lab z = nameOf Z K S nm cap x₀ (Z.φ z))
    (mid : ∀ z, 0 < height τ z → height τ z < S → lab z = nm z) : Side Z K K₁ S lab cap where
  ends := ends
  tight := tight
  three := three
  le := le
  lt := lt
  per := per
  mid z w h0 h1 h0' h1' he := nmid z w h0 h1 h0' h1' (by rw [← mid z h0 h1, ← mid w h0' h1', he])
  low z _ h0 hK := by rw [low z h0, nameOf, if_pos hK]
  fold z w _ h0 h1 h2 h3 he := by
    have hK : Z.φ z ∉ K := fun h => (ends.cover _).mp (.inl h) ⟨w, h1, h2, he.symm⟩
    have hex : ∃ y, 0 < height τ y ∧ height τ y < T ∧ height τ y < S ∧ Z.φ y = Z.φ z := ⟨w, h1, h2, h3, he.symm⟩
    obtain ⟨k1, k2, -, k4⟩ := hex.choose_spec
    obtain ⟨k, hk⟩ := Z.inner_inj k1 k2 h1 h2 (k4.trans he)
    rw [low z h0, mid w h1 h3, nameOf, if_neg hK, dif_pos hex, hk, nper]
  inj := inj
  off v hv w h0 h1 := by rw [mid w h0 h1]; exact off v hv w h0 h1

/-! ## Names for two given ends -/

/-- The translate of `z` by a multiple of `(a, b)` with first coordinate in `[0, a)`. -/
def wrap (a b : ℕ) (z : ℤ × ℤ) : ℤ × ℤ := (z.1 % a, z.2 - z.1 / a * b)

theorem wrap_eq (a b : ℕ) (z : ℤ × ℤ) : wrap a b z = z + (-(z.1 / a)) • ((a : ℤ), (b : ℤ)) := by
  have := Int.emod_add_mul_ediv z.1 a
  ext
  · simp only [wrap, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linarith
  · simp only [wrap, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring

theorem wrap_add {a : ℕ} (b : ℕ) (ha : 0 < a) (z : ℤ × ℤ) (k : ℤ) : wrap a b (z + k • ((a : ℤ), (b : ℤ))) = wrap a b z := by
  have h0 : (a : ℤ) ≠ 0 := by omega
  ext
  · simp [wrap]
  · simp only [wrap, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [Int.add_mul_ediv_right _ _ h0]; ring

theorem wrap_inj {a b : ℕ} {z w : ℤ × ℤ} (h : wrap a b z = wrap a b w) : ∃ k : ℤ, z = w + k • ((a : ℤ), (b : ℤ)) := by
  rw [wrap_eq, wrap_eq] at h
  refine ⟨z.1 / a - w.1 / a, ?_⟩
  generalize z.1 / (a : ℤ) = r at h ⊢
  generalize w.1 / (a : ℤ) = s at h ⊢
  have e : z = z + (-r) • ((a : ℤ), (b : ℤ)) + r • ((a : ℤ), (b : ℤ)) := by rw [neg_smul]; abel
  rw [e, h, sub_smul, neg_smul]; abel

theorem height_wrap {a b : ℕ} (z : ℤ × ℤ) : height ((a : ℤ), (b : ℤ)) (wrap a b z) = height ((a : ℤ), (b : ℤ)) z := by
  rw [wrap_eq]; simp only [height, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- The lattice points of the open strip with first coordinate in `[0, a)`. -/
noncomputable def window (a b S : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ico (0 : ℤ) a ×ˢ Finset.Icc (-(S : ℤ)) b).filter fun z =>
    0 < height ((a : ℤ), (b : ℤ)) z ∧ height ((a : ℤ), (b : ℤ)) z < S

theorem wrap_mem_window {a b : ℕ} (ha : 0 < a) {z : ℤ × ℤ} (h0 : 0 < height ((a : ℤ), (b : ℤ)) z)
    (h1 : height ((a : ℤ), (b : ℤ)) z < S) : wrap a b z ∈ window a b S := by
  have ha' : (0 : ℤ) < a := by omega
  have h2 := Int.emod_nonneg z.1 ha'.ne'
  have h3 := Int.emod_lt_of_pos z.1 ha'
  rw [← height_wrap] at h0 h1
  simp only [window, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc]
  refine ⟨⟨⟨h2, h3⟩, ?_, ?_⟩, h0, h1⟩
  · by_contra k
    push Not at k
    simp only [height] at h1
    have e1 : (wrap a b z).1 = z.1 % a := rfl
    rw [e1] at h1
    have := mul_nonneg (Int.natCast_nonneg b) h2
    nlinarith
  · by_contra k
    push Not at k
    simp only [height] at h0
    have e1 : (wrap a b z).1 = z.1 % a := rfl
    rw [e1] at h0
    have := mul_le_mul_of_nonneg_left h3.le (Int.natCast_nonneg b)
    nlinarith

/-- A finite set of names numbered. -/
theorem exists_numbering {B : Type*} (V : Finset B) (h : V.Nonempty) :
    ∃ num : B → Fin V.card, Set.InjOn num V ∧ ∀ x, ∃ y ∈ V, num y = x := by
  have hp : 0 < V.card := Finset.card_pos.mpr h
  refine ⟨fun y => if h : y ∈ V then V.equivFin ⟨y, h⟩ else ⟨0, hp⟩, ?_, fun x => ?_⟩
  · intro y hy y' hy' he
    rw [Finset.mem_coe] at hy hy'
    simp only [dif_pos hy, dif_pos hy'] at he
    exact congrArg Subtype.val (V.equivFin.injective he)
  · exact ⟨(V.equivFin.symm x).1, (V.equivFin.symm x).2, by simp⟩

/-- **Names for the two ends.** -/
theorem exists_pair {a b : ℕ} {Z : NetTube N ((a : ℤ), (b : ℤ)) T ε} {Z' : NetTube N' ((a : ℤ), (b : ℤ)) T' ε'}
    (hE : Z.Ends K K₁) (hE' : Z'.Ends K' K₁') (hL : Z.LowEnd K) (hL' : Z'.LowEnd K') (hba : b ≤ a) (h3 : 3 ≤ a + b)
    (hT : a + b ≤ T) (hT' : a + b ≤ T') (hS : a + b < S) (hd : Nat.gcd a b ∣ S) :
    ∃ (m : ℕ) (w : ℤ × ℤ) (lab : ℤ × ℤ → Fin m) (cap : Fin n → Fin m) (cap' : Fin n' → Fin m),
      Pair Z Z' K K₁ K' K₁' S w lab cap cap' := by
  have ha : 0 < a := by omega
  have hc : hexNorm ((a : ℤ), (b : ℤ)) = a + b := by simp only [hexNorm]; omega
  obtain ⟨w, hw⟩ : ∃ w, height ((a : ℤ), (b : ℤ)) w = S := by
    obtain ⟨k, hk⟩ := hd
    refine ⟨(k * Nat.gcdB a b, -(k * Nat.gcdA a b)), ?_⟩
    have := Nat.gcd_eq_gcd_ab a b
    rw [hk]; push_cast
    rw [this]; simp only [height]; ring
  have t : ∀ q, height ((a : ℤ), (b : ℤ)) (w - q) = S - height ((a : ℤ), (b : ℤ)) q := fun q => by rw [height_turn, hw]
  -- the names
  let V : Finset (Fin n ⊕ (ℤ × ℤ) ⊕ Fin n') := K.image Sum.inl ∪ ((window a b S).image (Sum.inr ∘ Sum.inl) ∪
    K'.image (Sum.inr ∘ Sum.inr))
  have hV1 : ∀ v ∈ K, (Sum.inl v : Fin n ⊕ (ℤ × ℤ) ⊕ Fin n') ∈ V := fun v hv =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)
  have hV2 : ∀ z, 0 < height ((a : ℤ), (b : ℤ)) z → height ((a : ℤ), (b : ℤ)) z < S →
      (Sum.inr (Sum.inl (wrap a b z)) : Fin n ⊕ (ℤ × ℤ) ⊕ Fin n') ∈ V := fun z h0 h1 =>
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, wrap_mem_window ha h0 h1, rfl⟩))
  have hV3 : ∀ v ∈ K', (Sum.inr (Sum.inr v) : Fin n ⊕ (ℤ × ℤ) ⊕ Fin n') ∈ V := fun v hv =>
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hv, rfl⟩))
  have h00 : height ((a : ℤ), (b : ℤ)) (0, -1) = a := by simp [height]
  obtain ⟨num, hnum, hsurj⟩ := exists_numbering V ⟨_, hV2 (0, -1) (by omega) (by omega)⟩
  let nm : ℤ × ℤ → Fin V.card := fun z => num (.inr (.inl (wrap a b z)))
  let cap : Fin n → Fin V.card := fun v => num (.inl v)
  let cap' : Fin n' → Fin V.card := fun v => num (.inr (.inr v))
  let x₀ : Fin V.card := nm (0, -1)
  let lab : ℤ × ℤ → Fin V.card := fun z =>
    if height ((a : ℤ), (b : ℤ)) z ≤ 0 then nameOf Z K S nm cap x₀ (Z.φ z)
    else if height ((a : ℤ), (b : ℤ)) z < S then nm z
    else nameOf Z' K' S (fun z => nm (w - z)) cap' x₀ (Z'.φ (w - z))
  have nper : ∀ z (k : ℤ), nm (z + k • ((a : ℤ), (b : ℤ))) = nm z := fun z k => by simp only [nm, wrap_add b ha]
  have nmid : ∀ z y, 0 < height ((a : ℤ), (b : ℤ)) z → height ((a : ℤ), (b : ℤ)) z < S → 0 < height ((a : ℤ), (b : ℤ)) y →
      height ((a : ℤ), (b : ℤ)) y < S → nm z = nm y → ∃ k : ℤ, z = y + k • ((a : ℤ), (b : ℤ)) := fun z y h0 h1 h0' h1' he => by
    have := hnum (hV2 z h0 h1) (hV2 y h0' h1') he
    exact wrap_inj (Sum.inl_injective (Sum.inr_injective this))
  have per : ∀ z, lab (z + ((a : ℤ), (b : ℤ))) = lab z := fun z => by
    have e1 : height ((a : ℤ), (b : ℤ)) (z + ((a : ℤ), (b : ℤ))) = height ((a : ℤ), (b : ℤ)) z := by
      simp only [height, Prod.fst_add, Prod.snd_add]; ring
    have e2 : nm (z + ((a : ℤ), (b : ℤ))) = nm z := by have := nper z 1; rwa [one_smul] at this
    have e3 : Z'.φ (w - (z + ((a : ℤ), (b : ℤ)))) = Z'.φ (w - z) := by
      rw [← Z'.periodic (w - (z + ((a : ℤ), (b : ℤ))))]; congr 1; abel
    simp only [lab, e1, e2, e3, Z.periodic]
  have mid : ∀ z, 0 < height ((a : ℤ), (b : ℤ)) z → height ((a : ℤ), (b : ℤ)) z < S → lab z = nm z := fun z h0 h1 => by
    simp only [lab]; rw [if_neg (not_le.mpr h0), if_pos h1]
  refine ⟨V.card, w, lab, cap, cap', ?_, ?_, hw, ?_, ?_⟩
  · refine side_of (nm := nm) (x₀ := x₀) hE hL (by omega) (by omega) (by omega) per nper nmid ?_ ?_ ?_ mid
    · exact fun v hv v' hv' he => Sum.inl_injective (hnum (hV1 v hv) (hV1 v' hv') he)
    · exact fun v hv y h0 h1 he => by have := hnum (hV1 v hv) (hV2 y h0 h1) he; simp at this
    · exact fun z h0 => by simp only [lab]; rw [if_pos h0]
  · refine side_of (nm := fun z => nm (w - z)) (x₀ := x₀) hE' hL' (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro z
      rw [← per (w - (z + ((a : ℤ), (b : ℤ))))]; congr 1; abel
    · intro z k
      change nm _ = nm _
      rw [← nper (w - (z + k • ((a : ℤ), (b : ℤ)))) k]; congr 1; abel
    · intro z y h0 h1 h0' h1' he
      obtain ⟨k, hk⟩ := nmid _ _ (by rw [t]; omega) (by rw [t]; omega) (by rw [t]; omega) (by rw [t]; omega) he
      refine ⟨-k, ?_⟩
      have : w - (w - z) = w - (w - y + k • ((a : ℤ), (b : ℤ))) := by rw [hk]
      rw [sub_sub_cancel] at this
      rw [this, neg_smul]; abel
    · exact fun v hv v' hv' he => Sum.inr_injective (Sum.inr_injective (hnum (hV3 v hv) (hV3 v' hv') he))
    · exact fun v hv y h0 h1 he => by
        have := hnum (hV3 v hv) (hV2 (w - y) (by rw [t]; omega) (by rw [t]; omega)) he; simp at this
    · intro z h0
      simp only [lab]
      rw [if_neg (by rw [t]; omega), if_neg (by rw [t]; omega), sub_sub_cancel]
    · exact fun z h0 h1 => mid _ (by rw [t]; omega) (by rw [t]; omega)
  · exact fun v hv v' hv' he => by have := hnum (hV1 v hv) (hV3 v' hv') he; simp at this
  · intro x
    obtain ⟨y, hy, rfl⟩ := hsurj x
    rcases Finset.mem_union.mp hy with h | h
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
      exact .inl ⟨v, hv, rfl⟩
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨h1, h0, h2⟩ := Finset.mem_filter.mp hz
      refine .inr (.inr ⟨z, h0, h2, ?_⟩)
      rw [mid z h0 h2]
      have h4 := Finset.mem_Ico.mp (Finset.mem_product.mp h1).1
      have : wrap a b z = z := by
        simp only [wrap, Int.emod_eq_of_lt h4.1 h4.2, Int.ediv_eq_zero_of_lt h4.1 h4.2, zero_mul, sub_zero]
      simp only [nm, this, Function.comp]
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
      exact .inr (.inl ⟨v, hv, rfl⟩)

/-- **The splice.** Two tubes of period `(a, b)`, at least as long as the circumference and with tight lower ends, in
6-nets. Then for every `S > a + b` divisible by `gcd a b` there is a 6-net `M` with a tube `W` of length `S`, whose end
at height 0 is that of the first tube, and whose other end, after a half turn, is that of the second. -/
theorem splice {a b : ℕ} (h6 : N.SixNet) (h6' : N'.SixNet) (Z : NetTube N ((a : ℤ), (b : ℤ)) T ε)
    (Z' : NetTube N' ((a : ℤ), (b : ℤ)) T' ε') (hE : Z.Ends K K₁) (hE' : Z'.Ends K' K₁') (hL : Z.LowEnd K)
    (hL' : Z'.LowEnd K') (hba : b ≤ a) (h3 : 3 ≤ a + b) (hT : a + b ≤ T) (hT' : a + b ≤ T') (S : ℕ) (hS : a + b < S)
    (hd : Nat.gcd a b ∣ S) :
    ∃ (m : ℕ) (M : Net m) (W : NetTube M ((a : ℤ), (b : ℤ)) S 1) (L₀ L₁ : Finset (Fin m)) (e : Fin n → Fin m)
      (e' : Fin n' → Fin m), M.SixNet ∧ W.Ends L₀ L₁ ∧ m + Nat.gcd a b = K.card + K'.card + S ∧ EndMap Z K W L₀ e ∧
        ∃ (w : ℤ × ℤ) (hw : height ((a : ℤ), (b : ℤ)) w = S), EndMap Z' K' (W.turn w hw) L₁ e' := by
  obtain ⟨m, w, lab, cap, cap', P⟩ := exists_pair hE hE' hL hL' hba h3 hT hT' hS hd
  obtain ⟨M, hM, hd, hd', hm⟩ := P.exists_net (by omega)
  let W := P.tube hM hd hd' hm
  have hW : W.Ends (K.image cap) (K'.image cap') := P.ends hM W fun _ => rfl
  refine ⟨m, M, W, K.image cap, K'.image cap', cap, cap', ?_, hW, ?_, P.endMap hM hd W (fun _ => rfl) hW, w, P.hw, ?_⟩
  · intro x
    rcases P.surj x with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨z, h0, h1, rfl⟩
    · rw [hd v hv]; exact h6 v
    · rw [hd' v hv]; exact h6' v
    · rw [hm z h0 h1]
  · have := hW.card
    rw [Finset.card_image_of_injOn P.s.inj, Finset.card_image_of_injOn P.s'.inj] at this
    have e : Int.gcd ((a : ℤ), (b : ℤ)).1 ((a : ℤ), (b : ℤ)).2 = Nat.gcd a b := Int.gcd_natCast_natCast a b
    rw [e] at this
    exact this.symm
  · exact P.symm.endMap (by rw [Pair.Rel, P.rel_symm]; exact hM) hd' (W.turn w P.hw) (fun _ => rfl) (hW.turn w P.hw)

end Chambers
