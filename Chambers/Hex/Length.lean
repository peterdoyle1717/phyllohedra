import Chambers.Hex.Surface
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Path
import Mathlib.Topology.UnitInterval

/-!
# Hex length

On a face `abc` a displacement has barycentric changes `(d_a, d_b, d_c)` summing to `0`. The unit ball of the hex
norm is the hexagon with corners the permutations of `(1, -1, 0)`, the six unit lattice vectors, so the hex norm is
`max |d_i| = (|d_a| + |d_b| + |d_c|) / 2`. Coordinates off the face are `0`, so on every closed face the hex norm is
half the `ℓ¹` norm of `ℝ^n`, and the hex length of a curve is half the sum of the variations of its coordinates.
-/

open scoped unitInterval ENNReal

namespace Chambers

variable {n : ℕ}

/-- The hex length of a curve on the surface: half the sum of the variations of its coordinates. -/
noncomputable def hexLen {N : Net n} (γ : I → N.Pt) : ℝ≥0∞ :=
  (∑ v : Fin n, eVariationOn (fun s => (γ s : Fin n → ℝ) v) Set.univ) / 2

/-- The hex distance: the least hex length of a path from `x` to `y` on the surface. -/
noncomputable def hexDist {N : Net n} (x y : N.Pt) : ℝ≥0∞ := ⨅ γ : Path x y, hexLen γ

/-- `γ` runs along the straight segment from `x` to `y` at constant speed. This determines `γ`. -/
def IsSegment {N : Net n} (γ : I → N.Pt) (x y : Fin n → ℝ) : Prop :=
  ∀ s : I, (γ s : Fin n → ℝ) = (1 - (s : ℝ)) • x + (s : ℝ) • y

/-! ## The variation of a coordinate -/

theorem Icc_zero_one_eq_univ : Set.Icc (0 : I) 1 = Set.univ :=
  Set.eq_univ_of_forall fun s => ⟨s.2.1, s.2.2⟩

/-- A function affine on `[a, b]`, with slope `q`, has variation `|q| (b - a)` there. -/
theorem eVariationOn_Icc_of_affine {f : I → ℝ} {a b : I} (hab : a ≤ b) (p q : ℝ)
    (hf : ∀ s ∈ Set.Icc a b, f s = p + ((s : ℝ) - a) * q) :
    eVariationOn f (Set.Icc a b) = ENNReal.ofReal (|q| * ((b : ℝ) - a)) := by
  apply le_antisymm
  · refine iSup_le fun ⟨k, u, hu, us⟩ => ?_
    have hstep : ∀ i, (u i : ℝ) ≤ u (i + 1) := fun i => hu (Nat.le_succ i)
    calc ∑ i ∈ Finset.range k, edist (f (u (i + 1))) (f (u i))
        = ∑ i ∈ Finset.range k, ENNReal.ofReal (|q| * ((u (i + 1) : ℝ) - u i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [edist_dist, Real.dist_eq, hf _ (us _), hf _ (us _),
            show p + ((u (i + 1) : ℝ) - a) * q - (p + ((u i : ℝ) - a) * q) = q * ((u (i + 1) : ℝ) - u i) by ring,
            abs_mul, abs_of_nonneg (sub_nonneg.mpr (hstep i))]
      _ = ENNReal.ofReal (∑ i ∈ Finset.range k, |q| * ((u (i + 1) : ℝ) - u i)) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (abs_nonneg q) (sub_nonneg.mpr (hstep i))).symm
      _ = ENNReal.ofReal (|q| * ((u k : ℝ) - u 0)) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => (u i : ℝ))]
      _ ≤ ENNReal.ofReal (|q| * ((b : ℝ) - a)) := by
          apply ENNReal.ofReal_le_ofReal
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg q)
          have h1 : (u k : ℝ) ≤ b := (us k).2
          have h2 : (a : ℝ) ≤ u 0 := (us 0).1
          linarith
  · have h := eVariationOn.edist_le f (s := Set.Icc a b) (x := b) (y := a) ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩
    rw [edist_dist, Real.dist_eq, hf b ⟨hab, le_rfl⟩, hf a ⟨le_rfl, hab⟩,
      show p + ((b : ℝ) - a) * q - (p + ((a : ℝ) - a) * q) = q * ((b : ℝ) - a) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab))] at h
    exact h

/-- The variation of a coordinate bounds its increment. -/
theorem edist_le_eVariationOn {N : Net n} (γ : I → N.Pt) (v : Fin n) (a b : I) :
    ENNReal.ofReal |(γ b : Fin n → ℝ) v - (γ a : Fin n → ℝ) v| ≤
      eVariationOn (fun s => (γ s : Fin n → ℝ) v) Set.univ := by
  have h := eVariationOn.edist_le (fun s => (γ s : Fin n → ℝ) v) (s := Set.univ) (Set.mem_univ b) (Set.mem_univ a)
  rwa [edist_dist, Real.dist_eq] at h

/-! ## Hex length of constant curves and segments -/

/-- V2. A constant curve has hex length `0`. -/
theorem hexLen_const {N : Net n} (p : N.Pt) : hexLen (fun _ : I => p) = 0 := by
  simp [hexLen, eVariationOn.constant_on]

/-- The hex length of a straight segment is half the `ℓ¹` distance of its ends. -/
theorem hexLen_of_isSegment {N : Net n} {γ : I → N.Pt} {x y : Fin n → ℝ} (h : IsSegment γ x y) :
    hexLen γ = ENNReal.ofReal ((∑ v, |y v - x v|) / 2) := by
  have hv : ∀ v, eVariationOn (fun s => (γ s : Fin n → ℝ) v) Set.univ = ENNReal.ofReal |y v - x v| := by
    intro v
    rw [← Icc_zero_one_eq_univ,
      eVariationOn_Icc_of_affine (zero_le_one' I) (x v) (y v - x v) (fun s _ => by
        rw [h s]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.Icc.coe_zero]; ring)]
    simp
  rw [hexLen, Finset.sum_congr rfl fun v _ => hv v, ← ENNReal.ofReal_sum_of_nonneg fun v _ => abs_nonneg _,
    ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- Half the `ℓ¹` distance between two points of a curve is at most its hex length. -/
theorem half_sum_abs_le_hexLen {N : Net n} (γ : I → N.Pt) (a b : I) :
    ENNReal.ofReal ((∑ v, |(γ b : Fin n → ℝ) v - (γ a : Fin n → ℝ) v|) / 2) ≤ hexLen γ := by
  rw [hexLen, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_sum_of_nonneg fun v _ => abs_nonneg _]
  gcongr with v
  exact edist_le_eVariationOn γ v a b

/-- If the changes `d` sum to `0`, each `|d v|` is at most half their `ℓ¹` norm. -/
theorem two_mul_abs_le_sum_abs {d : Fin n → ℝ} (hd : ∑ w, d w = 0) (v : Fin n) :
    2 * |d v| ≤ ∑ w, |d w| := by
  have h1 := Finset.add_sum_erase Finset.univ d (Finset.mem_univ v)
  have h2 := Finset.add_sum_erase Finset.univ (fun w => |d w|) (Finset.mem_univ v)
  have h3 := Finset.abs_sum_le_sum_abs d (Finset.univ.erase v)
  have h4 : ∑ w ∈ Finset.univ.erase v, d w = - d v := by linarith
  rw [h4, abs_neg] at h3
  linarith

/-- V6, the hat-function bound: the hex length of a curve bounds the change of every coordinate. -/
theorem abs_sub_le_hexLen {N : Net n} (γ : I → N.Pt) (v : Fin n) (a b : I) :
    ENNReal.ofReal |(γ b : Fin n → ℝ) v - (γ a : Fin n → ℝ) v| ≤ hexLen γ := by
  refine le_trans ?_ (half_sum_abs_le_hexLen γ a b)
  apply ENNReal.ofReal_le_ofReal
  have hd : ∑ w, ((γ b : Fin n → ℝ) w - (γ a : Fin n → ℝ) w) = 0 := by
    rw [Finset.sum_sub_distrib, (γ b).2.2.1, (γ a).2.2.1, sub_self]
  have := two_mul_abs_le_sum_abs hd v
  linarith

/-! ## Segments and the hex distance on a face -/

namespace Net

variable (N : Net n)

/-- The straight segment from `x` to `y`, two points of a common face, as a path on the surface. -/
noncomputable def segment (x y : N.Pt) (h : ∃ f ∈ N.faces, InFace f x ∧ InFace f y) : Path x y where
  toFun s := ⟨(1 - (s : ℝ)) • (x : Fin n → ℝ) + (s : ℝ) • (y : Fin n → ℝ), by
    obtain ⟨f, hf, hxf, hyf⟩ := h
    exact N.lineMap_mem_surface x.2 y.2 hf hxf hyf s.2.1 s.2.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  source' := by ext v; simp
  target' := by ext v; simp

theorem segment_isSegment (x y : N.Pt) (h : ∃ f ∈ N.faces, InFace f x ∧ InFace f y) :
    IsSegment (N.segment x y h) x y :=
  fun _ => rfl

end Net

/-- V8. On a face the hex distance is half the `ℓ¹` distance: at most by the straight segment, at least because
the variation of each coordinate bounds its increment. -/
theorem hexDist_eq_of_inFace {N : Net n} {x y : N.Pt} (h : ∃ f ∈ N.faces, InFace f x ∧ InFace f y) :
    hexDist x y = ENNReal.ofReal ((∑ v, |(x : Fin n → ℝ) v - (y : Fin n → ℝ) v|) / 2) := by
  apply le_antisymm
  · refine iInf_le_of_le (N.segment x y h) (le_of_eq ?_)
    rw [hexLen_of_isSegment (N.segment_isSegment x y h)]
    simp_rw [abs_sub_comm]
  · refine le_iInf fun γ => ?_
    have := half_sum_abs_le_hexLen (γ : I → N.Pt) 0 1
    simp only [Path.source, Path.target] at this
    simpa only [abs_sub_comm] using this

/-! ## The row curve -/

/-- The slot `i mod c` of a row of `c > 0` slots. -/
def slotMod {c : ℕ} (hc : 0 < c) (i : ℕ) : Fin c := ⟨i % c, Nat.mod_lt i hc⟩

theorem next_slotMod {c : ℕ} (hc : 0 < c) (i : ℕ) : next (slotMod hc i) = slotMod hc (i + 1) := by
  simp only [next, slotMod, Fin.mk.injEq]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem slotMod_val {c : ℕ} (hc : 0 < c) (i : Fin c) : slotMod hc i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- The row curve of a row `r` of `c > 0` slots, in the coordinates: the closed curve through
`r 0, …, r (c - 1), r 0`, affine on each of the `c` equal steps of the parameter. At `s`, with `c s = i + λ`,
`i = ⌊c s⌋`, it is `(1 - λ) r_i + λ r_{i+1}`, slots read mod `c`. -/
noncomputable def rowPath {c : ℕ} (hc : 0 < c) (r : Fin c → Fin n) (s : I) : Fin n → ℝ :=
  let i := ⌊(c : ℝ) * s⌋₊
  let lam := (c : ℝ) * s - i
  (1 - lam) • (Pi.single (r (slotMod hc i)) 1 : Fin n → ℝ) + lam • (Pi.single (r (slotMod hc (i + 1))) 1 : Fin n → ℝ)

/-- On the step `[i/c, (i+1)/c]`, closed at both ends, the row curve is the segment from `r_i` to `r_{i+1}`. -/
theorem rowPath_eq_of_mem_step {c : ℕ} (hc : 0 < c) (r : Fin c → Fin n) {i : ℕ} {s : I}
    (h1 : (i : ℝ) ≤ c * s) (h2 : (c : ℝ) * s ≤ i + 1) :
    rowPath hc r s = (1 - ((c : ℝ) * s - i)) • (Pi.single (r (slotMod hc i)) 1 : Fin n → ℝ) +
      ((c : ℝ) * s - i) • (Pi.single (r (slotMod hc (i + 1))) 1 : Fin n → ℝ) := by
  have hcs : 0 ≤ (c : ℝ) * s := le_trans (Nat.cast_nonneg i) h1
  rcases lt_or_eq_of_le h2 with h2 | h2
  · have hfl : ⌊(c : ℝ) * s⌋₊ = i := (Nat.floor_eq_iff hcs).mpr ⟨h1, h2⟩
    simp only [rowPath, hfl]
  · have hfl : ⌊(c : ℝ) * s⌋₊ = i + 1 := by rw [h2]; exact_mod_cast Nat.floor_natCast (i + 1)
    simp only [rowPath]
    rw [hfl, h2]
    push_cast
    simp

theorem rowPath_zero {c : ℕ} (hc : 0 < c) (r : Fin c → Fin n) :
    rowPath hc r 0 = (Pi.single (r ⟨0, hc⟩) 1 : Fin n → ℝ) := by
  simp [rowPath, slotMod]

theorem rowPath_one {c : ℕ} (hc : 0 < c) (r : Fin c → Fin n) :
    rowPath hc r 1 = (Pi.single (r ⟨0, hc⟩) 1 : Fin n → ℝ) := by
  simp [rowPath, slotMod]

/-- The row curve of a row lies on the surface. -/
theorem Net.rowPath_mem (N : Net n) {c : ℕ} (hc : 0 < c) {r : Fin c → Fin n} (hr : N.IsRow r) (s : I) :
    rowPath hc r s ∈ N.Surface := by
  have hcs : 0 ≤ (c : ℝ) * s := mul_nonneg (Nat.cast_nonneg c) s.2.1
  have h0 : 0 ≤ (c : ℝ) * s - ⌊(c : ℝ) * s⌋₊ := sub_nonneg.mpr (Nat.floor_le hcs)
  have h1 : (c : ℝ) * s - ⌊(c : ℝ) * s⌋₊ ≤ 1 := by have := Nat.lt_floor_add_one ((c : ℝ) * s); linarith
  obtain ⟨f, hf, hu, hw⟩ := N.exists_face_of_near (hr (slotMod hc ⌊(c : ℝ) * s⌋₊))
  rw [next_slotMod] at hw
  exact N.lineMap_mem_surface (N.single_mem_surface _) (N.single_mem_surface _) hf (inFace_single hu)
    (inFace_single hw) h0 h1

/-- The row curve of a row, as a curve on the surface. -/
noncomputable def Net.rowCurve (N : Net n) {c : ℕ} (hc : 0 < c) {r : Fin c → Fin n} (hr : N.IsRow r) :
    I → N.Pt :=
  fun s => ⟨rowPath hc r s, N.rowPath_mem hc hr s⟩

/-- `Σ_v |e_w v - e_u v|` is `0` or `2`. -/
theorem sum_abs_single_sub_single (u w : Fin n) :
    ∑ v, |(Pi.single w 1 : Fin n → ℝ) v - (Pi.single u 1 : Fin n → ℝ) v| = if u = w then 0 else 2 := by
  split_ifs with h
  · subst h; simp
  · rw [Fintype.sum_eq_add u w h (fun v hv => by simp [hv.1, hv.2])]
    simp [h, Ne.symm h]
    norm_num

/-- V5, the bridge to the discrete length: the row curve of a row of `c > 0` slots has hex length the number of
slots `i` with `r i ≠ r (i + 1)`. Stationary slots contribute `0`, every other step `1`; retraced edges count. -/
theorem Net.hexLen_rowCurve (N : Net n) {c : ℕ} (hc : 0 < c) {r : Fin c → Fin n} (hr : N.IsRow r) :
    hexLen (N.rowCurve hc hr) = ((Finset.univ.filter fun i => r i ≠ r (next i)).card : ℝ≥0∞) := by
  have hcpos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  -- the breakpoints `i / c`
  set br : ℕ → I := fun i => Set.projIcc 0 1 zero_le_one ((i : ℝ) / c) with hbr
  have hbr_mono : Monotone br := fun i j hij => Set.monotone_projIcc _ (by gcongr)
  have hbr_val : ∀ i ≤ c, (br i : ℝ) = i / c := fun i hi => by
    simp only [hbr]
    rw [Set.projIcc_of_mem]
    exact ⟨by positivity, (div_le_one hcpos).mpr (by exact_mod_cast hi)⟩
  set A : ℕ → Fin n → ℝ := fun i => (Pi.single (r (slotMod hc i)) 1 : Fin n → ℝ) with hA
  set B : ℕ → Fin n → ℝ := fun i => (Pi.single (r (slotMod hc (i + 1))) 1 : Fin n → ℝ) with hB
  -- on each step every coordinate is affine
  have hstep : ∀ v, ∀ i < c, eVariationOn (fun s => rowPath hc r s v) (Set.Icc (br i) (br (i + 1))) =
      ENNReal.ofReal |B i v - A i v| := by
    intro v i hi
    have hab : br i ≤ br (i + 1) := hbr_mono (Nat.le_succ i)
    rw [eVariationOn_Icc_of_affine hab (A i v) (c * (B i v - A i v)) (fun s hs => ?_)]
    · rw [hbr_val i hi.le, hbr_val (i + 1) hi, abs_mul, abs_of_pos hcpos]
      congr 1
      field_simp
      push_cast
      ring
    · have hs1 : (i : ℝ) / c ≤ s := by rw [← hbr_val i hi.le]; exact hs.1
      have hs2 : (s : ℝ) ≤ (i + 1 : ℕ) / c := by rw [← hbr_val (i + 1) hi]; exact hs.2
      have h1 : (i : ℝ) ≤ c * s := by rw [div_le_iff₀ hcpos] at hs1; linarith
      have h2 : (c : ℝ) * s ≤ i + 1 := by rw [le_div_iff₀ hcpos] at hs2; push_cast at hs2; linarith
      rw [rowPath_eq_of_mem_step hc r h1 h2]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA, hB]
      rw [hbr_val i hi.le]
      field_simp
      ring
  -- additivity over the `c` steps
  have hvar : ∀ v, eVariationOn (fun s => rowPath hc r s v) Set.univ =
      ∑ i ∈ Finset.range c, ENNReal.ofReal |B i v - A i v| := by
    intro v
    have h0 : br 0 = 0 := Subtype.ext (by rw [hbr_val 0 (Nat.zero_le _)]; simp)
    have h1 : br c = 1 := Subtype.ext (by rw [hbr_val c le_rfl]; simp [hcpos.ne'])
    rw [← Icc_zero_one_eq_univ, ← h0, ← h1, ← eVariationOn.sum' _ hbr_mono]
    exact Finset.sum_congr rfl fun i hi => hstep v i (Finset.mem_range.mp hi)
  -- the count
  have hcount : ∑ i ∈ Finset.range c, ∑ v, |B i v - A i v| =
      2 * ((Finset.univ.filter fun i : Fin c => r i ≠ r (next i)).card : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ v, |B i v - A i v|) c, Finset.card_filter, Nat.cast_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hA, hB, ← next_slotMod, slotMod_val, sum_abs_single_sub_single]
    split_ifs <;> simp_all
  have hsum : ∑ v : Fin n, eVariationOn (fun s => rowPath hc r s v) Set.univ =
      ENNReal.ofReal (2 * ((Finset.univ.filter fun i : Fin c => r i ≠ r (next i)).card : ℝ)) := by
    simp only [hvar]
    rw [← hcount, Finset.sum_comm,
      ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun v _ => abs_nonneg _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun v _ => abs_nonneg _]
  have : hexLen (N.rowCurve hc hr) = (∑ v : Fin n, eVariationOn (fun s => rowPath hc r s v) Set.univ) / 2 := rfl
  rw [this, hsum, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos two_pos, mul_div_cancel_left₀ _ two_ne_zero,
    ENNReal.ofReal_natCast]

end Chambers
