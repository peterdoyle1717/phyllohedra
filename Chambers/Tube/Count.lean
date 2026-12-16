import Chambers.Tube.Grown

/-!
# The number of vertices on a tube

For a tube of period `τ = (p, q)` and length `T` in a net with `n` vertices, `d = gcd(p, q)` divides `T`, the open tube
holds `T − d` vertices (`NetTube.card_inner`), and the two end pieces hold the rest: `|K₀| + |K₁| + T = n + d`
(`NetTube.Ends.card`). A lattice edge changes the height by at most the circumference (`height_edge`). -/

namespace Chambers

open Classical Tube

variable {n : ℕ} {N : Net n} {τ : ℤ × ℤ} {T : ℕ} {ε : ℤ}

theorem extend_lattice (φ : ℤ × ℤ → Fin n) (z : ℤ × ℤ) : extend φ ((z.1 : ℝ), (z.2 : ℝ)) = Pi.single (φ z) 1 := by
  simp [extend]

theorem NetTube.periodic_mul (Z : NetTube N τ T ε) (z : ℤ × ℤ) (k : ℤ) : Z.φ (z + k • τ) = Z.φ z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_smul, one_smul, ← add_assoc, Z.periodic, ih]
  | pred k ih => rw [← ih, ← Z.periodic (z + (-(k : ℤ) - 1) • τ), sub_smul, one_smul]; congr 1; abel

/-- Two lattice points strictly between the end lines with the same image differ by a multiple of the period. -/
theorem NetTube.inner_inj (Z : NetTube N τ T ε) {z w : ℤ × ℤ} (h1 : 0 < height τ z) (h2 : height τ z < T)
    (h3 : 0 < height τ w) (h4 : height τ w < T) (h : Z.φ z = Z.φ w) : ∃ k : ℤ, z = w + k • τ := by
  have e : ∀ z : ℤ × ℤ, heightR τ ((z.1 : ℝ), (z.2 : ℝ)) = (height τ z : ℝ) := fun z => by
    simp [heightR, height]
  obtain ⟨k, hk⟩ := Z.embedded ((z.1 : ℝ), (z.2 : ℝ)) ((w.1 : ℝ), (w.2 : ℝ)) (by rw [e]; exact_mod_cast h1)
    (by rw [e]; exact_mod_cast h2) (by rw [e]; exact_mod_cast h3) (by rw [e]; exact_mod_cast h4)
    (by rw [extend_lattice, extend_lattice, h])
  rw [Prod.mk_sub_mk, Prod.mk.injEq] at hk
  have a : z.1 - w.1 = k * τ.1 := by exact_mod_cast hk.1
  have b : z.2 - w.2 = k * τ.2 := by exact_mod_cast hk.2
  refine ⟨k, Prod.ext ?_ ?_⟩ <;> simp <;> omega

/-- The greatest common divisor of the period divides the length. -/
theorem NetTube.gcd_dvd (Z : NetTube N τ T ε) : Int.gcd τ.1 τ.2 ∣ T := by
  obtain ⟨z, hz, -⟩ := Z.end1
  have : (Int.gcd τ.1 τ.2 : ℤ) ∣ T := by
    rw [← hz]
    exact dvd_sub (Dvd.dvd.mul_right (Int.gcd_dvd_right ..) _) (Dvd.dvd.mul_right (Int.gcd_dvd_left ..) _)
  exact_mod_cast this

/-- **The open tube holds `T − d` vertices**, `d` the greatest common divisor of the period. -/
theorem NetTube.card_inner (Z : NetTube N τ T ε) :
    (Finset.univ.filter Z.Inner).card + Int.gcd τ.1 τ.2 = T := by
  obtain ⟨m, hm⟩ := Z.gcd_dvd
  set d := Int.gcd τ.1 τ.2 with hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => by
    have := Z.T_pos
    rw [h] at hm
    omega
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by
    have := Z.T_pos
    rw [h] at hm
    omega
  obtain ⟨p, hp⟩ : (d : ℤ) ∣ τ.1 := Int.gcd_dvd_left ..
  obtain ⟨q, hq⟩ : (d : ℤ) ∣ τ.2 := Int.gcd_dvd_right ..
  have hdz : (d : ℤ) ≠ 0 := by omega
  -- a lattice point of height `d`
  obtain ⟨x₀, y₀, hb⟩ : ∃ x₀ y₀ : ℤ, (d : ℤ) = τ.2 * x₀ - τ.1 * y₀ :=
    ⟨Int.gcdB τ.1 τ.2, -Int.gcdA τ.1 τ.2, by rw [hd, Int.gcd_eq_gcd_ab]; ring⟩
  have h1 : q * x₀ - p * y₀ = 1 := by
    refine mul_left_cancel₀ hdz ?_
    rw [hp, hq] at hb
    linear_combination -hb
  let P : ℕ × ℕ → ℤ × ℤ := fun i => ((i.1 + 1) * x₀ + i.2 * p, (i.1 + 1) * y₀ + i.2 * q)
  have hP : ∀ i, height τ (P i) = d * (i.1 + 1) := fun i => by
    simp only [P, height, hp, hq]
    linear_combination (d : ℤ) * (i.1 + 1) * h1
  have hr : ∀ i : ℕ × ℕ, i.1 < m - 1 → 0 < height τ (P i) ∧ height τ (P i) < T := fun i hi => by
    have h2 : (i.1 : ℤ) + 1 < m := by omega
    rw [hP, hm]
    push_cast
    exact ⟨by positivity, mul_lt_mul_of_pos_left h2 (by omega)⟩
  have key : (Finset.univ.filter Z.Inner).card = ((Finset.range (m - 1)) ×ˢ (Finset.range d)).card := by
    symm
    refine Finset.card_bij (fun i _ => Z.φ (P i)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_product, Finset.mem_range] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, P i, (hr i hi.1).1, (hr i hi.1).2, rfl⟩
    · intro i hi j hj h
      simp only [Finset.mem_product, Finset.mem_range] at hi hj
      obtain ⟨k, hk⟩ := Z.inner_inj (hr i hi.1).1 (hr i hi.1).2 (hr j hj.1).1 (hr j hj.1).2 h
      have e0 : i.1 = j.1 := by
        have h2 : height τ (P i) = height τ (P j) := by rw [hk]; simp [height]; ring
        rw [hP, hP] at h2
        have := mul_left_cancel₀ hdz h2
        omega
      have e1 := congrArg Prod.fst hk
      have e2 := congrArg Prod.snd hk
      simp only [P, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hp, hq, e0] at e1 e2
      have e3 : (i.2 : ℤ) - j.2 = d * k := by linear_combination (x₀ * e2 - y₀ * e1) - ((i.2 : ℤ) - j.2 - d * k) * h1
      have e4 : k = 0 := by
        have a : (d : ℤ) * k < d * 1 := by omega
        have b : (d : ℤ) * (-1) < d * k := by omega
        have := lt_of_mul_lt_mul_left a (by omega)
        have := lt_of_mul_lt_mul_left b (by omega)
        omega
      rw [e4, mul_zero] at e3
      exact Prod.ext e0 (by omega)
    · intro v hv
      obtain ⟨z, hz0, hzT, rfl⟩ := (Finset.mem_filter.mp hv).2
      set k := q * z.1 - p * z.2 with hk
      have hh : height τ z = d * k := by simp only [height, hp, hq, hk]; ring
      rw [hh] at hz0 hzT
      have k0 : 0 < k := (mul_pos_iff_of_pos_left (by omega)).mp hz0
      have k1 : k < m := by
        rw [hm] at hzT
        push_cast at hzT
        exact lt_of_mul_lt_mul_left hzT (by omega)
      -- the place of `z` on its line
      set j := z.2 * x₀ - z.1 * y₀ with hj
      have z1 : z.1 = k * x₀ + j * p := by rw [hk, hj]; linear_combination -z.1 * h1
      have z2 : z.2 = k * y₀ + j * q := by rw [hk, hj]; linear_combination -z.2 * h1
      refine ⟨((k - 1).toNat, (j % d).toNat), ?_, ?_⟩
      · have := Int.emod_lt_of_pos j (by omega : (0 : ℤ) < d)
        have := Int.emod_nonneg j hdz
        simp only [Finset.mem_product, Finset.mem_range]
        omega
      · have a : (((k - 1).toNat : ℕ) : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
        have b : (((j % d).toNat : ℕ) : ℤ) = j % d := Int.toNat_of_nonneg (Int.emod_nonneg j hdz)
        have c := Int.emod_add_mul_ediv j d
        have e : z = P ((k - 1).toNat, (j % d).toNat) + (j / d) • τ := by
          refine Prod.ext ?_ ?_
          · simp only [P, Prod.fst_add, Prod.smul_fst, smul_eq_mul, hp, a, b]
            linear_combination z1 - p * c
          · simp only [P, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hq, a, b]
            linear_combination z2 - q * c
        have e' := Z.periodic_mul (P ((k - 1).toNat, (j % d).toNat)) (j / d)
        rw [← e] at e'
        exact e'.symm
  rw [key, Finset.card_product, Finset.card_range, Finset.card_range, hm]
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

/-- **The end pieces hold all but `T − d` of the vertices.** -/
theorem NetTube.Ends.card {Z : NetTube N τ T ε} {K₀ K₁ : Finset (Fin n)} (h : Z.Ends K₀ K₁) :
    K₀.card + K₁.card + T = n + Int.gcd τ.1 τ.2 := by
  have h1 : K₀ ∪ K₁ = Finset.univ.filter fun v => ¬ Z.Inner v := by
    ext v
    simp [h.cover v]
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) Z.Inner
  rw [← h1, Finset.card_union_of_disjoint h.disjoint, Finset.card_univ, Fintype.card_fin] at h2
  have := Z.card_inner
  omega

theorem dvd_comb {k x y z : ℤ} (r s : ℤ) (hx : k ∣ x) (hy : k ∣ y) (h : z = r * x + s * y) : k ∣ z :=
  h ▸ dvd_add (hx.mul_left r) (hy.mul_left s)

/-- The greatest common divisor of a period of type `(a, b)` is that of `a` and `b`. -/
theorem gcd_eq {a b : ℕ} (h : HasType τ a b) : Int.gcd τ.1 τ.2 = Nat.gcd a b := by
  obtain ⟨-, g, hg, h⟩ := h
  obtain ⟨p, q⟩ := τ
  rw [← Int.gcd_natCast_natCast a b]
  have key : ∀ x y : ℤ, (∃ r s r' s' : ℤ, x = r * p + s * q ∧ y = r' * p + s' * q ∧ p = (s' * x - s * y) * (r * s' - s * r') ∧
      q = (r * y - r' * x) * (r * s' - s * r')) → Int.gcd p q = Int.gcd x y := by
    rintro x y ⟨r, s, r', s', h1, h2, h3, h4⟩
    refine Nat.dvd_antisymm ?_ ?_
    · exact Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd (dvd_comb r s (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..) h1)
        (dvd_comb r' s' (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..) h2))
    · exact Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd
        (dvd_comb (s' * (r * s' - s * r')) (-s * (r * s' - s * r')) (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)
          (by rw [h3]; ring))
        (dvd_comb (-r' * (r * s' - s * r')) (r * (r * s' - s * r')) (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)
          (by rw [h4]; ring)))
  simp only [symmetries, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Prod.mk.injEq] at h <;> rw [← h.1, ← h.2] <;> apply key
  · exact ⟨0, -1, 1, 1, by ring, by ring, by ring, by ring⟩
  · exact ⟨-1, -1, 1, 0, by ring, by ring, by ring, by ring⟩
  · exact ⟨-1, 0, 0, -1, by ring, by ring, by ring, by ring⟩
  · exact ⟨0, 1, -1, -1, by ring, by ring, by ring, by ring⟩
  · exact ⟨1, 1, -1, 0, by ring, by ring, by ring, by ring⟩
  · exact ⟨1, 1, 0, -1, by ring, by ring, by ring, by ring⟩
  · exact ⟨0, 1, 1, 0, by ring, by ring, by ring, by ring⟩
  · exact ⟨-1, 0, 1, 1, by ring, by ring, by ring, by ring⟩
  · exact ⟨-1, -1, 0, 1, by ring, by ring, by ring, by ring⟩
  · exact ⟨0, -1, -1, 0, by ring, by ring, by ring, by ring⟩
  · exact ⟨1, 0, -1, -1, by ring, by ring, by ring, by ring⟩

/-- **An edge changes the height by at most the circumference.** (`z` and `z + v` are the ends of a
lattice edge.) -/
theorem height_edge (τ z v : ℤ × ℤ) (hv : v ∈ [((1 : ℤ), (0 : ℤ)), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]) :
    |height τ (z + v) - height τ z| ≤ hexNorm τ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  have h1 : |τ.1| ≤ hexNorm τ ∧ |τ.2| ≤ hexNorm τ ∧ |τ.1 + τ.2| ≤ hexNorm τ := by
    simp only [hexNorm]; push_cast; simp
  simp only [abs_le] at h1 ⊢
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [height, Prod.fst_add, Prod.snd_add, mul_add, mul_one, mul_zero, mul_neg] <;> omega

end Chambers
