import Chambers.Hex.Sweepout
import Chambers.NetFacts
import Mathlib.Data.Real.ENatENNReal

/-!
# The filled-in map of a sweepout by edge loops is a sweepout in the hex metric

The filled-in map of a sweepout by edge loops of length `c`, read on the sphere through polar coordinates
(`filledSphere`), has curves of finite hex length, at most `c`, varying continuously with the time
(`filledSphere_length_step`). It covers the surface once by definition. So `hexC ≤ cDisc` (`hexC_le_cDisc`): half of the
edge-loop theorem. No constant map covers the surface once (`not_coversOnce_const`).
-/

open scoped ENNReal
local notation "I" => unitInterval

noncomputable section
namespace Chambers.Filled

variable {n : ℕ}

/-- A square with its prescribed diagonal. Coordinates are (slot,time). -/
def sq (d : Bool) (A B C D : Fin n → ℝ) (u x : ℝ) : Fin n → ℝ :=
  if d = false then
    if u ≤ x then (1-x) • A + (x-u) • B + u • C
    else (1-u) • A + x • C + (u-x) • D
  else
    if x+u ≤ 1 then (1-x-u) • A + x • B + u • D
    else (1-u) • B + (x+u-1) • C + (1-x) • D

theorem sq_left (d : Bool) (A B C D : Fin n → ℝ) (u : I) :
    sq d A B C D u 0 = (1-(u:ℝ)) • A + (u:ℝ) • D := by
  ext v
  cases d
  · by_cases h : (u:ℝ) ≤ 0
    · have he : (u:ℝ) = 0 := le_antisymm h u.2.1
      simp [sq, he]
    · simp [sq, h]
  · simp [sq, u.2.2]

theorem sq_right (d : Bool) (A B C D : Fin n → ℝ) (u : I) :
    sq d A B C D u 1 = (1-(u:ℝ)) • B + (u:ℝ) • C := by
  ext v
  cases d
  · simp [sq, u.2.2]
  · by_cases h : 1+(u:ℝ) ≤ 1
    · have he : (u:ℝ) = 0 := by linarith [u.2.1]
      simp [sq, he]
    · simp [sq, h]

theorem sq_bottom (d : Bool) (A B C D : Fin n → ℝ) (x : I) :
    sq d A B C D 0 x = (1-(x:ℝ)) • A + (x:ℝ) • B := by
  cases d <;> simp [sq, x.2.1, x.2.2]

theorem sq_top (d : Bool) (A B C D : Fin n → ℝ) (x : I) :
    sq d A B C D 1 x = (1-(x:ℝ)) • D + (x:ℝ) • C := by
  ext v
  cases d
  · by_cases h : 1 ≤ (x:ℝ)
    · have he : (x:ℝ) = 1 := le_antisymm x.2.2 h
      simp [sq, he]
    · simp [sq, h, add_comm]
  · by_cases h : (x:ℝ)+1 ≤ 1
    · have he : (x:ℝ) = 0 := by linarith [x.2.1]
      simp [sq, he]
    · simp [sq, h, add_comm]

theorem sq_continuous (d : Bool) (A B C D : Fin n → ℝ) :
    Continuous (fun p : ℝ × ℝ => sq d A B C D p.1 p.2) := by
  cases d
  · apply Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    intro p hp
    ext v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hp]
    ring
  · apply Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    intro p hp
    ext v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : p.2 = 1-p.1 := by linarith
    rw [this]
    ring

/-- The exact coordinate variation of a horizontal slice in one square. -/
theorem sq_variation (d : Bool) (A B C D : Fin n → ℝ) (u : I) (v : Fin n) :
    eVariationOn (fun x : I => sq d A B C D u x v) Set.univ =
      ENNReal.ofReal ((1-(u:ℝ)) * |B v-A v| + (u:ℝ) * |C v-D v|) := by
  have hu0 := u.2.1
  have hu1 := u.2.2
  let q : I := if d = false then u else ⟨1-u, by constructor <;> linarith⟩
  have hsplit := eVariationOn.Icc_add_Icc
    (fun x : I => sq d A B C D u x v) (s := Set.univ)
    (show (0:I) ≤ q from q.2.1) (show q ≤ (1:I) from q.2.2) (Set.mem_univ q)
  simp only [Set.univ_inter] at hsplit
  rw [← Icc_zero_one_eq_univ, ← hsplit]
  cases d
  · have hleft : eVariationOn (fun x : I => sq false A B C D u x v) (Set.Icc 0 u) =
        ENNReal.ofReal (|C v-D v| * (u:ℝ)) := by
      rw [eVariationOn_Icc_of_affine (show (0:I) ≤ u from u.2.1) ((1-(u:ℝ))*A v+(u:ℝ)*D v) (C v-D v)]
      · simp
      · intro x hx
        dsimp [sq]
        split_ifs with h
        · have he : (x:ℝ) = u := le_antisymm hx.2 h
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [he]; simp; ring
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
    have hright : eVariationOn (fun x : I => sq false A B C D u x v) (Set.Icc u 1) =
        ENNReal.ofReal (|B v-A v| * (1-(u:ℝ))) := by
      rw [eVariationOn_Icc_of_affine (show u ≤ (1:I) from u.2.2) ((1-(u:ℝ))*A v+(u:ℝ)*C v) (B v-A v)]
      · simp
      · intro x hx
        simp only [sq, ↓reduceIte, show (u:ℝ) ≤ x from hx.1,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    change eVariationOn _ (Set.Icc 0 u) + eVariationOn _ (Set.Icc u 1) = _
    rw [hleft, hright, ← ENNReal.ofReal_add (by positivity) (mul_nonneg (abs_nonneg _) (by linarith))]
    congr 1; ring
  · let q' : I := ⟨1-u, by constructor <;> linarith⟩
    have hleft : eVariationOn (fun x : I => sq true A B C D u x v) (Set.Icc 0 q') =
        ENNReal.ofReal (|B v-A v| * (1-(u:ℝ))) := by
      rw [eVariationOn_Icc_of_affine (show (0:I) ≤ q' from q'.2.1) ((1-(u:ℝ))*A v+(u:ℝ)*D v) (B v-A v)]
      · simp [q']
      · intro x hx
        have h : (x:ℝ)+(u:ℝ) ≤ 1 := by have := hx.2; change (x:ℝ) ≤ 1-u at this; linarith
        simp only [sq, Bool.true_eq_false, ↓reduceIte, h,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.Icc.coe_zero]
        ring
    have hright : eVariationOn (fun x : I => sq true A B C D u x v) (Set.Icc q' 1) =
        ENNReal.ofReal (|C v-D v| * (u:ℝ)) := by
      rw [eVariationOn_Icc_of_affine (show q' ≤ (1:I) from q'.2.2) ((1-(u:ℝ))*B v+(u:ℝ)*D v) (C v-D v)]
      · simp [q']
      · intro x hx
        have h : 1 ≤ (x:ℝ)+(u:ℝ) := by have := hx.1; change 1-(u:ℝ) ≤ x at this; linarith
        simp only [sq, Bool.true_eq_false, ↓reduceIte]
        split_ifs with h'
        · have he : (x:ℝ) = 1-u := by linarith
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          change _ = _ + ((x:ℝ)-(1-u)) * _
          rw [he]; ring
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          change _ = _ + ((x:ℝ)-(1-u)) * _
          ring
    change eVariationOn _ (Set.Icc 0 q') + eVariationOn _ (Set.Icc q' 1) = _
    rw [hleft, hright, ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (by linarith)) (by positivity)]
    congr 1; ring

/-- The filled slice between two rows, without any validity hypotheses. -/
def strip {c : ℕ} (hc : 0 < c) (r r' : Fin c → Fin n)
    (d : Fin c → Bool) (u : I) (s : I) : Fin n → ℝ :=
  let i := ⌊(c:ℝ)*s⌋₊
  sq (d (slotMod hc i)) (Pi.single (r (slotMod hc i)) 1)
    (Pi.single (r (slotMod hc (i+1))) 1)
    (Pi.single (r' (slotMod hc (i+1))) 1)
    (Pi.single (r' (slotMod hc i)) 1) u ((c:ℝ)*s-i)

theorem strip_eq_step {c : ℕ} (hc : 0 < c) (r r' : Fin c → Fin n)
    (d : Fin c → Bool) (u : I) {i : ℕ} {s : I}
    (h1 : (i:ℝ) ≤ c*s) (h2 : (c:ℝ)*s ≤ i+1) :
    strip hc r r' d u s =
      sq (d (slotMod hc i)) (Pi.single (r (slotMod hc i)) 1)
        (Pi.single (r (slotMod hc (i+1))) 1)
        (Pi.single (r' (slotMod hc (i+1))) 1)
        (Pi.single (r' (slotMod hc i)) 1) u ((c:ℝ)*s-i) := by
  have hcs : 0 ≤ (c:ℝ)*s := le_trans (Nat.cast_nonneg i) h1
  rcases lt_or_eq_of_le h2 with h2 | h2
  · have hf : ⌊(c:ℝ)*s⌋₊ = i := (Nat.floor_eq_iff hcs).mpr ⟨h1,h2⟩
    simp only [strip, hf]
  · have hf : ⌊(c:ℝ)*s⌋₊ = i+1 := by rw [h2]; exact_mod_cast Nat.floor_natCast (i+1)
    simp only [strip, hf]
    have hz : (c:ℝ)*s-(i+1:ℕ) = 0 := by rw [h2]; push_cast; ring
    have ho : (c:ℝ)*s-i = 1 := by rw [h2]; ring
    rw [hz, ho, sq_left, sq_right]

def br {c : ℕ} (i : ℕ) : I := Set.projIcc 0 1 zero_le_one ((i:ℝ)/c)

theorem br_val {c : ℕ} (hc : 0 < c) (i : ℕ) (hi : i ≤ c) :
    (br (c:=c) i : ℝ) = i/c := by
  have h : (i:ℝ)/c ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hc)).mpr (by exact_mod_cast hi)⟩
  simp only [br, Set.projIcc_of_mem _ h]

theorem br_mono {c : ℕ} : Monotone (br (c:=c)) := by
  intro i j hij
  exact Set.monotone_projIcc _ (by gcongr)

/-- Rescaling one closed slot preserves variation. -/
theorem variation_rescale {c : ℕ} (hc : 0 < c) (f : I → ℝ) (i : ℕ) (hi : i < c) :
    eVariationOn (fun s : I => f (Set.projIcc 0 1 zero_le_one ((c:ℝ)*s-i)))
      (Set.Icc (br (c:=c) i) (br (c:=c) (i+1))) = eVariationOn f Set.univ := by
  let φ : I → I := fun s => Set.projIcc 0 1 zero_le_one ((c:ℝ)*s-i)
  have hm : Monotone φ := by
    intro a b hab
    exact Set.monotone_projIcc _ (by gcongr)
  have him : φ '' Set.Icc (br (c:=c) i) (br (c:=c) (i+1)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    let s : I := ⟨((i:ℝ)+x)/c, by
      constructor
      · exact div_nonneg (add_nonneg (Nat.cast_nonneg i) x.2.1) (Nat.cast_nonneg c)
      · apply (div_le_one (Nat.cast_pos.mpr hc)).mpr
        have := x.2.2
        have : (i:ℝ)+1 ≤ c := by exact_mod_cast hi
        linarith⟩
    refine ⟨s, ⟨?_, ?_⟩, ?_⟩
    · change (br (c:=c) i : ℝ) ≤ ((i:ℝ)+x)/c
      rw [br_val hc i hi.le]
      gcongr
      exact le_add_of_nonneg_right x.2.1
    · change ((i:ℝ)+x)/c ≤ (br (c:=c) (i+1):ℝ)
      rw [br_val hc (i+1) hi]
      push_cast
      gcongr
      exact x.2.2
    · apply Subtype.ext
      change (Set.projIcc 0 1 zero_le_one ((c:ℝ)*(((i:ℝ)+x)/c)-i):ℝ) = x
      have he : (c:ℝ)*(((i:ℝ)+x)/c)-i = x := by field_simp; ring
      rw [he, Set.projIcc_of_mem _ x.2]
  exact (eVariationOn.comp_eq_of_monotoneOn f φ (hm.monotoneOn _)).trans (by rw [him])

theorem strip_variation_step {c : ℕ} (hc : 0 < c) (r r' : Fin c → Fin n)
    (d : Fin c → Bool) (u : I) (v : Fin n) (i : ℕ) (hi : i < c) :
    eVariationOn (fun s => strip hc r r' d u s v)
        (Set.Icc (br (c:=c) i) (br (c:=c) (i+1))) =
      ENNReal.ofReal ((1-(u:ℝ)) *
        |(Pi.single (r (slotMod hc (i+1))) 1 : Fin n → ℝ) v - (Pi.single (r (slotMod hc i)) 1 : Fin n → ℝ) v| +
        (u:ℝ) * |(Pi.single (r' (slotMod hc (i+1))) 1 : Fin n → ℝ) v - (Pi.single (r' (slotMod hc i)) 1 : Fin n → ℝ) v|) := by
  let f : I → ℝ := fun x =>
    sq (d (slotMod hc i)) (Pi.single (r (slotMod hc i)) 1)
      (Pi.single (r (slotMod hc (i+1))) 1)
      (Pi.single (r' (slotMod hc (i+1))) 1)
      (Pi.single (r' (slotMod hc i)) 1) u x v
  calc
    _ = eVariationOn (fun s : I => f (Set.projIcc 0 1 zero_le_one ((c:ℝ)*s-i)))
      (Set.Icc (br (c:=c) i) (br (c:=c) (i+1))) := by
        apply eVariationOn.congr
        intro s hs
        have h1 : (i:ℝ) ≤ c*s := by
          have h := hs.1
          change (br (c:=c) i : ℝ) ≤ s at h
          rw [br_val hc i hi.le, div_le_iff₀ (Nat.cast_pos.mpr hc)] at h
          linarith
        have h2 : (c:ℝ)*s ≤ i+1 := by
          have h := hs.2
          change (s:ℝ) ≤ br (c:=c) (i+1) at h
          rw [br_val hc (i+1) hi, le_div_iff₀ (Nat.cast_pos.mpr hc)] at h
          push_cast at h
          linarith
        change strip hc r r' d u s v = _
        rw [strip_eq_step hc r r' d u h1 h2]
        dsimp [f]
        rw [Set.projIcc_of_mem _ (show (c:ℝ)*s-i ∈ Set.Icc (0:ℝ) 1 by constructor <;> linarith)]
    _ = eVariationOn f Set.univ := variation_rescale hc f i hi
    _ = _ := sq_variation _ _ _ _ _ u v

/-- Exact variation, summed over the slots. -/
theorem strip_variation {c : ℕ} (hc : 0 < c) (r r' : Fin c → Fin n)
    (d : Fin c → Bool) (u : I) (v : Fin n) :
    eVariationOn (fun s => strip hc r r' d u s v) Set.univ =
      ∑ i : Fin c, ENNReal.ofReal ((1-(u:ℝ)) *
        |(Pi.single (r (next i)) 1 : Fin n → ℝ) v - (Pi.single (r i) 1 : Fin n → ℝ) v| +
        (u:ℝ) * |(Pi.single (r' (next i)) 1 : Fin n → ℝ) v - (Pi.single (r' i) 1 : Fin n → ℝ) v|) := by
  have h0 : br (c:=c) 0 = 0 := Subtype.ext (by rw [br_val hc 0 (Nat.zero_le _)]; simp)
  have h1 : br (c:=c) c = 1 := Subtype.ext (by rw [br_val hc c le_rfl]; simp [hc.ne'])
  rw [← Icc_zero_one_eq_univ, ← h0, ← h1, ← eVariationOn.sum' _ br_mono]
  rw [← Fin.sum_univ_eq_sum_range (fun i => eVariationOn (fun s => strip hc r r' d u s v)
    (Set.Icc (br (c:=c) i) (br (c:=c) (i+1)))) c]
  apply Finset.sum_congr rfl
  intro i _
  rw [strip_variation_step hc r r' d u v i i.2, ← next_slotMod, slotMod_val]

def rowLen {c : ℕ} (r : Fin c → Fin n) : ℕ :=
  (Finset.univ.filter fun i => r i ≠ r (next i)).card

theorem rowLen_le {c : ℕ} (r : Fin c → Fin n) : rowLen r ≤ c :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)

theorem rowLen_sum {c : ℕ} (r : Fin c → Fin n) :
    ∑ i : Fin c, ∑ v, |(Pi.single (r (next i)) 1 : Fin n → ℝ) v -
      (Pi.single (r i) 1 : Fin n → ℝ) v| = 2*(rowLen r : ℝ) := by
  simp only [sum_abs_single_sub_single]
  rw [rowLen, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp_all

theorem strip_length {c : ℕ} (hc : 0 < c) (r r' : Fin c → Fin n)
    (d : Fin c → Bool) (u : I) :
    (∑ v : Fin n, eVariationOn (fun s => strip hc r r' d u s v) Set.univ)/2 =
      ENNReal.ofReal ((1-(u:ℝ))*(rowLen r : ℝ)+(u:ℝ)*(rowLen r' : ℝ)) := by
  simp_rw [strip_variation hc r r' d u]
  rw [Finset.sum_comm]
  have hnon : ∀ i : Fin c, ∀ v : Fin n, 0 ≤ (1-(u:ℝ)) *
      |(Pi.single (r (next i)) 1 : Fin n → ℝ) v-(Pi.single (r i) 1 : Fin n → ℝ) v| +
      (u:ℝ) * |(Pi.single (r' (next i)) 1 : Fin n → ℝ) v-(Pi.single (r' i) 1 : Fin n → ℝ) v| := by
    intro i v
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr u.2.2) (abs_nonneg _))
      (mul_nonneg u.2.1 (abs_nonneg _))
  simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => hnon _ v)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun v _ => hnon i v))]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [rowLen_sum r, rowLen_sum r', ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_div_of_pos two_pos]
  congr 1
  ring

theorem face_of_spans {N : Net n} {a b z : Fin n} (h : N.Spans a b z) :
    ∃ f ∈ N.faces, a ∈ f.verts ∧ b ∈ f.verts ∧ z ∈ f.verts := by
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨f,hf,h⟩
  · obtain ⟨f,hf,hb,hz⟩ := N.exists_face_of_near h
    exact ⟨f,hf,hb,hb,hz⟩
  · obtain ⟨f,hf,hz,ha⟩ := N.exists_face_of_near h
    exact ⟨f,hf,ha,hz,hz⟩
  · obtain ⟨f,hf,ha,hb⟩ := N.exists_face_of_near h
    exact ⟨f,hf,ha,hb,ha⟩
  · refine ⟨f,hf,?_⟩
    obtain ⟨p,q,r⟩ := f
    simp only [faceMatch] at h
    split_ifs at h with h1 h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> simp [Tri.verts]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h2
      rcases h2 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> simp [Tri.verts]
    · simp at h

theorem triangle_mem {N : Net n} {a b z : Fin n} (h : N.Spans a b z)
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hs : α+β+γ=1) :
    α • (Pi.single a 1 : Fin n → ℝ)+β • (Pi.single b 1 : Fin n → ℝ)+γ • (Pi.single z 1 : Fin n → ℝ) ∈ N.Surface := by
  obtain ⟨f,hf,ha,hb,hz⟩ := face_of_spans h
  refine ⟨?_,?_,f,hf,?_⟩
  · intro v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsa := (N.single_mem_surface a).1 v
    have hsb := (N.single_mem_surface b).1 v
    have hsz := (N.single_mem_surface z).1 v
    positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    simpa using hs
  · intro v hv
    by_contra hnot
    have hne : v ≠ a ∧ v ≠ b ∧ v ≠ z := by
      constructor
      · rintro rfl; exact hnot ha
      · constructor <;> rintro rfl
        · exact hnot hb
        · exact hnot hz
    simp [hne.1,hne.2.1,hne.2.2] at hv

theorem sq_mem {N : Net n} {a b z e : Fin n} (d : Bool)
    (h : ∀ f ∈ squareTriangles a b z e d, N.Spans f.1 f.2.1 f.2.2) (u x : I) :
    sq d (Pi.single a 1) (Pi.single b 1) (Pi.single z 1) (Pi.single e 1) u x ∈ N.Surface := by
  have hs : ∀ f ∈ squareTriangles a b z e d, N.Spans f.1 f.2.1 f.2.2 := h
  cases d
  · have h1 := hs (a,b,z) (by simp [squareTriangles])
    have h2 := hs (a,z,e) (by simp [squareTriangles])
    simp only [sq, ↓reduceIte]
    split_ifs with hux
    · apply triangle_mem h1 (α:=1-(x:ℝ)) (β:=(x:ℝ)-u) (γ:=(u:ℝ)) (sub_nonneg.mpr x.2.2) (sub_nonneg.mpr hux) u.2.1
      ring
    · apply triangle_mem h2 (α:=1-(u:ℝ)) (β:=(x:ℝ)) (γ:=(u:ℝ)-x) (sub_nonneg.mpr u.2.2) x.2.1 (by linarith)
      ring
  · have h1 := hs (a,b,e) (by simp [squareTriangles])
    have h2 := hs (b,z,e) (by simp [squareTriangles])
    simp only [sq, Bool.true_eq_false, ↓reduceIte]
    split_ifs with hux
    · apply triangle_mem h1 (α:=1-(x:ℝ)-u) (β:=(x:ℝ)) (γ:=(u:ℝ)) (by linarith) x.2.1 u.2.1
      ring
    · apply triangle_mem h2 (α:=1-(u:ℝ)) (β:=(x:ℝ)+u-1) (γ:=1-(x:ℝ)) (sub_nonneg.mpr u.2.2) (by linarith) (sub_nonneg.mpr x.2.2)
      ring

theorem strip_continuous {c : ℕ} (hc : 0 < c) (r r' : Fin c → Fin n)
    (d : Fin c → Bool) : Continuous (fun p : I × I => strip hc r r' d p.1 p.2) := by
  let K : Fin c → Set (I × I) := fun i =>
    {p | (i:ℝ) ≤ (c:ℝ)*p.2 ∧ (c:ℝ)*p.2 ≤ (i:ℝ)+1}
  have hcov : ⋃ i, K i = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    let j := min ⌊(c:ℝ)*p.2⌋₊ (c-1)
    have hj : j < c := min_lt_of_pos hc _
    apply Set.mem_iUnion.mpr
    refine ⟨⟨j,hj⟩,?_,?_⟩
    · exact le_trans (by exact_mod_cast min_le_left ⌊(c:ℝ)*p.2⌋₊ (c-1))
        (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) p.2.2.1))
    · dsimp [j]
      rcases le_total ⌊(c:ℝ)*p.2⌋₊ (c-1) with h | h
      · rw [min_eq_left h]
        exact (Nat.lt_floor_add_one _).le
      · rw [min_eq_right h]
        have hc' : ((c-1:ℕ):ℝ)+1 = c := by exact_mod_cast Nat.sub_add_cancel hc
        rw [hc']
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) p.2.2.2
  apply (locallyFinite_of_finite K).continuous hcov
  · intro i
    change IsClosed {p : I × I | (i:ℝ) ≤ (c:ℝ)*p.2 ∧ (c:ℝ)*p.2 ≤ (i:ℝ)+1}
    have hf : Continuous (fun p : I × I => (c:ℝ)*p.2) := by fun_prop
    exact (isClosed_le continuous_const hf).inter (isClosed_le hf continuous_const)
  · intro i
    let F : I × I → Fin n → ℝ := fun p =>
      sq (d i) (Pi.single (r i) 1) (Pi.single (r (next i)) 1)
        (Pi.single (r' (next i)) 1) (Pi.single (r' i) 1) p.1 ((c:ℝ)*p.2-i)
    have hF : Continuous F := (sq_continuous _ _ _ _ _).comp (show Continuous (fun p : I × I => ((p.1:ℝ),(c:ℝ)*p.2-i)) by fun_prop)
    apply hF.continuousOn.congr
    intro p hp
    dsimp [F]
    rw [strip_eq_step hc r r' d p.1 hp.1 hp.2, ← next_slotMod, slotMod_val]

theorem frac_mem (c : ℕ) (s : I) :
    (c:ℝ)*s-⌊(c:ℝ)*s⌋₊ ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) s.2.1))
  · have := Nat.lt_floor_add_one ((c:ℝ)*s); linarith

theorem strip_bottom {c : ℕ} (hc : 0 < c) (r r' : Fin c → Fin n)
    (d : Fin c → Bool) (s : I) : strip hc r r' d 0 s = rowPath hc r s := by
  exact sq_bottom _ _ _ _ _ ⟨_,frac_mem c s⟩

theorem strip_top {c : ℕ} (hc : 0 < c) (r r' : Fin c → Fin n)
    (d : Fin c → Bool) (s : I) : strip hc r r' d 1 s = rowPath hc r' s := by
  exact sq_top _ _ _ _ _ ⟨_,frac_mem c s⟩

def ti (T : ℕ) (t : I) : ℕ := min ⌊(T:ℝ)*t⌋₊ (T-1)

theorem ti_bounds {T : ℕ} (hT : 0 < T) (t : I) :
    ti T t < T ∧ (ti T t:ℝ) ≤ T*t ∧ (T:ℝ)*t ≤ ti T t+1 := by
  refine ⟨min_lt_of_pos hT _,?_,?_⟩
  · exact le_trans (by exact_mod_cast min_le_left ⌊(T:ℝ)*t⌋₊ (T-1))
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) t.2.1))
  · dsimp [ti]
    rcases le_total ⌊(T:ℝ)*t⌋₊ (T-1) with h | h
    · rw [min_eq_left h]; exact (Nat.lt_floor_add_one _).le
    · rw [min_eq_right h]
      have he : ((T-1:ℕ):ℝ)+1 = T := by exact_mod_cast Nat.sub_add_cancel hT
      rw [he]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) t.2.2

def tu {T : ℕ} (hT : 0 < T) (t : I) : I :=
  ⟨(T:ℝ)*t-ti T t, by have h := ti_bounds hT t; constructor <;> linarith [h.2.1,h.2.2]⟩

theorem fill_eq_strip {N : Net n} {c : ℕ} (W : EdgeSweep N c)
    (hc : 0 < c) (hT : 0 < W.T) (t s : I) :
    fillPath W hc hT t s = strip hc
      (W.row ⟨ti W.T t,Nat.lt_succ_of_lt (ti_bounds hT t).1⟩)
      (W.row ⟨ti W.T t+1,Nat.succ_lt_succ (ti_bounds hT t).1⟩)
      (W.diag ⟨ti W.T t,(ti_bounds hT t).1⟩) (tu hT t) s := rfl

/-- On a closed time strip, including both boundary rows. -/
theorem fill_eq_step {N : Net n} {c : ℕ} (W : EdgeSweep N c)
    (hc : 0 < c) (hT : 0 < W.T) (k : Fin W.T) (t s : I)
    (h1 : (k:ℝ) ≤ W.T*t) (h2 : (W.T:ℝ)*t ≤ (k:ℝ)+1) :
    fillPath W hc hT t s = strip hc (W.row k.castSucc) (W.row k.succ) (W.diag k)
      (Set.projIcc 0 1 zero_le_one ((W.T:ℝ)*t-k)) s := by
  have hnon : 0 ≤ (W.T:ℝ)*t := mul_nonneg (Nat.cast_nonneg _) t.2.1
  have hproj : (Set.projIcc 0 1 zero_le_one ((W.T:ℝ)*t-k):ℝ) = (W.T:ℝ)*t-k := by
    rw [Set.projIcc_of_mem _ (show (W.T:ℝ)*t-k ∈ Set.Icc (0:ℝ) 1 by constructor <;> linarith)]
  rcases lt_or_eq_of_le h2 with h2 | h2
  · have hf : ⌊(W.T:ℝ)*t⌋₊ = k := (Nat.floor_eq_iff hnon).mpr ⟨h1,h2⟩
    have hk : ti W.T t = k := by simp [ti,hf,Nat.le_sub_one_of_lt k.2]
    rw [fill_eq_strip]
    have hu : tu hT t = Set.projIcc 0 1 zero_le_one ((W.T:ℝ)*t-k) :=
      Subtype.ext (by dsimp [tu]; rw [hk,hproj])
    simp only [hk,hu]
    rfl
  · have hf : ⌊(W.T:ℝ)*t⌋₊ = k+1 := by
      rw [h2, ← Nat.cast_add_one]; exact Nat.floor_natCast _
    have hu : Set.projIcc 0 1 zero_le_one ((W.T:ℝ)*t-k) = (1:I) :=
      Subtype.ext (by rw [hproj,h2]; simp)
    rw [hu,strip_top,fill_eq_strip]
    by_cases hk : k.val+1 < W.T
    · have he : ti W.T t = k+1 := by simp [ti,hf,Nat.le_sub_one_of_lt hk]
      have hu0 : tu hT t = 0 := Subtype.ext (by dsimp [tu]; rw [he,h2]; push_cast; ring)
      rw [hu0,strip_bottom]
      congr 2
      apply Fin.ext; exact he
    · have hlast : k.val+1 = W.T := by omega
      have he : ti W.T t = k := by
        unfold ti
        rw [hf,show W.T-1 = k.val by omega]
        exact min_eq_right (by omega)
      have hu1 : tu hT t = 1 := Subtype.ext (by dsimp [tu]; rw [he,h2]; simp)
      rw [hu1,strip_top]
      congr 2
      apply Fin.ext; change ti W.T t+1 = k.val+1; rw [he]

theorem continuous_time_cells {Y : Type*} [TopologicalSpace Y] {T : ℕ}
    (hT : 0 < T) (f : I × I → Y)
    (hf : ∀ k : Fin T, ContinuousOn f {p | (k:ℝ) ≤ T*p.1 ∧ (T:ℝ)*p.1 ≤ (k:ℝ)+1}) :
    Continuous f := by
  let K : Fin T → Set (I × I) := fun k =>
    {p | (k:ℝ) ≤ T*p.1 ∧ (T:ℝ)*p.1 ≤ (k:ℝ)+1}
  apply (locallyFinite_of_finite K).continuous
  · apply Set.eq_univ_of_forall
    intro p
    exact Set.mem_iUnion.mpr ⟨⟨ti T p.1,(ti_bounds hT p.1).1⟩,(ti_bounds hT p.1).2⟩
  · intro k
    have hc : Continuous (fun p : I × I => (T:ℝ)*p.1) := by fun_prop
    exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  · exact hf

theorem fill_continuous {N : Net n} {c : ℕ} (W : EdgeSweep N c)
    (hc : 0 < c) (hT : 0 < W.T) : Continuous (fun p : I × I => fillPath W hc hT p.1 p.2) := by
  apply continuous_time_cells hT
  intro k
  let F : I × I → Fin n → ℝ := fun p => strip hc (W.row k.castSucc) (W.row k.succ) (W.diag k)
    (Set.projIcc 0 1 zero_le_one ((W.T:ℝ)*p.1-k)) p.2
  have hF : Continuous F := (strip_continuous hc (W.row k.castSucc) (W.row k.succ) (W.diag k)).comp (by
    exact ((continuous_projIcc (a:=0) (b:=1) (h:=zero_le_one)).comp (show Continuous (fun p : I × I => (W.T:ℝ)*p.1-k) by fun_prop)).prodMk continuous_snd)
  apply hF.continuousOn.congr
  intro p hp
  exact fill_eq_step W hc hT k p.1 p.2 hp.1 hp.2

theorem fill_mem {N : Net n} {c : ℕ} (W : EdgeSweep N c)
    (hc : 0 < c) (hT : 0 < W.T) (hW : W.ValidFamily) (t s : I) :
    fillPath W hc hT t s ∈ N.Surface := by
  rw [fill_eq_strip]
  let k : Fin W.T := ⟨ti W.T t,(ti_bounds hT t).1⟩
  let i : Fin c := slotMod hc ⌊(c:ℝ)*s⌋₊
  apply sq_mem (N:=N) (W.diag k i) (u:=tu hT t) (x:=⟨_,frac_mem c s⟩)
  intro f hf
  apply hW.2.2.2.2 f
  apply List.mem_flatMap.mpr
  refine ⟨k,List.mem_finRange _,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_finRange _,?_⟩
  simpa only [EdgeSweep.square, k, i, next_slotMod] using hf

def filledCylinder {N : Net n} {c : ℕ} (W : EdgeSweep N c)
    (hc : 0 < c) (hT : 0 < W.T) (hW : W.ValidFamily) : C(I × I,N.Pt) :=
  ⟨fun p => ⟨fillPath W hc hT p.1 p.2,fill_mem W hc hT hW p.1 p.2⟩,
    (fill_continuous W hc hT).subtype_mk _⟩

theorem rowPath_const {c : ℕ} (hc : 0 < c) (r : Fin c → Fin n)
    (h : ∀ i j, r i = r j) (s : I) :
    rowPath hc r s = (Pi.single (r ⟨0,hc⟩) 1 : Fin n → ℝ) := by
  ext v
  simp only [rowPath,h _ ⟨0,hc⟩,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem fill_zero {N : Net n} {c : ℕ} (W : EdgeSweep N c)
    (hc : 0 < c) (hT : 0 < W.T) (hW : W.ValidFamily) (s : I) :
    fillPath W hc hT 0 s = (Pi.single (W.row 0 ⟨0,hc⟩) 1 : Fin n → ℝ) := by
  rw [fill_eq_step W hc hT ⟨0,hT⟩ 0 s (by simp) (by simp)]
  simp only [Set.Icc.coe_zero, mul_zero, Nat.cast_zero, sub_self]
  have hp : Set.projIcc (0:ℝ) 1 zero_le_one 0 = (0:I) := by apply Subtype.ext; simp
  rw [hp]
  rw [strip_bottom]
  exact rowPath_const hc _ hW.2.1 s

theorem fill_one {N : Net n} {c : ℕ} (W : EdgeSweep N c)
    (hc : 0 < c) (hT : 0 < W.T) (hW : W.ValidFamily) (s : I) :
    fillPath W hc hT 1 s = (Pi.single (W.row (Fin.last W.T) ⟨0,hc⟩) 1 : Fin n → ℝ) := by
  let k : Fin W.T := ⟨W.T-1,Nat.sub_lt hT Nat.one_pos⟩
  have hk : (k:ℝ)+1 = W.T := by exact_mod_cast Nat.sub_add_cancel hT
  rw [fill_eq_step W hc hT k 1 s (by simp only [Set.Icc.coe_one,mul_one]; linarith) (by simp [hk])]
  have he : Set.projIcc 0 1 zero_le_one ((W.T:ℝ)*(1:I)-k) = (1:I) := by
    apply Subtype.ext
    have he' : (W.T:ℝ)*(1:I)-k = 1 := by simp; linarith
    rw [he']; simp
  rw [he,strip_top]
  have hrow : k.succ = Fin.last W.T := Fin.ext (by dsimp [k]; omega)
  rw [hrow]
  exact rowPath_const hc _ hW.2.2.1 s

theorem fill_seam {N : Net n} {c : ℕ} (W : EdgeSweep N c)
    (hc : 0 < c) (hT : 0 < W.T) (t : I) :
    fillPath W hc hT t 0 = fillPath W hc hT t 1 := by
  rw [fill_eq_strip,fill_eq_strip]
  dsimp [strip]
  simp only [mul_zero,Nat.floor_zero,Nat.cast_zero,sub_self]
  rw [sq_left]
  simp only [mul_one,Nat.floor_natCast,sub_self]
  rw [sq_left]
  simp [slotMod]

theorem cylinder_factors {N : Net n} {c : ℕ} (W : EdgeSweep N c)
    (hc : 0 < c) (hT : 0 < W.T) (hW : W.ValidFamily) :
    Function.FactorsThrough (filledCylinder W hc hT hW) polar := by
  rintro ⟨t,s⟩ ⟨t',s'⟩ h
  apply Subtype.ext
  obtain ⟨rfl,h | h | h | ⟨h1,h2⟩ | ⟨h1,h2⟩⟩ := polar_eq_polar_iff.mp h
  · subst h; exact (fill_zero W hc hT hW s).trans (fill_zero W hc hT hW s').symm
  · subst h; exact (fill_one W hc hT hW s).trans (fill_one W hc hT hW s').symm
  · subst h; rfl
  · subst h1; subst h2; exact fill_seam W hc hT t
  · subst h1; subst h2; exact (fill_seam W hc hT t).symm

def filledSphere {N : Net n} {c : ℕ} (W : EdgeSweep N c)
    (hc : 0 < c) (hT : 0 < W.T) (hW : W.ValidFamily) : C(S2,N.Pt) :=
  isQuotientMap_polarMap.lift (filledCylinder W hc hT hW) (cylinder_factors W hc hT hW)

theorem filledSphere_polar {N : Net n} {c : ℕ} (W : EdgeSweep N c)
    (hc : 0 < c) (hT : 0 < W.T) (hW : W.ValidFamily) (t s : I) :
    (filledSphere W hc hT hW (polar (t,s)) : Fin n → ℝ) = fillPath W hc hT t s := by
  exact congrArg Subtype.val (DFunLike.congr_fun
    (isQuotientMap_polarMap.lift_comp (filledCylinder W hc hT hW) (cylinder_factors W hc hT hW)) (t,s))

theorem filledSphere_length_step {N : Net n} {c : ℕ} (W : EdgeSweep N c)
    (hc : 0 < c) (hT : 0 < W.T) (hW : W.ValidFamily)
    (k : Fin W.T) (t : I) (h1 : (k:ℝ) ≤ W.T*t) (h2 : (W.T:ℝ)*t ≤ (k:ℝ)+1) :
    hexLen (fun s => filledSphere W hc hT hW (polar (t,s))) =
      ENNReal.ofReal ((1-((W.T:ℝ)*t-k))*(rowLen (W.row k.castSucc):ℝ) +
        ((W.T:ℝ)*t-k)*(rowLen (W.row k.succ):ℝ)) := by
  unfold hexLen
  simp_rw [filledSphere_polar,fill_eq_step W hc hT k t _ h1 h2]
  rw [strip_length]
  congr 1
  have hp : (Set.projIcc 0 1 zero_le_one ((W.T:ℝ)*t-k):ℝ) = (W.T:ℝ)*t-k := by
    rw [Set.projIcc_of_mem _ (show (W.T:ℝ)*t-k ∈ Set.Icc (0:ℝ) 1 by constructor <;> linarith)]
  rw [hp]

set_option maxHeartbeats 1600000 in
theorem filledSphere_length_cont {N : Net n} {c : ℕ} (W : EdgeSweep N c)
    (hc : 0 < c) (hT : 0 < W.T) (hW : W.ValidFamily) :
    Continuous (fun t : I => hexLen (fun s => filledSphere W hc hT hW (polar (t,s)))) := by
  have hf : Continuous (fun p : I × I =>
      hexLen (fun s => filledSphere W hc hT hW (polar (p.1,s)))) := by
    apply continuous_time_cells hT
    intro k
    have hF : Continuous (fun p : I × I =>
        ENNReal.ofReal ((1-((W.T:ℝ)*p.1-k))*(rowLen (W.row k.castSucc):ℝ) +
          ((W.T:ℝ)*p.1-k)*(rowLen (W.row k.succ):ℝ))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    apply hF.continuousOn.congr
    intro p hp
    exact filledSphere_length_step W hc hT hW k p.1 hp.1 hp.2
  have hh := hf.comp (show Continuous (fun t : I => (t,(0:I))) from continuous_id.prodMk continuous_const)
  exact hh

theorem filledSphere_length_le {N : Net n} {c : ℕ} (W : EdgeSweep N c)
    (hc : 0 < c) (hT : 0 < W.T) (hW : W.ValidFamily) (t : I) :
    hexLen (fun s => filledSphere W hc hT hW (polar (t,s))) ≤ (c:ℝ≥0∞) := by
  let k : Fin W.T := ⟨ti W.T t,(ti_bounds hT t).1⟩
  rw [filledSphere_length_step W hc hT hW k t (ti_bounds hT t).2.1 (ti_bounds hT t).2.2,
    ← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  have h0 : 0 ≤ (W.T:ℝ)*t-k := sub_nonneg.mpr (ti_bounds hT t).2.1
  have h1 : (W.T:ℝ)*t-k ≤ 1 := by have := (ti_bounds hT t).2.2; dsimp [k]; linarith
  have ha : (rowLen (W.row k.castSucc):ℝ) ≤ c := by exact_mod_cast rowLen_le (W.row k.castSucc)
  have hb : (rowLen (W.row k.succ):ℝ) ≤ c := by exact_mod_cast rowLen_le (W.row k.succ)
  nlinarith

theorem sweep_T_pos {N : Net n} {c : ℕ} (W : EdgeSweep N c) (hW : W.IsSweep) : 0 < W.T := by
  by_contra h
  have hz : W.T = 0 := by omega
  have htri : W.triangles = [] := by
    unfold EdgeSweep.triangles
    rw [show List.finRange W.T = [] by rw [hz]; rfl]
    rfl
  obtain ⟨f,hf⟩ := List.exists_mem_of_ne_nil _ N.faces_ne_nil
  rcases hW.2 with h | h <;> have he := h f hf <;> simp [EdgeSweep.signedCount,htri] at he

/-- The requested filled map with the replacement covering definition. -/
def ofEdgeSweep {N : Net n} {c : ℕ} (W : EdgeSweep N c) (hc : 0 < c) (hW : W.IsSweep) :
    HexSweepout N where
  G := filledSphere W hc (sweep_T_pos W hW) hW.1
  coversOnce := by
    refine ⟨c,hc,W,sweep_T_pos W hW,hW,?_⟩
    intro t s v hv
    rw [filledSphere_polar]
    exact hv
  lengthFinite := fun t => ne_top_of_le_ne_top (by simp)
    (filledSphere_length_le W hc (sweep_T_pos W hW) hW.1 t)
  lengthCont := filledSphere_length_cont W hc (sweep_T_pos W hW) hW.1

theorem ofEdgeSweep_maxLen_le {N : Net n} {c : ℕ} (W : EdgeSweep N c)
    (hc : 0 < c) (hW : W.IsSweep) : (ofEdgeSweep W hc hW).maxLen ≤ (c:ℝ≥0∞) :=
  iSup_le (filledSphere_length_le W hc (sweep_T_pos W hW) hW.1)

theorem hexC_le_of_sweep {N : Net n} {c : ℕ} (W : EdgeSweep N c) (hW : W.IsSweep) :
    hexC N ≤ (c:ℝ≥0∞) := by
  have hc : 0 < c := by
    have h : (2:ℕ∞) ≤ c := (two_le_cDisc N).trans (iInf₂_le c ⟨W,hW⟩)
    have : 2 ≤ c := by exact_mod_cast h
    omega
  exact (iInf_le _ (ofEdgeSweep W hc hW)).trans (ofEdgeSweep_maxLen_le W hc hW)

/-- Half of the edge-loop theorem: the hex circumference is at most the discrete circumference. -/
theorem hexC_le_cDisc (N : Net n) : hexC N ≤ ((cDisc N:ℕ∞):ℝ≥0∞) := by
  classical
  by_cases hex : ∃ c : ℕ, ∃ W : EdgeSweep N c, W.IsSweep
  · let d := Nat.find hex
    obtain ⟨W,hW⟩ := Nat.find_spec hex
    have hd : cDisc N = (d:ℕ∞) := by
      apply le_antisymm
      · exact iInf₂_le d ⟨W,hW⟩
      · apply le_iInf₂
        intro c hc
        exact_mod_cast Nat.find_min' hex hc
    rw [hd]
    exact hexC_le_of_sweep W hW
  · have hd : cDisc N = ⊤ := by
      apply le_antisymm le_top
      apply le_iInf₂
      intro c hc
      exact (hex ⟨c,hc⟩).elim
    simp [hd]

/-- The filled-in map takes as a value the vertex of row `k` and slot `i`. -/
theorem fillPath_grid {N : Net n} {c : ℕ} (W : EdgeSweep N c) (hc : 0 < c) (hT : 0 < W.T) (k : Fin W.T) (i : Fin c) :
    ∃ t s : I, fillPath W hc hT t s = Pi.single (W.row k.castSucc i) 1 := by
  have hTr : (0 : ℝ) < W.T := by exact_mod_cast hT
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hk : (k : ℕ) < W.T := k.2
  have hi : (i : ℕ) < c := i.2
  refine ⟨⟨(k : ℕ) / W.T, by positivity, (div_le_one hTr).2 (by exact_mod_cast hk.le)⟩,
    ⟨(i : ℕ) / c, by positivity, (div_le_one hcr).2 (by exact_mod_cast hi.le)⟩, ?_⟩
  have h1 : (W.T : ℝ) * (((k : ℕ) : ℝ) / W.T) = ((k : ℕ) : ℝ) := by field_simp
  have h2 : (c : ℝ) * (((i : ℕ) : ℝ) / c) = ((i : ℕ) : ℝ) := by field_simp
  have hm : min (k : ℕ) (W.T - 1) = k := min_eq_left (by omega)
  have hs : slotMod hc (i : ℕ) = i := slotMod_val hc i
  have hk' : (⟨(k : ℕ), Nat.lt_succ_of_lt hk⟩ : Fin (W.T + 1)) = k.castSucc := rfl
  simp only [fillPath, h1, h2, Nat.floor_natCast, hm, sub_self, hs]
  simp [hk']

/-- The filled-in map takes as a value the vertex of the last row and slot `i`. -/
theorem fillPath_grid_last {N : Net n} {c : ℕ} (W : EdgeSweep N c) (hc : 0 < c) (hT : 0 < W.T) (i : Fin c) :
    ∃ t s : I, fillPath W hc hT t s = Pi.single (W.row (Fin.last W.T) i) 1 := by
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hi : (i : ℕ) < c := i.2
  refine ⟨1, ⟨(i : ℕ) / c, by positivity, (div_le_one hcr).2 (by exact_mod_cast hi.le)⟩, ?_⟩
  have h2 : (c : ℝ) * (((i : ℕ) : ℝ) / c) = ((i : ℕ) : ℝ) := by field_simp
  have hm : min W.T (W.T - 1) = W.T - 1 := min_eq_right (by omega)
  have hs : slotMod hc (i : ℕ) = i := slotMod_val hc i
  have hcast : (W.T : ℝ) - ((W.T - 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hlast : ∀ h, (⟨W.T - 1 + 1, h⟩ : Fin (W.T + 1)) = Fin.last W.T := by
    intro h; apply Fin.ext; simp; omega
  simp only [fillPath, Set.Icc.coe_one, mul_one, h2, Nat.floor_natCast, hm, sub_self, hs, hcast, hlast]
  norm_num

/-- Every vertex's coordinate is positive at some value of a map that covers the surface once. -/
theorem exists_pos_of_coversOnce {N : Net n} {G : C(S2, N.Pt)} (h : CoversOnce G) (v : Fin n) :
    ∃ x : S2, 0 < (G x : Fin n → ℝ) v := by
  obtain ⟨c, hc, W, hT, hW, h⟩ := h
  have hpos : ∀ (k : Fin (W.T + 1)) (i : Fin c), ∃ x : S2, 0 < (G x : Fin n → ℝ) (W.row k i) := by
    intro k i
    induction k using Fin.lastCases with
    | last =>
      obtain ⟨t, s, hts⟩ := fillPath_grid_last W hc hT i
      exact ⟨_, h t s _ (by rw [hts]; simp)⟩
    | cast k =>
      obtain ⟨t, s, hts⟩ := fillPath_grid W hc hT k i
      exact ⟨_, h t s _ (by rw [hts]; simp)⟩
  obtain ⟨f, hf, hv⟩ := N.exists_face_of_vertex v
  have hne : W.signedCount f ≠ 0 := by
    rcases hW.2 with h1 | h1 <;> rw [h1 f hf] <;> decide
  obtain ⟨x, hx, hxf⟩ : ∃ x ∈ W.triangles, faceMatch x f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    unfold EdgeSweep.signedCount
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact hcon x hx
  have hverts : v = x.1 ∨ v = x.2.1 ∨ v = x.2.2 := by
    obtain ⟨a, b, d⟩ := x
    obtain ⟨p, q, r⟩ := f
    simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton] at hv
    simp only [faceMatch] at hxf
    grind
  simp only [EdgeSweep.triangles, List.mem_flatMap, List.mem_finRange, true_and, EdgeSweep.square,
    squareTriangles] at hx
  obtain ⟨t, i, hx⟩ := hx
  split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with rfl | rfl <;> rcases hverts with rfl | rfl | rfl <;> exact hpos _ _

/-- No constant map covers the surface once. -/
theorem not_coversOnce_const (N : Net n) (p : N.Pt) : ¬ CoversOnce (ContinuousMap.const S2 p) := by
  intro h
  have hall : ∀ v, 0 < (p : Fin n → ℝ) v := fun v => by
    obtain ⟨x, hx⟩ := exists_pos_of_coversOnce h v
    simpa using hx
  obtain ⟨-, -, f, hf, hp⟩ := p.2
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ f.verts := fun v _ => hp v (hall v).ne'
  have h4 := N.four_le
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have h3 : f.verts.card ≤ 3 := Finset.card_le_three
  omega

end Chambers.Filled
