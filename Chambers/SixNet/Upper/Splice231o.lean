import Chambers.SixNet.Upper.Targets230o

/-! Round 231, Opus seat: `SpliceTurn` (Targets230o, 11d), PROVED. The splice of two pause-free rows at a common
vertex is, position by position, `s` rotated and then `t` rotated, with the two cut slots changed; the chain, the
row property and the turning are sums over positions, so only those two slots count. -/

namespace Chambers.R231o
open Classical Chambers.R229o Chambers.R230o
variable {n : ℕ} {N : Net n}

theorem mod_two {x a : ℕ} (h : x < 2 * a) : x % a = if x < a then x else x - a := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The rotation `k ↦ i + 1 + k` of `Fin a`. -/
def rot {a : ℕ} (i k : Fin a) : Fin a := ⟨(i.val + 1 + k.val) % a, Nat.mod_lt _ k.pos⟩

theorem rot_val {a : ℕ} (i k : Fin a) :
    (rot i k).val = if i.val + 1 + k.val < a then i.val + 1 + k.val else i.val + 1 + k.val - a := by
  unfold rot; simp only; rw [mod_two (by omega)]

theorem next_val {a : ℕ} (k : Fin a) : (next k).val = if k.val + 1 < a then k.val + 1 else 0 := by
  show (k.val + 1) % a = _
  rw [mod_two (by omega)]; split_ifs <;> omega

theorem rot_injective {a : ℕ} (i : Fin a) : Function.Injective (rot i) := by
  intro k l h
  have := congrArg Fin.val h
  rw [rot_val, rot_val] at this
  ext; split_ifs at this <;> omega

theorem sum_rot {M : Type*} [AddCommMonoid M] {a : ℕ} (i : Fin a) (g : Fin a → M) :
    ∑ k, g (rot i k) = ∑ k, g k :=
  Fintype.sum_bijective _ (Finite.injective_iff_bijective.mp (rot_injective i)) _ _ fun _ => rfl

theorem next_rot {a : ℕ} (i k : Fin a) (hk : k.val + 1 < a) : next (rot i k) = rot i ⟨k.val + 1, hk⟩ := by
  ext; rw [next_val, rot_val, rot_val]; simp only; split_ifs <;> omega

theorem rot_last {a : ℕ} (i k : Fin a) (hk : k.val + 1 = a) : rot i k = i := by
  ext; rw [rot_val]; split_ifs <;> omega

theorem rot_zero {a : ℕ} (i k : Fin a) (hk : k.val = 0) : rot i k = next i := by
  ext; rw [rot_val, next_val]; split_ifs <;> omega

theorem splice_cast {a b : ℕ} (s : Fin a → Fin n) (t : Fin b → Fin n) (i : Fin a) (j : Fin b) (k : Fin a) :
    splice s t i j (Fin.castAdd b k) = s (rot i k) := by
  unfold splice; rw [dif_pos (by simp)]; rfl

theorem splice_nat {a b : ℕ} (s : Fin a → Fin n) (t : Fin b → Fin n) (i : Fin a) (j : Fin b) (k : Fin b) :
    splice s t i j (Fin.natAdd a k) = t (rot j k) := by
  unfold splice; rw [dif_neg (by simp)]
  congr 1; ext; simp [rot]

theorem next_cast {a b : ℕ} (k : Fin a) (hk : k.val + 1 < a) :
    next (Fin.castAdd b k) = Fin.castAdd b ⟨k.val + 1, hk⟩ := by
  ext; rw [next_val]; simp only [Fin.val_castAdd]; split_ifs <;> omega

theorem next_cast_last {a b : ℕ} (hb : 0 < b) (k : Fin a) (hk : k.val + 1 = a) :
    next (Fin.castAdd b k) = Fin.natAdd a (⟨0, hb⟩ : Fin b) := by
  ext; rw [next_val]; simp only [Fin.val_castAdd, Fin.val_natAdd]; split_ifs <;> omega

theorem next_nat {a b : ℕ} (k : Fin b) (hk : k.val + 1 < b) :
    next (Fin.natAdd a k) = Fin.natAdd a ⟨k.val + 1, hk⟩ := by
  ext; rw [next_val]; simp only [Fin.val_natAdd]; split_ifs <;> omega

theorem next_nat_last {a b : ℕ} (ha : 0 < a) (k : Fin b) (hk : k.val + 1 = b) :
    next (Fin.natAdd a k) = Fin.castAdd b (⟨0, ha⟩ : Fin a) := by
  ext; rw [next_val]; simp only [Fin.val_castAdd, Fin.val_natAdd]; split_ifs <;> omega

theorem prev_eq_of_next {d : ℕ} {p q : Fin d} (h : next q = p) : R223.prev p = q := by
  rw [← h, R223.prev_next]

/-- The three positions of the splice at a slot of `s`. -/
theorem splice_cast_triple {a b : ℕ} (s : Fin a → Fin n) (t : Fin b → Fin n) (i : Fin a) (j : Fin b)
    (h : s i = t j) (ha : 2 ≤ a) (hb : 2 ≤ b) (k : Fin a) :
    splice s t i j (R223.prev (Fin.castAdd b k)) = s (R223.prev (rot i k)) ∧
    splice s t i j (Fin.castAdd b k) = s (rot i k) ∧
    splice s t i j (next (Fin.castAdd b k)) =
      if k.val + 1 < a then s (next (rot i k)) else t (next j) := by
  refine ⟨?_, splice_cast s t i j k, ?_⟩
  · rcases Nat.eq_zero_or_pos k.val with h0 | h0
    · have e1 : R223.prev (Fin.castAdd b k) = Fin.natAdd a (⟨b - 1, by omega⟩ : Fin b) :=
        prev_eq_of_next (by rw [next_nat_last (by omega) _ (by simp; omega)]; ext; simp [h0])
      rw [e1, splice_nat, rot_last _ _ (by simp; omega), rot_zero _ _ h0, R223.prev_next, h]
    · have e1 : R223.prev (Fin.castAdd b k) = Fin.castAdd b (⟨k.val - 1, by omega⟩ : Fin a) :=
        prev_eq_of_next (by rw [next_cast _ (by simp; omega)]; ext; simp; omega)
      have e2 : R223.prev (rot i k) = rot i ⟨k.val - 1, by omega⟩ :=
        prev_eq_of_next (by rw [next_rot _ _ (by simp; omega)]; congr 1; ext; simp; omega)
      rw [e1, e2, splice_cast]
  · split_ifs with hk
    · rw [next_cast _ hk, splice_cast, next_rot _ _ hk]
    · rw [next_cast_last (by omega) _ (by omega), splice_nat, rot_zero _ _ rfl]

/-- The three positions of the splice at a slot of `t`. -/
theorem splice_nat_triple {a b : ℕ} (s : Fin a → Fin n) (t : Fin b → Fin n) (i : Fin a) (j : Fin b)
    (h : s i = t j) (ha : 2 ≤ a) (hb : 2 ≤ b) (k : Fin b) :
    splice s t i j (R223.prev (Fin.natAdd a k)) = t (R223.prev (rot j k)) ∧
    splice s t i j (Fin.natAdd a k) = t (rot j k) ∧
    splice s t i j (next (Fin.natAdd a k)) =
      if k.val + 1 < b then t (next (rot j k)) else s (next i) := by
  refine ⟨?_, splice_nat s t i j k, ?_⟩
  · rcases Nat.eq_zero_or_pos k.val with h0 | h0
    · have e1 : R223.prev (Fin.natAdd a k) = Fin.castAdd b (⟨a - 1, by omega⟩ : Fin a) :=
        prev_eq_of_next (by rw [next_cast_last (by omega) _ (by simp; omega)]; ext; simp [h0])
      rw [e1, splice_cast, rot_last _ _ (by simp; omega), rot_zero _ _ h0, R223.prev_next, h]
    · have e1 : R223.prev (Fin.natAdd a k) = Fin.natAdd a (⟨k.val - 1, by omega⟩ : Fin b) :=
        prev_eq_of_next (by rw [next_nat _ (by simp; omega)]; ext; simp; omega)
      have e2 : R223.prev (rot j k) = rot j ⟨k.val - 1, by omega⟩ :=
        prev_eq_of_next (by rw [next_rot _ _ (by simp; omega)]; congr 1; ext; simp; omega)
      rw [e1, e2, splice_nat]
  · split_ifs with hk
    · rw [next_nat _ hk, splice_nat, next_rot _ _ hk]
    · rw [next_nat_last (by omega) _ (by omega), splice_cast, rot_zero _ _ rfl]

/-- The corner of `w` at position `p`, as `rcorner`. -/
noncomputable def cornerAt (N : Net n) {c : ℕ} (w : Fin c → Fin n) (p : Fin c) : ℕ :=
  rcorner N (w p) (w (R223.prev p)) (w (next p))

theorem rsec_eq_corner {c : ℕ} (w : Fin c → Fin n) (q : Fin c) : rsec N w q = cornerAt N w (next q) := by
  simp only [rsec, cornerAt, rcorner, R223.prev_next]

theorem turning_corner {c : ℕ} (w : Fin c → Fin n) : turning N w = ∑ p, (3 - (cornerAt N w p : ℤ)) := by
  unfold turning; simp only [rsec_eq_corner]
  exact SixNetLower.sum_next (fun p => 3 - (cornerAt N w p : ℤ))

theorem sum_except {M : Type*} [AddCommGroup M] {a : ℕ} (g h : Fin a → M) (k0 : Fin a)
    (hk : ∀ k, k ≠ k0 → g k = h k) : ∑ k, g k = ∑ k, h k + (g k0 - h k0) := by
  have e : ∑ k, (g k - h k) = g k0 - h k0 :=
    Finset.sum_eq_single k0 (fun k _ hne => by rw [hk k hne, sub_self]) (by simp)
  rw [Finset.sum_sub_distrib] at e
  rw [← e]; abel

theorem two_le_of_pausefree {a : ℕ} {s : Fin a → Fin n} (ps : ∀ k, s k ≠ s (next k)) (i : Fin a) : 2 ≤ a := by
  by_contra hlt
  have h1 : a = 1 := by have := i.pos; omega
  subst h1
  exact ps i (congrArg s (Subsingleton.elim _ _))

/-- PROVED: 11d, the splice identity. -/
theorem spliceTurn : SpliceTurn N := by
  intro a b s t i j hs ht ps pt h
  have ha := two_le_of_pausefree ps i
  have hb := two_le_of_pausefree pt j
  let ia : Fin a := ⟨a - 1, by omega⟩
  let jb : Fin b := ⟨b - 1, by omega⟩
  have hia : rot i ia = i := rot_last _ _ (by simp [ia]; omega)
  have hjb : rot j jb = j := rot_last _ _ (by simp [jb]; omega)
  have cT := splice_cast_triple s t i j h ha hb
  have nT := splice_nat_triple s t i j h ha hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    induction m using Fin.addCases with
    | left k =>
      rw [(cT k).2.1, (cT k).2.2]
      split_ifs with hk
      · exact hs _
      · rw [rot_last _ _ (by omega), h]; exact ht j
    | right k =>
      rw [(nT k).2.1, (nT k).2.2]
      split_ifs with hk
      · exact ht _
      · rw [rot_last _ _ (by omega), ← h]; exact hs i
  · intro m
    induction m using Fin.addCases with
    | left k =>
      rw [(cT k).2.1, (cT k).2.2]
      split_ifs with hk
      · exact ps _
      · rw [rot_last _ _ (by omega), h]; exact pt j
    | right k =>
      rw [(nT k).2.1, (nT k).2.2]
      split_ifs with hk
      · exact pt _
      · rw [rot_last _ _ (by omega), ← h]; exact ps i
  · funext e
    simp only [Net.walkChain, Pi.add_apply]
    rw [Fin.sum_univ_add]
    have e1 : ∑ k : Fin a, edgeVec (splice s t i j (Fin.castAdd b k)) (splice s t i j (next (Fin.castAdd b k))) e =
        ∑ k, edgeVec (s k) (s (next k)) e + (edgeVec (s i) (t (next j)) e - edgeVec (s i) (s (next i)) e) := by
      rw [Finset.sum_congr rfl (fun k _ => by rw [(cT k).2.1, (cT k).2.2]),
        sum_except _ (fun k => edgeVec (s (rot i k)) (s (next (rot i k))) e) ia, sum_rot i
          (fun k => edgeVec (s k) (s (next k)) e)]
      · simp only [ia, hia, show ¬ (a - 1 + 1 < a) by omega, if_false]
      · intro k hk
        have : k.val + 1 < a := by
          have := k.isLt; have : k.val ≠ a - 1 := fun e => hk (Fin.ext e); omega
        simp only [this, if_true]
    have e2 : ∑ k : Fin b, edgeVec (splice s t i j (Fin.natAdd a k)) (splice s t i j (next (Fin.natAdd a k))) e =
        ∑ k, edgeVec (t k) (t (next k)) e + (edgeVec (t j) (s (next i)) e - edgeVec (t j) (t (next j)) e) := by
      rw [Finset.sum_congr rfl (fun k _ => by rw [(nT k).2.1, (nT k).2.2]),
        sum_except _ (fun k => edgeVec (t (rot j k)) (t (next (rot j k))) e) jb, sum_rot j
          (fun k => edgeVec (t k) (t (next k)) e)]
      · simp only [jb, hjb, show ¬ (b - 1 + 1 < b) by omega, if_false]
      · intro k hk
        have : k.val + 1 < b := by
          have := k.isLt; have : k.val ≠ b - 1 := fun e => hk (Fin.ext e); omega
        simp only [this, if_true]
    rw [e1, e2, h]; abel
  · rw [turning_corner, turning_corner, turning_corner, Fin.sum_univ_add]
    have hsi : rsec N s (R223.prev i) = cornerAt N s i := by rw [rsec_eq_corner, R223.next_prev]
    have htj : rsec N t (R223.prev j) = cornerAt N t j := by rw [rsec_eq_corner, R223.next_prev]
    have e1 : ∑ k : Fin a, (3 - (cornerAt N (splice s t i j) (Fin.castAdd b k) : ℤ)) =
        ∑ k, (3 - (cornerAt N s k : ℤ)) +
          ((3 - (rcorner N (s i) (s (R223.prev i)) (t (next j)) : ℤ)) - (3 - (cornerAt N s i : ℤ))) := by
      simp only [cornerAt]
      rw [Finset.sum_congr rfl (fun k _ => by rw [(cT k).1, (cT k).2.1, (cT k).2.2]),
        sum_except _ (fun k => 3 - (rcorner N (s (rot i k)) (s (R223.prev (rot i k))) (s (next (rot i k))) : ℤ)) ia,
        sum_rot i (fun k => 3 - (rcorner N (s k) (s (R223.prev k)) (s (next k)) : ℤ))]
      · simp only [ia, hia, show ¬ (a - 1 + 1 < a) by omega, if_false]
      · intro k hk
        have : k.val + 1 < a := by
          have := k.isLt; have : k.val ≠ a - 1 := fun e => hk (Fin.ext e); omega
        simp only [this, if_true]
    have e2 : ∑ k : Fin b, (3 - (cornerAt N (splice s t i j) (Fin.natAdd a k) : ℤ)) =
        ∑ k, (3 - (cornerAt N t k : ℤ)) +
          ((3 - (rcorner N (s i) (t (R223.prev j)) (s (next i)) : ℤ)) - (3 - (cornerAt N t j : ℤ))) := by
      simp only [cornerAt]
      rw [Finset.sum_congr rfl (fun k _ => by rw [(nT k).1, (nT k).2.1, (nT k).2.2]),
        sum_except _ (fun k => 3 - (rcorner N (t (rot j k)) (t (R223.prev (rot j k))) (t (next (rot j k))) : ℤ)) jb,
        sum_rot j (fun k => 3 - (rcorner N (t k) (t (R223.prev k)) (t (next k)) : ℤ))]
      · simp only [jb, hjb, show ¬ (b - 1 + 1 < b) by omega, if_false, h]
      · intro k hk
        have : k.val + 1 < b := by
          have := k.isLt; have : k.val ≠ b - 1 := fun e => hk (Fin.ext e); omega
        simp only [this, if_true]
    rw [e1, e2, hsi, htj]; ring

end Chambers.R231o
