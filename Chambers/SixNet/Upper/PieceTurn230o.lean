import Chambers.SixNet.Upper.Removable230o

/-! Round 230, Opus seat, 385(b)(11) second paragraph: "one piece gives d + n - 6" and, reversed, `6 - d`, from the
one-region count with identity pairing (`PieceState`, 11c). PROVED. -/

namespace Chambers.R230o
open Classical Chambers.R229o
variable {n d : ℕ} {N : Net n}

theorem sec_iter {x b : Fin n} (hb : (x, b) ∈ dirEdges N.faces) {k : ℕ} (hk : k < (linkOf N.faces x).length) :
    sec N x b ((N.succAt x)^[k] b) = k := by
  have ha := iter_edge hb k
  have h1 := iter_sec hb ha
  have h2 := congrArg (N.nbrPos x) h1
  rw [iter_pos hb, iter_pos hb] at h2
  have h3 : sec N x b ((N.succAt x)^[k] b) % (linkOf N.faces x).length = k % (linkOf N.faces x).length :=
    Nat.ModEq.add_left_cancel' _ h2
  rwa [Nat.mod_eq_of_lt (sec_lt _ _ _), Nat.mod_eq_of_lt hk] at h3

theorem iter_ne {x b : Fin n} (hb : (x, b) ∈ dirEdges N.faces) {k : ℕ} (h0 : 0 < k)
    (hk : k < (linkOf N.faces x).length) : (N.succAt x)^[k] b ≠ b := by
  intro h
  have := sec_iter hb hk
  rw [h] at this
  have hd := N.nbrPos_lt hb
  have : sec N x b b = 0 := by
    unfold sec
    rw [Nat.add_comm, Nat.add_sub_cancel, Nat.mod_self]
  omega

theorem cycleParts_one_card : (R223.cycleParts (1 : Equiv.Perm (Fin d))).card = d := by
  unfold R223.cycleParts
  have : (fun i : Fin d => Finset.univ.filter fun j => ∃ m : ℕ, ((1 : Equiv.Perm (Fin d)) : Fin d → Fin d)^[m] i = j)
      = fun i => {i} := by
    funext i; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Equiv.Perm.coe_one,
      Function.iterate_id, id_eq]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩
  rw [this, Finset.card_image_of_injective _ (fun a b h => Finset.singleton_injective h), Finset.card_univ,
    Fintype.card_fin]

theorem sum_prev {M : Type*} [AddCommMonoid M] (g : Fin d → M) : ∑ i, g (R223.prev i) = ∑ i, g i := by
  rw [← SixNetLower.sum_next (fun i => g (R223.prev i))]
  simp only [R223.prev_next]

/-- The sector of a slot of a piece state with identity pairing: the in-edge and out-edge differ, and the piece's
sector is `k`, the right one `deg - k`. -/
theorem state_slot {s : Fin d → Fin n} {G : Finset (Tri n)} (S : R223.SectorState N s G) (h1 : S.sigma = 1)
    (hk : ∀ i, 0 < S.k i ∧ S.k i < (linkOf N.faces (s i)).length) (i : Fin d) :
    s (R223.prev i) ≠ s (next i) ∧ sec N (s i) (s (next i)) (s (R223.prev i)) = S.k i ∧
      sec N (s i) (s (R223.prev i)) (s (next i)) = (linkOf N.faces (s i)).length - S.k i := by
  have hend := S.endpoint i
  rw [h1, Equiv.Perm.coe_one, id_eq] at hend
  have hb : (s i, s (next i)) ∈ dirEdges N.faces := edge_of_moving S.row S.moving i
  have hne : s (R223.prev i) ≠ s (next i) := by
    rw [← hend]; exact iter_ne hb (hk i).1 (hk i).2
  have hs1 : sec N (s i) (s (next i)) (s (R223.prev i)) = S.k i := by rw [← hend]; exact sec_iter hb (hk i).2
  have ha : (s i, s (R223.prev i)) ∈ dirEdges N.faces := by
    have := N.dirEdges_symm _ (edge_of_moving S.row S.moving (R223.prev i))
    rwa [R223.next_prev] at this
  have hadd := sec_add hb ha hne.symm
  exact ⟨hne, hs1, by omega⟩

/-- PROVED: a piece on the left, with identity pairing and no empty or full sector, turns
`Σ δ(boundary slots) + D(open) - 6` ("one piece gives d + n - 6"). -/
theorem turning_left_of_state {s : Fin d → Fin n} {G : Finset (Tri n)} (S : R223.SectorState N s G)
    (h1 : S.sigma = 1) (hk : ∀ i, 0 < S.k i ∧ S.k i < (linkOf N.faces (s i)).length) :
    turning N s = ∑ i, N.deficit (s i) + R223.sideMass N s G - 6 := by
  have hgb := S.gaussBonnet
  rw [h1, cycleParts_one_card] at hgb
  unfold turning
  rw [← sum_prev (fun i => 3 - (rsec N s i : ℤ))]
  have hslot : ∀ i, (3 : ℤ) - (rsec N s (R223.prev i) : ℤ) = N.deficit (s i) - 3 + (S.k i : ℤ) := by
    intro i
    obtain ⟨hne, -, hs2⟩ := state_slot S h1 hk i
    unfold rsec Net.deficit
    rw [R223.next_prev, if_neg hne, hs2]
    have := (hk i).2
    push_cast [Nat.cast_sub this.le]
    ring
  rw [Finset.sum_congr rfl fun i _ => hslot i, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- PROVED: the same piece on the right (the tour reversed) turns `6 - D(open)` ("L's boundary tour reversed"). -/
theorem turning_right_of_state {s : Fin d → Fin n} {G : Finset (Tri n)} (S : R223.SectorState N s G)
    (h1 : S.sigma = 1) (hk : ∀ i, 0 < S.k i ∧ S.k i < (linkOf N.faces (s i)).length) :
    turning N (s ∘ Fin.rev) = 6 - R223.sideMass N s G := by
  have hgb := S.gaussBonnet
  rw [h1, cycleParts_one_card] at hgb
  unfold turning
  have hslot : ∀ i', (3 : ℤ) - (rsec N (s ∘ Fin.rev) i' : ℤ) = 3 - (S.k (R223.prev (Fin.rev i')) : ℤ) := by
    intro i'
    set j := R223.prev (Fin.rev i')
    have e1 : (s ∘ Fin.rev) i' = s (next j) := by simp [j, R223.next_prev]
    have e2 : (s ∘ Fin.rev) (next i') = s j := by simp [j, rev_next]
    have e3 : (s ∘ Fin.rev) (next (next i')) = s (R223.prev j) := by simp [j, rev_next]
    obtain ⟨hne, hs1, -⟩ := state_slot S h1 hk j
    unfold rsec
    rw [e1, e2, e3, if_neg (Ne.symm hne), hs1]
  rw [Finset.sum_congr rfl fun i _ => hslot i]
  rw [show (∑ i' : Fin d, ((3 : ℤ) - (S.k (R223.prev (Fin.rev i')) : ℤ))) = ∑ j, ((3 : ℤ) - (S.k j : ℤ)) by
    rw [← sum_prev (fun j => (3 : ℤ) - (S.k j : ℤ))]
    exact Fintype.sum_equiv Fin.revPerm _ _ (fun i' => rfl)]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

end Chambers.R230o
