import Chambers.SixNet.Upper.Audit180
import Chambers.Ring

/-!
# A balanced row has length at least 3

On a net with at least five vertices every balanced row has length at least 3 (`Net.three_le_rowLen_of_balanced`), so
`3 ≤ balLen` (`Net.three_le_balLen`). A row of length 2 goes along an edge `x y` and back. Its chain is zero, so the
vertices other than `x` and `y` are at one level, and their deficit is at most 6 only if `x` and `y` both have degree 3;
then the net is the tetrahedron. No condition on the other degrees is used.
-/

namespace Chambers

variable {n c : ℕ}

namespace Net

variable (N : Net n)

/-- If the pairs `(p, q), (q, r), (r, p)` are in the link of `v`, the neighbours of `v` are `p`, `q`, `r`. -/
theorem eq_of_link_triangle {v p q r : Fin n} (h1 : (p, q) ∈ linkOf N.faces v) (h2 : (q, r) ∈ linkOf N.faces v)
    (h3 : (r, p) ∈ linkOf N.faces v) {z : Fin n} (hz : (v, z) ∈ dirEdges N.faces) : z = p ∨ z = q ∨ z = r := by
  have hp : p ∈ linkSupport N.faces v := List.mem_map.mpr ⟨(p, q), h1, rfl⟩
  refine reflTransGen_closed (s := fun z => z = p ∨ z = q ∨ z = r) ?_
    ((N.link v).2 p hp z (N.mem_linkSupport_iff.mpr hz)) (Or.inl rfl)
  rintro a b hab (rfl | rfl | rfl)
  · exact Or.inr (Or.inl (N.linkOf_snd_unique hab h1))
  · exact Or.inr (Or.inr (N.linkOf_snd_unique hab h2))
  · exact Or.inl (N.linkOf_snd_unique hab h3)

/-- At a vertex of degree 3 the link closes after three steps. -/
theorem link_triangle {v y : Fin n} (h3 : (linkOf N.faces v).length = 3) (hy : (v, y) ∈ dirEdges N.faces) :
    ∃ a b, (y, a) ∈ linkOf N.faces v ∧ (a, b) ∈ linkOf N.faces v ∧ (b, y) ∈ linkOf N.faces v := by
  have hs0 := N.mem_linkSupport_iff.mpr hy
  have hs1 := N.succAt_mem_linkSupport hs0
  have hs2 := N.succAt_mem_linkSupport hs1
  have hs3 := N.succAt_mem_linkSupport hs2
  have e0 := N.mem_linkOf_succAt hs0
  have e1 := N.mem_linkOf_succAt hs1
  have e2 := N.mem_linkOf_succAt hs2
  set a := N.succAt v y
  set b := N.succAt v a
  set d := N.succAt v b
  have hya : y ≠ a := fun h => N.not_two_cycle (h ▸ e0) (h ▸ e0)
  have hab : a ≠ b := fun h => N.not_two_cycle (h ▸ e1) (h ▸ e1)
  have hbd : b ≠ d := fun h => N.not_two_cycle (h ▸ e2) (h ▸ e2)
  have hyb : y ≠ b := fun h => N.not_two_cycle e0 (by rw [h]; exact e1)
  have had : a ≠ d := fun h => N.not_two_cycle e1 (by rw [h]; exact e2)
  have hcard : (linkSupport N.faces v).toFinset.card = 3 := by
    rw [List.toFinset_card_of_nodup (N.linkSupport_nodup v), linkSupport, List.length_map, h3]
  have hsub : ({y, a, b} : Finset (Fin n)) ⊆ (linkSupport N.faces v).toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simpa using ‹_›
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [hcard, Finset.card_insert_of_notMem (by simp [hya, hyb]), Finset.card_pair hab])
  have hd : d ∈ ({y, a, b} : Finset (Fin n)) := by rw [heq]; simpa using hs3
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with hd | hd | hd
  · exact ⟨a, b, e0, e1, hd ▸ e2⟩
  · exact absurd hd.symm had
  · exact absurd hd.symm hbd

/-- Two adjacent vertices of degree 3 occur only in the tetrahedron. -/
theorem le_four_of_adjacent_three {x y : Fin n} (hxy : (x, y) ∈ dirEdges N.faces)
    (hx : (linkOf N.faces x).length = 3) (hy : (linkOf N.faces y).length = 3) : n ≤ 4 := by
  obtain ⟨a, b, x1, x2, x3⟩ := N.link_triangle hx hxy
  obtain ⟨f1, hf1, f1a, f1b, f1c⟩ := N.exists_face_of_mem_linkOf x1
  obtain ⟨f2, hf2, f2a, f2b, f2c⟩ := N.exists_face_of_mem_linkOf x2
  obtain ⟨f3, hf3, f3a, f3b, f3c⟩ := N.exists_face_of_mem_linkOf x3
  have y1 : (a, x) ∈ linkOf N.faces y := N.mem_linkOf_of_face hf1 f1b f1c
  have y2 : (x, b) ∈ linkOf N.faces y := N.mem_linkOf_of_face hf3 f3c f3a
  have y3 : (b, a) ∈ linkOf N.faces y := by
    obtain ⟨p, q, h1, h2, h3⟩ := N.link_triangle hy (N.mem_dirEdges_of_mem_face hf1 f1b)
    obtain rfl := N.linkOf_snd_unique h1 y1
    obtain rfl := N.linkOf_snd_unique h2 y2
    exact h3
  obtain ⟨f4, hf4, f4a, f4b, f4c⟩ := N.exists_face_of_mem_linkOf y3
  have a1 : (x, y) ∈ linkOf N.faces a := N.mem_linkOf_of_face hf1 f1c f1a
  have a2 : (y, b) ∈ linkOf N.faces a := N.mem_linkOf_of_face hf4 f4c f4a
  have a3 : (b, x) ∈ linkOf N.faces a := N.mem_linkOf_of_face hf2 f2b f2c
  have b1 : (x, a) ∈ linkOf N.faces b := N.mem_linkOf_of_face hf2 f2c f2a
  have b2 : (a, y) ∈ linkOf N.faces b := N.mem_linkOf_of_face hf4 f4b f4c
  have b3 : (y, x) ∈ linkOf N.faces b := N.mem_linkOf_of_face hf3 f3b f3c
  have hall : ∀ z, z = x ∨ z = y ∨ z = a ∨ z = b := by
    intro z
    refine reflTransGen_closed (s := fun z => z = x ∨ z = y ∨ z = a ∨ z = b) ?_
      ((SimpleGraph.reachable_iff_reflTransGen _ _).mp (N.connected.preconnected x z)) (Or.inl rfl)
    intro u w huw hu
    have hd : (u, w) ∈ dirEdges N.faces := by
      rcases huw.2 with h | h
      · exact h
      · exact N.dirEdges_symm _ h
    rcases hu with rfl | rfl | rfl | rfl
    · rcases N.eq_of_link_triangle x1 x2 x3 hd with h | h | h <;> simp [h]
    · rcases N.eq_of_link_triangle y1 y2 y3 hd with h | h | h <;> simp [h]
    · rcases N.eq_of_link_triangle a1 a2 a3 hd with h | h | h <;> simp [h]
    · rcases N.eq_of_link_triangle b1 b2 b3 hd with h | h | h <;> simp [h]
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ {x, y, a, b} := fun z _ => by simpa using hall z
  calc n = (Finset.univ : Finset (Fin n)).card := by simp
    _ ≤ ({x, y, a, b} : Finset (Fin n)).card := Finset.card_le_card hsub
    _ ≤ 4 := Finset.card_le_four

variable {N}

/-- On a net with at least five vertices, a balanced row has length at least 3. -/
theorem three_le_rowLen_of_balanced (hn : 5 ≤ n) {r : Fin c → Fin n} (hb : N.Balanced r) : 3 ≤ Net.rowLen r := by
  by_contra hlt
  have h2 : Net.rowLen r = 2 := by have := R180.balanced_two_le_rowLen hb; omega
  obtain ⟨i, j, hij, hset⟩ := Finset.card_eq_two.mp h2
  have hmove : ∀ k, r k ≠ r (next k) ↔ k = i ∨ k = j := by
    intro k
    have : k ∈ Finset.univ.filter (fun k => r k ≠ r (next k)) ↔ k ∈ ({i, j} : Finset (Fin c)) := by rw [hset]
    simpa using this
  have hmi := (hmove i).mpr (Or.inl rfl)
  have hmj := (hmove j).mpr (Or.inr rfl)
  have hstay : ∀ k, k ≠ i → k ≠ j → r k = r (next k) := fun k h1 h2 => by
    by_contra h
    rcases (hmove k).mp h with h | h
    · exact h1 h
    · exact h2 h
  -- a sum over the slots that vanishes at the pauses has two terms
  have htwo : ∀ F : Fin c → ℤ, (∀ k, r k = r (next k) → F k = 0) → ∑ k, F k = F i + F j := by
    intro F hF
    rw [← Finset.sum_pair hij]
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hF k (hstay k hk.1 hk.2)
  have htel : ∀ g : Fin n → ℤ, (g (r i) - g (r (next i))) + (g (r j) - g (r (next j))) = 0 := by
    intro g
    rw [← htwo (fun k => g (r k) - g (r (next k))) (fun k hk => by simp only; rw [← hk, sub_self]),
      Finset.sum_sub_distrib, SixNetLower.sum_next (fun k => g (r k)), sub_self]
  have h1 := htel fun v => if v = r i then 1 else 0
  have hjx : r (next j) = r i := by
    by_contra h
    simp only [if_true, if_neg (Ne.symm hmi), if_neg h] at h1
    split_ifs at h1 <;> omega
  have hne : r j ≠ r i := fun h => hmj (h.trans hjx.symm)
  have h3 := htel fun v => if v = r j then 1 else 0
  have hiy : r (next i) = r j := by
    by_contra h
    simp only [if_true, if_neg (Ne.symm hne), if_neg h, if_neg (Ne.symm hmj)] at h3
    omega
  have hzero : ∀ e, Net.walkChain r e = 0 := by
    intro e
    unfold Net.walkChain
    rw [htwo (fun k => edgeVec (r k) (r (next k)) e) (fun k hk => by simp only; rw [← hk, SixNetLower.edgeVec_self]),
      hiy, hjx, SixNetLower.edgeVec_swap (r j) (r i)]
    ring
  -- the row visits only `r i` and `r j`
  have hvis : ∀ k, r k = r i ∨ r k = r j := by
    intro k
    by_contra h
    push Not at h
    have hc : 0 < c := Nat.zero_lt_of_lt k.isLt
    have hit : ∀ m : ℕ, r ⟨(k.val + m) % c, Nat.mod_lt _ hc⟩ = r k := by
      intro m
      induction m with
      | zero => exact congrArg r (Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt]))
      | succ m ih =>
        have hs := hstay ⟨(k.val + m) % c, Nat.mod_lt _ hc⟩ (fun he => h.1 (by rw [← ih, he]))
          (fun he => h.2 (by rw [← ih, he]))
        rw [← ih, hs]
        refine congrArg r (Fin.ext ?_)
        show (k.val + (m + 1)) % c = ((k.val + m) % c + 1) % c
        rw [Nat.mod_add_mod, Nat.add_assoc]
    refine h.1 ((hit (c - k.val + i.val)).symm.trans (congrArg r (Fin.ext ?_)))
    show (k.val + (c - k.val + i.val)) % c = i.val
    have : k.val + (c - k.val + i.val) = i.val + c := by have := k.isLt; omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hQ : N.IsWinding r (fun _ => 0) := R180.zero_winding r hzero
  have hlev := ((R180.balanced_iff_given_winding hQ).mp hb).2 0
  have hset' : N.levelSet r (fun _ => 0) 0 = (Finset.univ.erase (r i)).erase (r j) := by
    ext v
    simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, implies_true]
    constructor
    · exact fun h => ⟨fun he => h j he.symm, fun he => h i he.symm⟩
    · rintro ⟨hj, hi⟩ k rfl
      rcases hvis k with h | h
      · exact hi h
      · exact hj h
  rw [hset', Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
    Finset.sum_erase_eq_sub (Finset.mem_univ _), N.sum_deficit] at hlev
  have hi3 := N.deficit_le_three (r i)
  have hj3 := N.deficit_le_three (r j)
  have hedge : (r i, r j) ∈ dirEdges N.faces := by
    rcases hb.1 i with h | h
    · exact absurd h hmi
    · rwa [hiy] at h
  have := N.le_four_of_adjacent_three hedge (by unfold Net.deficit at *; omega) (by unfold Net.deficit at *; omega)
  omega

/-- On a net with at least five vertices, the least length of a balanced row is at least 3. -/
theorem three_le_balLen (N : Net n) (hn : 5 ≤ n) : 3 ≤ N.balLen := by
  refine le_iInf₂ fun k hk => ?_
  obtain ⟨c, r, hb, rfl⟩ := hk
  exact_mod_cast three_le_rowLen_of_balanced hn hb

end Net

end Chambers
