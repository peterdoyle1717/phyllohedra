import Chambers.SixNet.Upper.Tours232o

/-! Round 232, Opus seat: a pair row runs each dart of each item once (`items_dsum`), and a piece's darts carry its
boundary (`piece_current`). -/

namespace Chambers.R232o
open Classical Chambers.R229o Chambers.R230o Chambers.R231o
variable {n c : ℕ} {N : Net n}

theorem card_items_dart {r : Fin c → Fin n} {F : Finset (Tri n)} (hr : N.IsRow r)
    (hcol : ∀ f g, N.RegionAdj r f g → (f ∈ F ↔ g ∈ F)) (a b : Fin n) :
    ((R229s.items N r F).filter fun it => (a, b) ∈ R229s.itemDarts r N it).card =
      (if Net.SuppEdge r a b ∧ N.faceOf a b ∈ F then 1 else 0) +
      (if Net.SuppEdge r a b ∧ N.faceOf a b ∉ F ∧ N.faceOf b a ∉ F then 1 else 0) := by
  unfold R229s.items
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  · rw [R230s.piece_incidence r F hr hcol, R230s.wire_incidence r F]
    split_ifs <;> simp
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨f, -, hf⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).1
    obtain ⟨e, -, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).1
    cases hf.trans he.symm

theorem count_pairRow {r : Fin c → Fin n} {F : Finset (Tri n)} (hP : PairRow N r F) (a b : Fin n) :
    ((Finset.univ.filter fun k => r k = a ∧ r (next k) = b).card : ℤ) =
      (if Net.SuppEdge r a b ∧ N.faceOf a b ∈ F then 1 else 0) +
      (if Net.SuppEdge r a b ∧ N.faceOf a b ∉ F ∧ N.faceOf b a ∉ F then 1 else 0) := by
  obtain ⟨hr, hm, -, hw, hinj⟩ := hP
  have le1 : ∀ x y, (Finset.univ.filter fun k => r k = x ∧ r (next k) = y).card ≤ 1 := by
    intro x y
    refine Finset.card_le_one.mpr fun k hk k' hk' => ?_
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hk).2
    obtain ⟨h1', h2'⟩ := (Finset.mem_filter.mp hk').2
    exact hinj k k' (h1.trans h1'.symm) (h2.trans h2'.symm)
  have hx := le1 a b
  have hy := le1 b a
  have hsupp : Net.SuppEdge r a b ↔
      0 < (Finset.univ.filter fun k => r k = a ∧ r (next k) = b).card ∨
      0 < (Finset.univ.filter fun k => r k = b ∧ r (next k) = a).card := by
    rw [← R221o.pp_iff_card, ← R221o.pp_iff_card]
    constructor
    · rintro ⟨k, -, h | h⟩
      · exact Or.inl ⟨k, h⟩
      · exact Or.inr ⟨k, h⟩
    · rintro (⟨k, h⟩ | ⟨k, h⟩)
      · exact ⟨k, hm k, Or.inl h⟩
      · exact ⟨k, hm k, Or.inr h⟩
  by_cases hs : Net.SuppEdge r a b
  · have he := R205.suppEdge_dir hr hs
    have hd := R180.winding_differences hw he
    rw [R194.chain_counts] at hd
    have hpos := hsupp.mp hs
    simp only [hs, true_and]
    split_ifs at hd ⊢ <;> first | omega | (exfalso; tauto)
  · rw [if_neg (fun h => hs h.1), if_neg (fun h => hs h.1)]
    have : ¬ 0 < (Finset.univ.filter fun k => r k = a ∧ r (next k) = b).card := fun h => hs (hsupp.mpr (Or.inl h))
    simp only [add_zero]; omega

/-- PROVED: the darts of the items of a pair row are its darts, each once. -/
theorem items_dsum {r : Fin c → Fin n} {F : Finset (Tri n)} (hP : PairRow N r F) (G : Fin n → Fin n → ℤ) :
    ∑ it ∈ R229s.items N r F, iSum N r it G = dSum r G := by
  have hcol := R231s.pair_colour_adj r F hP.2.2.2.1
  rw [dsum_count]
  unfold iSum
  have e1 : ∀ it, ∑ e ∈ R229s.itemDarts r N it, G e.1 e.2 =
      ∑ e : Fin n × Fin n, if e ∈ R229s.itemDarts r N it then G e.1 e.2 else 0 := by
    intro it; rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_congr rfl fun it _ => e1 it, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_items_dart hP.1 hcol, count_pairRow hP]
  push_cast; ring

/-- PROVED: the darts of a piece carry the boundary of its indicator. -/
theorem piece_current {r : Fin c → Fin n} (hr : N.IsRow r) (g : Tri n) (a b : Fin n) :
    iSum N r (Sum.inl (R188.regionFaces N r g)) (fun x y => edgeVec x y (a, b)) =
      ∑ f ∈ N.faces.toFinset, (if f ∈ R188.regionFaces N r g then (1 : ℤ) else 0) * f.bdry (a, b) := by
  set L := R188.regionFaces N r g
  have hcolL : ∀ f h, N.RegionAdj r f h → (f ∈ L ↔ h ∈ L) := fun f h hadj =>
    ⟨fun hf => mem_region_of_adj hf hadj, fun hh => mem_region_of_adj hh (R194o.regionAdj_symm hadj)⟩
  rw [← R231s.pairDarts_current r hr L hcolL a b]
  unfold iSum
  rw [← Finset.sum_coe_sort, R231s.dart_set_current]
  simp only [R229s.itemDarts, R231s.pairDarts, Finset.mem_filter, Finset.mem_univ, true_and]
  have hss := R185.supp_symm r a b
  by_cases hs : Net.SuppEdge r a b
  · have hs' := hss.mp hs
    simp only [hs, hs', true_and]
    split_ifs <;> tauto
  · have hs' : ¬ Net.SuppEdge r b a := fun h => hs (hss.mpr h)
    simp [hs, hs']

end Chambers.R232o
