import Chambers.SixNet.Upper.Region231s
import Chambers.SixNet.Upper.Strip232o

/-! Round 232, opus-high: `GoodPairCostItems` by 387(b)(1). A connected set `C` of items with one item `t`
reversed is traversed by an Euler row (`R229s.euler_row`) on labelled dart occurrences; a least connected `C` of
closed deficit at least 6 inside a connected `I` makes it balanced, and its cost then forces `C` to be all items. -/

namespace Chambers.R232o
open Classical Chambers.R229o Chambers.R230o Chambers.R231o
variable {n c : ℕ} {N : Net n}

section Cost
variable {r : Fin c → Fin n} {F : Finset (Tri n)}

theorem edgeVec_sum_at (x y v : Fin n) :
    ∑ b : Fin n, edgeVec x y (v, b) = (if x = v then 1 else 0) - (if y = v then 1 else 0) := by
  unfold edgeVec
  rw [Finset.sum_sub_distrib]
  simp only [Prod.mk.injEq, ite_and]
  have h1 : (x = v) ↔ (v = x) := eq_comm
  have h2 : (y = v) ↔ (v = y) := eq_comm
  simp only [h1, h2]
  by_cases hx : v = x <;> by_cases hy : v = y <;> simp [hx, hy]

/-- The face indicator of an item (zero for a wire). -/
noncomputable def ind (it : R229s.Item n) (f : Tri n) : ℤ :=
  Sum.elim (fun P => if f ∈ P then 1 else 0) (fun _ => 0) it

theorem ind_nonneg (it : R229s.Item n) (f : Tri n) : 0 ≤ ind it f := by
  rcases it with P | w <;> simp only [ind, Sum.elim_inl, Sum.elim_inr] <;> (try split_ifs) <;> omega

theorem ind_ne {it : R229s.Item n} {f : Tri n} (h : ind it f ≠ 0) : ∃ P, it = Sum.inl P ∧ f ∈ P := by
  rcases it with P | w
  · refine ⟨P, rfl, ?_⟩
    by_contra hf; simp [ind, hf] at h
  · simp [ind] at h

theorem ind_piece {P : Finset (Tri n)} {f : Tri n} (h : f ∈ P) : ind (Sum.inl P) f = 1 := by
  simp [ind, h]

/-- The chain of an item's darts is its face indicator's boundary. -/
theorem iSum_chain (hr : N.IsRow r) {it : R229s.Item n} (hit : it ∈ R229s.items N r F) (p : Fin n × Fin n) :
    iSum N r it (fun x y => edgeVec x y p) = ∑ f ∈ N.faces.toFinset, ind it f * f.bdry p := by
  rcases mem_items_cases hit with ⟨g, -, rfl⟩ | ⟨w, rfl⟩
  · rw [piece_current hr]; rfl
  · obtain ⟨hlt, -⟩ := wire_data hit
    have hne : w ≠ (w.2, w.1) := fun h => (ne_of_lt hlt) (congrArg Prod.fst h)
    simp only [iSum, R229s.itemDarts, ind, Sum.elim_inr, zero_mul, Finset.sum_const_zero]
    rw [Finset.sum_pair hne, SixNetLower.edgeVec_swap w.2]; ring

/-- Each item balances at each vertex. -/
theorem item_bal (hr : N.IsRow r) {it : R229s.Item n} (hit : it ∈ R229s.items N r F) (v : Fin n) :
    ((R229s.itemDarts r N it).filter fun e => e.1 = v).card =
      ((R229s.itemDarts r N it).filter fun e => e.2 = v).card := by
  have key : ∑ e ∈ R229s.itemDarts r N it, ((if e.1 = v then (1 : ℤ) else 0) - (if e.2 = v then 1 else 0)) = 0 := by
    calc _ = ∑ e ∈ R229s.itemDarts r N it, ∑ b : Fin n, edgeVec e.1 e.2 (v, b) :=
          Finset.sum_congr rfl fun e _ => (edgeVec_sum_at e.1 e.2 v).symm
      _ = ∑ b : Fin n, iSum N r it (fun x y => edgeVec x y (v, b)) := by rw [Finset.sum_comm]; rfl
      _ = ∑ b : Fin n, ∑ f ∈ N.faces.toFinset, ind it f * f.bdry (v, b) := by simp only [iSum_chain hr hit]
      _ = 0 := by
          rw [Finset.sum_comm]
          simp only [← Finset.mul_sum, R231s.bdry_sum_at, mul_zero, Finset.sum_const_zero]
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole] at key
  exact_mod_cast sub_eq_zero.mp key

theorem dart_to_piece (hr : N.IsRow r) {g : Tri n}
    (d : R206.Dart N r (N.faces.toFinset \ R188.regionFaces N r g)) :
    (d.val.2, d.val.1) ∈ R229s.itemDarts r N (Sum.inl (R188.regionFaces N r g)) := by
  obtain ⟨hs, hf⟩ := d.property
  have hd := N.dirEdges_symm _ (R205.suppEdge_dir hr hs)
  have hfN := (N.faceOf_spec hd).1
  simp only [R229s.itemDarts, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨(R185.supp_symm r _ _).mp hs, ?_⟩
  by_contra hn
  exact hf (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hfN, hn⟩)

theorem piece_to_dart {g : Tri n} {e : Fin n × Fin n}
    (he : e ∈ R229s.itemDarts r N (Sum.inl (R188.regionFaces N r g))) :
    R205.ContourDart N r (N.faces.toFinset \ R188.regionFaces N r g) e.2 e.1 := by
  simp only [R229s.itemDarts, Finset.mem_filter, Finset.mem_univ, true_and] at he
  exact ⟨(R185.supp_symm r _ _).mp he.1, fun h => (Finset.mem_sdiff.mp h).2 he.2⟩

theorem item_dart (hr : N.IsRow r) (hm : ∀ i, r i ≠ r (next i)) (hc : 0 < c) (hFf : ∀ f ∈ F, f ∈ N.faces)
    {it : R229s.Item n} (hit : it ∈ R229s.items N r F) : (R229s.itemDarts r N it).Nonempty := by
  rcases mem_items_cases hit with ⟨g, hg, rfl⟩ | ⟨w, rfl⟩
  · obtain ⟨d⟩ := R229s.region_darts_nonempty r hr ⟨⟨0, hc⟩, hm _⟩ g (hFf g hg)
    exact ⟨_, dart_to_piece hr d⟩
  · exact ⟨w, by simp [R229s.itemDarts]⟩

/-! ### Labelled occurrences -/

/-- Occurrences: an item of `C` with one of its darts. -/
abbrev Occ (N : Net n) (r : Fin c → Fin n) (C : Finset (R229s.Item n)) :=
  {x : R229s.Item n × (Fin n × Fin n) // x.1 ∈ C ∧ x.2 ∈ R229s.itemDarts r N x.1}

/-- Source and target of an occurrence, the item `t` reversed. -/
def osrc (t : R229s.Item n) (x : R229s.Item n × (Fin n × Fin n)) : Fin n := if x.1 = t then x.2.2 else x.2.1
def odst (t : R229s.Item n) (x : R229s.Item n × (Fin n × Fin n)) : Fin n := if x.1 = t then x.2.1 else x.2.2

theorem occ_sum {M : Type*} [AddCommMonoid M] (C : Finset (R229s.Item n))
    (φ : R229s.Item n × (Fin n × Fin n) → M) :
    ∑ x : Occ N r C, φ x.val = ∑ it ∈ C, ∑ e ∈ R229s.itemDarts r N it, φ (it, e) := by
  rw [← Finset.sum_finset_product (Finset.univ.filter fun x : R229s.Item n × (Fin n × Fin n) =>
    x.1 ∈ C ∧ x.2 ∈ R229s.itemDarts r N x.1) C (fun it => R229s.itemDarts r N it) (by intro p; simp)]
  exact (Finset.sum_subtype _ (fun x => by simp) φ).symm

theorem occ_card (C : Finset (R229s.Item n)) : Fintype.card (Occ N r C) = ∑ it ∈ C, (R229s.itemDarts r N it).card := by
  rw [Fintype.card_eq_sum_ones, occ_sum (φ := fun _ => (1 : ℕ))]
  simp

/-- Occurrences of one item are joined. -/
theorem within (hr : N.IsRow r) (hm : ∀ i, r i ≠ r (next i)) (hc : 0 < c) (hFf : ∀ f ∈ F, f ∈ N.faces)
    {C : Finset (R229s.Item n)} (hCI : C ⊆ R229s.items N r F) (t : R229s.Item n)
    (x y : Occ N r C) (hxy : x.val.1 = y.val.1) :
    Relation.EqvGen (fun a b : Occ N r C => odst t a.val = osrc t b.val) x y := by
  obtain ⟨⟨it, ex⟩, hxC, hxD⟩ := x
  obtain ⟨⟨it', ey⟩, hyC, hyD⟩ := y
  simp only at hxy; subst hxy
  rcases mem_items_cases (hCI hxC) with ⟨g, hg, rfl⟩ | ⟨w, rfl⟩
  · let φ : R206.Dart N r (N.faces.toFinset \ R188.regionFaces N r g) → Occ N r C := fun d =>
      ⟨(Sum.inl (R188.regionFaces N r g), (d.val.2, d.val.1)), hxC, dart_to_piece hr d⟩
    have hφ : ∀ a b, Relation.EqvGen (fun a b : R206.Dart N r (N.faces.toFinset \ R188.regionFaces N r g) =>
        a.val.2 = b.val.1) a b → Relation.EqvGen (fun a b : Occ N r C => odst t a.val = osrc t b.val) (φ a) (φ b) := by
      intro a b h
      induction h with
      | rel a b h =>
        by_cases ht : (Sum.inl (R188.regionFaces N r g) : R229s.Item n) = t
        · apply Relation.EqvGen.rel; simp only [φ, osrc, odst, ht, if_true]; exact h
        · apply Relation.EqvGen.symm; apply Relation.EqvGen.rel
          simp only [φ, osrc, odst, ht, if_false]; exact h.symm
      | refl => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have hconn := R231s.regionDartsConnected N r hr ⟨⟨0, hc⟩, hm _⟩ g (hFf g hg)
    have hx : (⟨(_, ex), hxC, hxD⟩ : Occ N r C) = φ ⟨(ex.2, ex.1), piece_to_dart hxD⟩ := Subtype.ext rfl
    have hy : (⟨(_, ey), hyC, hyD⟩ : Occ N r C) = φ ⟨(ey.2, ey.1), piece_to_dart hyD⟩ := Subtype.ext rfl
    rw [hx, hy]; exact hφ _ _ (hconn _ _)
  · have h12 : odst t (Sum.inr w, w) = osrc t (Sum.inr w, (w.2, w.1)) := by
      simp only [odst, osrc]
    have hx : ex = w ∨ ex = (w.2, w.1) := by simpa [R229s.itemDarts] using hxD
    have hy : ey = w ∨ ey = (w.2, w.1) := by simpa [R229s.itemDarts] using hyD
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ h12
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h12)
    · exact Relation.EqvGen.refl _

/-- A vertex of the row in an item has a dart of the item out of it and one into it. -/
theorem touch (hr : N.IsRow r) (hm : ∀ i, r i ≠ r (next i)) {it : R229s.Item n}
    (hit : it ∈ R229s.items N r F) {v : Fin n} (hv : v ∈ R229s.itemBoundary r it) :
    (∃ e ∈ R229s.itemDarts r N it, e.1 = v) ∧ (∃ e ∈ R229s.itemDarts r N it, e.2 = v) := by
  have one : ∃ e ∈ R229s.itemDarts r N it, e.1 = v ∨ e.2 = v := by
    obtain ⟨hvI, hvr⟩ := Finset.mem_inter.mp hv
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hvr
    rcases mem_items_cases hit with ⟨g, -, rfl⟩ | ⟨w, rfl⟩
    · simp only [R229s.itemVerts] at hvI
      obtain ⟨f, hf, hvf⟩ := Finset.mem_biUnion.mp hvI
      obtain ⟨z, (⟨hs, hz⟩ | ⟨hs, hz⟩)⟩ := piece_visit hr hm ⟨i, hi⟩ hf hvf
      · exact ⟨(v, z), by simp [R229s.itemDarts, hs, hz], Or.inl rfl⟩
      · exact ⟨(z, v), by simp [R229s.itemDarts, hs, hz], Or.inr rfl⟩
    · simp only [R229s.itemVerts, Finset.mem_insert, Finset.mem_singleton] at hvI
      refine ⟨w, by simp [R229s.itemDarts], ?_⟩
      rcases hvI with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
  have hb := item_bal hr hit v
  obtain ⟨e, he, h | h⟩ := one
  · have hp : 0 < ((R229s.itemDarts r N it).filter fun e => e.2 = v).card := by
      rw [← hb]; exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, h⟩⟩
    obtain ⟨e', he'⟩ := Finset.card_pos.mp hp
    exact ⟨⟨e, he, h⟩, e', (Finset.mem_filter.mp he').1, (Finset.mem_filter.mp he').2⟩
  · have hp : 0 < ((R229s.itemDarts r N it).filter fun e => e.1 = v).card := by
      rw [hb]; exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, h⟩⟩
    obtain ⟨e', he'⟩ := Finset.card_pos.mp hp
    exact ⟨⟨e', (Finset.mem_filter.mp he').1, (Finset.mem_filter.mp he').2⟩, e, he, h⟩

theorem occ_at (hr : N.IsRow r) (hm : ∀ i, r i ≠ r (next i)) {C : Finset (R229s.Item n)}
    (hCI : C ⊆ R229s.items N r F) (t : R229s.Item n) {it : R229s.Item n} (hit : it ∈ C) {v : Fin n}
    (hv : v ∈ R229s.itemBoundary r it) :
    (∃ x : Occ N r C, x.val.1 = it ∧ odst t x.val = v) ∧ (∃ x : Occ N r C, x.val.1 = it ∧ osrc t x.val = v) := by
  obtain ⟨⟨e1, h1, h1v⟩, ⟨e2, h2, h2v⟩⟩ := touch hr hm (hCI hit) hv
  by_cases ht : it = t
  · exact ⟨⟨⟨(it, e1), hit, h1⟩, rfl, by simp [odst, ht, h1v]⟩, ⟨⟨(it, e2), hit, h2⟩, rfl, by simp [osrc, ht, h2v]⟩⟩
  · exact ⟨⟨⟨(it, e2), hit, h2⟩, rfl, by simp [odst, ht, h2v]⟩, ⟨⟨(it, e1), hit, h1⟩, rfl, by simp [osrc, ht, h1v]⟩⟩

/-- The occurrences of a connected set of items are joined. -/
theorem occ_conn (hr : N.IsRow r) (hm : ∀ i, r i ≠ r (next i)) (hc : 0 < c) (hFf : ∀ f ∈ F, f ∈ N.faces)
    {C : Finset (R229s.Item n)} (hCI : C ⊆ R229s.items N r F) (hC : R229s.ConnectedItems r C)
    (t : R229s.Item n) (x y : Occ N r C) :
    Relation.EqvGen (fun a b : Occ N r C => odst t a.val = osrc t b.val) x y := by
  have main : ∀ j, Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧
      (R229s.itemBoundary r a ∩ R229s.itemBoundary r b).Nonempty) x.val.1 j →
      ∀ y : Occ N r C, y.val.1 = j → Relation.EqvGen (fun a b : Occ N r C => odst t a.val = osrc t b.val) x y := by
    intro j hj
    induction hj with
    | refl => intro y hy; exact within hr hm hc hFf hCI t x y hy.symm
    | tail _ hbc ih =>
      obtain ⟨hb, hc', v, hv⟩ := hbc
      obtain ⟨hvb, hvc⟩ := Finset.mem_inter.mp hv
      obtain ⟨⟨z, hz, hzv⟩, -⟩ := occ_at hr hm hCI t hb hvb
      obtain ⟨-, ⟨z', hz', hz'v⟩⟩ := occ_at hr hm hCI t hc' hvc
      intro y hy
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ (ih z hz)
        (Relation.EqvGen.rel _ _ (hzv.trans hz'v.symm))) (within hr hm hc hFf hCI t z' y (hz'.trans hy.symm))
  exact main _ (hC.2 _ x.prop.1 _ y.prop.1) y rfl

/-- The lemma of 387(b)(1): a connected set `C` of items, `t` reversed, is traversed by a row as long as its cost,
with winding the signed sum of its pieces, through the sources of all its occurrences. -/
theorem signed_row (hP : PairRow N r F) (hc : 0 < c) {C : Finset (R229s.Item n)} (hCI : C ⊆ R229s.items N r F)
    (hC : R229s.ConnectedItems r C) (t : R229s.Item n) :
    ∃ (d : ℕ) (w : Fin d → Fin n), N.IsRow w ∧ Net.rowLen w = ∑ it ∈ C, (R229s.itemDarts r N it).card ∧
      N.IsWinding w (fun f => ∑ it ∈ C, (if it = t then -1 else 1) * ind it f) ∧
      ∀ x : Occ N r C, ∃ k, w k = osrc t x.val := by
  obtain ⟨hr, hm, hFf, -, -⟩ := hP
  obtain ⟨it0, hit0⟩ := hC.1
  obtain ⟨e0, he0⟩ := item_dart hr hm hc hFf (hCI hit0)
  let seed : Occ N r C := ⟨(it0, e0), hit0, he0⟩
  have he : ∀ x : Occ N r C, (osrc t x.val, odst t x.val) ∈ dirEdges N.faces := by
    intro x
    have hd := R205.suppEdge_dir hr (dart_supp (hCI x.prop.1) x.prop.2)
    simp only [osrc, odst]; split_ifs
    · exact N.dirEdges_symm _ hd
    · exact hd
  have hbal : ∀ v, (Finset.univ.filter fun x : Occ N r C => osrc t x.val = v).card =
      (Finset.univ.filter fun x : Occ N r C => odst t x.val = v).card := by
    intro v
    have h1 := occ_sum (N := N) (r := r) C (fun y => if osrc t y = v then 1 else 0)
    have h2 := occ_sum (N := N) (r := r) C (fun y => if odst t y = v then 1 else 0)
    simp only at h1 h2
    rw [Finset.card_filter, Finset.card_filter, h1, h2]
    refine Finset.sum_congr rfl fun it hit => ?_
    have hb := item_bal hr (hCI hit) v
    rw [Finset.card_filter, Finset.card_filter] at hb
    by_cases ht : it = t
    · subst ht; simpa [osrc, odst] using hb.symm
    · simpa [osrc, odst, ht] using hb
  obtain ⟨d, w, eq, -, hrow, -, hpt, hlen, hwalk⟩ := R229s.euler_row N (fun x : Occ N r C => osrc t x.val)
    (fun x => odst t x.val) seed he hbal (occ_conn hr hm hc hFf hCI hC t)
  refine ⟨d, w, hrow, by rw [hlen, occ_card], ?_, fun x => ⟨eq.symm x, by rw [(hpt _).1, Equiv.apply_symm_apply]⟩⟩
  intro p
  rw [hwalk]
  show _ = ∑ x : Occ N r C, edgeVec (osrc t x.val) (odst t x.val) p
  have h3 := occ_sum (N := N) (r := r) C (fun y => edgeVec (osrc t y) (odst t y) p)
  simp only at h3
  rw [h3]
  have hit : ∀ it ∈ C, ∑ e ∈ R229s.itemDarts r N it, edgeVec (osrc t (it, e)) (odst t (it, e)) p =
      (if it = t then -1 else 1) * ∑ f ∈ N.faces.toFinset, ind it f * f.bdry p := by
    intro it hit
    rw [← iSum_chain hr (hCI hit) p]; unfold iSum
    by_cases ht : it = t
    · subst ht
      rw [if_pos rfl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [osrc, odst, if_true]
      rw [SixNetLower.edgeVec_swap]; ring
    · rw [if_neg ht, one_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [osrc, odst, if_neg ht]
  rw [Finset.sum_congr rfl hit]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Different pieces are disjoint. -/
theorem ind_disj {it1 it2 : R229s.Item n} (hit1 : it1 ∈ R229s.items N r F) (hit2 : it2 ∈ R229s.items N r F)
    {f : Tri n} (h1 : ind it1 f ≠ 0) (h2 : ind it2 f ≠ 0) : it1 = it2 := by
  obtain ⟨P1, rfl, hf1⟩ := ind_ne h1
  obtain ⟨P2, rfl, hf2⟩ := ind_ne h2
  rcases mem_items_cases hit1 with ⟨g1, -, e1⟩ | ⟨_, e1⟩
  · rcases mem_items_cases hit2 with ⟨g2, -, e2⟩ | ⟨_, e2⟩
    · cases e1; cases e2
      rw [← R194o.regionFaces_eq_of_mem r hf1, ← R194o.regionFaces_eq_of_mem r hf2]
    · cases e2
  · cases e1

theorem Q_split {C : Finset (R229s.Item n)} {t : R229s.Item n} (ht : t ∈ C) (f : Tri n) :
    (∑ it ∈ C, (if it = t then -1 else 1) * ind it f) = ∑ it ∈ C.erase t, ind it f - ind t f := by
  rw [← Finset.add_sum_erase C _ ht, if_pos rfl,
    Finset.sum_congr rfl fun it hit => by rw [if_neg (Finset.ne_of_mem_erase hit), one_mul]]
  ring

/-- The levels of 387(b)(1): the signed row of a least heavy connected set is balanced. -/
theorem signed_balanced (h6 : N.SixNet) (hg : GoodPair N r F) {C : Finset (R229s.Item n)}
    (hCI : C ⊆ R229s.items N r F) {t : R229s.Item n} (ht : t ∈ C)
    (h5 : ∑ v ∈ R229s.closedItems (C.erase t), N.deficit v ≤ 5) (h6C : 6 ≤ ∑ v ∈ R229s.closedItems C, N.deficit v)
    {d : ℕ} {w : Fin d → Fin n} (hrow : N.IsRow w)
    (hW : N.IsWinding w (fun f => ∑ it ∈ C, (if it = t then -1 else 1) * ind it f))
    (hvis : ∀ x : Occ N r C, ∃ k, w k = osrc t x.val) : N.Balanced w := by
  refine ⟨hrow, _, hW, fun ℓ => ?_⟩
  have hnn := Net.deficit_nonneg (N := N) h6
  have mono : ∀ {S T : Finset (Fin n)}, S ⊆ T → ∑ v ∈ S, N.deficit v ≤ ∑ v ∈ T, N.deficit v :=
    fun h => Finset.sum_le_sum_of_subset_of_nonneg h (fun v _ _ => hnn v)
  have face : ∀ v ∈ N.levelSet w (fun f => ∑ it ∈ C, (if it = t then -1 else 1) * ind it f) ℓ,
      (∀ k, w k ≠ v) ∧ ∀ h ∈ N.faces, v ∈ h.verts → ∑ it ∈ C.erase t, ind it h - ind t h = ℓ := by
    intro v hv
    simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact ⟨hv.1, fun h hh hvh => (Q_split ht h).symm.trans (hv.2 h hh hvh)⟩
  have hsum0 := fun h => Finset.sum_nonneg (s := C.erase t) fun it _ => ind_nonneg it h
  rcases lt_trichotomy ℓ 0 with hl | rfl | hl
  · have hneg : ∀ v ∈ N.levelSet w (fun f => ∑ it ∈ C, (if it = t then -1 else 1) * ind it f) ℓ,
        ∃ h, v ∈ h.verts ∧ ind t h ≠ 0 := by
      intro v hv
      obtain ⟨h, hh, hvh⟩ := N.exists_face_of_vertex v
      have hq := (face v hv).2 h hh hvh
      refine ⟨h, hvh, fun h0 => ?_⟩
      have := hsum0 h
      omega
    rcases mem_items_cases (hCI ht) with ⟨g, hgF, rfl⟩ | ⟨w0, rfl⟩
    · calc _ ≤ ∑ v ∈ N.regionVerts r g, N.deficit v := mono fun v hv => by
            obtain ⟨h, hvh, hi⟩ := hneg v hv
            obtain ⟨P, e, hP⟩ := ind_ne hi
            cases e
            exact R229s.mem_regionVerts_of_face r g h hP hvh
        _ ≤ 6 := by have := hg.2.1 g hgF; omega
    · calc _ ≤ ∑ v ∈ (∅ : Finset (Fin n)), N.deficit v := mono fun v hv => by
            obtain ⟨h, -, hi⟩ := hneg v hv
            exact absurd rfl hi
        _ ≤ 6 := by simp
  · have hoff : N.levelSet w (fun f => ∑ it ∈ C, (if it = t then -1 else 1) * ind it f) 0 ⊆
        Finset.univ \ R229s.closedItems C := by
      intro v hv
      obtain ⟨hoffw, hlev⟩ := face v hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvC => ?_⟩
      obtain ⟨it, hit, hvit⟩ := Finset.mem_biUnion.mp hvC
      rcases mem_items_cases (hCI hit) with ⟨g, hgF, rfl⟩ | ⟨w0, rfl⟩
      · simp only [R229s.itemVerts] at hvit
        obtain ⟨f, hf, hvf⟩ := Finset.mem_biUnion.mp hvit
        have hq := hlev f (region_face hf) hvf
        have h1 := ind_piece hf
        by_cases hit' : (Sum.inl (R188.regionFaces N r g) : R229s.Item n) = t
        · have hz : ∑ it ∈ C.erase t, ind it f = 0 := Finset.sum_eq_zero fun it' hit'' => by
            by_contra hne
            exact Finset.ne_of_mem_erase hit'' (ind_disj (hCI (Finset.mem_of_mem_erase hit'')) (hCI ht) hne
              (by rw [← hit', h1]; norm_num))
          rw [hz, ← hit', h1] at hq; norm_num at hq
        · have ht0 : ind t f = 0 := by
            by_contra hne
            exact hit' (ind_disj (hCI hit) (hCI ht) (by rw [h1]; norm_num) hne)
          have hge := Finset.single_le_sum (f := fun it => ind it f) (fun it _ => ind_nonneg it f)
            (Finset.mem_erase.mpr ⟨hit', hit⟩)
          simp only at hge
          rw [h1] at hge; rw [ht0] at hq; omega
      · simp only [R229s.itemVerts, Finset.mem_insert, Finset.mem_singleton] at hvit
        have hmem1 : w0 ∈ R229s.itemDarts r N (Sum.inr w0) := by simp [R229s.itemDarts]
        have hmem2 : (w0.2, w0.1) ∈ R229s.itemDarts r N (Sum.inr w0) := by simp [R229s.itemDarts]
        obtain ⟨k1, hk1⟩ := hvis ⟨(Sum.inr w0, w0), hit, hmem1⟩
        obtain ⟨k2, hk2⟩ := hvis ⟨(Sum.inr w0, (w0.2, w0.1)), hit, hmem2⟩
        simp only [osrc] at hk1 hk2
        split_ifs at hk1 hk2 <;> rcases hvit with rfl | rfl
        · exact hoffw k2 hk2
        · exact hoffw k1 hk1
        · exact hoffw k1 hk1
        · exact hoffw k2 hk2
    have hsd := Finset.sum_sdiff (Finset.subset_univ (R229s.closedItems C)) (f := N.deficit)
    rw [N.sum_deficit] at hsd
    have := mono hoff
    linarith
  · calc _ ≤ ∑ v ∈ R229s.closedItems (C.erase t), N.deficit v := mono fun v hv => by
          obtain ⟨h, hh, hvh⟩ := N.exists_face_of_vertex v
          have hq := (face v hv).2 h hh hvh
          have hex : ∃ it ∈ C.erase t, ind it h ≠ 0 := by
            by_contra hn
            simp only [not_exists, not_and, not_not] at hn
            rw [Finset.sum_eq_zero hn] at hq
            have := ind_nonneg t h
            omega
          obtain ⟨it, hit, hi⟩ := hex
          obtain ⟨P, rfl, hP⟩ := ind_ne hi
          exact mem_closedItems hit (piece_verts hP hvh)
      _ ≤ 6 := by omega

theorem pos_of_good (hG : GoodPair N r F) : 0 < c := by
  obtain ⟨⟨hrow, hpf, hFf, -, -⟩, hpc, hX, -⟩ := hG
  by_contra h0
  have hc0 : c = 0 := by omega
  subst hc0
  by_cases hF : F = ∅
  · have e : N.levelSet r (fun f => if f ∈ F then 1 else 0) 0 = Finset.univ := by
      ext v; simp [Net.levelSet, hF]
    rw [e, N.sum_deficit] at hX; norm_num at hX
  · obtain ⟨f, hf⟩ := Finset.nonempty_iff_ne_empty.mpr hF
    have e : N.regionVerts r f = Finset.univ := by
      ext v
      simp only [Net.regionVerts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      obtain ⟨g, hg, hv⟩ := vertex_on_face N v
      exact ⟨g, (N.dual_connected (hFf f hf) hg).mono
        (fun a b ⟨ha, hb, e, he, he'⟩ => ⟨ha, hb, e, he, he', fun ⟨i, _⟩ => i.elim0⟩), hv⟩
    have h5 := hpc f hf
    rw [e, N.sum_deficit] at h5; norm_num at h5

/-- A least connected set of closed deficit at least 6 inside `I`, and an item `t` of it whose removal leaves
closed deficit at most 5. -/
theorem min_prefix {I : Finset (R229s.Item n)} (hI : R229s.ConnectedItems r I)
    (h : 6 ≤ ∑ v ∈ R229s.closedItems I, N.deficit v) :
    ∃ C ⊆ I, R229s.ConnectedItems r C ∧ 6 ≤ ∑ v ∈ R229s.closedItems C, N.deficit v ∧
      ∃ t ∈ C, ∑ v ∈ R229s.closedItems (C.erase t), N.deficit v ≤ 5 := by
  obtain ⟨C, hCm, hmin⟩ := Finset.exists_min_image (I.powerset.filter fun C => R229s.ConnectedItems r C ∧
    6 ≤ ∑ v ∈ R229s.closedItems C, N.deficit v) Finset.card
    ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr subset_rfl, hI, h⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hCm
  obtain ⟨hCI, hCc, hC6⟩ := hCm
  refine ⟨C, hCI, hCc, hC6, ?_⟩
  have hsym : Symmetric fun a b : R229s.Item n =>
      (R229s.itemBoundary r a ∩ R229s.itemBoundary r b).Nonempty :=
    fun a b h => by simpa only [Finset.inter_comm] using h
  by_cases h1 : C.card < 2
  · have hC1 : C.card = 1 := by have := hCc.1.card_pos; omega
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp hC1
    refine ⟨t, Finset.mem_singleton_self t, ?_⟩
    simp [R229s.closedItems]
  · obtain ⟨t, htC, hct⟩ := exists_noncut hsym hCc (by omega)
    refine ⟨t, htC, ?_⟩
    by_contra hlt
    have hm6 : 6 ≤ ∑ v ∈ R229s.closedItems (C.erase t), N.deficit v := by omega
    have := hmin (C.erase t) (by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨(Finset.erase_subset _ _).trans hCI,
        by unfold R229s.ConnectedItems; unfold ConnR at hct; convert hct, hm6⟩)
    rw [Finset.card_erase_of_mem htC] at this; omega

/-- The cost of all items is the length of the row. -/
theorem cost_items (hP : PairRow N r F) :
    ∑ it ∈ R229s.items N r F, (R229s.itemDarts r N it).card = Net.rowLen r := by
  have h := items_dsum hP (fun _ _ => 1)
  simp only [iSum, dSum, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h
  have hl : Net.rowLen r = c := by
    unfold Net.rowLen
    rw [Finset.filter_true_of_mem (fun i _ => hP.2.1 i), Finset.card_univ, Fintype.card_fin]
  rw [hl]; exact_mod_cast h

/-- The first clause's other case: closed deficit of all items at most 5 makes `r` balanced. -/
theorem row_balanced (hg : GoodPair N r F)
    (h5 : ∑ v ∈ R229s.closedItems (R229s.items N r F), N.deficit v ≤ 5) (h6 : N.SixNet) : N.Balanced r := by
  obtain ⟨⟨hr, -, -, hwF, -⟩, -, hX, -⟩ := hg
  refine ⟨hr, _, hwF, fun ℓ => ?_⟩
  have hnn := Net.deficit_nonneg (N := N) h6
  have mono : ∀ {S T : Finset (Fin n)}, S ⊆ T → ∑ v ∈ S, N.deficit v ≤ ∑ v ∈ T, N.deficit v :=
    fun h => Finset.sum_le_sum_of_subset_of_nonneg h (fun v _ _ => hnn v)
  by_cases h0 : ℓ = 0
  · subst h0; exact hX
  · calc _ ≤ ∑ v ∈ R229s.closedItems (R229s.items N r F), N.deficit v := mono fun v hv => by
          simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          obtain ⟨h, hh, hvh⟩ := N.exists_face_of_vertex v
          have hq := hv.2 h hh hvh
          by_cases hF : h ∈ F
          · exact mem_closedItems (piece_mem_items hF) (piece_verts (mem_regionFaces_self hh) hvh)
          · rw [if_neg hF] at hq; omega
      _ ≤ 6 := by omega

/-- PROVED: `GoodPairCostItems`, by 387(b)(1). -/
theorem goodPairCostItems : GoodPairCostItems N := by
  intro h6 _ c r F hg
  have hP := hg.1
  obtain ⟨hr, hm, hFf, -, -⟩ := hg.1
  have hc := pos_of_good hg
  have key : ∀ I ⊆ R229s.items N r F, R229s.ConnectedItems r I →
      6 ≤ ∑ v ∈ R229s.closedItems I, N.deficit v →
      I = R229s.items N r F ∧ (Net.rowLen r : ℕ∞) = N.balLen := by
    intro I hII hI h6I
    obtain ⟨C, hCI, hCc, hC6, t, ht, h5⟩ := min_prefix hI h6I
    have hCs := hCI.trans hII
    obtain ⟨d, w, hrow, hlen, hW, hvis⟩ := signed_row hP hc hCs hCc t
    have hb := signed_balanced h6 hg hCs ht h5 hC6 hrow hW hvis
    have h1 := R180.balLen_le_rowLen hb
    have h2 := hg.2.2.2
    have hle : Net.rowLen r ≤ Net.rowLen w := by exact_mod_cast h2.trans h1
    rw [hlen, ← cost_items hP] at hle
    have hsd := Finset.sum_sdiff hCs (f := fun it => (R229s.itemDarts r N it).card)
    simp only at hsd
    have hz : ∑ it ∈ R229s.items N r F \ C, (R229s.itemDarts r N it).card = 0 := by omega
    have hCeq : C = R229s.items N r F := by
      refine Finset.Subset.antisymm hCs fun it hit => ?_
      by_contra hn
      have := (Finset.sum_eq_zero_iff.mp hz) it (Finset.mem_sdiff.mpr ⟨hit, hn⟩)
      exact (Finset.card_pos.mpr (item_dart hr hm hc hFf hit)).ne' this
    refine ⟨Finset.Subset.antisymm hII (hCeq ▸ hCI), le_antisymm h2 ?_⟩
    rw [← cost_items hP, ← hCeq, ← hlen]; exact h1
  refine ⟨?_, fun I hI hIc => ?_⟩
  · by_cases hh : 6 ≤ ∑ v ∈ R229s.closedItems (R229s.items N r F), N.deficit v
    · exact (key _ subset_rfl (items_connected hg) hh).2
    · exact le_antisymm hg.2.2.2 (R180.balLen_le_rowLen (row_balanced hg (by omega) h6))
  · by_contra hn
    exact hI.ne (key I hI.subset hIc (by omega)).1

end Cost
end Chambers.R232o
