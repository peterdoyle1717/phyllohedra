import Chambers.Grow.Region

/-!
# Counting the slots of a walk that bounds a set of faces

Let `r` be a pause-free closed walk with `d` slots whose winding is the indicator of a set `A` of faces, so that `A` is
on its left. Then `A` is a union of regions of `r`, its boundary length is at most `d` (`frontier_le`), and at most
`d − 2` when some slot has the face on its left off `A` (`frontier_add_two_le`).
-/

namespace Chambers.Grow

open Classical PC Chambers.Disc

variable {n d : ℕ} {N : Net n} {r : Fin d → Fin n} {A : Finset (Tri n)}

/-- The number of slots along `(a, b)` less the number along `(b, a)`. -/
theorem slots_sub (hw : N.IsWinding r (fun f => if f ∈ A then 1 else 0)) {a b : Fin n} (h : (a, b) ∈ dirEdges N.faces) :
    (if N.faceOf a b ∈ A then (1 : ℤ) else 0) - (if N.faceOf b a ∈ A then 1 else 0) =
      ((Finset.univ.filter fun i => r i = a ∧ r (next i) = b).card : ℤ) -
      ((Finset.univ.filter fun i => r i = b ∧ r (next i) = a).card : ℤ) := by
  rw [← R194.chain_counts]
  exact R180.winding_differences hw h

/-- A set of faces whose indicator is the winding of `r` is a union of regions. -/
theorem region_subset (hw : N.IsWinding r (fun f => if f ∈ A then 1 else 0)) :
    ∀ g ∈ A, R188.regionFaces N r g ⊆ A := by
  intro g hg x hx
  have h := (Finset.mem_filter.mp hx).2
  induction h with
  | refl => exact hg
  | @tail y z hy hyz ih =>
    obtain ⟨hyf, hzf, e, he, he', hs⟩ := hyz
    have hyA := ih (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hyf, hy⟩)
    have hd : (e.1, e.2) ∈ dirEdges N.faces := List.mem_flatMap.mpr ⟨y, hyf, he⟩
    have h1 := R180.winding_differences hw hd
    rw [R184.chain_zero_of_not_support r _ _ hs, N.faceOf_eq_of_mem hyf he, N.faceOf_eq_of_mem hzf he',
      if_pos hyA] at h1
    by_contra hn
    rw [if_neg hn] at h1
    omega

variable (hr : N.IsRow r) (hm : ∀ i, r i ≠ r (next i)) (hA : ∀ f ∈ A, f ∈ N.faces)
  (hw : N.IsWinding r (fun f => if f ∈ A then 1 else 0))
include hr hw

theorem exists_slot {e : Fin n × Fin n} (he : e ∈ frontier N A (Net.SuppEdge r)) :
    ∃ i, r i = e.1 ∧ r (next i) = e.2 := by
  obtain ⟨hs, hl⟩ := (mem_frontier_union hr (region_subset hw)).mp he
  have h := slots_sub hw (R205.suppEdge_dir hr hs)
  rw [if_pos hl] at h
  obtain ⟨i, -, hi | hi⟩ := hs
  · exact ⟨i, hi⟩
  · have hpos : 0 < (Finset.univ.filter fun i => r i = e.2 ∧ r (next i) = e.1).card :=
      Finset.card_pos.mpr ⟨i, by simp [hi.1, hi.2]⟩
    have : 0 < (Finset.univ.filter fun i => r i = e.1 ∧ r (next i) = e.2).card := by split_ifs at h <;> omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp this
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩

theorem frontier_subset_image : frontier N A (Net.SuppEdge r) ⊆
    (Finset.univ.filter fun i => N.faceOf (r i) (r (next i)) ∈ A).image fun i => (r i, r (next i)) := by
  intro e he
  obtain ⟨i, h1, h2⟩ := exists_slot hr hw he
  have := (mem_frontier.mp he).2.1
  exact Finset.mem_image.mpr ⟨i, by simp [h1, h2, this], by simp [h1, h2]⟩

/-- The boundary length of `A` is at most the number of slots. -/
theorem frontier_le : (frontier N A (Net.SuppEdge r)).card ≤ d := by
  refine (Finset.card_le_card (frontier_subset_image hr hw)).trans (Finset.card_image_le.trans ?_)
  exact (Finset.card_filter_le _ _).trans (by simp)

include hm

/-- If the face on the left of some slot is off `A`, the boundary length is at most the number of slots less two. -/
theorem frontier_add_two_le (hi : ∃ i, N.faceOf (r i) (r (next i)) ∉ A) :
    (frontier N A (Net.SuppEdge r)).card + 2 ≤ d := by
  obtain ⟨i, hi⟩ := hi
  have hd : (r i, r (next i)) ∈ dirEdges N.faces := (hr i).resolve_left (hm i)
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
    (fun i => N.faceOf (r i) (r (next i)) ∈ A)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have himg := frontier_subset_image hr hw
  have h := slots_sub hw hd
  have hpos : 0 < (Finset.univ.filter fun j => r j = r i ∧ r (next j) = r (next i)).card :=
    Finset.card_pos.mpr ⟨i, by simp⟩
  rw [if_neg hi] at h
  by_cases hb : N.faceOf (r (next i)) (r i) ∈ A
  · -- two slots run the other way, with `A` on their left
    rw [if_pos hb] at h
    obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp
      (show 1 < (Finset.univ.filter fun j => r j = r (next i) ∧ r (next j) = r i).card by omega)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
    have hjS : j ∈ Finset.univ.filter fun i => N.faceOf (r i) (r (next i)) ∈ A := by simp [hj.1, hj.2, hb]
    have hsub : frontier N A (Net.SuppEdge r) ⊆
        ((Finset.univ.filter fun i => N.faceOf (r i) (r (next i)) ∈ A).erase j).image fun i => (r i, r (next i)) := by
      intro e he
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp (himg he)
      by_cases hlj : l = j
      · exact Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨Ne.symm hjk, by simp [hk.1, hk.2, hb]⟩,
          by simp [hlj, hj.1, hj.2, hk.1, hk.2]⟩
      · exact Finset.mem_image.mpr ⟨l, Finset.mem_erase.mpr ⟨hlj, hl⟩, rfl⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem hjS] at h1
    have h2 : 0 < (Finset.univ.filter fun i => N.faceOf (r i) (r (next i)) ∈ A).card := Finset.card_pos.mpr ⟨j, hjS⟩
    have h3 : 0 < (Finset.univ.filter fun i => ¬ N.faceOf (r i) (r (next i)) ∈ A).card :=
      Finset.card_pos.mpr ⟨i, by simp [hi]⟩
    omega
  · -- a slot runs the other way, also with its left face off `A`
    rw [if_neg hb] at h
    obtain ⟨j, hj⟩ := Finset.card_pos.mp
      (show 0 < (Finset.univ.filter fun j => r j = r (next i) ∧ r (next j) = r i).card by omega)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hij : i ≠ j := fun h => hm i (by rw [h, hj.2, h])
    have h1 := (Finset.card_le_card himg).trans Finset.card_image_le
    have h3 : 1 < (Finset.univ.filter fun i => ¬ N.faceOf (r i) (r (next i)) ∈ A).card :=
      Finset.one_lt_card.mpr ⟨i, by simp [hi], j, by simp [hj.1, hj.2, hb], hij⟩
    omega

include hA

/-- The regions in `A` have interior deficit at most 5 when that of `A` is at most 6 and the boundary length of `A` is
less than the length of a shortest balanced row. -/
theorem light_of_short (h6 : N.SixNet) (hδ : ∑ v ∈ interior N A (Net.SuppEdge r), N.deficit v ≤ 6)
    (hp : ((frontier N A (Net.SuppEdge r)).card : ℕ∞) < N.balLen) (hd : 0 < d) :
    ∀ g ∈ A, ∑ v ∈ interior N (R188.regionFaces N r g) (Net.SuppEdge r), N.deficit v ≤ 5 := by
  intro g hg
  have hsub := region_subset hw g hg
  have h1 : interior N (R188.regionFaces N r g) (Net.SuppEdge r) ⊆ interior N A (Net.SuppEdge r) := fun v hv =>
    mem_interior.mpr ⟨fun f hf hvf => hsub ((mem_interior.mp hv).1 f hf hvf), (mem_interior.mp hv).2⟩
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg h1 fun v _ _ => N.deficit_nonneg h6 v
  by_contra hlt
  have h3 := balLen_le_region h6 hr ⟨⟨0, hd⟩, hm _⟩ (hA g hg) (by omega)
  have h4 : frontier N (R188.regionFaces N r g) (Net.SuppEdge r) ⊆ frontier N A (Net.SuppEdge r) := by
    intro e he
    obtain ⟨h5, h6⟩ := (mem_frontier_union hr fun x hx => (region_eq hx).subset).mp he
    exact (mem_frontier_union hr (region_subset hw)).mpr ⟨h5, hsub h6⟩
  have h5 : ((frontier N (R188.regionFaces N r g) (Net.SuppEdge r)).card : ℕ∞) ≤
      (frontier N A (Net.SuppEdge r)).card := by exact_mod_cast Finset.card_le_card h4
  exact absurd hp (not_lt.mpr (h3.trans h5))

/-- **The light case.** `A` is on the left of a walk of `d` slots and its regions have interior deficit at most 5: then
`|A| ≤ d² − 4`, or `A` is empty. -/
theorem light_bound (h6 : N.SixNet) (hd : 0 < d) (hne : A.Nonempty)
    (hδ : ∀ g ∈ A, ∑ v ∈ interior N (R188.regionFaces N r g) (Net.SuppEdge r), N.deficit v ≤ 5) :
    A.card + 4 ≤ d ^ 2 :=
  (regions_le h6 hr ⟨⟨0, hd⟩, hm _⟩ hA (region_subset hw) hne hδ).trans
    (Nat.pow_le_pow_left (frontier_le hr hw) 2)

/-- **The blocked case.** `A` is on the left of a walk of `d` slots, some slot has its left face off `A`, the interior
deficit of `A` is at most 6, and `d ≤ balLen + 1`: then `|A| ≤ (d − 2)² − 4`, or `A` is empty. -/
theorem blocked_bound (h6 : N.SixNet) (hi : ∃ i, N.faceOf (r i) (r (next i)) ∉ A) (hne : A.Nonempty)
    (hδ : ∑ v ∈ interior N A (Net.SuppEdge r), N.deficit v ≤ 6) (hb : (d : ℕ∞) ≤ N.balLen + 1) :
    A.card + 4 ≤ (d - 2) ^ 2 := by
  have h2 := frontier_add_two_le hr hm hw hi
  have hd : 0 < d := by omega
  have hp : ((frontier N A (Net.SuppEdge r)).card : ℕ∞) < N.balLen := by
    induction hl : N.balLen with
    | top => exact ENat.coe_lt_top _
    | coe l =>
      rw [hl] at hb
      have : d ≤ l + 1 := by exact_mod_cast hb
      exact_mod_cast (by omega : (frontier N A (Net.SuppEdge r)).card < l)
  exact (regions_le h6 hr ⟨⟨0, hd⟩, hm _⟩ hA (region_subset hw) hne
    (light_of_short hr hm hA hw h6 hδ hp hd)).trans (Nat.pow_le_pow_left (by omega) 2)

end Chambers.Grow
