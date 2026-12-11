import Chambers.SixNet.Upper.Base232o

/-! Round 232, Opus seat: tours of every connected set of the other items (386(b)(5), first two steps), by
induction along a non-cut order (`exists_noncut`), each step by `step`. The darts of distinct items are disjoint,
and no dart of one other item is the reverse of a dart of another (`RestNoFF`'s hypothesis). -/

namespace Chambers.R232o
open Classical Chambers.R229o Chambers.R230o Chambers.R231o
variable {n c : ℕ} {N : Net n}

section
variable {r : Fin c → Fin n} {F : Finset (Tri n)}

theorem wire_data {w : Fin n × Fin n} (hit : (Sum.inr w : R229s.Item n) ∈ R229s.items N r F) :
    w.1 < w.2 ∧ Net.SuppEdge r w.1 w.2 ∧ N.faceOf w.1 w.2 ∉ F ∧ N.faceOf w.2 w.1 ∉ F := by
  simp only [R229s.items, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at hit
  rcases hit with ⟨_, _, h⟩ | ⟨w', hw', h⟩
  · cases h
  · cases h; exact hw'

theorem dart_supp {it : R229s.Item n} (hit : it ∈ R229s.items N r F) {e : Fin n × Fin n}
    (he : e ∈ R229s.itemDarts r N it) : Net.SuppEdge r e.1 e.2 := by
  rcases mem_items_cases hit with ⟨f, -, rfl⟩ | ⟨w, rfl⟩
  · exact (Finset.mem_filter.mp he).2.1
  · obtain ⟨-, hs, -, -⟩ := wire_data hit
    change e ∈ ({w, (w.2, w.1)} : Finset _) at he
    rcases Finset.mem_insert.mp he with rfl | h
    · exact hs
    · rw [Finset.mem_singleton.mp h]; exact (R185.supp_symm r _ _).mp hs

theorem same_dart (hcol : ∀ f g, N.RegionAdj r f g → (f ∈ F ↔ g ∈ F)) {it1 it2 : R229s.Item n}
    (h1 : it1 ∈ R229s.items N r F) (h2 : it2 ∈ R229s.items N r F) {e : Fin n × Fin n}
    (he1 : e ∈ R229s.itemDarts r N it1) (he2 : e ∈ R229s.itemDarts r N it2) : it1 = it2 := by
  rcases mem_items_cases h1 with ⟨f1, hf1, rfl⟩ | ⟨w1, rfl⟩ <;>
    rcases mem_items_cases h2 with ⟨f2, hf2, rfl⟩ | ⟨w2, rfl⟩
  · have a1 := (Finset.mem_filter.mp he1).2.2
    have a2 := (Finset.mem_filter.mp he2).2.2
    rw [← R194o.regionFaces_eq_of_mem r a1, ← R194o.regionFaces_eq_of_mem r a2]
  · exfalso
    have a1 := (Finset.mem_filter.mp he1).2.2
    have hF := (R230s.colour_of_region r F hcol a1).mp hf1
    obtain ⟨-, -, n1, n2⟩ := wire_data h2
    change e ∈ ({w2, (w2.2, w2.1)} : Finset _) at he2
    rcases Finset.mem_insert.mp he2 with rfl | h
    · exact n1 hF
    · rw [Finset.mem_singleton.mp h] at hF; exact n2 hF
  · exfalso
    have a2 := (Finset.mem_filter.mp he2).2.2
    have hF := (R230s.colour_of_region r F hcol a2).mp hf2
    obtain ⟨-, -, n1, n2⟩ := wire_data h1
    change e ∈ ({w1, (w1.2, w1.1)} : Finset _) at he1
    rcases Finset.mem_insert.mp he1 with rfl | h
    · exact n1 hF
    · rw [Finset.mem_singleton.mp h] at hF; exact n2 hF
  · obtain ⟨l1, -⟩ := wire_data h1
    obtain ⟨l2, -⟩ := wire_data h2
    change e ∈ ({w1, (w1.2, w1.1)} : Finset _) at he1
    change e ∈ ({w2, (w2.2, w2.1)} : Finset _) at he2
    obtain ⟨a1, b1⟩ := w1; obtain ⟨a2, b2⟩ := w2
    simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
    simp only at l1 l2
    rcases he1 with rfl | rfl <;> rcases he2 with h | h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · rfl
    · exact absurd (lt_trans l1 l2) (lt_irrefl _)
    · exact absurd (lt_trans l1 l2) (lt_irrefl _)
    · rfl

/-- The other pieces lie in `F` off `L`. -/
theorem rest_piece_sub (hcol : ∀ f g, N.RegionAdj r f g → (f ∈ F ↔ g ∈ F)) {g : Tri n} {P : Finset (Tri n)}
    (hP : (Sum.inl P : R229s.Item n) ∈ restItems N r F g) : P ⊆ F \ R188.regionFaces N r g := by
  obtain ⟨hne, hit⟩ := Finset.mem_erase.mp hP
  rcases mem_items_cases hit with ⟨f, hf, he⟩ | ⟨w, he⟩
  · cases he
    intro h hh
    refine Finset.mem_sdiff.mpr ⟨(R230s.colour_of_region r F hcol hh).mp hf, fun hL => hne ?_⟩
    rw [← R194o.regionFaces_eq_of_mem r hh, R194o.regionFaces_eq_of_mem r hL]
  · cases he

theorem rev_dart (hcol : ∀ f g, N.RegionAdj r f g → (f ∈ F ↔ g ∈ F)) {g : Tri n}
    (hno : ∀ a b, Net.SuppEdge r a b → N.faceOf a b ∈ F \ R188.regionFaces N r g →
      N.faceOf b a ∉ F \ R188.regionFaces N r g)
    {it1 it2 : R229s.Item n} (h1 : it1 ∈ restItems N r F g) (h2 : it2 ∈ restItems N r F g) {a b : Fin n}
    (he1 : (a, b) ∈ R229s.itemDarts r N it1) (he2 : (b, a) ∈ R229s.itemDarts r N it2) : it1 = it2 := by
  have h1' := (Finset.mem_erase.mp h1).2
  have h2' := (Finset.mem_erase.mp h2).2
  rcases mem_items_cases h1' with ⟨f1, -, rfl⟩ | ⟨w1, rfl⟩
  · rcases mem_items_cases h2' with ⟨f2, -, rfl⟩ | ⟨w2, rfl⟩
    · exfalso
      have s1 := (Finset.mem_filter.mp he1).2
      have s2 := (Finset.mem_filter.mp he2).2
      exact hno a b s1.1 (rest_piece_sub hcol h1 s1.2) (rest_piece_sub hcol h2 s2.2)
    · have : (a, b) ∈ R229s.itemDarts r N (Sum.inr w2) := by
        change (b, a) ∈ ({w2, (w2.2, w2.1)} : Finset _) at he2
        change (a, b) ∈ ({w2, (w2.2, w2.1)} : Finset _)
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at he2 ⊢
        tauto
      exact same_dart hcol h1' h2' he1 this
  · have : (b, a) ∈ R229s.itemDarts r N (Sum.inr w1) := by
      change (a, b) ∈ ({w1, (w1.2, w1.1)} : Finset _) at he1
      change (b, a) ∈ ({w1, (w1.2, w1.1)} : Finset _)
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at he1 ⊢
      tauto
    exact same_dart hcol h1' h2' this he2

/-- PROVED: every item of a good pair with no F-bridge has a tour with left sectors in it. -/
theorem item_tour (h6 : N.SixNet) (hg : GoodPair N r F) (hnf : NoFBridge N r F) {it : R229s.Item n}
    (hit : it ∈ R229s.items N r F) : ∃ (d : ℕ) (tt : Fin d → Fin n), TourInv N r {it} tt ∧ LeftIn N r it tt := by
  have hr := hg.1.1
  have hm := hg.1.2.1
  rcases mem_items_cases hit with ⟨f, hf, rfl⟩ | ⟨w, rfl⟩
  · have hfN := hg.1.2.2.1 f hf
    have hPF : R188.regionFaces N r f ⊆ F := region_subset hg.1.2.2.2.1 hf
    have hno : ∀ a b, Net.SuppEdge r a b → N.faceOf a b ∈ R188.regionFaces N r f →
        N.faceOf b a ∉ R188.regionFaces N r f := by
      intro a b hs h1 h2
      apply hnf a b hs (hPF h1) (hPF h2)
      rw [R194o.regionFaces_eq_of_mem r h1, R194o.regionFaces_eq_of_mem r h2]
    have hmass : openMass N r (R188.regionFaces N r f) ≤ 6 := by
      have hsub : N.levelSet r (fun h => if h ∈ R188.regionFaces N r f then 1 else 0) 1 ⊆ N.regionVerts r f := by
        intro v hv
        simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        obtain ⟨h, hh, hvh⟩ := N.exists_face_of_vertex v
        have := hv.2 h hh hvh
        have hhP : h ∈ R188.regionFaces N r f := by by_contra hc; simp [hc] at this
        exact R229s.mem_regionVerts_of_face r f h hhP hvh
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => Net.deficit_nonneg (N := N) h6 v)
      unfold openMass
      linarith [hg.2.1 f hf]
    obtain ⟨d, s, hT, hL, -, -⟩ := piece_tour h6 hr hm hfN hno hmass
    exact ⟨d, s, hT, hL⟩
  · obtain ⟨hlt, hs, -, -⟩ := wire_data hit
    exact ⟨2, _, wire_tour hr hlt hs⟩

/-- PROVED: one more item, at a common vertex (386(b)(5), "adding an item t at a common vertex x, same sign"). -/
theorem extend (h6 : N.SixNet) (hg : GoodPair N r F) {g : Tri n}
    (hno : ∀ a b, Net.SuppEdge r a b → N.faceOf a b ∈ F \ R188.regionFaces N r g →
      N.faceOf b a ∉ F \ R188.regionFaces N r g)
    {I : Finset (R229s.Item n)} (hI : I ⊆ restItems N r F g) {t : R229s.Item n} (ht : t ∈ restItems N r F g)
    (htI : t ∉ I) {a b : ℕ} {u : Fin a → Fin n} {tt : Fin b → Fin n} (hu : TourInv N r I u)
    (htt : TourInv N r {t} tt) (hL : LeftIn N r t tt) {x : Fin n} (hxu : ∃ k, u k = x) (hxt : ∃ k, tt k = x) :
    ∃ (d : ℕ) (w : Fin d → Fin n), TourInv N r (insert t I) w := by
  have hcol := R231s.pair_colour_adj r F hg.1.2.2.2.1
  have hitems : ∀ it ∈ I, it ∈ R229s.items N r F := fun it h => (Finset.mem_erase.mp (hI h)).2
  have ht' := (Finset.mem_erase.mp ht).2
  obtain ⟨j, rfl⟩ := hxt
  obtain ⟨k0, hk0⟩ := hxu
  have hdj : ∀ j', (tt j', tt (next j')) ∈ R229s.itemDarts r N t := by
    intro j'; obtain ⟨it, hit, h⟩ := htt.dart_mem j'; rw [Finset.mem_singleton.mp hit] at h; exact h
  have hq' := nbr_next htt.row htt.mov j
  have hp' := nbr_prev htt.row htt.mov j
  have hf0 := N.faceOf_spec hq'
  have hnot : ¬ InPieces I (N.faceOf (tt j) (tt (next j))) := by
    rintro ⟨P', hP', hf'⟩
    have hs := dart_supp ht' (hdj j)
    have : (tt j, tt (next j)) ∈ R229s.itemDarts r N (Sum.inl P') :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hf'⟩
    exact htI (same_dart hcol (hitems _ hP') ht' this (hdj j) ▸ hP')
  obtain ⟨i, hi, hS1⟩ := hu.cover k0 _ hf0.1 (hk0 ▸ (Tri.mem_verts_of_mem_dirEdges hf0.2).1) hnot
  have hij : u i = tt j := hi.trans hk0
  have hdi1 : ∃ it ∈ I, (u (R223.prev i), tt j) ∈ R229s.itemDarts r N it := by
    obtain ⟨it, hit, h⟩ := hu.dart_mem (R223.prev i); rw [R223.next_prev, hij] at h; exact ⟨it, hit, h⟩
  have hdi2 : ∃ it ∈ I, (tt j, u (next i)) ∈ R229s.itemDarts r N it := by
    obtain ⟨it, hit, h⟩ := hu.dart_mem i; rw [hij] at h; exact ⟨it, hit, h⟩
  have hdp : (tt (R223.prev j), tt j) ∈ R229s.itemDarts r N t := by
    have := hdj (R223.prev j); rwa [R223.next_prev] at this
  refine ⟨_, _, step h6 htI hu htt i j hij (by rw [hij]; exact hS1) ?_ ?_⟩
  · intro z hz hle
    rw [hij] at hz hle
    obtain ⟨it1, hit1, hd1⟩ := hdi1
    obtain ⟨it2, hit2, hd2⟩ := hdi2
    have notI : ∀ it ∈ I, it ≠ t := fun it h e => htI (e ▸ h)
    have hzi := iter_sec hq' hz
    by_cases hl0 : sec N (tt j) (tt (next j)) z = 0
    · rw [hl0] at hzi
      have hzq : z = tt (next j) := hzi.symm
      subst hzq
      constructor
      · intro e; rw [← e] at hd1
        exact notI it1 hit1 (rev_dart hcol hno (hI hit1) ht hd1 (hdj j))
      · intro e; rw [← e] at hd2
        exact notI it2 hit2 (same_dart hcol (hitems _ hit2) ht' hd2 (hdj j))
    by_cases hlA : sec N (tt j) (tt (next j)) z = sec N (tt j) (tt (next j)) (tt (R223.prev j))
    · have hzp : z = tt (R223.prev j) := by rw [← hzi, hlA, iter_sec hq' hp']
      subst hzp
      constructor
      · intro e; rw [← e] at hd1
        exact notI it1 hit1 (same_dart hcol (hitems _ hit1) ht' hd1 hdp)
      · intro e; rw [← e] at hd2
        exact notI it2 hit2 (rev_dart hcol hno (hI hit2) ht hd2 hdp)
    · have hns := (hL j z hz (by omega)).2 (by omega)
      constructor
      · intro e; rw [← e] at hd1
        exact hns ((R185.supp_symm r _ _).mp (dart_supp (hitems _ hit1) hd1))
      · intro e; rw [← e] at hd2
        exact hns (dart_supp (hitems _ hit2) hd2)
  · intro z hz hlt
    rw [hij] at hz hlt ⊢
    exact (hL j z hz hlt).1

/-- PROVED: every connected set of the other items has a tour. -/
theorem tours (h6 : N.SixNet) (hg : GoodPair N r F) (hnf : NoFBridge N r F) {g : Tri n}
    (hno : ∀ a b, Net.SuppEdge r a b → N.faceOf a b ∈ F \ R188.regionFaces N r g →
      N.faceOf b a ∉ F \ R188.regionFaces N r g) :
    ∀ k (I : Finset (R229s.Item n)), I ⊆ restItems N r F g → R229s.ConnectedItems r I → I.card = k →
      ∃ (d : ℕ) (u : Fin d → Fin n), TourInv N r I u := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro I hIs hc hk
  have hsym : Symmetric fun a b : R229s.Item n =>
      (R229s.itemBoundary r a ∩ R229s.itemBoundary r b).Nonempty :=
    fun a b h => by simpa only [Finset.inter_comm] using h
  by_cases h1 : I.card < 2
  · have hcard : I.card = 1 := by have := hc.1.card_pos; omega
    obtain ⟨it, rfl⟩ := Finset.card_eq_one.mp hcard
    obtain ⟨d, tt, hT, -⟩ := item_tour h6 hg hnf (Finset.mem_erase.mp (hIs (Finset.mem_singleton_self it))).2
    exact ⟨d, tt, hT⟩
  · obtain ⟨v, hvI, hcv⟩ := exists_noncut hsym hc (by omega)
    have hcard' : (I.erase v).card = k - 1 := by rw [Finset.card_erase_of_mem hvI]; omega
    obtain ⟨d, u, hu⟩ := ih (k - 1) (by omega) (I.erase v) ((Finset.erase_subset _ _).trans hIs)
      (by unfold R229s.ConnectedItems; unfold ConnR at hcv; convert hcv) hcard'
    obtain ⟨w, hw⟩ : (I.erase v).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a', b', ⟨-, hb', hR⟩, rfl, hbv⟩ :=
      exists_cross (P := fun x => x = v) (hc.2 v hvI w (Finset.mem_of_mem_erase hw)) rfl
        (Finset.ne_of_mem_erase hw)
    obtain ⟨x, hx⟩ := hR
    obtain ⟨hxa, hxb⟩ := Finset.mem_inter.mp hx
    have hb'' : b' ∈ I.erase a' := Finset.mem_erase.mpr ⟨hbv, hb'⟩
    obtain ⟨d', tt, hT, hL⟩ := item_tour h6 hg hnf (Finset.mem_erase.mp (hIs hvI)).2
    obtain ⟨d'', w', hw'⟩ := extend h6 hg hno ((Finset.erase_subset _ _).trans hIs) (hIs hvI)
      (Finset.notMem_erase _ _) hu hT hL ((hu.verts x).mpr ⟨b', hb'', hxb⟩)
      ((hT.verts x).mpr ⟨a', Finset.mem_singleton_self _, hxa⟩)
    rw [Finset.insert_erase hvI] at hw'
    exact ⟨d'', w', hw'⟩

end

end Chambers.R232o
