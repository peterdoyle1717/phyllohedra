import Chambers.SixNet.Upper.Pair231s
import Chambers.SixNet.Upper.PushLedger231s
import Chambers.SixNet.Upper.Region231s
import Chambers.SixNet.Upper.Step232o
import Chambers.SixNet.Upper.Tour231o

/-! Round 232, Opus seat: the tours of single items, with the tour invariant. A wire's tour is its two darts (both
U-turns, every face in a right sector); a piece's tour is `PieceState`'s (each right sector all but the piece's own
corner, the corner's inner spokes off the support); its reversal turns at least `6 - D(L°)`. -/

namespace Chambers.R232o
open Classical Chambers.R229o Chambers.R230o Chambers.R231o
variable {n c : ℕ} {N : Net n}

/-- The left sector of every slot of `tt` lies in the item's piece, its inner spokes off the support. -/
def LeftIn (N : Net n) (r : Fin c → Fin n) (t : R229s.Item n) {d : ℕ} (tt : Fin d → Fin n) : Prop :=
  ∀ j z, (tt j, z) ∈ dirEdges N.faces →
    sec N (tt j) (tt (next j)) z < sec N (tt j) (tt (next j)) (tt (R223.prev j)) →
    InPieces {t} (N.faceOf (tt j) z) ∧ (0 < sec N (tt j) (tt (next j)) z → ¬ Net.SuppEdge r (tt j) z)

theorem dsum_count {d : ℕ} (w : Fin d → Fin n) (G : Fin n → Fin n → ℤ) :
    dSum w G = ∑ e : Fin n × Fin n,
      ((Finset.univ.filter fun k => w k = e.1 ∧ w (next k) = e.2).card : ℤ) * G e.1 e.2 := by
  unfold dSum
  rw [← Finset.sum_fiberwise Finset.univ (fun k => (w k, w (next k))) (fun k => G (w k) (w (next k)))]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hf : (Finset.univ.filter fun k => (w k, w (next k)) = e) =
      Finset.univ.filter fun k => w k = e.1 ∧ w (next k) = e.2 := by
    ext k; simp [Prod.ext_iff]
  rw [hf, Finset.sum_congr rfl (g := fun _ => G e.1 e.2), Finset.sum_const, nsmul_eq_mul]
  intro k hk
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hk).2
  rw [h1, h2]

theorem iSum_piece (r : Fin c → Fin n) (P : Finset (Tri n)) (G : Fin n → Fin n → ℤ) :
    iSum N r (Sum.inl P) G = ∑ e : Fin n × Fin n,
      if Net.SuppEdge r e.1 e.2 ∧ N.faceOf e.1 e.2 ∈ P then G e.1 e.2 else 0 := by
  unfold iSum R229s.itemDarts; rw [Finset.sum_filter]

theorem fin2_next0 : next (0 : Fin 2) = 1 := rfl
theorem fin2_next1 : next (1 : Fin 2) = 0 := rfl
theorem fin2_prev (p : Fin 2) : R223.prev p = next p := by fin_cases p <;> rfl

/-- PROVED: the tour of a wire. -/
theorem wire_tour {r : Fin c → Fin n} (hr : N.IsRow r) {e : Fin n × Fin n} (hlt : e.1 < e.2)
    (hs : Net.SuppEdge r e.1 e.2) :
    TourInv N r {(Sum.inr e : R229s.Item n)} (![e.1, e.2] : Fin 2 → Fin n) ∧
      LeftIn N r (Sum.inr e) (![e.1, e.2] : Fin 2 → Fin n) := by
  have hne : e.1 ≠ e.2 := ne_of_lt hlt
  have h12 := R205.suppEdge_dir hr hs
  have h21 := N.dirEdges_symm _ h12
  set w : Fin 2 → Fin n := ![e.1, e.2]
  have hw : ∀ p : Fin 2, (w p, w (next p)) ∈ dirEdges N.faces := by
    intro p; fin_cases p
    · exact h12
    · exact h21
  have hrow : N.IsRow w := fun p => Or.inr (hw p)
  have hmov : ∀ p, w p ≠ w (next p) := fun p => N.dirEdge_ne (hw p)
  have hon1 := on_row_of_supp hs
  have hon2 := on_row_of_supp ((R185.supp_symm r _ _).mp hs)
  refine ⟨⟨by norm_num, hrow, hmov, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro G
    unfold dSum iSum R229s.itemDarts
    rw [Finset.sum_singleton, Fin.sum_univ_two, fin2_next0, fin2_next1, Finset.sum_pair]
    · rfl
    · intro h; exact hne (congrArg Prod.fst h)
  · intro v
    simp only [Finset.mem_singleton, exists_eq_left, R229s.itemBoundary, R229s.itemVerts, Finset.mem_inter,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k
      · exact ⟨Or.inl rfl, hon1⟩
      · exact ⟨Or.inr rfl, hon2⟩
    · rintro ⟨rfl | rfl, -⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  · intro p f hf hvf _
    obtain ⟨z, hz, rfl⟩ := face_spoke hf hvf
    refine ⟨p, rfl, (inRS_iff hrow hmov p _).mpr ⟨z, hz, rfl, ?_⟩⟩
    have : cornerAt N w p = (linkOf N.faces (w p)).length := by
      unfold cornerAt rcorner; rw [fin2_prev, if_pos rfl]
    rw [this]; exact sec_lt _ _ _
  · have hcl : R229s.closedItems {(Sum.inr e : R229s.Item n)} = {e.1, e.2} := by
      unfold R229s.closedItems; rw [Finset.singleton_biUnion]; rfl
    rw [hcl, Finset.sum_pair hne, turning_wire]
    simp [w]
  · intro j z _ hlt'
    rw [← fin2_prev, sec_self] at hlt'
    omega

theorem inPieces_single (P : Finset (Tri n)) (f : Tri n) :
    InPieces {(Sum.inl P : R229s.Item n)} f ↔ f ∈ P := by
  constructor
  · rintro ⟨P', hP', hf⟩
    rw [Finset.mem_singleton, Sum.inl.injEq] at hP'
    exact hP' ▸ hf
  · exact fun h => ⟨P, Finset.mem_singleton_self _, h⟩

theorem mem_region_of_adj {r : Fin c → Fin n} {g0 h1 h2 : Tri n} (h1P : h1 ∈ R188.regionFaces N r g0)
    (hadj : N.RegionAdj r h1 h2) : h2 ∈ R188.regionFaces N r g0 := by
  simp only [R188.regionFaces, Finset.mem_filter, List.mem_toFinset] at h1P ⊢
  exact ⟨hadj.2.1, h1P.2.tail hadj⟩

theorem region_face {r : Fin c → Fin n} {g0 h : Tri n} (hh : h ∈ R188.regionFaces N r g0) : h ∈ N.faces :=
  List.mem_toFinset.mp (Finset.mem_filter.mp hh).1

/-- PROVED: a vertex of the row on a face of a piece has a dart of the piece at it. -/
theorem piece_visit {r : Fin c → Fin n} (hr : N.IsRow r) (hm : ∀ i, r i ≠ r (next i)) {g0 : Tri n} {v : Fin n}
    (hon : ∃ i, r i = v) {f : Tri n} (hf : f ∈ R188.regionFaces N r g0) (hvf : v ∈ f.verts) :
    ∃ z, (Net.SuppEdge r v z ∧ N.faceOf v z ∈ R188.regionFaces N r g0) ∨
      (Net.SuppEdge r z v ∧ N.faceOf z v ∈ R188.regionFaces N r g0) := by
  obtain ⟨i0, hi0⟩ := hon
  obtain ⟨a0, ha0, hfa⟩ := face_spoke (region_face hf) hvf
  have hsb : Net.SuppEdge r v (r (next i0)) := ⟨i0, hm i0, Or.inl ⟨hi0, rfl⟩⟩
  have hb := R205.suppEdge_dir hr hsb
  have claim : ∀ l, l ≤ sec N v a0 (r (next i0)) →
      (∃ z, (Net.SuppEdge r v z ∧ N.faceOf v z ∈ R188.regionFaces N r g0) ∨
        (Net.SuppEdge r z v ∧ N.faceOf z v ∈ R188.regionFaces N r g0)) ∨
      N.faceOf v ((N.succAt v)^[l] a0) ∈ R188.regionFaces N r g0 := by
    intro l
    induction l with
    | zero => intro _; right; simpa [hfa] using hf
    | succ l ih =>
      intro hl
      rcases ih (by omega) with h | h
      · exact Or.inl h
      have hz := iter_edge ha0 l
      have hz' := N.succAt_mem hz
      by_cases hs : Net.SuppEdge r (N.succAt v ((N.succAt v)^[l] a0)) v
      · left; refine ⟨_, Or.inr ⟨hs, ?_⟩⟩; rw [N.faceOf_succAt hz]; exact h
      · right; rw [Function.iterate_succ_apply']
        refine mem_region_of_adj h ⟨(N.faceOf_spec hz).1, (N.faceOf_spec hz').1,
          (N.succAt v ((N.succAt v)^[l] a0), v), ?_, (N.faceOf_spec hz').2, hs⟩
        rw [← N.faceOf_succAt hz]; exact (N.faceOf_spec (N.dirEdges_symm _ hz')).2
  rcases claim _ le_rfl with h | h
  · exact h
  · exact ⟨_, Or.inl ⟨hsb, by rwa [iter_sec ha0 hb] at h⟩⟩

/-- PROVED: the tour of a piece (from `PieceState`, by Sol's `RegionContour`), with the tour invariant, its left
sectors in the piece, no U-turn, and its reversal turning at least `6 - D(P°)`. -/
theorem piece_tour (h6 : N.SixNet) {r : Fin c → Fin n} (hr : N.IsRow r) (hm : ∀ i, r i ≠ r (next i))
    {g0 : Tri n} (hg0 : g0 ∈ N.faces)
    (hno : ∀ a b, Net.SuppEdge r a b → N.faceOf a b ∈ R188.regionFaces N r g0 →
      N.faceOf b a ∉ R188.regionFaces N r g0)
    (hmass : openMass N r (R188.regionFaces N r g0) ≤ 6) :
    ∃ (d : ℕ) (s : Fin d → Fin n), TourInv N r {(Sum.inl (R188.regionFaces N r g0) : R229s.Item n)} s ∧
      LeftIn N r (Sum.inl (R188.regionFaces N r g0)) s ∧ (∀ j, s (R223.prev j) ≠ s (next j)) ∧
      6 - openMass N r (R188.regionFaces N r g0) ≤ turning N (s ∘ Fin.rev) := by
  set P := R188.regionFaces N r g0 with hPdef
  obtain ⟨d, s, S, h1, hk, hcnt⟩ := pieceState_of (R231s.regionContour N) r hr hm g0 hg0 hno hmass
  have hslot := fun j => state_slot S h1 hk j
  have hnn := Net.deficit_nonneg (N := N) h6
  have hed : ∀ j, (s j, s (next j)) ∈ dirEdges N.faces := nbr_next S.row S.moving
  have hep : ∀ j, (s j, s (R223.prev j)) ∈ dirEdges N.faces := nbr_prev S.row S.moving
  have visits : ∀ v, (∃ k, s k = v) ↔ v ∈ R229s.itemBoundary r (Sum.inl P) := by
    intro v
    constructor
    · rintro ⟨k, rfl⟩
      have hpos : 0 < (Finset.univ.filter fun i => s i = s k ∧ s (next i) = s (next k)).card :=
        Finset.card_pos.mpr ⟨k, by simp⟩
      rw [hcnt] at hpos
      split_ifs at hpos with hc
      · have hd := N.faceOf_spec (R205.suppEdge_dir hr hc.1)
        exact Finset.mem_inter.mpr ⟨piece_verts hc.2 (Tri.mem_verts_of_mem_dirEdges hd.2).1, on_row_of_supp hc.1⟩
      · omega
    · intro hv
      obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
      obtain ⟨f, hf, hvf⟩ := Finset.mem_biUnion.mp hv1
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hv2
      obtain ⟨z, ⟨hs, hz⟩ | ⟨hs, hz⟩⟩ := piece_visit hr hm ⟨i, hi⟩ hf hvf
      · have hpos : 0 < (Finset.univ.filter fun i => s i = v ∧ s (next i) = z).card := by
          rw [hcnt, if_pos ⟨hs, hz⟩]; norm_num
        obtain ⟨k, hk1, -⟩ := (R221o.pp_iff_card s v z).mpr hpos
        exact ⟨k, hk1⟩
      · have hpos : 0 < (Finset.univ.filter fun i => s i = z ∧ s (next i) = v).card := by
          rw [hcnt, if_pos ⟨hs, hz⟩]; norm_num
        obtain ⟨k, -, hk2⟩ := (R221o.pp_iff_card s z v).mpr hpos
        exact ⟨next k, hk2⟩
  refine ⟨d, s, ⟨S.nonempty, S.row, S.moving, ?_, ?_, ?_, ?_⟩, ?_, fun j => (hslot j).1, ?_⟩
  · -- darts
    intro G
    rw [Finset.sum_singleton, dsum_count, iSum_piece]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hcnt]; split_ifs <;> simp
  · intro v; rw [visits]; simp
  · -- property (R): every face off the piece is in the right sector of every slot
    intro p f hf hvf hnot
    rw [inPieces_single] at hnot
    refine ⟨p, rfl, ?_⟩
    obtain ⟨z, hz, rfl⟩ := face_spoke hf hvf
    obtain ⟨hne, hk1, hk2⟩ := hslot p
    refine (inRS_iff S.row S.moving p _).mpr ⟨z, hz, rfl, ?_⟩
    have hc : cornerAt N s p = sec N (s p) (s (R223.prev p)) (s (next p)) := by
      unfold cornerAt rcorner; rw [if_neg hne]
    rw [hc]
    have hl : S.k p ≤ sec N (s p) (s (next p)) z := by
      by_contra hlt
      exact hnot (by rw [← iter_sec (hed p) hz]; exact S.cornerMem p _ (by omega))
    rw [← hk1] at hl
    rw [sec_eq_secN (hep p) hz, sec_eq_secN (hep p) (hed p)]
    rw [sec_eq_secN (hed p) hz, sec_eq_secN (hed p) (hep p)] at hl
    have hne' : N.nbrPos (s p) (s (R223.prev p)) ≠ N.nbrPos (s p) (s (next p)) :=
      fun e => hne (N.nbrPos_inj (hep p) (hed p) e)
    have l1 := N.nbrPos_lt (hep p); have l2 := N.nbrPos_lt (hed p); have l3 := N.nbrPos_lt hz
    have s1 := secN_spec (linkOf N.faces (s p)).length (N.nbrPos (s p) (s (R223.prev p))) (N.nbrPos (s p) z)
    have s2 := secN_spec (linkOf N.faces (s p)).length (N.nbrPos (s p) (s (R223.prev p)))
      (N.nbrPos (s p) (s (next p)))
    have s3 := secN_spec (linkOf N.faces (s p)).length (N.nbrPos (s p) (s (next p))) (N.nbrPos (s p) z)
    have s4 := secN_spec (linkOf N.faces (s p)).length (N.nbrPos (s p) (s (next p)))
      (N.nbrPos (s p) (s (R223.prev p)))
    omega
  · -- turning
    have hcl : R229s.closedItems {(Sum.inl P : R229s.Item n)} = R229s.itemVerts (Sum.inl P) := by
      unfold R229s.closedItems; rw [Finset.singleton_biUnion]
    rw [hcl, turning_left_of_state S h1 hk]
    have hsub : R229s.itemVerts (Sum.inl P) ⊆ Finset.univ.image s ∪ R223.sideInterior s P := by
      intro v hv
      obtain ⟨f, hf, hvf⟩ := Finset.mem_biUnion.mp hv
      by_cases hvis : ∃ k, s k = v
      · obtain ⟨k, rfl⟩ := hvis; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · simp only [not_exists] at hvis
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvis, f, hf, hvf⟩)
    have e1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hnn v)
    have e2 := Finset.sum_union_inter (s₁ := Finset.univ.image s) (s₂ := R223.sideInterior s P) (f := N.deficit)
    have e3 : 0 ≤ ∑ v ∈ Finset.univ.image s ∩ R223.sideInterior s P, N.deficit v :=
      Finset.sum_nonneg fun v _ => hnn v
    have e4 : ∑ v ∈ Finset.univ.image s, N.deficit v ≤ ∑ k, N.deficit (s k) :=
      Finset.sum_image_le_of_nonneg fun v _ => hnn v
    unfold R223.sideMass
    linarith
  · -- left sectors
    intro j z hz hlt
    obtain ⟨hne, hk1, -⟩ := hslot j
    rw [hk1] at hlt
    have hzi := iter_sec (hed j) hz
    refine ⟨(inPieces_single _ _).mpr (by rw [← hzi]; exact S.cornerMem j _ hlt), fun hpos hs => ?_⟩
    have hfz : N.faceOf (s j) z ∈ P := by rw [← hzi]; exact S.cornerMem j _ hlt
    have hfz' : N.faceOf z (s j) ∈ P := by
      have e : z = N.succAt (s j) ((N.succAt (s j))^[sec N (s j) (s (next j)) z - 1] (s (next j))) := by
        rw [← Function.iterate_succ_apply' (N.succAt (s j)), show (sec N (s j) (s (next j)) z - 1).succ =
          sec N (s j) (s (next j)) z by omega, hzi]
      rw [e, N.faceOf_succAt (iter_edge (hed j) _)]
      exact S.cornerMem j _ (by omega)
    exact hno _ _ hs hfz hfz'
  · -- the reversal
    rw [turning_right_of_state S h1 hk]
    have hsub : R223.sideInterior s P ⊆ N.levelSet r (fun f => if f ∈ P then 1 else 0) 1 := by
      intro v hv
      obtain ⟨hv1, f, hf, hvf⟩ := (Finset.mem_filter.mp hv).2
      have hoff : ∀ i, r i ≠ v := by
        intro i hi
        obtain ⟨k, hk'⟩ := (visits v).mpr (Finset.mem_inter.mpr ⟨piece_verts hf hvf,
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩⟩)
        exact hv1 k hk'
      simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hoff, fun h hh hvh => ?_⟩
      have hreach := region_reach_off_row hoff (region_face hf) hh hvf hvh
      have : h ∈ P := by
        simp only [hPdef, R188.regionFaces, Finset.mem_filter, List.mem_toFinset] at hf ⊢
        exact ⟨hh, hf.2.trans hreach⟩
      simp [this]
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hnn v)
    unfold R223.sideMass openMass
    linarith

end Chambers.R232o
