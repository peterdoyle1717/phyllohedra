import Chambers.SixNet.Upper.Piece231o

/-! Round 231, Opus seat: `PieceState` (11c) from Sol's `RegionContour` (R230s), PROVED. The region's contour `s`
is the actual contour of its own support: an earlier support hit in the scan from a dart would be an edge with the
piece on both sides. Its reversal carries the identity state of `first_outside_row`, the outside mass being the
piece's open deficit; no corner is full, again since no edge has the piece on both sides. -/

namespace Chambers.R231o
open Classical Chambers.R229o Chambers.R230o
open R223 (prev next_prev prev_next)
variable {n c d : ℕ} {N : Net n}

/-- Faces at a vertex off the support are in one region. -/
theorem region_reach_off_row {r : Fin c → Fin n} {v : Fin n} (hv : ∀ i, r i ≠ v) {f h : Tri n}
    (hf : f ∈ N.faces) (hh : h ∈ N.faces) (hvf : v ∈ f.verts) (hvh : v ∈ h.verts) :
    Relation.ReflTransGen (N.RegionAdj r) f h := by
  have step : ∀ y z, (y, z) ∈ linkOf N.faces v → N.RegionAdj r (N.faceOf v y) (N.faceOf v z) := by
    intro y z hyz
    obtain ⟨f, hf, h1, -, h3⟩ := N.exists_face_of_mem_linkOf hyz
    have hvz : (v, z) ∈ dirEdges N.faces := N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hf h3)
    rw [N.faceOf_eq_of_mem hf h1]
    refine ⟨hf, (N.faceOf_spec hvz).1, (z, v), h3, (N.faceOf_spec hvz).2, ?_⟩
    rintro ⟨i, _, ⟨_, h2⟩ | ⟨h2, _⟩⟩
    · exact hv _ h2
    · exact hv _ h2
  have path : ∀ x y, Relation.ReflTransGen (LinkRel N.faces v) x y →
      Relation.ReflTransGen (N.RegionAdj r) (N.faceOf v x) (N.faceOf v y) := by
    intro x y hp
    induction hp with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (step _ _ hbc)
  obtain ⟨x, hx⟩ := Tri.exists_mem_dirEdges_of_mem_verts hvf
  obtain ⟨y, hy⟩ := Tri.exists_mem_dirEdges_of_mem_verts hvh
  have key := path x y ((N.link v).2 x (mem_linkSupport_of_mem_dirEdges N.distinct hf hx) y
    (mem_linkSupport_of_mem_dirEdges N.distinct hh hy))
  rwa [N.faceOf_eq_of_mem hf hx, N.faceOf_eq_of_mem hh hy] at key

theorem filter_rev_card (s : Fin d → Fin n) (a b : Fin n) :
    (Finset.univ.filter fun i => (s ∘ Fin.rev) i = a ∧ (s ∘ Fin.rev) (next i) = b).card =
      (Finset.univ.filter fun j => s j = b ∧ s (next j) = a).card := by
  apply Finset.card_bij' (fun i _ => Fin.rev (next i)) (fun j _ => prev (Fin.rev j))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    rw [R205.next_rev_next]; exact ⟨hi.2, hi.1⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
    rw [next_prev, Fin.rev_rev]
    have e : Fin.rev (prev (Fin.rev j)) = next j := by unfold prev; rw [Fin.rev_rev, Fin.rev_rev]
    rw [e]; exact ⟨hj.2, hj.1⟩
  · intro i _; rw [Fin.rev_rev, prev_next]
  · intro j _; rw [next_prev, Fin.rev_rev]

/-- PROVED: `PieceState` from Sol's `RegionContour`. -/
theorem pieceState_of (hRC : R230s.RegionContour N) : PieceState N := by
  intro c r hr hpf g hg hno hmass
  have hPf : ∀ f ∈ R188.regionFaces N r g, f ∈ N.faces := fun f hf =>
    List.mem_toFinset.mp (Finset.mem_filter.mp hf).1
  have hgP : g ∈ R188.regionFaces N r g := mem_regionFaces_self hg
  -- the row moves
  have hc : 0 < c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    subst hc0
    have e : N.levelSet r (fun f => if f ∈ R188.regionFaces N r g then 1 else 0) 1 = Finset.univ := by
      ext v
      simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine ⟨fun i => i.elim0, fun f hf _ => ?_⟩
      have : f ∈ R188.regionFaces N r g := by
        simp only [R188.regionFaces, Finset.mem_filter, List.mem_toFinset]
        exact ⟨hf, (N.dual_connected hg hf).mono
          (fun a b ⟨ha, hb, e, he, he'⟩ => ⟨ha, hb, e, he, he', fun ⟨i, _⟩ => i.elim0⟩)⟩
      simp [this]
    unfold openMass at hmass
    rw [e, N.sum_deficit] at hmass; norm_num at hmass
  obtain ⟨d, s, hs, hA, hCs, -, hsupp, hvis⟩ := hRC r hr hpf g hg
  -- a vertex of the row on the region
  obtain ⟨i1, hi1⟩ := item_on_row (F := {g}) hr (fun f hf => by rw [Finset.mem_singleton.mp hf]; exact hg)
    ⟨0, hc⟩ (hpf _) (piece_mem_items (Finset.mem_singleton_self g))
  obtain ⟨f1, hf1, hv1⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hi1).1
  obtain ⟨j1, -⟩ := (hvis (r i1)).mpr ⟨⟨i1, rfl⟩, R229s.mem_regionVerts_of_face r g f1 hf1 hv1⟩
  have hspf : ∀ i, s i ≠ s (next i) := hA.1.1
  -- the contour is its own actual contour
  have hcd : ∀ a b, R205.ContourDart N r (N.faces.toFinset \ R188.regionFaces N r g) a b ↔
      R205.ContourDart N s (N.faces.toFinset \ R188.regionFaces N r g) a b := by
    intro a b
    constructor
    · intro h
      have hc1 := hA.1.2 a b
      rw [if_pos h] at hc1
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter
        fun i => s i = a ∧ s (next i) = b).card)
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hi
      exact ⟨⟨i, hspf i, Or.inl ⟨h1, h2⟩⟩, h.2⟩
    · intro h; exact ⟨hsupp _ _ h.1, h.2⟩
  have hAs : R205.ActualContour N s (N.faces.toFinset \ R188.regionFaces N r g) s := by
    refine ⟨⟨hspf, fun a b => ?_⟩, fun i => ?_⟩
    · rw [hA.1.2 a b]
      by_cases h : R205.ContourDart N r (N.faces.toFinset \ R188.regionFaces N r g) a b
      · rw [if_pos h, if_pos ((hcd a b).mp h)]
      · rw [if_neg h, if_neg (fun h' => h ((hcd a b).mpr h'))]
    · rw [hA.2 i]
      have hdr : R205.ContourDart N r (N.faces.toFinset \ R188.regionFaces N r g) (s i) (s (next i)) := by
        have hc1 := hA.1.2 (s i) (s (next i))
        have hpos : 0 < (Finset.univ.filter fun j => s j = s i ∧ s (next j) = s (next i)).card :=
          Finset.card_pos.mpr ⟨i, by simp⟩
        split_ifs at hc1 with h
        · exact h
        · omega
      obtain ⟨k, hk0, hkL, hkeq, hks, -, hkF, -⟩ := R206.contourSucc_spec hs hCs ((hcd _ _).mp hdr)
      rw [hkeq]
      apply R206.contourSucc_eq_of_first r _ _ k hk0 hkL (hsupp _ _ hks)
      intro j hj0 hjk hsj
      have hd0 : (s (next i), s i) ∈ dirEdges N.faces :=
        N.dirEdges_symm _ (R205.suppEdge_dir hr hdr.1)
      have hin : ∀ m, m < k → N.faceOf (s (next i)) ((N.succAt (s (next i)))^[m] (s i)) ∈
          R188.regionFaces N r g := by
        intro m hm
        have h1 := hkF m hm
        have h2 := (N.faceOf_spec (R182.iterate_neighbour hd0 m)).1
        simp only [Finset.mem_sdiff, List.mem_toFinset, not_and, not_not] at h1
        exact h1 h2
      apply hno _ _ hsj (hin j hjk)
      have e : (N.succAt (s (next i)))^[j] (s i) =
          N.succAt (s (next i)) ((N.succAt (s (next i)))^[j - 1] (s i)) := by
        rw [← Function.iterate_succ_apply' (N.succAt (s (next i))), show (j - 1).succ = j by omega]
      rw [e, N.faceOf_succAt (R182.iterate_neighbour hd0 _)]
      exact hin (j - 1) (by omega)
  -- the outside of the contour is the piece
  have hGP : N.faces.toFinset \ (N.faces.toFinset \ R188.regionFaces N r g) = R188.regionFaces N r g := by
    ext f
    simp only [Finset.mem_sdiff, List.mem_toFinset, not_and, not_not]
    exact ⟨fun h => h.2 h.1, fun h => ⟨hPf f h, fun _ => h⟩⟩
  have hside : R223.sideInterior (s ∘ Fin.rev) (R188.regionFaces N r g) =
      N.levelSet r (fun f => if f ∈ R188.regionFaces N r g then 1 else 0) 1 := by
    ext v
    simp only [R223.sideInterior, Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply]
    constructor
    · rintro ⟨h1, f, hfP, hvf⟩
      have hoff : ∀ i, r i ≠ v := by
        intro i hi
        obtain ⟨j, hj⟩ := (hvis v).mpr ⟨⟨i, hi⟩, R229s.mem_regionVerts_of_face r g f hfP hvf⟩
        exact h1 (Fin.rev j) (by rw [Fin.rev_rev, hj])
      refine ⟨hoff, fun h hh hvh => ?_⟩
      have : h ∈ R188.regionFaces N r g := by
        simp only [R188.regionFaces, Finset.mem_filter, List.mem_toFinset] at hfP ⊢
        exact ⟨hh, hfP.2.trans (region_reach_off_row hoff hfP.1 hh hvf hvh)⟩
      simp [this]
    · rintro ⟨h1, h2⟩
      refine ⟨fun i hi => ?_, ?_⟩
      · obtain ⟨⟨j, hj⟩, -⟩ := (hvis v).mp ⟨_, hi⟩
        exact h1 j hj
      · obtain ⟨f, hf, hvf⟩ := vertex_on_face N v
        have := h2 f hf hvf
        refine ⟨f, ?_, hvf⟩
        by_contra hc; simp [hc] at this
  have hmass6 : R223.sideMass N (s ∘ Fin.rev)
      (N.faces.toFinset \ (N.faces.toFinset \ R188.regionFaces N r g)) ≤ 6 := by
    rw [hGP]; unfold R223.sideMass; rw [hside]; exact hmass
  obtain ⟨k, hk, H⟩ := first_outside_row s _ s hs ⟨j1, hspf j1⟩ hCs hAs hmass6
  rw [hGP] at H
  obtain ⟨hrow, hmov, hfac, -, hend, hmem, huniq, hcov, -, -, hwind, hoff, hGB⟩ := H
  set t := s ∘ Fin.rev with ht
  have hend' : ∀ i, (N.succAt (t i))^[k i] (t (next i)) = t (prev ((1 : Equiv.Perm (Fin d)) i)) :=
    fun i => hend i (prev i) (by rw [next_prev]; rfl)
  have hsm : R223.sideMass N t (R188.regionFaces N r g) = R223o.offMass N t (R188.regionFaces N r g) :=
    (R224.offMass_eq_sideMass t _ hfac).symm
  let S : R223.SectorState N t (R188.regionFaces N r g) :=
    { nonempty := Nat.zero_lt_of_lt j1.isLt
      row := hrow
      moving := hmov
      faces := fun f hf => List.mem_toFinset.mpr (hfac f hf)
      sigma := 1
      sameLabel := fun _ => rfl
      k := k
      bound := fun i => (hk i).2
      endpoint := hend'
      winding := hwind
      cornerMem := hmem
      cornerAtlas := by
        intro v z hvz hv hf
        obtain ⟨i, m, hm, hiv, hz⟩ := hcov v z hvz hv hf
        refine ⟨⟨i, ⟨m, hm⟩⟩, ⟨hiv, hz⟩, ?_⟩
        rintro ⟨i', ⟨m', hm'⟩⟩ ⟨hiv', hz'⟩
        dsimp only at hiv' hz'
        obtain ⟨h1, h2⟩ := huniq i' i m' m hm' hm (hiv'.trans hiv.symm)
          (by rw [hiv', hz', hiv, hz])
        subst h1; subst h2; rfl
      positiveOut := fun i _ => by simpa using hmem i 0 (hk i).1
      positiveEnd := fun i => ⟨fun _ => (hk _).1, fun _ => (hk i).1⟩
      wireClosed := fun i h => absurd h (hk i).1.ne'
      wireInvolution := fun i h => absurd h (hk i).1.ne'
      budget := by rw [hsm]; exact hoff
      gaussBonnet := by
        rw [hsm, R230o.cycleParts_one_card]
        rw [R224.numCycles_one, Finset.sum_add_distrib] at hGB
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hGB
        linarith }
  refine ⟨d, t, S, rfl, fun i => ⟨(hk i).1, ?_⟩, fun a b => ?_⟩
  · -- no full corner
    show k i < _
    rcases lt_or_eq_of_le (hk i).2 with h | h
    · exact h
    exfalso
    have hdl : 3 ≤ (linkOf N.faces (t i)).length := (N.link _).1
    have hdart : Net.SuppEdge r (t i) (t (next i)) := by
      refine (R185.supp_symm r _ _).mp (hsupp _ _ ⟨Fin.rev (next i), hspf _, Or.inl ⟨rfl, ?_⟩⟩)
      show s (next (Fin.rev (next i))) = s (Fin.rev i)
      rw [R205.next_rev_next]
    have hd := R205.suppEdge_dir hr hdart
    have h0 := hmem i 0 (hk i).1
    have hlast := hmem i (k i - 1) (by have := (hk i).1; omega)
    have e : N.faceOf (t (next i)) (t i) =
        N.faceOf (t i) ((N.succAt (t i))^[k i - 1] (t (next i))) := by
      rw [← N.faceOf_succAt (R182.iterate_neighbour hd _), ← Function.iterate_succ_apply'
        (N.succAt (t i)), show (k i - 1).succ = k i by have := (hk i).1; omega, h,
        R206.link_period hd]
    exact hno _ _ hdart (by simpa using h0) (by rw [e]; exact hlast)
  · -- the darts of the piece
    rw [filter_rev_card, hA.1.2 b a]
    have hiff : R205.ContourDart N r (N.faces.toFinset \ R188.regionFaces N r g) b a ↔
        Net.SuppEdge r a b ∧ N.faceOf a b ∈ R188.regionFaces N r g := by
      constructor
      · rintro ⟨h1, h2⟩
        have h1' := (R185.supp_symm r _ _).mp h1
        have hf := (N.faceOf_spec (R205.suppEdge_dir hr h1')).1
        simp only [Finset.mem_sdiff, List.mem_toFinset, not_and, not_not] at h2
        exact ⟨h1', h2 hf⟩
      · rintro ⟨h1, h2⟩
        refine ⟨(R185.supp_symm r _ _).mp h1, ?_⟩
        simp only [Finset.mem_sdiff, List.mem_toFinset, not_and, not_not]
        exact fun _ => h2
    by_cases h : Net.SuppEdge r a b ∧ N.faceOf a b ∈ R188.regionFaces N r g
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

end Chambers.R231o
