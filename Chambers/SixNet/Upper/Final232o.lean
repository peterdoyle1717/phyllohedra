import Chambers.SixNet.Upper.Count232o

/-! Round 232, Opus seat: `SignedTourG`, PROVED (386(b)(5) with the round-231 mend). The tour of the other items
(`tours`) is spliced with the reversed tour of `L` at a vertex they share; the right sector of the old tour there
contains `L`'s corner (property (R)), and the turning adds (`arith_rev`). -/

namespace Chambers.R232o
open Classical Chambers.R229o Chambers.R230o Chambers.R231o
variable {n c : ℕ} {N : Net n}

/-- All the items of a good pair are connected (the proof of `R231o.itemsConnected`, which uses neither `SixNet`
nor `NoSuccess`). -/
theorem items_connected {r : Fin c → Fin n} {F : Finset (Tri n)} (hG : GoodPair N r F) :
    R229s.ConnectedItems r (R229s.items N r F) := by
  obtain ⟨⟨hrow, hpf, hFf, -, -⟩, hpc, hX, -⟩ := hG
  have hc : 0 < c := by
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
  let I := R229s.items N r F
  let Rel := fun a b => a ∈ I ∧ b ∈ I ∧ (R229s.itemBoundary r a ∩ R229s.itemBoundary r b).Nonempty
  have hsym : Symmetric fun a b : R229s.Item n =>
      (R229s.itemBoundary r a ∩ R229s.itemBoundary r b).Nonempty :=
    fun a b h => by simpa only [Finset.inter_comm] using h
  choose it hit hb1 hb2 using fun i => slot_item (F := F) hrow i (hpf i)
  let i0 : Fin c := ⟨0, hc⟩
  have chain : ∀ m (hm : m < c), Relation.ReflTransGen Rel (it i0) (it ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero => intro _; exact .refl
    | succ m ih =>
      intro hm
      have hn : next (⟨m, by omega⟩ : Fin c) = ⟨m + 1, hm⟩ := by ext; rw [next_val]; simp [hm]
      refine (ih (by omega)).tail ⟨hit _, hit _, r ⟨m + 1, hm⟩, Finset.mem_inter.mpr ⟨?_, hb1 _⟩⟩
      have := hb2 ⟨m, by omega⟩; rwa [hn] at this
  have toBase : ∀ a ∈ I, Relation.ReflTransGen Rel a (it i0) := by
    intro a ha
    obtain ⟨i, hi⟩ := item_on_row hrow hFf i0 (hpf i0) ha
    have h1 : Rel a (it i) := ⟨ha, hit i, r i, Finset.mem_inter.mpr ⟨hi, hb1 i⟩⟩
    exact (Relation.ReflTransGen.single h1).trans (connR_symm hsym (chain i.val i.isLt))
  obtain ⟨a0, ha0⟩ := (⟨it i0, hit i0⟩ : I.Nonempty)
  exact ⟨⟨a0, ha0⟩, fun a ha b hb => (toBase a ha).trans (connR_symm hsym (toBase b hb))⟩

theorem rev_prev {d : ℕ} (y : Fin d) : Fin.rev (R223.prev y) = next (Fin.rev y) := by
  have h := rev_next (R223.prev y)
  rw [R223.next_prev] at h
  rw [h, R223.next_prev]

theorem tri_rev {d : ℕ} (s : Fin d → Fin n) (k : Fin d) :
    tri (s ∘ Fin.rev) (Fin.rev k) = (s (next k), s k, s (R223.prev k)) := by
  simp only [tri, Function.comp_apply, rev_prev, rev_next, Fin.rev_rev]

/-- The reversed tour of a piece: its right sectors lie in the piece, and their inner spokes are off the support. -/
theorem rev_sector {r : Fin c → Fin n} {P : Finset (Tri n)} {d : ℕ} {s : Fin d → Fin n}
    (_hs : TourInv N r {(Sum.inl P : R229s.Item n)} s) (hL : LeftIn N r (Sum.inl P) s)
    (hne : ∀ j, s (R223.prev j) ≠ s (next j)) (k : Fin d) :
    cornerAt N (s ∘ Fin.rev) (Fin.rev k) = sec N (s k) (s (next k)) (s (R223.prev k)) ∧
    ∀ z, (s k, z) ∈ dirEdges N.faces → sec N (s k) (s (next k)) z < sec N (s k) (s (next k)) (s (R223.prev k)) →
      N.faceOf (s k) z ∈ P ∧ (0 < sec N (s k) (s (next k)) z → ¬ Net.SuppEdge r (s k) z) := by
  have e := tri_rev s k
  simp only [tri, Prod.mk.injEq] at e
  refine ⟨by simp only [cornerAt, rcorner, e.1, e.2.1, e.2.2, if_neg (hne k).symm], fun z hz hlt => ?_⟩
  obtain ⟨h1, h2⟩ := hL k z hz hlt
  exact ⟨(inPieces_single _ _).mp h1, h2⟩

theorem rev_inRS {r : Fin c → Fin n} {P : Finset (Tri n)} {d : ℕ} {s : Fin d → Fin n}
    (hs : TourInv N r {(Sum.inl P : R229s.Item n)} s) (hL : LeftIn N r (Sum.inl P) s)
    (hne : ∀ j, s (R223.prev j) ≠ s (next j)) (p : Fin d) (f : Tri n) (h : InRS N (s ∘ Fin.rev) p f) : f ∈ P := by
  obtain ⟨hc, hin⟩ := rev_sector hs hL hne (Fin.rev p)
  rw [Fin.rev_rev] at hc
  have e := tri_rev s (Fin.rev p)
  rw [Fin.rev_rev] at e
  simp only [tri, Prod.mk.injEq] at e
  obtain ⟨m, hm, rfl⟩ := h
  rw [hc] at hm
  have hed := nbr_next hs.row hs.mov (Fin.rev p)
  have hD : m < (linkOf N.faces (s (Fin.rev p))).length := lt_of_lt_of_le hm (sec_lt _ _ _).le
  rw [e.1, e.2.1]
  refine (hin _ (iter_edge hed m) ?_).1
  rw [sec_iter hed hD]; exact hm

/-- PROVED: `SignedTourG`. -/
theorem signedTourG : SignedTourG N := by
  intro h6 c r F hg hnf g hgF hconn hno
  have hr := hg.1.1
  have hm := hg.1.2.1
  have hcol := R231s.pair_colour_adj r F hg.1.2.2.2.1
  set L := R188.regionFaces N r g with hLdef
  set rest := restItems N r F g with hrest
  have hLI : (Sum.inl L : R229s.Item n) ∈ R229s.items N r F := piece_mem_items hgF
  have hrestI : ∀ it ∈ rest, it ∈ R229s.items N r F := fun it h => (Finset.mem_erase.mp h).2
  have hnn := Net.deficit_nonneg (N := N) h6
  -- the tour of the other items
  obtain ⟨a, u, hu⟩ := tours h6 hg hnf hno rest.card rest subset_rfl hconn rfl
  -- the tour of L
  have hgN := hg.1.2.2.1 g hgF
  have hLF : L ⊆ F := region_subset hg.1.2.2.2.1 hgF
  have hnoL : ∀ a b, Net.SuppEdge r a b → N.faceOf a b ∈ L → N.faceOf b a ∉ L := by
    intro a b hs h1 h2
    apply hnf a b hs (hLF h1) (hLF h2)
    rw [R194o.regionFaces_eq_of_mem r h1, R194o.regionFaces_eq_of_mem r h2]
  have hmassL : openMass N r L ≤ 6 := by
    have hsub : N.levelSet r (fun h => if h ∈ L then 1 else 0) 1 ⊆ N.regionVerts r g := by
      intro v hv
      simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨h, hh, hvh⟩ := N.exists_face_of_vertex v
      have := hv.2 h hh hvh
      have hhP : h ∈ L := by by_contra hc; simp [hc] at this
      exact R229s.mem_regionVerts_of_face r g h hhP hvh
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hnn v)
    unfold openMass
    linarith [hg.2.1 g hgF]
  obtain ⟨b, s, hs, hLs, hne, hTrev⟩ := piece_tour h6 hr hm hgN hnoL hmassL
  -- a vertex of L on another item
  obtain ⟨it0, hit0⟩ := hconn.1
  obtain ⟨a', b', ⟨-, hb', hR⟩, rfl, hbv⟩ :=
    exists_cross (P := fun x => x = (Sum.inl L : R229s.Item n))
      ((items_connected hg).2 _ hLI it0 (hrestI it0 hit0)) rfl
      (fun e => (Finset.mem_erase.mp hit0).1 e)
  have hb'rest : b' ∈ rest := Finset.mem_erase.mpr ⟨hbv, hb'⟩
  obtain ⟨x, hx⟩ := hR
  obtain ⟨hxL, hxb⟩ := Finset.mem_inter.mp hx
  obtain ⟨k, hk⟩ := (hs.verts x).mpr ⟨_, Finset.mem_singleton_self _, hxL⟩
  obtain ⟨k0, hk0⟩ := (hu.verts x).mpr ⟨b', hb'rest, hxb⟩
  -- the reversed tour of L
  have etri := tri_rev s k
  simp only [tri, Prod.mk.injEq] at etri
  obtain ⟨ep, ex, eq⟩ := etri
  have hrow' : N.IsRow (s ∘ Fin.rev) := by
    intro p
    have e := tri_rev s (Fin.rev p)
    rw [Fin.rev_rev] at e
    simp only [tri, Prod.mk.injEq] at e
    rw [e.2.1, e.2.2]
    exact Or.inr (nbr_prev hs.row hs.mov _)
  have hmov' : ∀ p, (s ∘ Fin.rev) p ≠ (s ∘ Fin.rev) (next p) := by
    intro p
    have e := tri_rev s (Fin.rev p)
    rw [Fin.rev_rev] at e
    simp only [tri, Prod.mk.injEq] at e
    rw [e.2.1, e.2.2]
    exact N.dirEdge_ne (nbr_prev hs.row hs.mov _)
  have hjx : (s ∘ Fin.rev) (Fin.rev k) = x := by rw [ex]; exact hk
  -- the first face of L's corner at x lies in a right sector of u
  have hed := nbr_next hs.row hs.mov k
  have hep := nbr_prev hs.row hs.mov k
  have hA0 : 0 < sec N (s k) (s (next k)) (s (R223.prev k)) := sec_pos hed hep (hne k).symm
  obtain ⟨hcA, hin⟩ := rev_sector hs hLs hne k
  have hf0L : N.faceOf (s k) (s (next k)) ∈ L := (hin _ hed (by rw [sec_self]; exact hA0)).1
  have hf0 := N.faceOf_spec hed
  have hnot : ¬ InPieces rest (N.faceOf (s k) (s (next k))) := by
    rintro ⟨P', hP', hf'⟩
    exact (Finset.mem_sdiff.mp (rest_piece_sub hcol hP' hf')).2 hf0L
  obtain ⟨i, hi, hS⟩ := hu.cover k0 _ hf0.1 (by rw [hk0, ← hk]; exact (Tri.mem_verts_of_mem_dirEdges hf0.2).1)
    hnot
  have hij : u i = (s ∘ Fin.rev) (Fin.rev k) := by rw [hi, hk0, hjx]
  have hux : u i = s k := by rw [hi, hk0, hk]
  -- the splice
  have hST := spliceTurn (N := N) u (s ∘ Fin.rev) i (Fin.rev k) hu.row hrow' hu.mov hmov' hij
  have ha2 := two_le_of_pausefree hu.mov i
  have hb2 := two_le_of_pausefree hmov' (Fin.rev k)
  set w := splice u (s ∘ Fin.rev) i (Fin.rev k) with hw
  -- the turning
  have hturn : turning N w = turning N u + turning N (s ∘ Fin.rev) := by
    have hT := hST.2.2.2
    rw [rsec_prev, rsec_prev, ← hij] at hT
    have hp := nbr_prev hu.row hu.mov i
    have hq := nbr_next hu.row hu.mov i
    rw [hux] at hp hq
    have hPp' : (s ∘ Fin.rev) (R223.prev (Fin.rev k)) = s (next k) := ep
    have hQq' : (s ∘ Fin.rev) (next (Fin.rev k)) = s (R223.prev k) := eq
    rw [hPp', hQq', hux] at hT
    obtain ⟨z, hz, hfz, hzlt⟩ := (inRS_iff hu.row hu.mov i _).mp hS
    rw [hux] at hz hfz hzlt
    have hz0 : z = s (next k) := faceOf_inj hz hed hfz
    rw [hz0] at hzlt
    have hcorner : cornerAt N u i = rcorner N (s k) (u (R223.prev i)) (u (next i)) := by
      simp only [cornerAt, hux]
    rw [hcorner] at hzlt
    have hR : (N.nbrPos (s k) (u (R223.prev i)) = N.nbrPos (s k) (u (next i)) ∧
        rcorner N (s k) (u (R223.prev i)) (u (next i)) = (linkOf N.faces (s k)).length) ∨
        (N.nbrPos (s k) (u (R223.prev i)) ≠ N.nbrPos (s k) (u (next i)) ∧
        rcorner N (s k) (u (R223.prev i)) (u (next i)) =
          secN (linkOf N.faces (s k)).length (N.nbrPos (s k) (u (R223.prev i))) (N.nbrPos (s k) (u (next i)))) := by
      rw [rcorner_eq hp hq]; split_ifs with h
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr ⟨h, rfl⟩
    have hdp : Net.SuppEdge r (s k) (u (R223.prev i)) := by
      obtain ⟨it, hit, hd⟩ := hu.dart_mem (R223.prev i)
      rw [R223.next_prev, hux] at hd
      exact (R185.supp_symm r _ _).mp (dart_supp (hrestI it hit) hd)
    have hdq : Net.SuppEdge r (s k) (u (next i)) := by
      obtain ⟨it, hit, hd⟩ := hu.dart_mem i
      rw [hux] at hd
      exact dart_supp (hrestI it hit) hd
    have harith := arith_rev (Z0 := N.nbrPos (s k) (s (next k))) (N.nbrPos_lt hp) (N.nbrPos_lt hq)
      (N.nbrPos_lt hep) (N.nbrPos_lt hed) (N.nbrPos_lt hed) hR (sec_eq_secN hed hep)
      hA0 (by rw [← sec_eq_secN hed hed, sec_self]; exact hA0) (by rw [← sec_eq_secN hp hed]; exact hzlt)
      (by
        rw [← sec_eq_secN hed hp]
        rintro ⟨h1, h2⟩
        exact (hin _ hp h2).2 h1 hdp)
      (by
        rw [← sec_eq_secN hed hq]
        rintro ⟨h1, h2⟩
        exact (hin _ hq h2).2 h1 hdq)
    rw [← rcorner_eq hp hep, ← rcorner_eq hed hq] at harith
    have hA : rcorner N (s k) (s (next k)) (s (R223.prev k)) = sec N (s k) (s (next k)) (s (R223.prev k)) := by
      unfold rcorner; rw [if_neg (hne k).symm]
    rw [hA] at hT
    have harith' : (rcorner N (s k) (u (R223.prev i)) (s (R223.prev k)) : ℤ) +
        (rcorner N (s k) (s (next k)) (u (next i)) : ℤ) =
        (rcorner N (s k) (u (R223.prev i)) (u (next i)) : ℤ) +
          (sec N (s k) (s (next k)) (s (R223.prev k)) : ℤ) := by exact_mod_cast harith
    linarith
  -- the conclusion
  have hvis := visits_splice u (s ∘ Fin.rev) i (Fin.rev k) hij ha2 hb2
  have hcl_u : ∀ v, (∃ m, u m = v) → v ∈ R229s.closedItems rest := by
    rintro v ⟨m, rfl⟩
    obtain ⟨it, hit, hv⟩ := (hu.verts _).mp ⟨m, rfl⟩
    exact mem_closedItems hit (Finset.mem_inter.mp hv).1
  have hitems : R229s.items N r F = insert (Sum.inl L) rest := (Finset.insert_erase hLI).symm
  have hsum : ∀ G : Fin n → Fin n → ℤ, dSum r G = dSum u G + iSum N r (Sum.inl L) G := by
    intro G
    have hLr : (Sum.inl L : R229s.Item n) ∉ rest := Finset.notMem_erase _ _
    rw [← items_dsum hg.1 G, hitems, Finset.sum_insert hLr, hu.darts G]; ring
  have hsL : ∀ G : Fin n → Fin n → ℤ, dSum s G = iSum N r (Sum.inl L) G := by
    intro G; rw [hs.darts G, Finset.sum_singleton]
  have hrevsum : ∀ G : Fin n → Fin n → ℤ, dSum (s ∘ Fin.rev) G = dSum s (fun x y => G y x) := by
    intro G
    unfold dSum
    simp only [Function.comp_apply, rev_next]
    rw [show (∑ k : Fin b, G (s (Fin.rev k)) (s (R223.prev (Fin.rev k)))) = ∑ k, G (s k) (s (R223.prev k)) from
      Fintype.sum_equiv Fin.revPerm _ _ (fun k => rfl)]
    rw [← SixNetLower.sum_next (fun k => G (s k) (s (R223.prev k)))]
    simp only [R223.prev_next]
  refine ⟨a + b, w, hST.1, hST.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · -- the length
    have hlen : ∀ {d : ℕ} (v : Fin d → Fin n), (∀ m, v m ≠ v (next m)) → Net.rowLen v = d := by
      intro d v hv
      unfold Net.rowLen
      rw [Finset.filter_true_of_mem (fun m _ => hv m), Finset.card_univ, Fintype.card_fin]
    rw [hlen w hST.2.1, hlen r hm]
    have h1 := hsum (fun _ _ => 1)
    have h2 := hsL (fun _ _ => 1)
    unfold dSum at h1 h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1 h2
    have : ((c : ℕ) : ℤ) = (a : ℤ) + (b : ℤ) := by rw [h1, h2]
    omega
  · -- the winding
    intro e
    obtain ⟨e1, e2⟩ := e
    have hu' := hsum (fun x y => edgeVec x y (e1, e2))
    have hc := piece_current hr g e1 e2
    have hrw : (∑ f ∈ N.faces.toFinset, (if f ∈ F then (1 : ℤ) else 0) * f.bdry (e1, e2)) =
        dSum r (fun x y => edgeVec x y (e1, e2)) := hg.1.2.2.2.1 (e1, e2)
    have ht'c := hrevsum (fun x y => edgeVec x y (e1, e2))
    rw [hsL] at ht'c
    have hneg : iSum N r (Sum.inl L) (fun x y => edgeVec y x (e1, e2)) =
        - iSum N r (Sum.inl L) (fun x y => edgeVec x y (e1, e2)) := by
      unfold iSum; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [edgeVec]; ring
    rw [hneg] at ht'c
    rw [hST.2.2.1]
    change _ = dSum u (fun x y => edgeVec x y (e1, e2)) + dSum (s ∘ Fin.rev) (fun x y => edgeVec x y (e1, e2))
    rw [ht'c]
    have hQ : ∀ f, signedQ F L f * f.bdry (e1, e2) = (if f ∈ F then (1 : ℤ) else 0) * f.bdry (e1, e2) -
        2 * ((if f ∈ L then (1 : ℤ) else 0) * f.bdry (e1, e2)) := by
      intro f
      unfold signedQ
      by_cases h1 : f ∈ L
      · simp [h1, hLF h1]; ring
      · by_cases h2 : f ∈ F <;> simp [h1, h2]
    rw [Finset.sum_congr rfl fun f _ => hQ f, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hc, hrw, hu']
    ring
  · -- the vertices
    intro v
    rw [hvis]
    have ht'v : (∃ m, (s ∘ Fin.rev) m = v) ↔ ∃ m, s m = v :=
      ⟨fun ⟨m, h⟩ => ⟨_, h⟩, fun ⟨m, h⟩ => ⟨Fin.rev m, by simp [h]⟩⟩
    rw [ht'v, hu.verts, hs.verts]
    constructor
    · rintro (⟨it, -, hv⟩ | ⟨it, -, hv⟩)
      · obtain ⟨m, -, hm'⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).2; exact ⟨m, hm'⟩
      · obtain ⟨m, -, hm'⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).2; exact ⟨m, hm'⟩
    · rintro ⟨m, rfl⟩
      obtain ⟨it, hit, hv⟩ := row_vertex_item (F := F) hr hm m
      have hb : r m ∈ R229s.itemBoundary r it :=
        Finset.mem_inter.mpr ⟨hv, Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩⟩
      rw [hitems] at hit
      rcases Finset.mem_insert.mp hit with rfl | h
      · exact Or.inr ⟨_, Finset.mem_singleton_self _, hb⟩
      · exact Or.inl ⟨it, h, hb⟩
  · -- the fans at vertices on no other item
    intro p τ hτ hoff
    have key : ∀ m f, w m ∉ R229s.closedItems rest → InRS N w m f → f ∈ L := by
      intro m f hm' hf
      rcases splice_tri_cases u (s ∘ Fin.rev) i (Fin.rev k) hij ha2 hb2 m with ⟨q, -, e⟩ | ⟨q, -, e⟩ | e | e
      · exact absurd (hcl_u _ ⟨q, (congrArg (fun y => y.2.1) e).symm⟩) hm'
      · exact rev_inRS hs hLs hne q f ((inRS_tri e f).mp hf)
      · exact absurd (hcl_u _ ⟨i, (congrArg (fun y => y.2.1) e).symm⟩) hm'
      · exact absurd (hcl_u _ ⟨i, by rw [hij]; exact (congrArg (fun y => y.2.1) e).symm⟩) hm'
    refine key (next p) _ hoff ⟨τ, ?_, ?_⟩
    · rw [← rsec_eq_corner]; exact hτ
    · rw [R223.prev_next]; rfl
  · -- the turning
    rw [hturn]
    have h1 := hu.turn
    linarith
end Chambers.R232o
