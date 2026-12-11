import Chambers.SixNet.Upper.Assembly230o
import Chambers.SixNet.Upper.Final232o

/-! Round 232, Opus seat: `SignedStrip`, PROVED by 387(b)(2). Level 0 needs no case split: it misses `F°` (all of
whose vertices keep level `±1` or lie on the new row), and `D(F°) ≥ 7`, so it carries at most `12 - 7 = 5`. Levels
`≥ 1` lie in `Cl(rest)`; levels `≤ -1` in `L`'s closure. A one-face right sector would give a shorter balanced row
(`shortcut_row`); the strip's released vertices are handled by `sweepAtRelease` and the fan hypothesis. -/

namespace Chambers.R232o
open Classical Chambers.R229o Chambers.R230o Chambers.R231o
variable {n c : ℕ} {N : Net n}

/-- The shortcut row: slot `next i` takes the vertex of slot `i`; the chain changes by `ε ∂F₀`. (The construction
of `R229o.shortcut`, without its balance.) -/
theorem shortcut_row {w : Fin c → Fin n} (hw : N.IsRow w) (hm : ∀ i, w i ≠ w (next i)) (i : Fin c)
    (hab : N.Near (w i) (w (next (next i)))) (F0 : Tri n) (hFf : F0 ∈ N.faces) (ε : ℤ)
    (hch : ∀ e, edgeVec (w i) (w (next (next i))) e - edgeVec (w i) (w (next i)) e -
      edgeVec (w (next i)) (w (next (next i))) e = ε * F0.bdry e)
    {Q : Tri n → ℤ} (hQ : N.IsWinding w Q) :
    N.IsRow (Function.update w (next i) (w i)) ∧
      N.IsWinding (Function.update w (next i) (w i)) (fun f => Q f + ε * if f = F0 then 1 else 0) ∧
      Net.rowLen (Function.update w (next i) (w i)) < Net.rowLen w ∧
      (∀ t, t ≠ next i → Function.update w (next i) (w i) t = w t) := by
  set j := next i with hj
  set w' := Function.update w j (w i) with hw'
  have hij : i ≠ j := fun h => hm i (by rw [← hj, ← h])
  have hjj : next j ≠ j := fun h => hm j (by rw [h])
  have hw'i : w' i = w i := Function.update_of_ne hij _ _
  have hw'j : w' j = w i := Function.update_self _ _ _
  have hw'nj : w' (next j) = w (next j) := Function.update_of_ne hjj _ _
  have hother : ∀ t, t ≠ i → t ≠ j → w' t = w t ∧ w' (next t) = w (next t) := by
    intro t hti htj
    refine ⟨Function.update_of_ne htj _ _, Function.update_of_ne ?_ _ _⟩
    intro h
    exact hti (SixNetLower.next_injective h)
  have hpt : ∀ e t, edgeVec (w' t) (w' (next t)) e = edgeVec (w t) (w (next t)) e +
      ((if t = i then -edgeVec (w i) (w j) e else 0) +
        (if t = j then edgeVec (w i) (w (next j)) e - edgeVec (w j) (w (next j)) e else 0)) := by
    intro e t
    by_cases hti : t = i
    · subst hti
      rw [if_pos rfl, if_neg hij, ← hj, hw'i, hw'j, SixNetLower.edgeVec_self]
      ring
    by_cases htj : t = j
    · subst htj
      rw [if_neg hti, if_pos rfl, hw'j, hw'nj]
      ring
    rw [if_neg hti, if_neg htj, (hother t hti htj).1, (hother t hti htj).2]
    ring
  have hchain : ∀ e, Net.walkChain w' e = Net.walkChain w e + ε * F0.bdry e := by
    intro e
    unfold Net.walkChain
    rw [Finset.sum_congr rfl (fun t _ => hpt e t), Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), ← hch e]
    ring
  have hQ' : N.IsWinding w' (fun f => Q f + ε * if f = F0 then 1 else 0) := by
    intro e
    simp only [add_mul, Finset.sum_add_distrib, hQ e, hchain e, mul_assoc, ← Finset.mul_sum, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', if_pos (List.mem_toFinset.mpr hFf)]
  have hrow : N.IsRow w' := by
    intro t
    by_cases hti : t = i
    · subst hti; rw [← hj, hw'i, hw'j]; exact Or.inl rfl
    by_cases htj : t = j
    · subst htj; rw [hw'j, hw'nj]; exact hab
    rw [(hother t hti htj).1, (hother t hti htj).2]
    exact hw t
  refine ⟨hrow, hQ', ?_, fun t ht => Function.update_of_ne ht _ _⟩
  have hlen : Net.rowLen w = c := by
    unfold Net.rowLen
    rw [Finset.filter_true_of_mem (fun t _ => hm t), Finset.card_univ, Fintype.card_fin]
  rw [hlen]
  unfold Net.rowLen
  have hsub : (Finset.univ.filter fun t => w' t ≠ w' (next t)) ⊆ Finset.univ.erase i := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    rintro rfl
    exact ht (by rw [← hj, hw'i, hw'j])
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
  have : 0 < c := Fin.pos i
  omega

section
variable {r : Fin c → Fin n} {F : Finset (Tri n)} {g : Tri n}

theorem signedQ_cases (_hLF : R188.regionFaces N r g ⊆ F) (f : Tri n) :
    (signedQ F (R188.regionFaces N r g) f = 1 ∧ f ∈ F \ R188.regionFaces N r g) ∨
    (signedQ F (R188.regionFaces N r g) f = 0 ∧ f ∉ F) ∨
    (signedQ F (R188.regionFaces N r g) f = -1 ∧ f ∈ R188.regionFaces N r g) := by
  unfold signedQ
  by_cases hL : f ∈ R188.regionFaces N r g
  · right; right; simp [hL]
  · by_cases hF : f ∈ F
    · left; simp [hL, hF]
    · right; left; simp [hL, hF]

theorem off_Fo_le (h6 : N.SixNet) (hF7 : 7 ≤ openMass N r F) {S : Finset (Fin n)}
    (hS : ∀ v ∈ S, v ∉ N.levelSet r (fun f => if f ∈ F then 1 else 0) 1) : ∑ v ∈ S, N.deficit v ≤ 5 := by
  have hnn := Net.deficit_nonneg (N := N) h6
  have hd : Disjoint S (N.levelSet r (fun f => if f ∈ F then 1 else 0) 1) :=
    Finset.disjoint_left.mpr fun v hv => hS v hv
  have h1 := Finset.sum_union hd (f := N.deficit)
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (S ∪ N.levelSet r (fun f => if f ∈ F then 1 else 0) 1)) (fun v _ _ => hnn v)
  rw [N.sum_deficit] at h2
  unfold openMass at hF7
  linarith

theorem rest_cl (hg : GoodPair N r F) {h : Tri n} (hh : h ∈ F \ R188.regionFaces N r g) {v : Fin n}
    (hv : v ∈ h.verts) : v ∈ R229s.closedItems (restItems N r F g) := by
  obtain ⟨hF, hL⟩ := Finset.mem_sdiff.mp hh
  have hhN := hg.1.2.2.1 h hF
  refine mem_closedItems (it := Sum.inl (R188.regionFaces N r h)) (Finset.mem_erase.mpr ⟨fun e => hL ?_,
    piece_mem_items hF⟩) (piece_verts (mem_regionFaces_self hhN) hv)
  rw [← Sum.inl.inj e]; exact mem_regionFaces_self hhN

theorem not_allL (hg : GoodPair N r F) (hnf : NoFBridge N r F) (hgF : g ∈ F) {v : Fin n} (hv : ∃ i, r i = v)
    (hall : ∀ f ∈ N.faces, v ∈ f.verts → f ∈ R188.regionFaces N r g) : False := by
  obtain ⟨i, rfl⟩ := hv
  have hs : Net.SuppEdge r (r i) (r (next i)) := ⟨i, hg.1.2.1 i, Or.inl ⟨rfl, rfl⟩⟩
  have hd := R205.suppEdge_dir hg.1.1 hs
  have h1 := N.faceOf_spec hd
  have h2 := N.faceOf_spec (N.dirEdges_symm _ hd)
  have a1 := hall _ h1.1 (Tri.mem_verts_of_mem_dirEdges h1.2).1
  have a2 := hall _ h2.1 (Tri.mem_verts_of_mem_dirEdges h2.2).2
  have hLF : R188.regionFaces N r g ⊆ F := region_subset hg.1.2.2.2.1 hgF
  apply hnf _ _ hs (hLF a1) (hLF a2)
  rw [R194o.regionFaces_eq_of_mem r a1, R194o.regionFaces_eq_of_mem r a2]

/-- The old levels: a vertex all of whose faces have signed winding `ℓ`. -/
theorem lev (hg : GoodPair N r F) (hgF : g ∈ F) {v : Fin n} {ℓ : ℤ}
    (hv : ∀ f ∈ N.faces, v ∈ f.verts → signedQ F (R188.regionFaces N r g) f = ℓ) :
    (1 ≤ ℓ → v ∈ R229s.closedItems (restItems N r F g)) ∧ (ℓ ≤ -1 → v ∈ N.regionVerts r g) ∧
      (ℓ = 0 → v ∉ N.levelSet r (fun f => if f ∈ F then 1 else 0) 1) := by
  have hLF : R188.regionFaces N r g ⊆ F := region_subset hg.1.2.2.2.1 hgF
  obtain ⟨h, hh, hvh⟩ := N.exists_face_of_vertex v
  have hq := hv h hh hvh
  refine ⟨fun hl => ?_, fun hl => ?_, fun hl hFo => ?_⟩
  · rcases signedQ_cases hLF h with ⟨e, hm⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> try omega
    exact rest_cl hg hm hvh
  · rcases signedQ_cases hLF h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, hm⟩ <;> try omega
    exact R229s.mem_regionVerts_of_face r g h hm hvh
  · simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hFo
    have := hFo.2 h hh hvh
    rcases signedQ_cases hLF h with ⟨e, hm⟩ | ⟨e, hm⟩ | ⟨e, -⟩ <;> try omega
    simp [hm] at this

end

/-- PROVED: `SignedStrip`. -/
theorem signedStrip : SignedStrip N := by
  intro h6 c r F hg hnf g hgF _ hrest5 hF7 d w hb hl hm hQ hvw hfan
  have hLF : (R188.regionFaces N r g) ⊆ F := region_subset hg.1.2.2.2.1 hgF
  have hL5 := hg.2.1 g hgF
  have hnn := Net.deficit_nonneg (N := N) h6
  -- vertices of `w` are on `r`, hence off `F°`
  have hnotFo : ∀ v, (∃ i, w i = v) → v ∉ N.levelSet r (fun f => if f ∈ F then 1 else 0) 1 := by
    intro v hv hFo
    simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hFo
    obtain ⟨i, hi⟩ := (hvw v).mp hv
    exact hFo.1 i hi
  have hE := edge_of_moving hb.1 hm
  -- every right sector has at least two faces
  have h2 : ∀ i, 2 ≤ rsec N w i := by
    intro i
    by_contra hlt
    have hxa : (w (next i), w i) ∈ dirEdges N.faces := N.dirEdges_symm _ (hE i)
    have hxb : (w (next i), w (next (next i))) ∈ dirEdges N.faces := hE (next i)
    have hU : w i ≠ w (next (next i)) := by
      intro h
      have : rsec N w i = (linkOf N.faces (w (next i))).length := by unfold rsec; rw [if_pos h]
      have := (N.link (w (next i))).1
      omega
    have hsec1 : sec N (w (next i)) (w i) (w (next (next i))) = 1 := by
      have h1 := sec_pos hxa hxb hU
      have : rsec N w i = sec N (w (next i)) (w i) (w (next (next i))) := by unfold rsec; rw [if_neg hU]
      omega
    have hs : N.succAt (w (next i)) (w i) = w (next (next i)) := by
      have := iter_sec hxa hxb; rwa [hsec1] at this
    have hf0N := (N.faceOf_spec hxa).1
    have hch : ∀ e, edgeVec (w i) (w (next (next i))) e - edgeVec (w i) (w (next i)) e -
        edgeVec (w (next i)) (w (next (next i))) e = 1 * (N.faceOf (w (next i)) (w i)).bdry e := by
      intro e
      rw [bdry_faceOf hxa, hs, SixNetLower.edgeVec_swap (w i) (w (next i)),
        SixNetLower.edgeVec_swap (w (next i)) (w (next (next i)))]
      ring
    obtain ⟨hrow', hQ', hlen', hsame⟩ := shortcut_row hb.1 hm i (Or.inr (hs ▸ succAt_edge hxa)) (N.faceOf (w (next i)) (w i)) hf0N 1 hch hQ
    set w' := Function.update w (next i) (w i)
    have hi_ne : i ≠ next i := fun h => hm i (by rw [← h])
    have hnn_ne : next (next i) ≠ next i := fun h => hm (next i) (by rw [h])
    -- the faces at `(w (next i))` other than `(N.faceOf (w (next i)) (w i))`
    have hh1 := N.faceOf_spec hxb
    have hh1ne : N.faceOf (w (next i)) (w (next (next i))) ≠ (N.faceOf (w (next i)) (w i)) := fun e => hU (faceOf_inj hxa hxb e.symm)
    have hbal' : N.Balanced w' := by
      refine ⟨hrow', _, hQ', fun ℓ => ?_⟩
      -- a vertex of the new level set: either off `w`, with its old level, or `(w (next i))`
      have hmem : ∀ v ∈ N.levelSet w' (fun f => signedQ F (R188.regionFaces N r g) f + 1 * if f = (N.faceOf (w (next i)) (w i)) then 1 else 0) ℓ,
          (v ≠ (w (next i)) ∧ ∀ f ∈ N.faces, v ∈ f.verts → signedQ F (R188.regionFaces N r g) f = ℓ) ∨
          (v = (w (next i)) ∧ signedQ F (R188.regionFaces N r g) (N.faceOf (w (next i)) (w (next (next i)))) = ℓ ∧ signedQ F (R188.regionFaces N r g) (N.faceOf (w (next i)) (w i)) + 1 = ℓ) := by
        intro v hv
        simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        obtain ⟨hoff, hall⟩ := hv
        by_cases hvx : v = (w (next i))
        · subst hvx
          refine Or.inr ⟨rfl, ?_, ?_⟩
          · have := hall _ hh1.1 (Tri.mem_verts_of_mem_dirEdges hh1.2).1
            simpa [hh1ne] using this
          · have := hall (N.faceOf (w (next i)) (w i)) hf0N (Tri.mem_verts_of_mem_dirEdges (N.faceOf_spec hxa).2).1
            rw [if_pos rfl, one_mul] at this; exact this
        · refine Or.inl ⟨hvx, fun f hf hvf => ?_⟩
          have := hall f hf hvf
          by_cases hff : f = (N.faceOf (w (next i)) (w i))
          · exfalso
            rw [hff] at hvf
            rcases mem_verts_faceOf hxa hvf with h | h | h
            · exact hvx h
            · exact hoff i (by rw [hsame i hi_ne]; exact h.symm)
            · rw [hs] at h; exact hoff (next (next i)) (by rw [hsame _ hnn_ne]; exact h.symm)
          · simpa [hff] using this
      rcases lt_trichotomy ℓ 0 with hneg | hz | hpos
      · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := N.regionVerts r g) ?_
          (fun v _ _ => hnn v)) (by linarith)
        intro v hv
        rcases hmem v hv with ⟨-, hall⟩ | ⟨-, -, hq⟩
        · exact (lev hg hgF hall).2.1 (by omega)
        · exfalso
          rcases signedQ_cases hLF (N.faceOf (w (next i)) (w i)) with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> omega
      · subst hz
        refine le_trans (off_Fo_le h6 hF7 fun v hv => ?_) (by norm_num)
        rcases hmem v hv with ⟨-, hall⟩ | ⟨rfl, -, -⟩
        · exact (lev hg hgF hall).2.2 rfl
        · exact hnotFo _ ⟨next i, rfl⟩
      · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (t := R229s.closedItems (restItems N r F g)) ?_ (fun v _ _ => hnn v)) (by linarith)
        intro v hv
        rcases hmem v hv with ⟨-, hall⟩ | ⟨rfl, hq, -⟩
        · exact (lev hg hgF hall).1 (by omega)
        · rcases signedQ_cases hLF (N.faceOf (w (next i)) (w (next (next i)))) with ⟨e, hm'⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;>
            try omega
          exact rest_cl hg hm' (Tri.mem_verts_of_mem_dirEdges hh1.2).1
    have h1 := R180.balLen_le_rowLen hbal'
    rw [← hl] at h1
    exact absurd (ENat.coe_le_coe.mp h1) (not_le.mpr hlen')
  -- the strip
  have hF := fans_rsec h6 hb.1 hm h2
  refine ⟨h2, strip_isRow hF, _, strip_winding hF hQ, fun ℓ => ?_⟩
  have hmem : ∀ v ∈ N.levelSet (strip N w (rsec N w)) (fun f => signedQ F (R188.regionFaces N r g) f + sweep N w (rsec N w) f) ℓ,
      ((∀ i, w i ≠ v) ∧ ∀ f ∈ N.faces, v ∈ f.verts → signedQ F (R188.regionFaces N r g) f = ℓ) ∨
      ((∃ i, w i = v) ∧ (∀ t, strip N w (rsec N w) t ≠ v) ∧
        ∀ f ∈ N.faces, v ∈ f.verts → signedQ F (R188.regionFaces N r g) f + sweep N w (rsec N w) f = ℓ) := by
    intro v hv
    simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hoff, hall⟩ := hv
    by_cases hvw' : ∃ i, w i = v
    · exact Or.inr ⟨hvw', hoff, hall⟩
    · simp only [not_exists] at hvw'
      refine Or.inl ⟨hvw', fun f hf hvf => ?_⟩
      have := hall f hf hvf
      have hs0 : sweep N w (rsec N w) f = 0 := by
        by_contra hne
        rcases sweep_support hF hne v hvf with ⟨i, hi⟩ | ⟨t, ht⟩
        · exact hvw' i hi
        · exact hoff t ht
      rw [hs0, add_zero] at this; exact this
  rcases lt_trichotomy ℓ 0 with hneg | hz | hpos
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := N.regionVerts r g) ?_
      (fun v _ _ => hnn v)) (by linarith)
    intro v hv
    rcases hmem v hv with ⟨-, hall⟩ | ⟨hon, -, hall⟩
    · exact (lev hg hgF hall).2.1 (by omega)
    · exfalso
      obtain ⟨i, hi⟩ := hon
      refine not_allL hg hnf hgF ((hvw v).mp ⟨i, hi⟩) fun f hf hvf => ?_
      have := hall f hf hvf
      have := sweep_nonneg (N := N) w (rsec N w) f
      rcases signedQ_cases hLF f with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, hm'⟩
      · omega
      · omega
      · exact hm'
  · subst hz
    refine le_trans (off_Fo_le h6 hF7 fun v hv => ?_) (by norm_num)
    rcases hmem v hv with ⟨-, hall⟩ | ⟨hon, -, -⟩
    · exact (lev hg hgF hall).2.2 rfl
    · exact hnotFo _ hon
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (t := R229s.closedItems (restItems N r F g)) ?_ (fun v _ _ => hnn v)) (by linarith)
    intro v hv
    rcases hmem v hv with ⟨-, hall⟩ | ⟨hon, hoffs, hall⟩
    · exact (lev hg hgF hall).1 (by omega)
    · by_contra hcl
      -- a face of `X` at `v`
      have hX : ∃ h ∈ N.faces, v ∈ h.verts ∧ h ∉ F := by
        by_contra hno
        simp only [not_exists, not_and, not_not] at hno
        refine not_allL hg hnf hgF ((hvw v).mp hon) fun f hf hvf => ?_
        by_contra hfL
        exact hcl (rest_cl hg (Finset.mem_sdiff.mpr ⟨hno f hf hvf, hfL⟩) hvf)
      obtain ⟨h, hh, hvh, hhF⟩ := hX
      have hsw := sweepAtRelease (N := N) w (rsec N w) hF v hon hoffs h hh hvh
      have hs0 : sweep N w (rsec N w) h = 0 := by
        rw [hsw]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun m hm' => ?_
        rw [if_neg]
        rintro ⟨hwi, rfl⟩
        have := hfan i m (Finset.mem_range.mp hm') (by rw [hwi]; exact hcl)
        rw [hwi] at this
        exact hhF (hLF this)
      have := hall h hh hvh
      rw [hs0, add_zero] at this
      rcases signedQ_cases hLF h with ⟨-, hm1⟩ | ⟨e, -⟩ | ⟨-, hm3⟩
      · exact hhF (Finset.mem_sdiff.mp hm1).1
      · omega
      · exact hhF (hLF hm3)

end Chambers.R232o
