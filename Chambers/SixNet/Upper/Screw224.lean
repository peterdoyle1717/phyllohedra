import Chambers.SixNet.Upper.NoChord224
import Chambers.SixNet.Upper.Screw184

namespace Chambers.R224
open PC Classical
open R223 (prev next_prev prev_next firstSpoke secondSpoke)
variable {n d : ℕ} {N : Net n} {s : Fin d → Fin n} {G : Finset (Tri n)}
  {σ : Equiv.Perm (Fin d)} {k : Fin d → ℕ}

theorem state_corner_unique (H : R223o.SectorState N s G σ k)
    (i j : Fin d) (a b : ℕ) (ha : a < k i) (hb : b < k j)
    (hv : s i = s j)
    (hf : N.faceOf (s i) ((N.succAt (s i))^[a] (s (next i))) =
      N.faceOf (s j) ((N.succAt (s j))^[b] (s (next j)))) : i = j ∧ a = b := by
  have he (l : Fin d) := R223o.dart_mem (state_row H) (state_moving H) l
  have hz : (N.succAt (s i))^[a] (s (next i)) = (N.succAt (s j))^[b] (s (next j)) := by
    apply R222.face_spoke_injective (s i) _ _ (R182.iterate_neighbour (he i) a)
      (by simpa only [hv] using R182.iterate_neighbour (he j) b)
    simpa only [hv] using hf
  exact H.2.2.2.2.2.2.1 i j a b ha hb hv hz

theorem state_three (H : R223o.SectorState N s G σ k) (hσ : σ = 1) (hk : ∀ i, k i = 3) :
    R182.ThreeSector N s := by
  intro i
  simpa only [hk,hσ,Equiv.Perm.one_apply,prev_next] using state_endpoint H (next i)

/-- No injectivity of the old row and no lower bound of three slots is used. -/
theorem screw_strip_nodup (H : R223o.SectorState N s G σ k)
    (hσ : σ = 1) (hk : ∀ i, k i = 3) :
    ((stepTris s (R182.screwRow N s) (fun _ => false)).map Tri.verts).Nodup := by
  let W := R182.screwRow N s
  let x : Fin d → Bool → Tri n := fun i b =>
    if b then (s i,W (next i),W i) else (s i,s (next i),W (next i))
  let f : Fin d → Bool → Tri n := fun i b =>
    if b then N.faceOf (s i) (firstSpoke N s i) else N.faceOf (s i) (s (next i))
  have he (i : Fin d) := R223o.dart_mem (state_row H) (state_moving H) i
  have hW (i j : Fin d) : W i ≠ s j := by
    exact (no_chord H hσ hk i j).2
  have hm (i : Fin d) (b : Bool) : faceMatch (x i b) (f i b) = 1 := by
    cases b <;> dsimp only [x,f] <;>
      rw [show W (next i) = firstSpoke N s i from (three_compat H hσ hk i).symm]
    · exact R182.link_face_match (he i)
    · exact R182.link_face_match (N.succAt_mem (he i))
  have hf (i : Fin d) (b : Bool) : f i b ∈ N.faces := by
    cases b
    · exact (N.faceOf_spec (he i)).1
    · exact (N.faceOf_spec (N.succAt_mem (he i))).1
  have hface (i j : Fin d) (b e : Bool) (hh : (x i b).verts = (x j e).verts) : f i b = f j e := by
    apply N.face_eq_of_verts (hf i b) (hf j e)
    exact (Tri.verts_of_faceMatch (by rw [hm]; norm_num)).symm.trans
      (hh.trans (Tri.verts_of_faceMatch (by rw [hm]; norm_num)))
  have hv (i j : Fin d) (b : Bool) : s j ∈ (x i b).verts ↔
      if b then s j = s i else s j = s i ∨ s j = s (next i) := by
    cases b <;> simp [x,Tri.verts,Ne.symm (hW i j),Ne.symm (hW (next i) j)]
  have hinj : ∀ i b j e, (x i b).verts = (x j e).verts → i=j ∧ b=e := by
    intro i b j e hh
    have hmem (l : Fin d) : s l ∈ (x i b).verts ↔ s l ∈ (x j e).verts := by rw [hh]
    simp only [hv] at hmem
    have hfeq := hface i j b e hh
    cases b <;> cases e <;> simp only [Bool.false_eq_true,if_false,if_true] at hmem hfeq ⊢
    · have hai := (hmem i).mp (Or.inl rfl)
      rcases hai with hai | hai
      · refine ⟨(state_corner_unique H i j 0 0 (by rw [hk]; omega) (by rw [hk]; omega) hai ?_).1,True.intro⟩
        exact hfeq
      · have haj : s (next i) = s j := by
          rcases (hmem (next i)).mp (Or.inr rfl) with ha | ha
          · exact ha
          · exact False.elim ((state_moving H i) (hai.trans ha.symm))
        have hrev : (s (next i),s i) ∈ (f i false).dirEdges := by
          rw [hfeq]
          simpa only [f,haj,hai] using (N.faceOf_spec (he j)).2
        exact False.elim (Tri.not_mem_swap (N.distinct _ (hf i false)) (N.faceOf_spec (he i)).2 hrev)
    · have h1 := (hmem i).mp (Or.inl rfl)
      have h2 := (hmem (next i)).mp (Or.inr rfl)
      exact False.elim ((state_moving H i) (h1.trans h2.symm))
    · have h1 := (hmem j).mpr (Or.inl rfl)
      have h2 := (hmem (next j)).mpr (Or.inr rfl)
      exact False.elim ((state_moving H j) (h1.trans h2.symm))
    · have hai := (hmem i).mp rfl
      refine ⟨(state_corner_unique H i j 1 1 (by rw [hk]; omega) (by rw [hk]; omega) hai ?_).1,True.intro⟩
      exact hfeq
  change (((List.finRange d).flatMap fun i => [x i false,x i true]).map Tri.verts).Nodup
  rw [List.map_flatMap]
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,
      List.not_mem_nil,or_false,List.nodup_nil,and_true]
    refine ⟨?_,by simp⟩
    intro hh
    have ht := (hinj i false i true hh).2
    cases ht
  · refine (List.nodup_finRange d).imp_of_mem ?_
    intro i j _ _ hij t ht ht'
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at ht ht'
    rcases ht with rfl | rfl <;> rcases ht' with hh | hh
    · exact hij (hinj i false j false hh).1
    · exact hij (hinj i false j true hh).1
    · exact hij (hinj i true j false hh).1
    · exact hij (hinj i true j true hh).1

/-- The computed screw removes a nonempty face set once, positively, with
residual winding. The old row may repeat labels and may have two slots. -/
theorem screw_exact (H : R223o.SectorState N s G σ k)
    (hσ : σ = 1) (hk : ∀ i, k i = 3) (hd : 0 < d) :
    ∃ C : Finset (Tri n), C⊆G ∧ C.Nonempty ∧
      GStep N s (R182.screwRow N s) (fun _ => false) ∧
      N.IsWinding (R182.screwRow N s) (fun f => if f∈G\C then 1 else 0) ∧
      (G\C).card<G.card ∧
      ∀ f∈N.faces,
        sgn f (stepTris s (R182.screwRow N s) (fun _ => false))=(if f∈C then 1 else 0) ∧
        cov f (stepTris s (R182.screwRow N s) (fun _ => false))=(if f∈C then 1 else 0) := by
  classical
  have he (i : Fin d) := R223o.dart_mem (state_row H) (state_moving H) i
  have hs := state_three H hσ hk
  have hfaces : ∀ f ∈ G, f ∈ N.faces := H.2.2.1
  have hG : ∀ i t, t < 3 → N.faceOf (s i) ((N.succAt (s i))^[t] (s (next i))) ∈ G := by
    intro i t ht
    exact state_corner H i t (by rw [hk]; exact ht)
  have hQ := H.2.2.2.2.2.2.2.2.2.2.1
  let xs := stepTris s (R182.screwRow N s) (fun _ => false)
  have hst := R182.screw_from_links s he hs
  have hpG := R182.screw_faces_in_region G s he hs hG
  have hp : ∀ x∈xs,∃ f∈N.faces,faceMatch x f=1 := by
    intro x hx
    obtain ⟨f,hf,hm⟩ := hpG x hx
    exact ⟨f,hfaces f hf,hm⟩
  have hnd : (xs.map Tri.verts).Nodup := screw_strip_nodup H hσ hk
  have hcnt := R184.positive_nodup_counts xs hp hnd
  have hcovG : ∀ f∈N.faces,cov f xs=1 → f∈G := by
    intro f hf hh
    have hn : (xs.filter fun x => faceMatch x f≠0)≠[] := by
      intro hz
      have hh' : (xs.filter fun x => faceMatch x f≠0).length=1 := hh
      rw [hz] at hh'
      simp at hh'
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hn
    obtain ⟨hx,hxf⟩ := List.mem_filter.mp hx
    have hxf' : faceMatch x f≠0 := of_decide_eq_true hxf
    obtain ⟨g,hg,hm⟩ := hpG x hx
    have hind := R183.positive_match_indicator (hfaces g hg) hm f hf
    by_cases hfg : f=g
    · exact hfg ▸ hg
    · rw [if_neg hfg] at hind
      exact False.elim (hxf' hind)
  let C := G.filter fun f => cov f xs=1
  have hsub : C⊆G := Finset.filter_subset _ _
  have hC : ∀ f∈N.faces,f∈C ↔ cov f xs=1 := by
    intro f hf
    simp only [C,Finset.mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hcovG f hf h,h⟩⟩
  have hcval : ∀ f∈N.faces,
      sgn f xs=(if f∈C then 1 else 0) ∧ cov f xs=(if f∈C then 1 else 0) := by
    intro f hf
    obtain ⟨hsg,hcv⟩ := hcnt f hf
    by_cases hcf : f∈C
    · have hh := (hC f hf).mp hcf
      simp [hcf,hh,hsg]
    · have hh : cov f xs=0 := by
        have hn : cov f xs≠1 := fun h => hcf ((hC f hf).mpr h)
        omega
      simp [hcf,hh,hsg]
  have hnon : C.Nonempty := by
    let i : Fin d := ⟨0,hd⟩
    let f := N.faceOf (s i) (s (next i))
    have hf : f∈G := hG i 0 (by omega)
    have hx : (s i,s (next i),R182.screwRow N s (next i))∈xs := by
      apply List.mem_flatMap.mpr
      refine ⟨i,List.mem_finRange i,?_⟩
      simp [squareTriangles]
    have hm : faceMatch (s i,s (next i),R182.screwRow N s (next i)) f=1 := by
      rw [← R182.screw_compat s he hs i]
      exact R182.link_face_match (he i)
    have hh : 0<cov f xs := List.length_pos_of_ne_nil
      (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hx,by simp [hm]⟩))
    have hh' := (hcnt f (hfaces f hf)).2
    exact ⟨f,(hC f (hfaces f hf)).mpr (by omega)⟩
  have hwind := R183.strip_residual_winding hst hQ
  have hwres : N.IsWinding (R182.screwRow N s) (fun f => if f∈G\C then 1 else 0) := by
    apply R183.winding_congr_on_faces hwind
    intro f hf
    change (if f∈G then (1 : ℤ) else 0)-sgn f xs=_
    rw [(hcval f hf).1]
    by_cases hcf : f∈C
    · have hff := hsub hcf
      simp [hcf,hff]
    · simp [hcf]
  have hproper : G\C ⊂ G := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,?_⟩
    intro heq
    obtain ⟨f,hf⟩ := hnon
    have hm : f∈G\C := heq.symm ▸ hsub hf
    exact (Finset.mem_sdiff.mp hm).2 hf
  exact ⟨C,hsub,hnon,hst,hwres,Finset.card_lt_card hproper,hcval⟩

/-- A positive occurrence forces membership in the exact recorded face set. -/
theorem mem_of_positive_occurrence {xs : List (Tri n)} {C : Finset (Tri n)}
    (hcnt : ∀ f ∈ N.faces, cov f xs = if f ∈ C then 1 else 0)
    {f x : Tri n} (hf : f ∈ N.faces) (hx : x ∈ xs) (hm : faceMatch x f = 1) : f ∈ C := by
  have hp : 0 < cov f xs := List.length_pos_of_ne_nil
    (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hx,by simp [hm]⟩))
  by_contra h
  rw [hcnt f hf,if_neg h] at hp
  omega

theorem screw_first_mem (H : R223o.SectorState N s G σ k)
    (hσ : σ = 1) (hk : ∀ i, k i = 3) {C : Finset (Tri n)}
    (hcnt : ∀ f ∈ N.faces, cov f (stepTris s (R182.screwRow N s) (fun _ => false)) =
      if f ∈ C then 1 else 0) (i : Fin d) :
    N.faceOf (s i) (s (next i)) ∈ C := by
  have he := R223o.dart_mem (state_row H) (state_moving H) i
  apply mem_of_positive_occurrence hcnt (N.faceOf_spec he).1
    (x := (s i,s (next i),R182.screwRow N s (next i)))
  · apply List.mem_flatMap.mpr
    exact ⟨i,List.mem_finRange i,by simp [squareTriangles]⟩
  · rw [← R182.screw_compat s (fun j => R223o.dart_mem (state_row H) (state_moving H) j)
      (state_three H hσ hk) i]
    exact R182.link_face_match he

theorem screw_middle_mem (H : R223o.SectorState N s G σ k)
    (hσ : σ = 1) (hk : ∀ i, k i = 3) {C : Finset (Tri n)}
    (hcnt : ∀ f ∈ N.faces, cov f (stepTris s (R182.screwRow N s) (fun _ => false)) =
      if f ∈ C then 1 else 0) (i : Fin d) :
    N.faceOf (s i) (firstSpoke N s i) ∈ C := by
  have he := N.succAt_mem (R223o.dart_mem (state_row H) (state_moving H) i)
  apply mem_of_positive_occurrence hcnt (N.faceOf_spec he).1
    (x := (s i,R182.screwRow N s (next i),R182.screwRow N s i))
  · apply List.mem_flatMap.mpr
    exact ⟨i,List.mem_finRange i,by simp [squareTriangles]⟩
  · rw [← R182.screw_compat s (fun j => R223o.dart_mem (state_row H) (state_moving H) j)
      (state_three H hσ hk) i]
    exact R182.link_face_match he

/-- Every side face touching an old row label is in the screw collar. -/
theorem screw_old_corner_erased (H : R223o.SectorState N s G σ k)
    (hσ : σ = 1) (hk : ∀ i, k i = 3) {C : Finset (Tri n)}
    (hcnt : ∀ f ∈ N.faces, cov f (stepTris s (R182.screwRow N s) (fun _ => false)) =
      if f ∈ C then 1 else 0) {f : Tri n} (hf : f ∈ G) (j : Fin d) (hv : s j ∈ f.verts) : f ∈ C := by
  have hfN := H.2.2.1 f hf
  obtain ⟨z,hz⟩ := Tri.exists_mem_dirEdges_of_mem_verts hv
  have he := N.mem_dirEdges_of_mem_face hfN hz
  have hfeq := N.faceOf_eq_of_mem hfN hz
  obtain ⟨i,t,ht,hi,hz'⟩ := state_cover H (s j) z he ⟨j,rfl⟩ (hfeq.symm ▸ hf)
  have hh : N.faceOf (s i) ((N.succAt (s i))^[t] (s (next i))) = f := by
    rw [hi,hz',hfeq]
  have ht3 : t < 3 := by simpa only [hk] using ht
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
  · simp only [Function.iterate_zero,Function.id_def] at hh
    rw [← hh]
    exact screw_first_mem H hσ hk hcnt i
  · simp only [Function.iterate_one] at hh
    rw [← hh]
    exact screw_middle_mem H hσ hk hcnt i
  · have he2 := R182.iterate_neighbour (R223o.dart_mem (state_row H) (state_moving H) i) 2
    have hend : N.succAt (s i) ((N.succAt (s i))^[2] (s (next i))) = s (prev i) := by
      simpa only [hk,hσ,Equiv.Perm.one_apply,Function.iterate_succ_apply'] using state_endpoint H i
    have hface := N.faceOf_succAt he2
    rw [hend,hh] at hface
    have hc := screw_first_mem H hσ hk hcnt (prev i)
    simpa only [next_prev,hface] using hc

/-- The screw cannot turn an old boundary label into a residual interior label. -/
theorem screw_mass_le (H : R223o.SectorState N s G σ k) (h6 : N.SixNet)
    (hσ : σ = 1) (hk : ∀ i, k i = 3) {C : Finset (Tri n)}
    (hcnt : ∀ f ∈ N.faces, cov f (stepTris s (R182.screwRow N s) (fun _ => false)) =
      if f ∈ C then 1 else 0) :
    R223o.offMass N (R182.screwRow N s) (G \ C) ≤ R223o.offMass N s G := by
  unfold R223o.offMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro v hv
    obtain ⟨hW,f,hfN,hf,hvf⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨hfG,hfC⟩ := Finset.mem_sdiff.mp hf
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,f,hfN,hfG,hvf⟩
    intro j hj
    exact hfC (screw_old_corner_erased H hσ hk hcnt hfG j (hj.symm ▸ hvf))
  · intro v _ _
    exact N.deficit_nonneg h6 v

end Chambers.R224
