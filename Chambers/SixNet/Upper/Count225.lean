import Chambers.SixNet.Upper.Incidence225

namespace Chambers.R225
open Classical PC
variable {n c d : ℕ} {N : Net n}

/-- The vertices of the complex are its contour labels and its unvisited side vertices. -/
theorem contour_vertices_partition (r : Fin c → Fin n) (F : Finset (Tri n)) (s : Fin d → Fin n)
    (hr : N.IsRow r) (hm : ∃ i, r i ≠ r (next i)) (hC : R203.ContourData N r F)
    (hA : R205.ActualContour N r F s) :
    R224.contourVertices r F = R223.sideInterior s F ∪ Finset.univ.image s := by
  have hi := (R205.dartCounts_facts hr hm hC hA.1).2.2.1
  ext v
  simp only [R224.contourVertices,R223.sideInterior,Finset.mem_union,Finset.mem_biUnion,
    Finset.mem_filter,Finset.mem_univ,true_and]
  rw [← hi]
  by_cases hv : v ∈ Finset.univ.image s
  · simp [hv]
  · have hoff : ∀ i, s i ≠ v := by simpa only [Finset.mem_image,Finset.mem_univ,true_and,not_exists] using hv
    simp [hv,hoff]

/-- Euler one and the proved edge incidence give the initial inside count. -/
theorem first_inside_count_of_euler (hE : R224.ContourEulerTarget N) : R224.FirstInsideCountTarget N := by
  intro c d r F s hb hC hA
  have he := hE r F hb.1 (R205.exists_move_of_balanced hb) hC
  have hi := contour_incidence r F s hb.1 hC hA
  have hp := contour_vertices_partition r F s hb.1 (R205.exists_move_of_balanced hb) hC hA
  have hd : Disjoint (R223.sideInterior s F) (Finset.univ.image s) := by
    apply Finset.disjoint_left.mpr
    intro v hv hs
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hs
    exact (Finset.mem_filter.mp hv).2.1 i hi
  rw [hp,Finset.card_union_of_disjoint hd] at he
  push_cast at he
  omega

/-- An occurrence atlas counts face corners at visited labels, once per actual face corner. -/
theorem atlas_corner_sum (s : Fin d → Fin n) (G : Finset (Tri n)) (k : Fin d → ℕ)
    (hrow : N.IsRow s) (hmov : ∀ i, s i ≠ s (next i)) (hG : ∀ f ∈ G, f ∈ N.faces)
    (hmem : ∀ i t, t < k i → N.faceOf (s i) ((N.succAt (s i))^[t] (s (next i))) ∈ G)
    (huniq : ∀ i j a b, a < k i → b < k j → s i = s j →
      (N.succAt (s i))^[a] (s (next i)) = (N.succAt (s j))^[b] (s (next j)) → i=j ∧ a=b)
    (hcover : ∀ v z, (v,z) ∈ dirEdges N.faces → (∃ i,s i=v) → N.faceOf v z ∈ G →
      ∃ i t, t < k i ∧ s i=v ∧ (N.succAt v)^[t] (s (next i))=z) :
    (∑ i, (k i : ℤ)) = ∑ v ∈ Finset.univ.image s, R181.faceFan G v := by
  let B := Finset.univ.image s
  let T := G.sigma fun f => f.verts ∩ B
  let a : (Σ i, Fin (k i)) → (Σ _ : Tri n, Fin n) := fun p =>
    ⟨N.faceOf (s p.1) ((N.succAt (s p.1))^[p.2.val] (s (next p.1))),s p.1⟩
  have ha : ∀ p, a p ∈ T := by
    intro p
    have he := R182.iterate_neighbour (R223o.dart_mem hrow hmov p.1) p.2.val
    exact Finset.mem_sigma.mpr ⟨hmem _ _ p.2.isLt,Finset.mem_inter.mpr
      ⟨(Tri.mem_verts_of_mem_dirEdges (N.faceOf_spec he).2).1,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩⟩
  have hcard : (∑ i, k i) = T.card := by
    have hh : (Finset.univ : Finset (Σ i, Fin (k i))).card = T.card := by
      apply Finset.card_bij (fun p _ => a p)
      · intro p _; exact ha p
      · intro p _ q _ hpq
        have hv : s p.1 = s q.1 := congrArg Sigma.snd hpq
        have hf := congrArg Sigma.fst hpq
        dsimp only [a] at hf
        have he1 := R182.iterate_neighbour (R223o.dart_mem hrow hmov p.1) p.2.val
        have he2 := R182.iterate_neighbour (R223o.dart_mem hrow hmov q.1) q.2.val
        rw [← hv] at he2 hf
        have hz := R222.face_spoke_injective _ _ _ he1 he2 hf
        obtain ⟨h1,h2⟩ := huniq _ _ _ _ p.2.isLt q.2.isLt hv (by simpa only [hv] using hz)
        cases p with | mk i p =>
          cases q with | mk j q =>
            dsimp only at h1 h2
            subst j
            have heq : p=q := Fin.ext h2
            subst q
            rfl
      · rintro ⟨f,v⟩ hfv
        obtain ⟨hf,hv,hB⟩ := Finset.mem_sigma.mp hfv |>.imp_right Finset.mem_inter.mp
        obtain ⟨z,hz⟩ := Tri.exists_mem_dirEdges_of_mem_verts hv
        have he := N.mem_dirEdges_of_mem_face (hG f hf) hz
        have hface : N.faceOf v z = f := N.faceOf_eq_of_mem (hG f hf) hz
        obtain ⟨i,t,ht,hiv,hit⟩ := hcover v z he (by simpa only [B,Finset.mem_image,Finset.mem_univ,true_and] using hB)
          (hface.symm ▸ hf)
        refine ⟨⟨i,⟨t,ht⟩⟩,Finset.mem_univ _,?_⟩
        dsimp only [a]
        rw [hiv,hit,hface]
    simpa only [Finset.card_univ,Fintype.card_sigma,Fintype.card_fin] using hh
  have hc : (T.card : ℤ) = ∑ v ∈ B, R181.faceFan G v := by
    rw [Finset.card_sigma]
    push_cast
    calc
      _ = ∑ f ∈ G, ∑ v ∈ B, (if v ∈ f.verts then (1 : ℤ) else 0) := by
        apply Finset.sum_congr rfl
        intro f _
        rw [Finset.sum_boole]
        norm_cast
        congr 1
        ext v
        simp [and_comm]
      _ = _ := by rw [Finset.sum_comm]; rfl
  rw [← hc,← hcard]
  norm_cast

/-- A winding side contains every supplied face at each of its interior labels. -/
theorem interior_full_star (s : Fin d → Fin n) (G : Finset (Tri n))
    (hG : ∀ f ∈ G, f ∈ N.faces) (hW : N.IsWinding s (fun f => if f∈G then 1 else 0))
    (v : Fin n) (hv : v ∈ R223.sideInterior s G) :
    R181.faceFan G v = ((linkOf N.faces v).length : ℤ) := by
  have hb := R223.sideInterior_eq_bucket s G (fun f hf => List.mem_toFinset.mpr (hG f hf)) hW
  have hall := (Finset.mem_filter.mp (hb ▸ hv)).2.2
  have hg : ∀ f ∈ N.faces, v ∈ f.verts → f ∈ G := by
    intro f hf hvf
    have hh := hall f hf hvf
    by_contra hn
    simp [hn] at hh
  rw [linkOf,SixNetLower.link_len]
  rw [← List.sum_toFinset _ N.nodup_faces]
  unfold R181.faceFan
  apply Finset.sum_subset (fun f hf => List.mem_toFinset.mpr (hG f hf))
  intro f hf hn
  have hvf : v ∉ f.verts := fun hvf => hn (hg f (List.mem_toFinset.mp hf) hvf)
  simp [hvf]

/-- Summing actual face corners gives the mass, with repeated boundary labels counted once. -/
theorem side_mass_corner_identity (s : Fin d → Fin n) (G : Finset (Tri n)) (k : Fin d → ℕ)
    (hG : ∀ f ∈ G, f ∈ N.faces) (hW : N.IsWinding s (fun f => if f∈G then 1 else 0))
    (hK : (∑ i,(k i : ℤ)) = ∑ v ∈ Finset.univ.image s, R181.faceFan G v) :
    R223o.offMass N s G = 6*((R223.sideInterior s G).card : ℤ) - 3*(G.card : ℤ) + ∑ i,(k i : ℤ) := by
  let I := R223.sideInterior s G
  let B := Finset.univ.image s
  have hd : Disjoint I B := by
    apply Finset.disjoint_left.mpr
    intro v hv hb
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hb
    exact (Finset.mem_filter.mp hv).2.1 i hi
  have hsum := R181.sum_faceFan N G (I ∪ B) hG (by
    intro f hf v hv
    by_cases hb : v ∈ B
    · exact Finset.mem_union_right _ hb
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,f,hf,hv⟩
      simpa only [B,Finset.mem_image,Finset.mem_univ,true_and,not_exists] using hb)
  rw [Finset.sum_union hd,← hK] at hsum
  rw [R224.offMass_eq_sideMass s G hG]
  unfold R223.sideMass Net.deficit
  calc
    _ = ∑ v ∈ I, (6-R181.faceFan G v) := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [interior_full_star s G hG hW v hv]
    _ = _ := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const,nsmul_eq_mul]
      change (I.card : ℤ)*6 - _ = _
      linarith

end Chambers.R225
