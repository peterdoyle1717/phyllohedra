import Chambers.SixNet.Upper.Corners224

namespace Chambers.R224
open PC Classical
open R223 (prev next_prev prev_next)
variable {n d : ℕ} {N : Net n} {s : Fin d → Fin n} {G C : Finset (Tri n)}
  {σ : Equiv.Perm (Fin d)} {k : Fin d → ℕ}

theorem screw_zero_no_face (H : R223o.SectorState N s G σ k) (h6 : N.SixNet)
    (hσ : σ = 1) (hk : ∀ i, k i = 3) (hC : C ⊆ G)
    (hcnt : ∀ f ∈ N.faces, cov f (stepTris s (R182.screwRow N s) (fun _ => false)) =
      if f ∈ C then 1 else 0) (i : Fin d) (hi : screwResidualK N s i = 0)
    {f : Tri n} (hf : f ∈ G \ C) (hv : R182.screwRow N s i ∈ f.verts) : False := by
  have hfN := H.2.2.1 f (Finset.mem_sdiff.mp hf).1
  obtain ⟨z,hz⟩ := Tri.exists_mem_dirEdges_of_mem_verts hv
  have he := N.mem_dirEdges_of_mem_face hfN hz
  have hface := N.faceOf_eq_of_mem hfN hz
  obtain ⟨t,ht,-⟩ := (screw_residual_corner_iff H h6 hσ hk hC hcnt i z he).mp (hface.symm ▸ hf)
  omega

/-- The residual wire involution is forced by the complementary corners and distinct new darts. -/
theorem screw_residual_wire (H : R223o.SectorState N s G σ k) (h6 : N.SixNet)
    (hσ : σ = 1) (hk : ∀ i, k i = 3) (hC : C ⊆ G)
    (hcnt : ∀ f ∈ N.faces, cov f (stepTris s (R182.screwRow N s) (fun _ => false)) =
      if f ∈ C then 1 else 0) :
    let W := R182.screwRow N s
    let ρ := fibrePerm W (screw_fibre_le_two H h6 hσ hk)
    let K := screwResidualK N s
    ∀ i, K i = 0 → ∀ j, next j = ρ i → K j = 0 ∧ ∀ j', next j' = ρ j → j'=i := by
  intro W ρ K i hi j hj
  have hrow := (R182.screw_from_links s
    (fun i => R223o.dart_mem (state_row H) (state_moving H) i) (state_three H hσ hk)).2.1
  have hmov := screw_new_moving H hσ hk
  have hlabel (l : Fin d) : W (ρ l) = W l := fibrePerm_label W _ l
  have hend (l : Fin d) : (N.succAt (W l))^[K l] (W (next l)) = W (prev (ρ l)) :=
    screw_residual_endpoint H h6 hσ hk l
  have hp : j = prev (ρ i) := by apply SixNetLower.next_injective; rw [hj,next_prev]
  have hforward : W (next i) = W j := by simpa only [hi,Function.iterate_zero,Function.id_def,← hp] using hend i
  have hback : W (next j) = W i := by rw [hj,hlabel]
  have hjzero : K j = 0 := by
    by_contra hn
    have hjpos : 0 < K j := by omega
    have he := R223o.dart_mem hrow hmov j
    have hf : N.faceOf (W j) (W (next j)) ∈ G \ C :=
      (screw_residual_corner_iff H h6 hσ hk hC hcnt j _ he).mpr ⟨0,hjpos,rfl⟩
    have hv := (Tri.mem_verts_of_mem_dirEdges (N.faceOf_spec he).2).2
    apply screw_zero_no_face H h6 hσ hk hC hcnt i hi hf
    change W i ∈ (N.faceOf (W j) (W (next j))).verts
    rw [← hback]
    exact hv
  refine ⟨hjzero,?_⟩
  intro j' hj'
  have hp' : j' = prev (ρ j) := by apply SixNetLower.next_injective; rw [hj',next_prev]
  have hstart : W j' = W i := by
    have hh := hend j
    rw [hjzero] at hh
    change W (next j) = W (prev (ρ j)) at hh
    rw [← hp'] at hh
    exact hh.symm.trans hback
  have hfinish : W (next j') = W (next i) := by rw [hj',hlabel,← hforward]
  exact screw_new_pair_injective H hσ hk (Prod.ext hstart hfinish)

/-- Full screw preservation over the single imported sector state, including repeated labels. -/
theorem screw_state (H : R223o.SectorState N s G σ k) (h6 : N.SixNet)
    (hσ : σ = 1) (hk : ∀ i, k i = 3) (hC : C ⊆ G)
    (hwind : N.IsWinding (R182.screwRow N s) (fun f => if f ∈ G \ C then 1 else 0))
    (hcnt : ∀ f ∈ N.faces, cov f (stepTris s (R182.screwRow N s) (fun _ => false)) =
      if f ∈ C then 1 else 0) :
    R223o.SectorState N (R182.screwRow N s) (G \ C)
      (fibrePerm (R182.screwRow N s) (screw_fibre_le_two H h6 hσ hk)) (screwResidualK N s) := by
  let W := R182.screwRow N s
  let ρ := fibrePerm W (screw_fibre_le_two H h6 hσ hk)
  let K := screwResidualK N s
  have hrow := (R182.screw_from_links s
    (fun i => R223o.dart_mem (state_row H) (state_moving H) i) (state_three H hσ hk)).2.1
  have hmov := screw_new_moving H hσ hk
  refine ⟨hrow,hmov,fun f hf => H.2.2.1 f (Finset.mem_sdiff.mp hf).1,
    fibrePerm_label W _,?_,?_,screw_residual_corner_unique H hσ hk,?_,
    screw_residual_planar H h6 hσ hk,screw_residual_wire H h6 hσ hk hC hcnt,hwind,?_,
    screw_residual_GB H h6 hσ hk hC hcnt⟩
  · intro i j hj
    have hp : j = prev (ρ i) := by apply SixNetLower.next_injective; rw [hj,next_prev]
    have hh : (N.succAt (W i))^[K i] (W (next i)) = W (prev (ρ i)) :=
      screw_residual_endpoint H h6 hσ hk i
    rw [← hp] at hh
    exact hh
  · intro i t ht
    have he := R182.iterate_neighbour (R223o.dart_mem hrow hmov i) t
    exact (screw_residual_corner_iff H h6 hσ hk hC hcnt i _ he).mpr ⟨t,ht,rfl⟩
  · intro v x he hv hf
    obtain ⟨i,hi⟩ := hv
    have hiW : W i = v := hi
    have hei : (W i,x) ∈ dirEdges N.faces := by rw [hiW]; exact he
    have hfi : N.faceOf (W i) x ∈ G \ C := by rw [hiW]; exact hf
    obtain ⟨t,ht,hz⟩ := (screw_residual_corner_iff H h6 hσ hk hC hcnt i x hei).mp hfi
    change (N.succAt (W i))^[t] (W (next i)) = x at hz
    rw [hiW] at hz
    exact ⟨i,t,ht,hi,hz⟩
  · exact le_trans (screw_mass_le H h6 hσ hk hcnt) H.2.2.2.2.2.2.2.2.2.2.2.1

/-- The actual exact strip and its fully constructed residual state. -/
theorem screw_preserves (H : R223o.SectorState N s G σ k) (h6 : N.SixNet)
    (hσ : σ = 1) (hk : ∀ i, k i = 3) (hd : 0 < d) :
    ∃ C : Finset (Tri n), C ⊆ G ∧ C.card = 2*d ∧
      GStep N s (R182.screwRow N s) (fun _ => false) ∧
      (G \ C).card < G.card ∧
      (∀ f ∈ N.faces, sgn f (stepTris s (R182.screwRow N s) (fun _ => false)) =
        (if f ∈ C then 1 else 0) ∧
        cov f (stepTris s (R182.screwRow N s) (fun _ => false)) = (if f ∈ C then 1 else 0)) ∧
      R223o.SectorState N (R182.screwRow N s) (G \ C)
        (fibrePerm (R182.screwRow N s) (screw_fibre_le_two H h6 hσ hk)) (screwResidualK N s) := by
  obtain ⟨C,hC,-,hst,hwind,hlt,hcounts⟩ := screw_exact H hσ hk hd
  have hcnt := fun f hf => (hcounts f hf).2
  exact ⟨C,hC,screw_card H hσ hk hC hcnt,hst,hlt,hcounts,screw_state H h6 hσ hk hC hwind hcnt⟩

end Chambers.R224
