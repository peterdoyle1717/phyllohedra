import Chambers.SixNet.Upper.Screw224

namespace Chambers.R224
open PC Classical
variable {n d : ℕ} {N : Net n} {s : Fin d → Fin n} {G : Finset (Tri n)}
  {σ : Equiv.Perm (Fin d)} {k : Fin d → ℕ}

/-- Exact positive face counts and distinct vertex sets identify the support cardinal. -/
theorem positive_support_card (xs : List (Tri n)) (C : Finset (Tri n))
    (hC : ∀ f ∈ C, f ∈ N.faces)
    (hp : ∀ x ∈ xs, ∃ f ∈ N.faces, faceMatch x f = 1)
    (hnd : (xs.map Tri.verts).Nodup)
    (hcnt : ∀ f ∈ N.faces, cov f xs = if f ∈ C then 1 else 0) :
    C.card = xs.length := by
  let lab : Tri n → Tri n := fun x => N.faceOf x.1 x.2.1
  have hl : ∀ x ∈ xs, lab x ∈ N.faces ∧ faceMatch x (lab x) = 1 := by
    intro x hx
    obtain ⟨f,hf,hm⟩ := hp x hx
    have he : (x.1,x.2.1) ∈ f.dirEdges :=
      (EdgeSweep.scJ_dirEdges_of_faceMatch (by simp [Tri.dirEdges])).1 hm
    have heq : lab x = f := N.faceOf_eq_of_mem hf he
    exact ⟨heq.symm ▸ hf,by rw [heq]; exact hm⟩
  have hv : (xs.map lab).map Tri.verts = xs.map Tri.verts := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    exact (Tri.verts_of_faceMatch (by rw [(hl x hx).2]; norm_num)).symm
  have hnl : (xs.map lab).Nodup := List.Nodup.of_map Tri.verts (by rw [hv]; exact hnd)
  have heq : C = (xs.map lab).toFinset := by
    ext f
    constructor
    · intro hf
      have hc := hcnt f (hC f hf)
      rw [if_pos hf] at hc
      have hn : (xs.filter fun x => faceMatch x f ≠ 0) ≠ [] := by
        intro hh
        change (xs.filter fun x => faceMatch x f ≠ 0).length = 1 at hc
        simp only [hh,List.length_nil] at hc
        omega
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hn
      obtain ⟨hx,hxf⟩ := List.mem_filter.mp hx
      have hif := R183.positive_match_indicator (hl x hx).1 (hl x hx).2 f (hC f hf)
      have hfl : f = lab x := by
        by_contra hh
        rw [if_neg hh] at hif
        exact of_decide_eq_true hxf hif
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,hfl.symm⟩)
    · intro hf
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
      exact mem_of_positive_occurrence hcnt (hl x hx).1 hx (hl x hx).2
  rw [heq,List.toFinset_card_of_nodup hnl,List.length_map]

/-- The screw's support contains precisely two distinct faces per material slot. -/
theorem screw_card (H : R223o.SectorState N s G σ k)
    (hσ : σ = 1) (hk : ∀ i, k i = 3) {C : Finset (Tri n)} (hC : C ⊆ G)
    (hcnt : ∀ f ∈ N.faces, cov f (stepTris s (R182.screwRow N s) (fun _ => false)) =
      if f ∈ C then 1 else 0) : C.card = 2*d := by
  have he (i : Fin d) := R223o.dart_mem (state_row H) (state_moving H) i
  have hp := R182.screw_faces_in_region G s he (state_three H hσ hk)
    (fun i t ht => state_corner H i t (by rw [hk]; exact ht))
  have hcard := positive_support_card _ C (fun f hf => H.2.2.1 f (hC hf))
    (fun x hx => by obtain ⟨f,hf,hm⟩ := hp x hx; exact ⟨f,H.2.2.1 f hf,hm⟩)
    (screw_strip_nodup H hσ hk) hcnt
  rw [hcard]
  simp [stepTris,squareTriangles,List.length_flatMap,List.map_const',List.sum_replicate,
    Nat.mul_comm]

end Chambers.R224
