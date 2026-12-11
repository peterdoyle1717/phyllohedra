import Chambers.SixNet.Upper.Cycle224

namespace Chambers.R224
open PC Classical
open R223 (prev next_prev prev_next)
variable {n d : ℕ} {N : Net n} {s : Fin d → Fin n} {G : Finset (Tri n)}
  {σ : Equiv.Perm (Fin d)} {k : Fin d → ℕ}

theorem screw_new_pair_injective (H : R223o.SectorState N s G σ k)
    (hσ : σ = 1) (hk : ∀ i, k i = 3) :
    Function.Injective (fun i => (R182.screwRow N s i,R182.screwRow N s (next i))) := by
  intro i j hh
  obtain ⟨h1,h2⟩ := Prod.mk.inj hh
  have hsp : screwWedgeSpoke N s (next i) 0 = screwWedgeSpoke N s (next j) 0 := by
    simpa only [screwWedgeSpoke,Fin.val_zero,ite_true,prev_next] using h1
  have hi := (screw_wedge_injective H hσ hk (next i) (next j) 0 0 h2 hsp).1
  exact SixNetLower.next_injective hi

theorem screw_new_moving (H : R223o.SectorState N s G σ k)
    (hσ : σ = 1) (hk : ∀ i, k i = 3) :
    ∀ i, R182.screwRow N s i ≠ R182.screwRow N s (next i) := by
  intro i
  have he := screw_wedge_neighbour H hσ hk (next i) 0
  change (R182.screwRow N s (next i),R182.screwRow N s (prev (next i))) ∈ dirEdges N.faces at he
  rw [prev_next] at he
  exact (N.dirEdge_ne he).symm

theorem screw_residual_bound (i : Fin d) :
    screwResidualK N s i < (linkOf N.faces (R182.screwRow N s i)).length := by
  have hd := (N.link (R182.screwRow N s i)).1
  unfold screwResidualK
  split_ifs <;> omega

/-- Positive residual fans can occur only at a singly visited new label. -/
theorem screw_positive_label_unique (i j : Fin d)
    (hpos : 0 < screwResidualK N s i)
    (hv : R182.screwRow N s i = R182.screwRow N s j) : i=j := by
  by_contra hh
  have hother : ∃ j, j ≠ i ∧ R182.screwRow N s j = R182.screwRow N s i := ⟨j,Ne.symm hh,hv.symm⟩
  have hk : screwResidualK N s i = 0 := if_pos hother
  omega

/-- The residual occurrence atlas is injective for the concrete lengths. -/
theorem screw_residual_corner_unique (H : R223o.SectorState N s G σ k)
    (hσ : σ = 1) (hk : ∀ i, k i = 3) (i j : Fin d) (a b : ℕ)
    (ha : a < screwResidualK N s i) (hb : b < screwResidualK N s j)
    (hv : R182.screwRow N s i = R182.screwRow N s j)
    (hz : (N.succAt (R182.screwRow N s i))^[a] (R182.screwRow N s (next i)) =
      (N.succAt (R182.screwRow N s j))^[b] (R182.screwRow N s (next j))) : i=j ∧ a=b := by
  have hij := screw_positive_label_unique i j (by omega) hv
  subst j
  refine ⟨rfl,?_⟩
  have he := R223o.dart_mem (R182.screw_from_links s
    (fun i => R223o.dart_mem (state_row H) (state_moving H) i) (state_three H hσ hk)).2.1
    (screw_new_moving H hσ hk) i
  have ho := orbit_spec (N.linkSupport_nodup _) (N.mem_linkSupport_iff.mpr he)
    (fun z hz => N.succAt_mem_linkSupport hz)
    (fun z hz w hw => N.exists_iterate_of_reflTransGen ((N.link _).2 z hz w hw))
  have hlen : (linkSupport N.faces (R182.screwRow N s i)).length =
      (linkOf N.faces (R182.screwRow N s i)).length := by simp [linkSupport]
  apply ho.2.1 _ _ hz
  · rw [hlen]
    exact lt_trans ha (screw_residual_bound i)
  · rw [hlen]
    exact lt_trans hb (screw_residual_bound i)

/-- Clause (2d) for the concrete residual data, independently of the face-set atlas. -/
theorem screw_residual_planar (H : R223o.SectorState N s G σ k) (h6 : N.SixNet)
    (hσ : σ = 1) (hk : ∀ i, k i = 3) :
    let W := R182.screwRow N s
    let K := screwResidualK N s
    ∀ i t, 0 < t → t < K i → ∀ j, W j = W i →
      (N.succAt (W i))^[t] (W (next i)) ≠ W (next j) ∧
      ∀ j', next j' = j → (N.succAt (W i))^[t] (W (next i)) ≠ W j' := by
  intro W K i t ht htk j hv
  have hpos : 0 < screwResidualK N s i := lt_trans ht htk
  have hij := screw_positive_label_unique i j hpos hv.symm
  subst j
  have hsingle : fibreMate W i = i := by
    have hnot : ¬∃ j, j ≠ i ∧ W j = W i := by
      rintro ⟨j,hj,hv⟩
      exact hj (screw_positive_label_unique i j hpos hv.symm).symm
    simp [fibreMate,hnot]
  have hend := screw_residual_endpoint H h6 hσ hk i
  change (N.succAt (W i))^[K i] (W (next i)) = W (prev (fibreMate W i)) at hend
  rw [hsingle] at hend
  have hrow := (R182.screw_from_links s
    (fun i => R223o.dart_mem (state_row H) (state_moving H) i) (state_three H hσ hk)).2.1
  have he := R223o.dart_mem hrow (screw_new_moving H hσ hk) i
  have ho := orbit_spec (N.linkSupport_nodup _) (N.mem_linkSupport_iff.mpr he)
    (fun z hz => N.succAt_mem_linkSupport hz)
    (fun z hz w hw => N.exists_iterate_of_reflTransGen ((N.link _).2 z hz w hw))
  have hlen : (linkSupport N.faces (W i)).length = (linkOf N.faces (W i)).length := by simp [linkSupport]
  have hK : K i < (linkSupport N.faces (W i)).length := by rw [hlen]; exact screw_residual_bound i
  constructor
  · intro hz
    have hh := ho.2.1 (lt_trans htk hK) (show 0 < (linkSupport N.faces (W i)).length from lt_trans ht (lt_trans htk hK)) (by simpa using hz)
    omega
  · intro j' hj' hz
    have hp : j' = prev i := by apply SixNetLower.next_injective; rw [hj',next_prev]
    have hh := ho.2.1 (lt_trans htk hK) hK (hz.trans (by rw [hp]; exact hend.symm))
    omega

end Chambers.R224
