import Chambers.SixNet.Upper.Region184

namespace Chambers.R184
open PC
variable {n c : ℕ} {N : Net n}

/-- Positive recorded faces have equal signed and cover counts. Distinct
triangle vertex sets force each cover count to be at most one. -/
theorem positive_nodup_counts (xs : List (Tri n))
    (hp : ∀ x∈xs,∃ f∈N.faces,faceMatch x f=1)
    (hnd : (xs.map Tri.verts).Nodup) (f : Tri n) (hf : f∈N.faces) :
    sgn f xs=(cov f xs : ℤ) ∧ cov f xs≤1 := by
  classical
  have hm : ∀ x∈xs,faceMatch x f=if faceMatch x f≠0 then 1 else 0 := by
    intro x hx
    obtain ⟨g,hg,hmatch⟩ := hp x hx
    have hh := R183.positive_match_indicator hg hmatch f hf
    by_cases h : f=g
    · rw [h] at hh ⊢
      simp only [ite_true] at hh
      rw [hh]
      norm_num
    · rw [if_neg h] at hh
      rw [hh]
      norm_num
  have hsg : sgn f xs=(cov f xs : ℤ) := by
    unfold sgn cov
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hmx := hm x List.mem_cons_self
      have hmt : ∀ y∈xs,faceMatch y f=if faceMatch y f≠0 then 1 else 0 :=
        fun y hy => hm y (List.mem_cons_of_mem _ hy)
      have ht := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
        (List.nodup_cons.mp hnd).2 hmt
      by_cases h : faceMatch x f≠0
      · simp [h] at hmx
        simp only [List.map_cons,List.sum_cons,List.filter_cons,hmx,ne_eq,one_ne_zero,not_false_eq_true,decide_true,ite_true,List.length_cons,Nat.cast_add,Nat.cast_one]
        simp only [ne_eq] at ht ⊢
        omega
      · simp [show faceMatch x f=0 from not_not.mp h,ht]
  refine ⟨hsg,?_⟩
  let ys := xs.filter fun x => faceMatch x f≠0
  have hy : (ys.map Tri.verts).Nodup :=
    hnd.sublist ((List.filter_sublist (p := fun x => decide (faceMatch x f≠0)) (l := xs)).map Tri.verts)
  have hs : (ys.map Tri.verts).toFinset ⊆ {f.verts} := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact Finset.mem_singleton.mpr (Tri.verts_of_faceMatch (of_decide_eq_true (List.mem_filter.mp hx).2))
  have hh := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hy] at hh
  simpa only [List.length_map,Finset.card_singleton] using hh

end Chambers.R184
