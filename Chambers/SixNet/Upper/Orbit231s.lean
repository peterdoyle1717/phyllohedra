import Chambers.SixNet.Upper.Star231s

namespace Chambers.R231s
open Classical R205 R206 R229s R230s
variable {n c d : ℕ} {N : Net n}

/-- Enumerate a single regional successor orbit, without presupposing that it
exhausts the region. This uses only the already proved local successor. -/
theorem regional_orbit_row (r : Fin c → Fin n) (hr : N.IsRow r) (f : Tri n)
    (seed : Dart N r (N.faces.toFinset \ R188.regionFaces N r f)) :
    ∃ d, ∃ s : Fin d → Fin n, 0 < d ∧ N.IsRow s ∧
      (∀ i, ContourDart N r (N.faces.toFinset \ R188.regionFaces N r f) (s i) (s (next i))) ∧
      Function.Injective (fun i => (s i,s (next i))) ∧
      (∀ i, s (next (next i)) = contourSucc N r (s i) (s (next i))) ∧
      (∀ a b, (∃ i, s i = a ∧ s (next i) = b) ↔
        ∃ j, (fun e : Fin n × Fin n => (e.2,contourSucc N r e.1 e.2))^[j] seed.val = (a,b)) := by
  let D := Dart N r (N.faces.toFinset \ R188.regionFaces N r f)
  let step : D → D := fun e => ⟨(e.val.2,contourSucc N r e.val.1 e.val.2),
    region_successor r hr f _ _ e.property⟩
  have hi : Function.Injective step := by
    intro a b h
    exact Subtype.ext (support_successor_injective r hr _ _ _ _ a.property.1 b.property.1
      (congrArg Subtype.val h))
  have hit (j : ℕ) : (step^[j] seed).val =
      (fun e : Fin n × Fin n => (e.2,contourSucc N r e.1 e.2))^[j] seed.val := by
    induction j with
    | zero => rfl
    | succ j ih => simpa only [Function.iterate_succ_apply',step] using
        (congrArg (fun e : Fin n × Fin n => (e.2,contourSucc N r e.1 e.2)) ih)
  let k := Function.minimalPeriod step seed
  have hkp : 0 < k := Function.minimalPeriod_pos_of_mem_periodicPts (hi.mem_periodicPts seed)
  let T : Fin k → D := fun i => step^[i.val] seed
  have hnext : ∀ i, T (next i) = step (T i) := by
    intro i
    change step^[(i.val+1)%k] seed = step (step^[i.val] seed)
    by_cases hi : i.val+1 < k
    · rw [Nat.mod_eq_of_lt hi,Function.iterate_succ_apply']
    · have he : i.val+1=k := by omega
      rw [he,Nat.mod_self]
      rw [← Function.iterate_succ_apply' (f := step),show i.val.succ=k by omega]
      exact (Function.iterate_minimalPeriod (f := step) (x := seed)).symm
  have hTi : Function.Injective T := by
    intro i j h
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt h)
  let s : Fin k → Fin n := fun i => (T i).val.1
  have hp : ∀ i, (s i,s (next i)) = (T i).val := by
    intro i
    change ((T i).val.1,(T (next i)).val.1) = (T i).val
    rw [hnext]
  have hd : ∀ i, ContourDart N r (N.faces.toFinset \ R188.regionFaces N r f) (s i) (s (next i)) := by
    intro i
    have ht := (T i).property
    change ContourDart N r _ (s i,s (next i)).1 (s i,s (next i)).2
    rw [hp]
    exact ht
  refine ⟨k,s,hkp,fun i => Or.inr (suppEdge_dir hr (hd i).1),hd,?_,?_,?_⟩
  · intro i j hij
    exact hTi (Subtype.ext ((hp i).symm.trans (hij.trans (hp j))))
  · intro i
    have hh := congrArg (fun z : D => z.val.2) (hnext i)
    change (T (next i)).val.2 = contourSucc N r (T i).val.1 (T i).val.2 at hh
    exact (congrArg Prod.snd (hp (next i))).trans (hh.trans (by rw [← hp i]))
  · intro a b
    constructor
    · rintro ⟨i,hi,hj⟩
      exact ⟨i.val,(hit i.val).symm.trans ((hp i).symm.trans (Prod.ext hi hj))⟩
    · rintro ⟨j,hj⟩
      let i : Fin k := ⟨j%k,Nat.mod_lt _ hkp⟩
      have he : (T i).val=(a,b) := by
        change (step^[j%k] seed).val=(a,b)
        rw [Function.iterate_mod_minimalPeriod_eq,hit]
        exact hj
      exact ⟨i,Prod.mk.inj ((hp i).trans he)⟩

/-- The local proof also identifies exactly the winding-p faces at any vertex
of the orbit. This is the invariant propagated along the old row. -/
theorem regional_star_at (r : Fin c → Fin n) (hr : N.IsRow r) (f : Tri n)
    (s : Fin d → Fin n)
    (hd : ∀ i, ContourDart N r (N.faces.toFinset \ R188.regionFaces N r f) (s i) (s (next i)))
    (hnext : ∀ i, s (next (next i)) = contourSucc N r (s i) (s (next i)))
    (P : Tri n → ℤ) (hP : N.IsWinding s P)
    (a b : Fin n) (hab : ∃ i, s i = a ∧ s (next i) = b)
    (z : Fin n) (hbz : Net.SuppEdge r b z) :
    (N.faceOf z b ∈ R188.regionFaces N r f → ∃ i, s i = b ∧ s (next i) = z) ∧
    (N.faceOf b z ∈ R188.regionFaces N r f → ∃ i, s i = z ∧ s (next i) = b) ∧
    (∀ g ∈ N.faces, b ∈ g.verts → (P g = P f ↔ g ∈ R188.regionFaces N r f)) := by
  apply regional_star r hr (R188.regionFaces N r f) s ?_ hnext P hP (P f)
    (regional_constant r s (R221o.sub_support hd) P hP f) ?_ a b hab z hbz
  · intro i
    have he := suppEdge_dir hr (hd i).1
    exact ⟨(hd i).1,by
      simpa only [Finset.mem_sdiff,List.mem_toFinset,
        (N.faceOf_spec (N.dirEdges_symm _ he)).1,true_and,not_not] using (hd i).2⟩
  · intro x y he hn
    by_contra h
    exact hn (R191.region_boundary_support r f he h)

end Chambers.R231s
