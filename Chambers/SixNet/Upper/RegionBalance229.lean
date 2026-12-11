import Chambers.SixNet.Upper.Count229

namespace Chambers.R229s
open Classical R205 R206
variable {n c : ℕ} {N : Net n}

/-- The first support hit needs only the old row, not an indicator winding. -/
theorem first_support (r : Fin c → Fin n) (hr : N.IsRow r) {a b : Fin n}
    (hab : Net.SuppEdge r a b) :
    ∃ k, 0 < k ∧ k ≤ (linkOf N.faces b).length ∧
      contourSucc N r a b = (N.succAt b)^[k] a ∧
      Net.SuppEdge r b ((N.succAt b)^[k] a) ∧
      ∀ j, 0 < j → j < k → ¬ Net.SuppEdge r b ((N.succAt b)^[j] a) := by
  have hba := (R185.supp_symm r a b).mp hab
  have he := suppEdge_dir hr hba
  have hper := link_period he
  have hL : 3 ≤ (linkOf N.faces b).length := (N.link b).1
  unfold contourSucc
  cases hf : (List.range' 1 (linkOf N.faces b).length).find?
      (fun k => decide (Net.SuppEdge r b ((N.succAt b)^[k] a))) with
  | none =>
    exfalso
    rw [List.find?_range'_eq_none] at hf
    have hh := hf (linkOf N.faces b).length (by omega) (by omega)
    rw [hper] at hh
    simp [hba] at hh
  | some k =>
    rw [List.find?_range'_eq_some] at hf
    obtain ⟨hp, hk, hlt⟩ := hf
    rw [List.mem_range'_1] at hk
    refine ⟨k, by omega, by omega, by simp, of_decide_eq_true hp, ?_⟩
    intro j hj hjk
    have hh := hlt j (by omega) hjk
    simpa using hh

/-- The first support scan stays in its old right region. -/
theorem region_successor (r : Fin c → Fin n) (hr : N.IsRow r) (f : Tri n)
    (a b : Fin n)
    (hd : ContourDart N r (N.faces.toFinset \ R188.regionFaces N r f) a b) :
    ContourDart N r (N.faces.toFinset \ R188.regionFaces N r f) b (contourSucc N r a b) := by
  obtain ⟨k, hk, hkL, heq, hs, hskip⟩ := first_support r hr hd.1
  have he : (b,a) ∈ dirEdges N.faces := suppEdge_dir hr ((R185.supp_symm r a b).mp hd.1)
  let t := fun j => (N.succAt b)^[j] a
  have ht : ∀ j, (b, t j) ∈ dirEdges N.faces := fun j => R182.iterate_neighbour he j
  have hR0 : N.faceOf b a ∈ R188.regionFaces N r f := by
    simpa only [Finset.mem_sdiff, List.mem_toFinset, (N.faceOf_spec he).1, true_and, not_not] using hd.2
  have scan : ∀ j, j < k → N.faceOf b (t j) ∈ R188.regionFaces N r f := by
    intro j
    induction j with
    | zero => intro _; exact hR0
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hface : N.faceOf (t (j+1)) b = N.faceOf b (t j) := by
        simpa only [t, Function.iterate_succ_apply'] using N.faceOf_succAt (ht j)
      have hnew := N.faceOf_spec (ht (j+1))
      have hold := N.faceOf_spec (N.dirEdges_symm _ (ht (j+1)))
      have hstep : N.RegionAdj r (N.faceOf b (t j)) (N.faceOf b (t (j+1))) := by
        refine ⟨(N.faceOf_spec (ht j)).1, hnew.1, (t (j+1),b), ?_, hnew.2, ?_⟩
        · rw [← hface]; exact hold.2
        · intro h
          exact hskip (j+1) (by omega) hj ((R185.supp_symm r _ _).mp h)
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hnew.1,
        ((Finset.mem_filter.mp hprev).2).tail hstep⟩
  have hlast := scan (k-1) (by omega)
  have hface := N.faceOf_succAt (ht (k-1))
  have hk' : N.succAt b (t (k-1)) = t k := by
    dsimp only [t]
    rw [← Function.iterate_succ_apply' (f := N.succAt b), show (k-1).succ = k by omega]
  rw [hk'] at hface
  rw [heq]
  refine ⟨hs, ?_⟩
  have hright : N.faceOf (t k) b ∈ R188.regionFaces N r f := hface ▸ hlast
  exact fun h => (Finset.mem_sdiff.mp h).2 hright

/-- The support-only dart successor is injective, including bridge tips. -/
theorem support_successor_injective (r : Fin c → Fin n) (hr : N.IsRow r)
    (a b u v : Fin n) (hab : Net.SuppEdge r a b) (huv : Net.SuppEdge r u v)
    (heq : (b, contourSucc N r a b) = (v, contourSucc N r u v)) : (a,b) = (u,v) := by
  obtain ⟨rfl, hs⟩ := Prod.mk.inj heq
  obtain ⟨k, hk, hkD, hks, -, hskipk⟩ := first_support r hr hab
  obtain ⟨l, hl, hlD, hls, -, hskipl⟩ := first_support r hr huv
  have ha := (R185.supp_symm r a b).mp hab
  have hu := (R185.supp_symm r u b).mp huv
  have h := first_return_injective (N.succAt b) (Net.SuppEdge r b)
    (linkOf N.faces b).length a u ha hu (link_period (suppEdge_dir hr ha)) (link_period (suppEdge_dir hr hu))
    k l hk hl hkD hlD hskipk hskipl (hks.symm.trans (hs.trans hls))
  exact Prod.ext h rfl

/-- Equal incoming and outgoing regional dart counts, derived from the local scan. -/
theorem region_darts_balanced (r : Fin c → Fin n) (hr : N.IsRow r) (f : Tri n) :
    let F := N.faces.toFinset \ R188.regionFaces N r f
    ∀ v, (Finset.univ.filter fun e : Dart N r F => e.val.1 = v).card =
      (Finset.univ.filter fun e : Dart N r F => e.val.2 = v).card := by
  intro F v
  let g : Dart N r F → Dart N r F := fun e =>
    ⟨(e.val.2, contourSucc N r e.val.1 e.val.2), region_successor r hr f _ _ e.property⟩
  have hinj : Function.Injective g := by
    intro e h heh
    apply Subtype.ext
    exact support_successor_injective r hr _ _ _ _ e.property.1 h.property.1 (congrArg Subtype.val heh)
  let e := Equiv.ofBijective g ⟨hinj, Finite.surjective_of_injective hinj⟩
  have hlabel : ∀ x, (e x).val.1 = x.val.2 := fun _ => rfl
  symm
  apply Finset.card_bij (fun x _ => e x)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlabel x).trans (Finset.mem_filter.mp hx).2⟩
  · intro x _ y _ hxy
    exact e.injective hxy
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hlabel, e.apply_symm_apply]
    exact (Finset.mem_filter.mp hy).2
end Chambers.R229s
