import Chambers.SixNet.Upper.Region230s

namespace Chambers.R231s
open Classical R205 R206 R229s R230s
variable {n c d : ℕ} {N : Net n}

/-- A closed regional subrow has constant winding on its old face region. -/
theorem regional_constant (r : Fin c → Fin n) (s : Fin d → Fin n)
    (hsub : ∀ a b, Net.SuppEdge s a b → Net.SuppEdge r a b)
    (P : Tri n → ℤ) (hP : N.IsWinding s P) (f : Tri n) :
    ∀ g ∈ R188.regionFaces N r f, P g = P f := by
  intro g hg
  exact (R184.winding_region hP
    (region_reach_subsupport r s hsub (Finset.mem_filter.mp hg).2)).symm

/-- Star closure needs constancy on the chosen region, rather than an indicator
winding of the old row. Spokes with neither face in the region may be skipped. -/
theorem regional_star (r : Fin c → Fin n) (hr : N.IsRow r)
    (L : Finset (Tri n)) (s : Fin d → Fin n)
    (hd : ∀ i, Net.SuppEdge r (s i) (s (next i)) ∧ N.faceOf (s (next i)) (s i) ∈ L)
    (hnext : ∀ i, s (next (next i)) = contourSucc N r (s i) (s (next i)))
    (P : Tri n → ℤ) (hP : N.IsWinding s P) (p : ℤ)
    (hconst : ∀ f ∈ L, P f = p)
    (hsame : ∀ x y, (x,y) ∈ dirEdges N.faces → ¬ Net.SuppEdge r x y →
      (N.faceOf x y ∈ L ↔ N.faceOf y x ∈ L))
    (a b : Fin n) (hab : ∃ i, s i = a ∧ s (next i) = b)
    (z : Fin n) (hbz : Net.SuppEdge r b z) :
    (N.faceOf z b ∈ L → ∃ i, s i = b ∧ s (next i) = z) ∧
    (N.faceOf b z ∈ L → ∃ i, s i = z ∧ s (next i) = b) ∧
    (∀ g ∈ N.faces, b ∈ g.verts → (P g = p ↔ g ∈ L)) := by
  let Q := fun x y => ∃ i, s i = x ∧ s (next i) = y
  have hD : ∀ x y, Q x y → Net.SuppEdge r x y ∧ N.faceOf y x ∈ L := by
    rintro x y ⟨i,hi,hj⟩
    simpa only [hi,hj] using hd i
  have hzcount : ∀ x y, ¬ Q x y →
      (Finset.univ.filter fun i => s i = x ∧ s (next i) = y).card = 0 := by
    intro x y hn
    exact Nat.eq_zero_of_not_pos (fun hp => hn ((R221o.pp_iff_card s x y).mpr hp))
  have ha : (b,a) ∈ dirEdges N.faces :=
    suppEdge_dir hr ((R185.supp_symm r a b).mp (hD a b hab).1)
  let t := fun k => (N.succAt b)^[k] a
  have htE : ∀ k, (b,t k) ∈ dirEdges N.faces := fun k => R182.iterate_neighbour ha k
  have hright : ∀ k, N.faceOf (t (k+1)) b = N.faceOf b (t k) := by
    intro k
    simpa only [t,Function.iterate_succ_apply'] using N.faceOf_succAt (htE k)
  have scan : ∀ k, k ≤ (linkOf N.faces b).length →
      ((∃ l, l ≤ k ∧ Q (t l) b ∧
        (∀ j, l < j → j ≤ k → ¬ Net.SuppEdge r b (t j)) ∧ N.faceOf b (t k) ∈ L) ∨
        P (N.faceOf b (t k)) ≠ p) ∧
      (0 < k → Net.SuppEdge r b (t k) →
        (N.faceOf (t k) b ∈ L → Q b (t k)) ∧
        (N.faceOf b (t k) ∈ L → Q (t k) b)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Or.inl ⟨0,le_rfl,hab,fun j h1 h2 => by omega,(hD a b hab).2⟩,
        fun h => by omega⟩
    | succ k ih =>
      intro hk
      have hw := R180.winding_differences hP (htE (k+1))
      rw [hright k,R194.chain_counts] at hw
      rcases (ih (by omega)).1 with ⟨l,hl,hin,hskip,hL⟩ | hoff
      · by_cases hs : Net.SuppEdge r b (t (k+1))
        · have hiter : ∀ j, (N.succAt b)^[j] (t l) = t (j+l) := fun j =>
            (Function.iterate_add_apply (N.succAt b) j l a).symm
          have hsucc : contourSucc N r (t l) b = t (k+1) := by
            have hh := R206.contourSucc_eq_of_first (N := N) r (t l) b (k+1-l)
              (by omega) (by omega) ?_ ?_
            · simpa only [hiter,show k+1-l+l=k+1 by omega] using hh
            · rw [hiter,show k+1-l+l=k+1 by omega]; exact hs
            · intro j hj hjlt; rw [hiter]; exact hskip (j+l) (by omega) (by omega)
          have hout : Q b (t (k+1)) := by
            obtain ⟨i,hi,hj⟩ := hin
            exact ⟨next i,hj,by rw [hnext i,hi,hj,hsucc]⟩
          have hpold := hconst _ hL
          by_cases hnew : N.faceOf b (t (k+1)) ∈ L
          · have hpnew := hconst _ hnew
            have hpos := (R221o.pp_iff_card s _ _).mp hout
            have hin' : Q (t (k+1)) b := (R221o.pp_iff_card s _ _).mpr (by omega)
            exact ⟨Or.inl ⟨k+1,le_rfl,hin',fun j hj hj' => by omega,hnew⟩,
              fun _ _ => ⟨fun _ => hout,fun _ => hin'⟩⟩
          · have hn : ¬ Q (t (k+1)) b := fun h => hnew (hD _ _ h).2
            have hc := hzcount _ _ hn
            have hpos := (R221o.pp_iff_card s _ _).mp hout
            have hpnew : P (N.faceOf b (t (k+1))) ≠ p := by omega
            exact ⟨Or.inr hpnew,fun _ _ => ⟨fun _ => hout,fun h => (hnew h).elim⟩⟩
        · have hsL := hsame _ _ (htE (k+1)) hs
          rw [hright k] at hsL
          exact ⟨Or.inl ⟨l,by omega,hin,fun j hj hj' => by
            by_cases he : j=k+1
            · simpa only [he] using hs
            · exact hskip j hj (by omega),hsL.mpr hL⟩,fun _ h => (hs h).elim⟩
      · have hnot : N.faceOf b (t k) ∉ L := fun h => hoff (hconst _ h)
        have hnout : ¬ Q b (t (k+1)) := by
          intro h
          exact hnot (by rw [← hright k]; exact (hD _ _ h).2)
        have hco := hzcount _ _ hnout
        by_cases hnew : N.faceOf b (t (k+1)) ∈ L
        · have hpnew := hconst _ hnew
          have hin' : Q (t (k+1)) b := (R221o.pp_iff_card s _ _).mpr (by omega)
          exact ⟨Or.inl ⟨k+1,le_rfl,hin',fun j hj hj' => by omega,hnew⟩,
            fun _ _ => ⟨fun h => (hnot (by rw [← hright k]; exact h)).elim,fun _ => hin'⟩⟩
        · have hni : ¬ Q (t (k+1)) b := fun h => hnew (hD _ _ h).2
          have hci := hzcount _ _ hni
          have hpnew : P (N.faceOf b (t (k+1))) ≠ p := by omega
          exact ⟨Or.inr hpnew,fun _ _ =>
            ⟨fun h => (hnot (by rw [← hright k]; exact h)).elim,fun h => (hnew h).elim⟩⟩
  have horbit := orbit_spec (N.linkSupport_nodup b) (N.mem_linkSupport_iff.mpr ha)
    (fun x hx => N.succAt_mem_linkSupport hx)
    (fun x hx y hy => N.exists_iterate_of_reflTransGen ((N.link b).2 x hx y hy))
  have hlen : (linkSupport N.faces b).length = (linkOf N.faces b).length := by
    simp only [linkSupport,List.length_map]
  have hlevel : ∀ g ∈ N.faces, b ∈ g.verts → (P g = p ↔ g ∈ L) := by
    intro g hg hbg
    obtain ⟨y,hy⟩ := Tri.exists_mem_dirEdges_of_mem_verts hbg
    have he := N.mem_dirEdges_of_mem_face hg hy
    obtain ⟨k,hk,hky⟩ := horbit.2.2 y (N.mem_linkSupport_iff.mpr he)
    have hface : N.faceOf b (t k) = g := by
      rw [show t k = y from hky]
      exact N.faceOf_eq_of_mem hg hy
    constructor
    · intro hp
      rcases (scan k (by omega)).1 with ⟨l,hl,hin,hskip,hL⟩ | hn
      · rwa [hface] at hL
      · exact (hn (hface ▸ hp)).elim
    · exact hconst g
  have hboth : (N.faceOf z b ∈ L → Q b z) ∧ (N.faceOf b z ∈ L → Q z b) := by
    obtain ⟨k,hk,hkz⟩ := horbit.2.2 z (N.mem_linkSupport_iff.mpr (suppEdge_dir hr hbz))
    have hlen : (linkSupport N.faces b).length = (linkOf N.faces b).length := by
      simp only [linkSupport,List.length_map]
    by_cases h0 : k=0
    · subst h0
      have hz : t (linkOf N.faces b).length = z := (R206.link_period ha).trans hkz
      have h := (scan _ le_rfl).2 (by have := (N.link b).1; omega) (by rw [hz]; exact hbz)
      simpa only [hz] using h
    · have h := (scan k (by omega)).2 (by omega) (by simpa only [t,hkz] using hbz)
      simpa only [t,hkz] using h
  exact ⟨hboth.1,hboth.2,hlevel⟩

end Chambers.R231s
