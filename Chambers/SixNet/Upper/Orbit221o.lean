import Chambers.SixNet.Upper.Glue207
import Chambers.SixNet.Upper.Length208
import Chambers.SixNet.Upper.List206
import Mathlib.Data.List.ChainOfFn
import Mathlib.Topology.LocallyFinite
import Chambers.SixNet.Upper.Orbit220
import Chambers.SixNet.Upper.Proof206
import Chambers.SixNet.Upper.Winding209

/-! Round 221 (Opus seat). `R205.ContourOrbit` for every face set `F`, on every net, generalizing Sol's
`R220.contourOrbit_empty`. The orbit of a seed dart is closed (i) under reversal of wire darts (both faces off `F`),
by exterior constancy of its winding, and (ii) under passage between frontier darts whose left faces lie in one
non-support region of `F`, by Sol's `R220.frontier_subrow_difference`. A scan of one cyclic link then gives every
dart at every vertex the orbit reaches. Add-only; no definition is repeated; nothing is assumed. -/

namespace Chambers.R221o
open PC R205 R206 Classical
variable {n c d : ℕ} {N : Net n}

/-- Across a spoke that is not a support edge of `R`, both faces have the same status in `F`. -/
theorem same_status {R : Fin c → Fin n} {F : Finset (Tri n)} (hC : R203.ContourData N R F)
    {x y : Fin n} (he : (x, y) ∈ dirEdges N.faces) (hn : ¬ Net.SuppEdge R x y) :
    (N.faceOf x y ∈ F ↔ N.faceOf y x ∈ F) := by
  have h := R180.winding_differences hC.2.2.1 he
  rw [R184.chain_zero_of_not_support R x y hn] at h
  by_cases h1 : N.faceOf x y ∈ F <;> by_cases h2 : N.faceOf y x ∈ F <;> simp [h1, h2] at h ⊢

/-- A row of contour darts has support inside the support of `R`. -/
theorem sub_support {R : Fin c → Fin n} {F : Finset (Tri n)} {S : Fin d → Fin n}
    (hd : ∀ i, ContourDart N R F (S i) (S (next i))) :
    ∀ a b, Net.SuppEdge S a b → Net.SuppEdge R a b := by
  rintro a b ⟨i, _, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩
  · simpa only [h1, h2] using (hd i).1
  · exact (R185.supp_symm R b a).mp (by simpa only [h1, h2] using (hd i).1)

theorem pp_iff_card (S : Fin d → Fin n) (a b : Fin n) :
    (∃ i, S i = a ∧ S (next i) = b) ↔ 0 < (Finset.univ.filter fun i => S i = a ∧ S (next i) = b).card := by
  rw [Finset.card_pos]
  constructor
  · rintro ⟨i, h⟩; exact ⟨i, by simp [h]⟩
  · rintro ⟨i, hi⟩; exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- PROVED: a closed row of contour darts traversing a wire edge (both faces off `F`) one way traverses it the
other way too. -/
theorem wire_reverse {R : Fin c → Fin n} {F : Finset (Tri n)} (hC : R203.ContourData N R F)
    {S : Fin d → Fin n} (hS : N.IsRow S) (hd : ∀ i, ContourDart N R F (S i) (S (next i)))
    {a b : Fin n} (he : (a, b) ∈ dirEdges N.faces) (h1 : N.faceOf a b ∉ F) (h2 : N.faceOf b a ∉ F)
    (h : ∃ i, S i = a ∧ S (next i) = b) : ∃ i, S i = b ∧ S (next i) = a := by
  obtain ⟨P, hP⟩ := R209.integer_winding N S hS
  have hc := R220.subrow_exterior_constant R F hC S (sub_support hd) P hP _ _
    (N.faceOf_spec he).1 (N.faceOf_spec (N.dirEdges_symm _ he)).1 h1 h2
  have hw := R180.winding_differences hP he
  rw [hc, sub_self, R194.chain_counts] at hw
  rw [pp_iff_card] at h ⊢
  omega

/-- PROVED: two frontier darts whose left faces lie in one non-support region of `R` are traversed equally often by
any closed row of contour darts; in particular one is in the row when the other is. -/
theorem frontier_component {R : Fin c → Fin n} {F : Finset (Tri n)} (hC : R203.ContourData N R F)
    {S : Fin d → Fin n} (hS : N.IsRow S) (hd : ∀ i, ContourDart N R F (S i) (S (next i)))
    {a b a' b' : Fin n} (he : (a, b) ∈ dirEdges N.faces) (he' : (a', b') ∈ dirEdges N.faces)
    (hin : N.faceOf a b ∈ F) (hout : N.faceOf b a ∉ F)
    (hin' : N.faceOf a' b' ∈ F) (hout' : N.faceOf b' a' ∉ F)
    (hpath : Relation.ReflTransGen (N.RegionAdj R) (N.faceOf a b) (N.faceOf a' b'))
    (h : ∃ i, S i = a ∧ S (next i) = b) : ∃ i, S i = a' ∧ S (next i) = b' := by
  obtain ⟨P, hP⟩ := R209.integer_winding N S hS
  obtain ⟨g, hg, hgF⟩ := hC.2.1
  have h1 := R220.frontier_subrow_difference R F hC S hd P hP g hg hgF a b he hin hout
  have h2 := R220.frontier_subrow_difference R F hC S hd P hP g hg hgF a' b' he' hin' hout'
  have hpath' : Relation.ReflTransGen (N.RegionAdj S) (N.faceOf a b) (N.faceOf a' b') := by
    apply Relation.ReflTransGen.mono _ hpath
    rintro f g' ⟨hf, hg', e, h1e, h2e, hn⟩
    exact ⟨hf, hg', e, h1e, h2e, fun hs => hn (sub_support hd _ _ hs)⟩
  have heq := R184.winding_region hP hpath'
  rw [pp_iff_card] at h ⊢
  omega

/-- PROVED: star closure for every `F`. If a closed row of contour darts obeying the installed successor contains
one dart into `b`, it contains every contour dart out of `b` and every contour dart into `b`. -/
theorem star_closed {R : Fin c → Fin n} {F : Finset (Tri n)} (hR : N.IsRow R)
    (hC : R203.ContourData N R F)
    {S : Fin d → Fin n} (hS : N.IsRow S) (hd : ∀ i, ContourDart N R F (S i) (S (next i)))
    (hnext : ∀ i, S (next (next i)) = contourSucc N R (S i) (S (next i)))
    (a b : Fin n) (hab : ∃ i, S i = a ∧ S (next i) = b) (z : Fin n) (hbz : Net.SuppEdge R b z) :
    (ContourDart N R F b z → ∃ i, S i = b ∧ S (next i) = z) ∧
    (ContourDart N R F z b → ∃ i, S i = z ∧ S (next i) = b) := by
  let P := fun x y => ∃ i, S i = x ∧ S (next i) = y
  have hdart : ∀ x y, P x y → ContourDart N R F x y := by
    rintro x y ⟨i, hi, hj⟩
    simpa only [hi, hj] using hd i
  have ha : (b, a) ∈ dirEdges N.faces :=
    suppEdge_dir hR ((R185.supp_symm R a b).mp (hdart a b hab).1)
  let t := fun k => (N.succAt b)^[k] a
  have htE : ∀ k, (b, t k) ∈ dirEdges N.faces := fun k => R182.iterate_neighbour ha k
  have hright : ∀ j, N.faceOf (t (j+1)) b = N.faceOf b (t j) := by
    intro j
    show N.faceOf ((N.succAt b)^[j+1] a) b = _
    rw [Function.iterate_succ_apply']
    exact N.faceOf_succAt (htE j)
  have run : ∀ l m, (∀ j, l < j → j ≤ l+m → ¬ Net.SuppEdge R b (t j)) →
      (N.faceOf b (t (l+m)) ∈ F ↔ N.faceOf b (t l) ∈ F) ∧
      Relation.ReflTransGen (N.RegionAdj R) (N.faceOf b (t l)) (N.faceOf b (t (l+m))) := by
    intro l m
    induction m with
    | zero => intro _; exact ⟨Iff.rfl, .refl⟩
    | succ m ih =>
      intro hskip
      obtain ⟨h1, h2⟩ := ih (fun j hj hjk => hskip j hj (by omega))
      have hn : ¬ Net.SuppEdge R b (t (l+m+1)) := hskip (l+m+1) (by omega) (by omega)
      have hs := same_status hC (htE (l+m+1)) hn
      rw [hright (l+m)] at hs
      refine ⟨hs.trans h1, h2.tail ?_⟩
      have hf : N.faceOf b (t (l+m)) ∈ N.faces := (N.faceOf_spec (htE (l+m))).1
      have hg := N.faceOf_spec (htE (l+m+1))
      have hx := (N.faceOf_spec (N.dirEdges_symm _ (htE (l+m+1)))).2
      rw [hright (l+m)] at hx
      exact ⟨hf, hg.1, (t (l+m+1), b), hx, hg.2, fun h => hn ((R185.supp_symm R _ _).mp h)⟩
  have scan : ∀ k, k ≤ (linkOf N.faces b).length →
      (∃ l, l ≤ k ∧ (∀ j, l < j → j ≤ k → ¬ Net.SuppEdge R b (t j)) ∧
        (P (t l) b ∨ (P b (t l) ∧ N.faceOf b (t l) ∈ F))) ∧
      (0 < k → Net.SuppEdge R b (t k) →
        (ContourDart N R F b (t k) → P b (t k)) ∧ (ContourDart N R F (t k) b → P (t k) b)) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨⟨0, le_rfl, fun j h1 h2 => by omega, Or.inl hab⟩, fun h => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨l, hl, hskip, hst⟩ := (ih (by omega)).1
      by_cases hs : Net.SuppEdge R b (t (k+1))
      · obtain ⟨hstat, hpath⟩ := run l (k-l) (fun j h1 h2 => hskip j h1 (by omega))
        rw [show l + (k-l) = k by omega] at hstat hpath
        rcases hst with h1 | ⟨h1, hF⟩
        · have hiter : ∀ j, (N.succAt b)^[j] (t l) = t (j+l) := fun j =>
            (Function.iterate_add_apply (N.succAt b) j l a).symm
          have hsucc : contourSucc N R (t l) b = t (k+1) := by
            have hh := R206.contourSucc_eq_of_first (N := N) R (t l) b (k+1-l) (by omega) (by omega) ?_ ?_
            · simpa only [hiter, show k+1-l+l = k+1 by omega] using hh
            · rw [hiter, show k+1-l+l = k+1 by omega]; exact hs
            · intro j hj hjlt; rw [hiter]; exact hskip (j+l) (by omega) (by omega)
          have hout : P b (t (k+1)) := by
            obtain ⟨i, hi, hj⟩ := h1
            exact ⟨next i, hj, by rw [hnext i, hi, hj, hsucc]⟩
          have hlF : N.faceOf b (t l) ∉ F := (hdart _ _ h1).2
          have hkF : N.faceOf b (t k) ∉ F := fun h => hlF (hstat.mp h)
          by_cases hk1 : N.faceOf b (t (k+1)) ∈ F
          · exact ⟨⟨k+1, le_rfl, fun j h1 h2 => by omega, Or.inr ⟨hout, hk1⟩⟩,
              fun _ _ => ⟨fun _ => hout, fun hd' => absurd hk1 hd'.2⟩⟩
          · have hin : P (t (k+1)) b := wire_reverse hC hS hd (htE (k+1)) hk1
              (by rw [hright k]; exact hkF) hout
            exact ⟨⟨k+1, le_rfl, fun j h1 h2 => by omega, Or.inl hin⟩, fun _ _ => ⟨fun _ => hout, fun _ => hin⟩⟩
        · have hkF : N.faceOf b (t k) ∈ F := hstat.mpr hF
          have hk1 : N.faceOf b (t (k+1)) ∉ F := by
            rcases hC.2.2.2.2 b (t (k+1)) hs with h | h
            · exact h
            · exact absurd (by rw [hright k]; exact hkF) h
          have hin : P (t (k+1)) b := frontier_component hC hS hd (htE l) (N.dirEdges_symm _ (htE (k+1)))
            hF (hdart _ _ h1).2 (by rw [hright k]; exact hkF) hk1 (by rw [hright k]; exact hpath) h1
          exact ⟨⟨k+1, le_rfl, fun j h1 h2 => by omega, Or.inl hin⟩,
            fun _ _ => ⟨fun hd' => absurd (by rw [hright k]; exact hkF) hd'.2, fun _ => hin⟩⟩
      · refine ⟨⟨l, by omega, fun j h1 h2 => ?_, hst⟩, fun _ h => absurd h hs⟩
        rcases Nat.lt_or_ge j (k+1) with h | h
        · exact hskip j h1 (by omega)
        · rwa [show j = k+1 by omega]
  have horbit := orbit_spec (N.linkSupport_nodup b) (N.mem_linkSupport_iff.mpr ha)
    (fun x hx => N.succAt_mem_linkSupport hx)
    (fun x hx y hy => N.exists_iterate_of_reflTransGen ((N.link b).2 x hx y hy))
  have hbzE := suppEdge_dir hR hbz
  obtain ⟨k, hk, hkz⟩ := horbit.2.2 z (N.mem_linkSupport_iff.mpr hbzE)
  have hlen : (linkSupport N.faces b).length = (linkOf N.faces b).length := by
    simp only [linkSupport, List.length_map]
  have hD : 3 ≤ (linkOf N.faces b).length := (N.link b).1
  have hper : t (linkOf N.faces b).length = a := R206.link_period ha
  by_cases h0 : k = 0
  · subst h0
    have hz : t (linkOf N.faces b).length = z := hper.trans hkz
    have h := (scan _ le_rfl).2 (by omega) (by rw [hz]; exact hbz)
    rw [hz] at h
    exact h
  · have h := (scan k (by omega)).2 (by omega) (by simpa only [t, hkz] using hbz)
    simpa only [t, hkz] using h

/-- PROVED: the complete `ContourOrbit` conclusion for every face set, on every net, from a valid row with one move
and the existing weak `ContourData`. -/
theorem contourOrbit_general (R : Fin c → Fin n) (F : Finset (Tri n)) (hR : N.IsRow R)
    (hm : ∃ i, R i ≠ R (next i)) (hC : R203.ContourData N R F) :
    ∃ k, ∃ S : Fin k → Fin n, ActualContour N R F S := by
  obtain ⟨j, hj⟩ := hm
  have hsj : Net.SuppEdge R (R j) (R (next j)) := ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨x, y, hxy, j0, hj0⟩ : ∃ x y, ContourDart N R F x y ∧ ∃ j0, R j0 = y := by
    rcases hC.2.2.2.2 _ _ hsj with h | h
    · exact ⟨R (next j), R j, ⟨(R185.supp_symm R _ _).mp hsj, h⟩, j, rfl⟩
    · exact ⟨R j, R (next j), ⟨hsj, h⟩, next j, rfl⟩
  let e : Dart N R F := ⟨(x, y), hxy⟩
  obtain ⟨k, S, hk, hS, hd, hi, hnext, himage⟩ := R220.dart_orbit_row R F hR hC e
  have hseed : ∃ i, S i = x ∧ S (next i) = y := (himage x y).mpr ⟨0, rfl⟩
  have star := star_closed hR hC hS hd hnext
  have hsurj : Function.Surjective (next : Fin k → Fin k) :=
    Finite.surjective_of_injective SixNetLower.next_injective
  have hpred : ∀ v, (∃ i, S i = v) → ∃ a, ∃ l, S l = a ∧ S (next l) = v := by
    rintro v ⟨i, hi⟩
    obtain ⟨l, hl⟩ := hsurj i
    exact ⟨S l, l, rfl, by rw [hl]; exact hi⟩
  have hactive : ∀ i, ∃ a, ∃ l, S l = a ∧ S (next l) = R i := by
    have go : ∀ m, ∃ a, ∃ l, S l = a ∧ S (next l) = R (next^[m] j0) := by
      intro m
      induction m with
      | zero => obtain ⟨l, hl, hl'⟩ := hseed; exact ⟨x, l, hl, hl'.trans hj0.symm⟩
      | succ m ih =>
        obtain ⟨a, l, hl, hl'⟩ := ih
        rw [Function.iterate_succ_apply']
        by_cases he : R (next^[m] j0) = R (next (next^[m] j0))
        · exact ⟨a, l, hl, hl'.trans he⟩
        · have hs : Net.SuppEdge R (R (next^[m] j0)) (R (next (next^[m] j0))) :=
            ⟨next^[m] j0, he, Or.inl ⟨rfl, rfl⟩⟩
          obtain ⟨h1, h2⟩ := star a _ ⟨l, hl, hl'⟩ _ hs
          rcases hC.2.2.2.2 _ _ hs with hF | hF
          · obtain ⟨u, hu, hu'⟩ := h2 ⟨(R185.supp_symm R _ _).mp hs, hF⟩
            exact hpred _ ⟨u, hu⟩
          · obtain ⟨u, hu, hu'⟩ := h1 ⟨hs, hF⟩
            exact ⟨_, u, hu, hu'⟩
    intro i
    obtain ⟨m, hm⟩ := R194.next_reaches j0 i
    simpa only [hm] using go m
  have hcover : ∀ a b, ContourDart N R F a b ↔ ∃ i, (S i, S (next i)) = (a, b) := by
    intro a b
    constructor
    · intro hab
      have hinc : ∃ x', ∃ l, S l = x' ∧ S (next l) = a := by
        obtain ⟨i, hne, ⟨ha, _⟩ | ⟨_, ha⟩⟩ := hab.1
        · obtain ⟨x', l, h1, h2⟩ := hactive i; exact ⟨x', l, h1, h2.trans ha⟩
        · obtain ⟨x', l, h1, h2⟩ := hactive (next i); exact ⟨x', l, h1, h2.trans ha⟩
      obtain ⟨x', l, h1, h2⟩ := hinc
      obtain ⟨u, hu, hu'⟩ := (star x' a ⟨l, h1, h2⟩ b hab.1).1 hab
      exact ⟨u, Prod.ext hu hu'⟩
    · rintro ⟨i, hi⟩
      have ha := congrArg Prod.fst hi
      have hb := congrArg Prod.snd hi
      change S i = a at ha
      change S (next i) = b at hb
      simpa only [ha, hb] using hd i
  have hmove : ∀ i, S i ≠ S (next i) := fun i he => N.dirEdge_ne (suppEdge_dir hR (hd i).1) he
  exact ⟨k, S, R206.dartCounts_of_enumeration R F S hmove hi hcover, hnext⟩

/-- PROVED: the round-205 premise `ContourOrbit` holds on every net. -/
theorem contourOrbit (N : Net n) : ContourOrbit N := by
  intro _ c r F hb _ hC
  exact contourOrbit_general r F hb.1 (exists_move_of_balanced hb) hC

end Chambers.R221o
