import Chambers.SixNet.Upper.Chain203
import Chambers.SixNet.Upper.Strip229o

/-! Round 229, Opus seat (item 384(b)(1), (d)): the finish. If no balanced row of length `balLen` has a cone on it,
every slot has sectors of at least two faces on both sides, both strips are balanced rows of length `balLen`, every
neighbour of a vertex on such a row is on such a row, and all degrees are 6: impossible. -/

namespace Chambers.R229o
open Classical
variable {n c : ℕ} {N : Net n}

/-- The hypothesis of the finish: no balanced row of length `balLen` has a cone: every visited
vertex has deficit zero. -/
def NoCone (N : Net n) : Prop :=
  ∀ (c : ℕ) (r : Fin c → Fin n), N.Balanced r → (Net.rowLen r : ℕ∞) = N.balLen → ∀ i, N.deficit (r i) = 0

/-- RouteContour's negation on a 6-net: no pause-free balanced row of length `balLen` is a contour row. -/
def NoSuccess (N : Net n) : Prop :=
  ¬ ∃ (c : ℕ) (r : Fin c → Fin n) (F : Finset (Tri n)), N.Balanced r ∧ (Net.rowLen r : ℕ∞) = N.balLen ∧
    (∀ i, r i ≠ r (next i)) ∧ R203.ContourData N r F

/-! ## Sector sizes from positions in the link -/

/-- The number of `succAt x` steps from `a` to `b` (below the degree), for neighbours `a`, `b` of `x`; otherwise
`nbrPos`'s defaults are used. -/
noncomputable def sec (N : Net n) (x a b : Fin n) : ℕ :=
  (N.nbrPos x b + (linkOf N.faces x).length - N.nbrPos x a) % (linkOf N.faces x).length

theorem mod_aux {p q d : ℕ} (hp : p < d) (hq : q < d) : (p + (q + d - p) % d) % d = q := by
  rcases le_or_gt p q with h | h
  · rw [show q + d - p = (q - p) + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show q - p < d by omega),
      show p + (q - p) = q by omega, Nat.mod_eq_of_lt hq]
  · rw [Nat.mod_eq_of_lt (show q + d - p < d by omega), show p + (q + d - p) = q + d by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hq]

theorem iter_edge {x a : Fin n} (ha : (x, a) ∈ dirEdges N.faces) (m : ℕ) :
    (x, (N.succAt x)^[m] a) ∈ dirEdges N.faces := by
  induction m with
  | zero => exact ha
  | succ m ih => rw [Function.iterate_succ_apply']; exact N.succAt_mem ih

theorem iter_pos {x a : Fin n} (ha : (x, a) ∈ dirEdges N.faces) (m : ℕ) :
    N.nbrPos x ((N.succAt x)^[m] a) = (N.nbrPos x a + m) % (linkOf N.faces x).length := by
  have hd : 3 ≤ (linkOf N.faces x).length := (N.link x).1
  induction m with
  | zero => rw [Nat.add_zero, Nat.mod_eq_of_lt (N.nbrPos_lt ha)]; rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', N.nbrPos_succAt (iter_edge ha m), ih, ← Nat.add_assoc, Nat.add_mod _ 1,
      Nat.mod_mod, ← Nat.add_mod]

theorem iter_sec {x a b : Fin n} (ha : (x, a) ∈ dirEdges N.faces) (hb : (x, b) ∈ dirEdges N.faces) :
    (N.succAt x)^[sec N x a b] a = b := by
  apply N.nbrPos_inj (iter_edge ha _) hb
  rw [iter_pos ha]
  exact mod_aux (N.nbrPos_lt ha) (N.nbrPos_lt hb)

theorem sec_lt (x a b : Fin n) : sec N x a b < (linkOf N.faces x).length :=
  Nat.mod_lt _ (by have := (N.link x).1; omega)

theorem sec_pos {x a b : Fin n} (ha : (x, a) ∈ dirEdges N.faces) (hb : (x, b) ∈ dirEdges N.faces) (h : a ≠ b) :
    1 ≤ sec N x a b := by
  by_contra h0
  have h1 := iter_sec ha hb
  rw [show sec N x a b = 0 by omega] at h1
  exact h h1

theorem sec_add {x a b : Fin n} (ha : (x, a) ∈ dirEdges N.faces) (hb : (x, b) ∈ dirEdges N.faces) (h : a ≠ b) :
    sec N x a b + sec N x b a = (linkOf N.faces x).length := by
  have hne : N.nbrPos x a ≠ N.nbrPos x b := fun e => h (N.nbrPos_inj ha hb e)
  have la := N.nbrPos_lt ha
  have lb := N.nbrPos_lt hb
  unfold sec
  generalize N.nbrPos x a = p at *
  generalize N.nbrPos x b = q at *
  generalize (linkOf N.faces x).length = d at *
  rcases lt_or_gt_of_ne hne with h | h
  · rw [show q + d - p = (q - p) + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (show p + d - q < d by omega)]
    omega
  · rw [show p + d - q = (p - q) + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show p - q < d by omega),
      Nat.mod_eq_of_lt (show q + d - p < d by omega)]
    omega

/-! ## Shortcuts -/

/-- PROVED: replacing the vertex of slot `next i` by `w i` changes the chain by `ε` times a face's boundary and
gives a shorter balanced row, when the old row is pause-free with no cone on it. -/
theorem shortcut (h6 : N.SixNet) {w : Fin c → Fin n} (hb : N.Balanced w) (hm : ∀ i, w i ≠ w (next i))
    (hflat : ∀ i, N.deficit (w i) = 0) (i : Fin c) (hab : N.Near (w i) (w (next (next i))))
    (F : Tri n) (hFf : F ∈ N.faces) (ε : ℤ)
    (hch : ∀ e, edgeVec (w i) (w (next (next i))) e - edgeVec (w i) (w (next i)) e -
      edgeVec (w (next i)) (w (next (next i))) e = ε * F.bdry e)
    (hv : ε ≠ 0 → ∀ v ∈ F.verts, ∃ j, w j = v) :
    N.Balanced (Function.update w (next i) (w i)) ∧
      Net.rowLen (Function.update w (next i) (w i)) < Net.rowLen w := by
  set j := next i with hj
  set w' := Function.update w j (w i) with hw'
  have hij : i ≠ j := fun h => hm i (by rw [← hj, ← h])
  have hjj : next j ≠ j := fun h => hm j (by rw [h])
  have hw'i : w' i = w i := Function.update_of_ne hij _ _
  have hw'j : w' j = w i := Function.update_self _ _ _
  have hw'nj : w' (next j) = w (next j) := Function.update_of_ne hjj _ _
  have hother : ∀ t, t ≠ i → t ≠ j → w' t = w t ∧ w' (next t) = w (next t) := by
    intro t hti htj
    refine ⟨Function.update_of_ne htj _ _, Function.update_of_ne ?_ _ _⟩
    intro h
    exact hti (SixNetLower.next_injective h)
  have hpt : ∀ e t, edgeVec (w' t) (w' (next t)) e = edgeVec (w t) (w (next t)) e +
      ((if t = i then -edgeVec (w i) (w j) e else 0) +
        (if t = j then edgeVec (w i) (w (next j)) e - edgeVec (w j) (w (next j)) e else 0)) := by
    intro e t
    by_cases hti : t = i
    · subst hti
      rw [if_pos rfl, if_neg hij, ← hj, hw'i, hw'j, SixNetLower.edgeVec_self]
      ring
    by_cases htj : t = j
    · subst htj
      rw [if_neg hti, if_pos rfl, hw'j, hw'nj]
      ring
    rw [if_neg hti, if_neg htj, (hother t hti htj).1, (hother t hti htj).2]
    ring
  have hchain : ∀ e, Net.walkChain w' e = Net.walkChain w e + ε * F.bdry e := by
    intro e
    unfold Net.walkChain
    rw [Finset.sum_congr rfl (fun t _ => hpt e t), Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), ← hch e]
    ring
  obtain ⟨-, Q, hQ, -⟩ := id hb
  have hQ' : N.IsWinding w' (fun f => Q f + ε * if f = F then 1 else 0) := by
    intro e
    simp only [add_mul, Finset.sum_add_distrib, hQ e, hchain e, mul_assoc, ← Finset.mul_sum, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', if_pos (List.mem_toFinset.mpr hFf)]
  have hrow : N.IsRow w' := by
    intro t
    by_cases hti : t = i
    · subst hti; rw [← hj, hw'i, hw'j]; exact Or.inl rfl
    by_cases htj : t = j
    · subst htj; rw [hw'j, hw'nj]; exact hab
    rw [(hother t hti htj).1, (hother t hti htj).2]
    exact hb.1 t
  refine ⟨balanced_of_release h6 hb hQ hrow hQ' hflat ?_, ?_⟩
  · intro f _ hne v hv'
    have hfF : f = F := by by_contra h; simp [h] at hne
    have hε : ε ≠ 0 := by intro h; simp [h] at hne
    subst hfF
    exact Or.inl (hv hε v hv')
  · have hlen : Net.rowLen w = c := by
      unfold Net.rowLen
      rw [Finset.filter_true_of_mem (fun t _ => hm t), Finset.card_univ, Fintype.card_fin]
    rw [hlen]
    unfold Net.rowLen
    have hsub : (Finset.univ.filter fun t => w' t ≠ w' (next t)) ⊆ Finset.univ.erase i := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl
      exact ht (by rw [← hj, hw'i, hw'j])
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    have : 0 < c := Fin.pos i
    omega

/-! ## Reversal -/

theorem balanced_rev {w : Fin c → Fin n} (hb : N.Balanced w) : N.Balanced (w ∘ Fin.rev) := by
  obtain ⟨hr, Q, hQ, hbal⟩ := hb
  refine ⟨R205.isRow_rev hr, fun f => -Q f, ?_, fun ℓ => ?_⟩
  · intro e
    rw [R223.walkChain_rev]
    simp only [neg_mul, Finset.sum_neg_distrib, hQ e, Pi.neg_apply]
  · have he : N.levelSet (w ∘ Fin.rev) (fun f => -Q f) ℓ = N.levelSet w Q (-ℓ) := by
      ext v
      simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun i h => h1 (Fin.rev i) (by rw [Fin.rev_rev]; exact h), fun f hf hvf => by
          have := h2 f hf hvf; omega⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun i => h1 (Fin.rev i), fun f hf hvf => by have := h2 f hf hvf; omega⟩
    rw [he]
    exact hbal (-ℓ)

theorem rev_next (x : Fin c) : Fin.rev (next x) = R223.prev (Fin.rev x) := by
  simp [R223.prev, Fin.rev_rev]

/-- The slot of the reversed row whose three vertices are those of slot `σ i'` of `w`, read backwards. -/
theorem rev_slot (w : Fin c → Fin n) (i' : Fin c) :
    (w ∘ Fin.rev) i' = w (next (next (R223.prev (R223.prev (Fin.rev i'))))) ∧
      (w ∘ Fin.rev) (next i') = w (next (R223.prev (R223.prev (Fin.rev i')))) ∧
      (w ∘ Fin.rev) (next (next i')) = w (R223.prev (R223.prev (Fin.rev i'))) := by
  simp only [Function.comp_apply, R223.next_prev, rev_next]
  exact ⟨trivial, trivial, trivial⟩

/-! ## The finish -/

theorem edge_of_moving {w : Fin c → Fin n} (hr : N.IsRow w) (hm : ∀ i, w i ≠ w (next i)) (i : Fin c) :
    (w i, w (next i)) ∈ dirEdges N.faces := (hr i).resolve_left (hm i)

theorem deg_six {v : Fin n} (h : N.deficit v = 0) : (linkOf N.faces v).length = 6 := by
  unfold Net.deficit at h; omega

/-- PROVED: on a pause-free balanced row of length `balLen` with no cone on it, no slot is a U-turn and both
sectors of every slot have at least two faces (else a shortcut is a shorter balanced row). -/
theorem flat_slots (h6 : N.SixNet) (H : NoCone N) {w : Fin c → Fin n} (hb : N.Balanced w)
    (hl : (Net.rowLen w : ℕ∞) = N.balLen) (hm : ∀ i, w i ≠ w (next i)) (i : Fin c) :
    w i ≠ w (next (next i)) ∧ 2 ≤ sec N (w (next i)) (w i) (w (next (next i))) ∧
      2 ≤ sec N (w (next i)) (w (next (next i))) (w i) := by
  have hflat := H c w hb hl
  have hE := edge_of_moving hb.1 hm
  have hxa : (w (next i), w i) ∈ dirEdges N.faces := N.dirEdges_symm _ (hE i)
  have hxb : (w (next i), w (next (next i))) ∈ dirEdges N.faces := hE (next i)
  have short : ∀ (F : Tri n), F ∈ N.faces → ∀ ε : ℤ, N.Near (w i) (w (next (next i))) →
      (∀ e, edgeVec (w i) (w (next (next i))) e - edgeVec (w i) (w (next i)) e -
        edgeVec (w (next i)) (w (next (next i))) e = ε * F.bdry e) →
      (ε ≠ 0 → ∀ v ∈ F.verts, ∃ j, w j = v) → False := by
    intro F hFf ε hab hch hv
    obtain ⟨hb', hlt⟩ := shortcut h6 hb hm hflat i hab F hFf ε hch hv
    have h1 := R180.balLen_le_rowLen hb'
    rw [← hl] at h1
    exact absurd (ENat.coe_le_coe.mp h1) (not_le.mpr hlt)
  have hab : w i ≠ w (next (next i)) := by
    intro h
    refine short (N.faceOf (w (next i)) (w i)) (N.faceOf_spec hxa).1 0 (Or.inl h) (fun e => ?_)
      (fun h0 => absurd rfl h0)
    rw [← h, SixNetLower.edgeVec_self, SixNetLower.edgeVec_swap (w (next i)) (w i)]
    ring
  refine ⟨hab, ?_, ?_⟩
  · have h1 := sec_pos hxa hxb hab
    by_contra h2
    have hs : N.succAt (w (next i)) (w i) = w (next (next i)) := by
      have := iter_sec hxa hxb
      rwa [show sec N (w (next i)) (w i) (w (next (next i))) = 1 by omega] at this
    refine short (N.faceOf (w (next i)) (w i)) (N.faceOf_spec hxa).1 1
      (Or.inr (hs ▸ succAt_edge hxa)) (fun e => ?_) (fun _ v hv => ?_)
    · rw [bdry_faceOf hxa, hs, SixNetLower.edgeVec_swap (w i) (w (next i)),
        SixNetLower.edgeVec_swap (w (next i)) (w (next (next i)))]
      ring
    · rcases mem_verts_faceOf hxa hv with rfl | rfl | rfl
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨next (next i), hs.symm⟩
  · have h1 := sec_pos hxb hxa (Ne.symm hab)
    by_contra h2
    have hs : N.succAt (w (next i)) (w (next (next i))) = w i := by
      have := iter_sec hxb hxa
      rwa [show sec N (w (next i)) (w (next (next i))) (w i) = 1 by omega] at this
    have hba : (w (next (next i)), w i) ∈ dirEdges N.faces := hs ▸ succAt_edge hxb
    refine short (N.faceOf (w (next i)) (w (next (next i)))) (N.faceOf_spec hxb).1 (-1)
      (Or.inr (N.dirEdges_symm _ hba)) (fun e => ?_) (fun _ v hv => ?_)
    · rw [bdry_faceOf hxb, hs, SixNetLower.edgeVec_swap (w (next (next i))) (w i)]
      ring
    · rcases mem_verts_faceOf hxb hv with rfl | rfl | rfl
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨i, hs.symm⟩

/-- PROVED: every neighbour of a vertex on a pause-free balanced row of length `balLen` lies on a balanced row of
length `balLen` (the row itself, its right strip, or the right strip of its reversal), when no such row has a
cone on it. -/
theorem neighbour_on_flat (h6 : N.SixNet) (H : NoCone N) {w : Fin c → Fin n} (hb : N.Balanced w)
    (hl : (Net.rowLen w : ℕ∞) = N.balLen) (hm : ∀ i, w i ≠ w (next i)) (i : Fin c) {u : Fin n}
    (hu : (w (next i), u) ∈ dirEdges N.faces) :
    ∃ (d : ℕ) (r : Fin d → Fin n), N.Balanced r ∧ (Net.rowLen r : ℕ∞) = N.balLen ∧ ∃ t, r t = u := by
  have hflat := H c w hb hl
  have hE := edge_of_moving hb.1 hm
  have hS := flat_slots h6 H hb hl hm
  set kR : Fin c → ℕ := fun j => sec N (w (next j)) (w j) (w (next (next j))) with hkR
  set kL : Fin c → ℕ := fun j => sec N (w (next j)) (w (next (next j))) (w j) with hkL
  have hdeg : ∀ j, (linkOf N.faces (w (next j))).length = 6 := fun j => deg_six (hflat (next j))
  have hsum : ∀ j, kR j + kL j = 6 := fun j =>
    (sec_add (N.dirEdges_symm _ (hE j)) (hE (next j)) (hS j).1).trans (hdeg j)
  have hFR : Fans N w kR := ⟨hE, fun j => (hS j).2.1, fun j => by have := hsum j; omega,
    fun j => iter_sec (N.dirEdges_symm _ (hE j)) (hE (next j))⟩
  set σ : Fin c → Fin c := fun i' => R223.prev (R223.prev (Fin.rev i')) with hσdef
  have hσ := rev_slot (n := n) w
  have hE' : ∀ i', ((w ∘ Fin.rev) i', (w ∘ Fin.rev) (next i')) ∈ dirEdges N.faces := by
    intro i'
    rw [(hσ i').1, (hσ i').2.1]
    exact N.dirEdges_symm _ (hE (next (σ i')))
  have hFL : Fans N (w ∘ Fin.rev) (fun i' => kL (σ i')) := ⟨hE', fun i' => (hS (σ i')).2.2,
    fun i' => by have := hsum (σ i'); omega, fun i' => by
      change (N.succAt ((w ∘ Fin.rev) (next i')))^[kL (σ i')] ((w ∘ Fin.rev) i') = (w ∘ Fin.rev) (next (next i'))
      rw [(hσ i').1, (hσ i').2.1, (hσ i').2.2]
      exact iter_sec (hE (next (σ i'))) (N.dirEdges_symm _ (hE (σ i')))⟩
  have hbR := strip_balanced h6 hb hFR hflat
  have hbL := strip_balanced h6 (balanced_rev hb) hFL (fun i' => hflat _)
  have hσinj : Function.Injective σ := by
    intro p q h
    have h' := congrArg (fun z => next (next z)) h
    simp only [hσdef, R223.next_prev] at h'
    exact Fin.rev_injective h'
  have hσbij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσinj
  have hlenL : Net.rowLen (strip N (w ∘ Fin.rev) (fun i' => kL (σ i'))) = ∑ j, (kL j - 2) := by
    rw [strip_rowLen hFL]
    exact hσbij.sum_comp (fun j => kL j - 2)
  have hlenR : Net.rowLen (strip N w kR) = ∑ j, (kR j - 2) := strip_rowLen hFR
  have hw : Net.rowLen w = c := by
    unfold Net.rowLen
    rw [Finset.filter_true_of_mem (fun t _ => hm t), Finset.card_univ, Fintype.card_fin]
  have htot : ∑ j, (kR j - 2) + ∑ j, (kL j - 2) = 2 * c := by
    rw [← Finset.sum_add_distrib]
    have : ∀ j, kR j - 2 + (kL j - 2) = 2 := fun j => by
      have h1 := hsum j
      have h2 : 2 ≤ kR j := (hS j).2.1
      have h3 : 2 ≤ kL j := (hS j).2.2
      omega
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hgeR := R180.balLen_le_rowLen hbR
  have hgeL := R180.balLen_le_rowLen hbL
  rw [← hl, hw] at hgeR hgeL
  rw [hlenR] at hgeR
  rw [hlenL] at hgeL
  have hgeR' := ENat.coe_le_coe.mp hgeR
  have hgeL' := ENat.coe_le_coe.mp hgeL
  have hLR : (Net.rowLen (strip N w kR) : ℕ∞) = N.balLen := by
    rw [← hl, hw, hlenR]; congr 1; omega
  have hLL : (Net.rowLen (strip N (w ∘ Fin.rev) (fun i' => kL (σ i'))) : ℕ∞) = N.balLen := by
    rw [← hl, hw, hlenL]; congr 1; omega
  have hxa : (w (next i), w i) ∈ dirEdges N.faces := N.dirEdges_symm _ (hE i)
  have hmu := iter_sec hxa hu
  have hm6 : sec N (w (next i)) (w i) u < 6 := hdeg i ▸ sec_lt _ _ _
  set m := sec N (w (next i)) (w i) u with hmdef
  by_cases hmR : m ≤ kR i
  · by_cases hm0 : m = 0
    · rw [hm0] at hmu
      exact ⟨c, w, hb, hl, i, hmu⟩
    by_cases hmk : m = kR i
    · refine ⟨c, w, hb, hl, next (next i), ?_⟩
      rw [← hFR.last i, ← hmu, hmk]
      rfl
    obtain ⟨t, ht⟩ := strip_mem hFR i (m := m) (by omega) (by omega)
    exact ⟨_, _, hbR, hLR, t, ht.trans hmu⟩
  · have hsplit : m = (m - kR i) + kR i := by omega
    have hu2 : (N.succAt (w (next i)))^[m - kR i] (w (next (next i))) = u := by
      have hl' : (N.succAt (w (next i)))^[kR i] (w i) = w (next (next i)) := hFR.last i
      have hadd : (N.succAt (w (next i)))^[m] (w i) =
          (N.succAt (w (next i)))^[m - kR i] ((N.succAt (w (next i)))^[kR i] (w i)) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
      rw [← hmu, hadd, hl']
    set i' := Fin.rev (next (next i)) with hi'
    have hσi : σ i' = i := by simp [hσdef, hi', R223.prev_next]
    have hx' : (w ∘ Fin.rev) (next i') = w (next i) := by
      rw [(hσ i').2.1]; exact congrArg (fun z => w (next z)) hσi
    have ha' : (w ∘ Fin.rev) i' = w (next (next i)) := by
      rw [(hσ i').1]; exact congrArg (fun z => w (next (next z))) hσi
    obtain ⟨t, ht⟩ := strip_mem hFL i' (m := m - kR i) (by omega) (by
      have := hsum i; simp only [hσi]; omega)
    refine ⟨_, _, hbL, hLL, t, ht.trans ?_⟩
    change (N.succAt ((w ∘ Fin.rev) (next i')))^[m - kR i] ((w ∘ Fin.rev) i') = u
    rw [hx', ha', hu2]

/-- PROVED: with no cone on any balanced row of length `balLen`, a 6-net is impossible: the vertices on such rows
are closed under adjacency, so they are all the vertices, and all deficits would be 0. -/
theorem false_of_noCone (h6 : N.SixNet) (H : NoCone N) : False := by
  obtain ⟨c0, r0, hb0, hl0⟩ := R188.exists_shortest_balanced N h6
  have hc0 : 0 < c0 := by
    rcases Nat.eq_zero_or_pos c0 with h | h
    · subst h; exact absurd hb0 (R180.empty_not_balanced r0)
    · exact h
  let Z : Fin n → Prop := fun v =>
    ∃ (d : ℕ) (r : Fin d → Fin n), N.Balanced r ∧ (Net.rowLen r : ℕ∞) = N.balLen ∧ ∃ t, r t = v
  have hZ0 : Z (r0 ⟨0, hc0⟩) := ⟨c0, r0, hb0, hl0, _, rfl⟩
  have hstep : ∀ v u, Z v → (v, u) ∈ dirEdges N.faces → Z u := by
    rintro v u ⟨d, r, hb, hl, t, rfl⟩ hvu
    obtain ⟨d', S, -, hS, -, hSl, hSi, hSm⟩ := R196.moving_representative r hb
    have hmem : r t ∈ Finset.univ.image S := by rw [hSi]; exact Finset.mem_image_of_mem r (Finset.mem_univ t)
    obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hmem
    have hl' : (Net.rowLen S : ℕ∞) = N.balLen := by rw [hSl]; exact hl
    have hsn : S (next (R223.prev s)) = r t := by rw [R223.next_prev]; exact hs
    exact neighbour_on_flat h6 H hS hl' hSm (R223.prev s) (by rw [hsn]; exact hvu)
  have hall : ∀ v, Z v := by
    intro v
    have hreach := (SimpleGraph.reachable_iff_reflTransGen (r0 ⟨0, hc0⟩) v).mp (N.connected.preconnected _ _)
    induction hreach with
    | refl => exact hZ0
    | tail _ hadj ih =>
      rcases ((SimpleGraph.fromRel_adj _ _ _).mp hadj).2 with h | h
      · exact hstep _ _ ih h
      · exact hstep _ _ ih (N.dirEdges_symm _ h)
  have hz : ∀ v, N.deficit v = 0 := fun v => by
    obtain ⟨d, r, hb, hl, t, rfl⟩ := hall v
    exact H d r hb hl t
  have h12 := N.sum_deficit
  simp [hz] at h12

/-- PROVED: RouteContour from the statement that, with no success, no balanced row of length `balLen` has a
cone on it (383(b)(1) to (4), to be proved). -/
theorem routeContour_of_noCone (h : N.SixNet → NoSuccess N → NoCone N) : R203.RouteContour N := by
  intro h6
  by_contra hn
  exact false_of_noCone h6 (h h6 hn)

end Chambers.R229o
