import Chambers.Tube.TwoSides
import Chambers.Tube.Turn
import Chambers.Grow.Pattern

/-!
# The two ends of a tube (spec notes/g1-specs/2026-12-16-converse-r1.md, §3 and §9)

A tube of period `(c − b, b)`, `b < c`, `3 ≤ c`, sign 1 and length `T > c` has two end pieces, each of deficit 6
(`NetTube.exists_ends`), and the net has a balanced closed walk of length at most `c` (`NetTube.balLen_le`). -/

namespace Chambers

open Classical Tube Net NetTube Grow Chambers.Disc

variable {n : ℕ} {N : Net n} {T c b : ℕ}

namespace NetTube

variable (Z : NetTube N (Strip.per c b) T 1)

/-- A lattice triangle that meets the open strip is a triangle of a rung, whose height is that of its highest corner. -/
theorem tri_rung (hb : b < c) {p v : ℤ × ℤ} (hv : v ∈ dirs) (hA : Act (Strip.per c b) T p v) : ∃ t s y,
    rungFace N Z.col (t, s, y) = N.faceOf (Z.φ p) (Z.φ (p + v)) ∧ 0 < ht c b s y ∧ ht c b s y < T + c ∧
      height (Strip.per c b) p ≤ ht c b s y ∧ height (Strip.per c b) (p + v) ≤ ht c b s y ∧
      height (Strip.per c b) (p + rot v) ≤ ht c b s y ∧
      ht c b s y ≤ height (Strip.per c b) p + c ∧ (ht c b s y = height (Strip.per c b) p ∨
      ht c b s y = height (Strip.per c b) (p + v) ∨ ht c b s y = height (Strip.per c b) (p + rot v)) := by
  have hccw := Z.ccw hv hA
  obtain ⟨x, y⟩ := p
  have hb' : (b : ℤ) < c := by exact_mod_cast hb
  have hh : ∀ d : ℤ × ℤ, height (Strip.per c b) ((x, y) + d) = height (Strip.per c b) (x, y) + (b * d.1 - (c - b) * d.2) :=
    fun d => by simp only [height, Strip.per, Prod.fst_add, Prod.snd_add]; ring
  have hc : ∀ s y' : ℤ, ht c b s y' = height (Strip.per c b) (x, y) + (b * (s - y' - x) - (c - b) * (y' - y)) :=
    fun s y' => by simp only [ht, height, Strip.per]; ring
  unfold Act at hA
  simp only [hh] at hA ⊢
  set H := height (Strip.per c b) (x, y)
  have f1 := hccw.faceOf_rot
  have f2 := hccw.rot.faceOf_rot
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [rot, Prod.mk_add_mk] at hA hccw f1 f2 ⊢
  · refine ⟨false, x + y + 1, y, ?_, ?_⟩
    · simp only [rungFace, col]; congr 2 <;> ext <;> simp <;> ring
    · rw [hc]; ring_nf at hA ⊢; simp only [true_or, or_true, and_true]; omega
  · refine ⟨true, x + y, y, ?_, ?_⟩
    · simp only [rungFace, col]; congr 2 <;> ext <;> simp <;> ring
    · rw [hc]; ring_nf at hA ⊢; simp only [true_or, and_true]; omega
  · refine ⟨false, x + y, y, ?_, ?_⟩
    · rw [← f1, ← f2]; simp only [rungFace, col]; congr 2 <;> ext <;> simp <;> ring
    · rw [hc]; ring_nf at hA ⊢; simp only [true_or, and_true]; omega
  · refine ⟨true, x + y - 1, y - 1, ?_, ?_⟩
    · rw [← f1, ← f2]; simp only [rungFace, col]; congr 2 <;> ext <;> simp <;> ring
    · rw [hc]; ring_nf at hA ⊢; simp only [or_true, and_true]; omega
  · refine ⟨false, x + y, y - 1, ?_, ?_⟩
    · rw [← f1]; simp only [rungFace, col]; congr 2 <;> ext <;> simp <;> ring
    · rw [hc]; ring_nf at hA ⊢; simp only [or_true, and_true]; omega
  · refine ⟨true, x + y, y - 1, ?_, ?_⟩
    · rw [← f1]; simp only [rungFace, col]; congr 2 <;> ext <;> simp <;> ring
    · rw [hc]; ring_nf at hA ⊢; simp only [true_or, or_true, and_true]; omega

/-- A face with a corner on the open tube is the face of a lattice triangle at that corner, and the tube covers it. -/
theorem face_inner {f : Tri n} (hf : f ∈ N.faces) {z : ℤ × ℤ} (h0 : 0 < height (Strip.per c b) z)
    (h1 : height (Strip.per c b) z < T) (hv : Z.φ z ∈ f.verts) :
    ∃ v ∈ dirs, Act (Strip.per c b) T z v ∧ f = N.faceOf (Z.φ z) (Z.φ (z + v)) ∧ Z.Covers f := by
  obtain ⟨x, hx, rfl⟩ := exists_dir hf hv
  obtain ⟨v, hv', rfl⟩ := Z.neighbour h0 h1 hx
  have hA : Act (Strip.per c b) T z v := ⟨.inl h1, .inl h0⟩
  refine ⟨v, hv', hA, rfl, ?_⟩
  obtain ⟨Δ, hΔ⟩ := exists_isTri z hv'
  refine ⟨Δ, hΔ.active.mpr hA, ?_⟩
  rw [hΔ.match_eq, (Z.ccw hv' hA).match_one]; exact one_ne_zero

variable (hb : b < c) (hc : 3 ≤ c) (hT : c < T)
include hb hc hT

theorem ring_edge (s : ℤ) : (Z.ring s, Z.ring (s + 1)) ∈ dirEdges N.faces := by
  obtain ⟨a1, a2⟩ := ring_ht (b := b) hc s
  have hd : Dev N c b Z.col 0 (T + c - 1) := Z.dev hb.le
  rcases (win_stair (by omega : 0 < c) hb.le (c : ℤ)).step s with h | h
  · obtain ⟨-, r⟩ := hd.rung (s + 1) (win c b c s) (by rw [ht_right]; omega) (by rw [ht_right]; omega)
    rw [add_sub_cancel_right] at r
    simp only [ring, path, h]; exact r.1
  · obtain ⟨r, -⟩ := hd.rung s (win c b c s) a1 (by omega)
    simp only [ring, path, h]; exact r.1

/-- **The low side of the ring.** -/
theorem exists_low : ∃ A, Bounds N c Z.ring A ∧ ∀ t s y, 0 < ht c b s y → ht c b s y < T + c →
    (rungFace N Z.col (t, s, y) ∈ A ↔ ht c b s y ≤ c) := by
  have hper := Z.ring_per hb hc
  have hE := Z.ring_edge hb hc hT
  have hrow : N.IsRow (row c Z.ring) := fun i => by rw [row_next hper]; exact .inr (hE i.val)
  have hd : Dev N c b Z.col 0 (T + c - 1) := Z.dev hb.le
  obtain ⟨Q, hQ⟩ := R209.integer_winding N _ hrow
  obtain ⟨q, hq⟩ := Z.sides hb hc hT hQ
  have hmem : ∀ t s y, 0 < ht c b s y → ht c b s y < T + c → rungFace N Z.col (t, s, y) ∈ N.faces := by
    intro t s y h1 h2
    obtain ⟨r1, r2⟩ := hd.rung s y h1 (by omega)
    cases t
    · exact r2.face
    · exact r1.face
  -- a face that is not covered has no corner on the open tube
  have hcov : ∀ f ∈ N.faces, (∃ t s y, rungFace N Z.col (t, s, y) = f ∧ 0 < ht c b s y ∧ ht c b s y < T + c) ∨
      ∀ s, Z.ring s ∉ f.verts := by
    intro f hf
    by_cases h : ∃ s, Z.ring s ∈ f.verts
    · obtain ⟨s, hs⟩ := h
      obtain ⟨a1, a2⟩ := ring_ht (b := b) hc s
      rw [ht_eq] at a1 a2
      obtain ⟨v, hv, hA, rfl, -⟩ := Z.face_inner hf a1 (by omega) hs
      obtain ⟨t, s', y, e, h1, h2, -⟩ := Z.tri_rung hb hv hA
      exact .inl ⟨t, s', y, e, h1, h2⟩
    · exact .inr fun s hs => h ⟨s, hs⟩
  have two : ∀ f ∈ N.faces, Q f = q ∨ Q f = q - 1 := by
    intro f hf
    have h1 : 0 < ht c b 0 (win c b c 0) ∧ ht c b 0 (win c b c 0) ≤ c := ring_ht hc 0
    have hstart := hmem true 0 (win c b c 0) h1.1 (by omega)
    induction N.dual_connected hstart hf with
    | refl => left; rw [hq true _ _ h1.1 (by omega), if_pos h1.2]
    | @tail f g _ hfg ih =>
      obtain ⟨hf, hg, e, he, he'⟩ := hfg
      rcases hcov g hg with ⟨t, s, y, rfl, h2, h3⟩ | hno
      · rw [hq t s y h2 h3]; split_ifs <;> simp
      · have k := R180.winding_differences hQ (N.mem_dirEdges_of_mem_face hf he)
        rw [N.faceOf_eq_of_mem hf he, N.faceOf_eq_of_mem hg he'] at k
        have hz : Net.walkChain (row c Z.ring) (e.1, e.2) = 0 := by
          have hv1 : e.1 ∈ g.verts := by
            obtain ⟨p, q, r⟩ := g
            simp only [Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he'
            simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton]; tauto
          rw [walkChain_row hper]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [edgeVec, if_neg, if_neg, sub_zero]
          · rw [Prod.mk.injEq]; rintro ⟨h, -⟩; exact hno _ (h ▸ hv1)
          · rw [Prod.mk.injEq]; rintro ⟨h, -⟩; exact hno _ (h ▸ hv1)
        rw [hz] at k
        rw [show Q g = Q f by linarith]; exact ih hf
  refine ⟨N.faces.toFinset.filter fun f => Q f = q, ⟨hper, hE, fun f hf => by simp at hf; exact hf.1, ?_⟩, ?_⟩
  · refine R180.winding_of_differences hrow fun u w huw => ?_
    rw [← R180.winding_differences hQ huw]
    have f1 := (N.faceOf_spec huw).1
    have f2 := (N.faceOf_spec (N.dirEdges_symm _ huw)).1
    simp only [Finset.mem_filter, List.mem_toFinset, f1, f2, true_and]
    rcases two _ f1 with h1 | h1 <;> rcases two _ f2 with h2 | h2 <;> rw [h1, h2] <;> simp
  · intro t s y h1 h2
    simp only [Finset.mem_filter, List.mem_toFinset, hmem t s y h1 h2, true_and, hq t s y h1 h2]
    split_ifs with h <;> simp [h]

omit hb in
theorem ring_inj {s t : ℤ} (h : Z.ring s = Z.ring t) : ∃ k : ℤ, s = t + k * c := by
  obtain ⟨a1, a2⟩ := ring_ht (b := b) hc s
  obtain ⟨b1, b2⟩ := ring_ht (b := b) hc t
  obtain ⟨k, hk, -⟩ := Z.col_inj a1 (by omega) b1 (by omega) h
  exact ⟨k, hk⟩

/-- The sectors of the ring on its low side are those of the lattice path. -/
theorem ring_sectors {A : Finset (Tri n)} (hA : Bounds N c Z.ring A)
    (hlow : ∀ t s y, 0 < ht c b s y → ht c b s y < T + c → (rungFace N Z.col (t, s, y) ∈ A ↔ ht c b s y ≤ c)) :
    Sectors N c Z.ring A (Grow.turn (win c b c)) := by
  have hst := win_stair (by omega : 0 < c) hb.le (c : ℤ)
  have hb' : (b : ℤ) < c := by exact_mod_cast hb
  -- the data at a slot
  have key : ∀ s, ∃ p : ℤ × ℤ, ∃ v ∈ dirs, 0 < height (Strip.per c b) p ∧ height (Strip.per c b) p < T ∧ Z.φ p = Z.ring s ∧
      Z.φ (p + v) = Z.ring (s + 1) ∧ Z.φ (p + rot^[Grow.turn (win c b c) s] v) = Z.ring (s - 1) ∧
      0 < Grow.turn (win c b c) s ∧ Grow.turn (win c b c) s < 6 ∧
      ∀ j ≤ Grow.turn (win c b c) s, height (Strip.per c b) (p + rot^[j] v) ≤ c ∧ height (Strip.per c b) p ≤ c := by
    intro s
    obtain ⟨a1, a2⟩ := ring_ht (b := b) hc s
    obtain ⟨b1, b2⟩ := ring_ht (b := b) hc (s + 1)
    obtain ⟨d1, d2⟩ := ring_ht (b := b) hc (s - 1)
    have e1 := hst.step s
    have e2 := hst.step (s - 1)
    rw [sub_add_cancel] at e2
    set y := win c b c s with hy
    have hH : ∀ d : ℤ × ℤ, height (Strip.per c b) ((s - y, y) + d) = ht c b s y + (b * d.1 - (c - b) * d.2) := fun d => by
      simp only [ht, height, Strip.per, Prod.fst_add, Prod.snd_add]; ring
    refine ⟨(s - y, y), (1 - (win c b c (s + 1) - y), win c b c (s + 1) - y), ?_, by rw [← ht_eq]; exact a1,
      by rw [← ht_eq]; omega, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rcases e1 with h | h <;> rw [h] <;> simp
    · simp only [ring, path, col]; congr 1; ext <;> simp only [Prod.mk_add_mk] <;> ring
    · rcases e1 with h | h <;> rcases e2 with h' | h' <;>
        [have ht' : Grow.turn (win c b c) s = 3 := (by unfold Grow.turn; omega);
         have ht' : Grow.turn (win c b c) s = 4 := (by unfold Grow.turn; omega);
         have ht' : Grow.turn (win c b c) s = 2 := (by unfold Grow.turn; omega);
         have ht' : Grow.turn (win c b c) s = 3 := (by unfold Grow.turn; omega)] <;>
        (rw [ht', h]; simp only [ring, path, col, Function.iterate_succ, Function.iterate_zero, Function.comp, id, rot]
         congr 1; ext <;> simp only [Prod.mk_add_mk] <;> omega)
    · rcases e1 with h | h <;> rcases e2 with h' | h' <;> (unfold Grow.turn; omega)
    · rcases e1 with h | h <;> rcases e2 with h' | h' <;> (unfold Grow.turn; omega)
    · intro j hj
      rw [← ht_eq]
      refine ⟨?_, a2⟩
      rw [hH]
      rcases e1 with h | h <;> rcases e2 with h' | h' <;> rw [h] at b1 b2 ⊢ <;>
        [have ht' : Grow.turn (win c b c) s = 3 := (by unfold Grow.turn; omega);
         have ht' : Grow.turn (win c b c) s = 4 := (by unfold Grow.turn; omega);
         have ht' : Grow.turn (win c b c) s = 2 := (by unfold Grow.turn; omega);
         have ht' : Grow.turn (win c b c) s = 3 := (by unfold Grow.turn; omega)] <;> rw [ht'] at hj <;>
        (have e3 : ht c b (s - 1) (win c b c (s - 1)) = ht c b s y - b + c * (y - win c b c (s - 1)) := by
           unfold ht; ring
         rw [e3] at d1 d2
         have e4 : y - win c b c (s - 1) = 0 ∨ y - win c b c (s - 1) = 1 := by omega
         simp only [ht_right, ht_succ] at b1 b2
         interval_cases j <;> simp [rot] <;> rcases e4 with e4 | e4 <;> rw [e4] at d1 d2 <;> omega)
  have hdeg : ∀ s, (linkOf N.faces (Z.ring s)).length = 6 := fun s => by
    obtain ⟨p, v, -, h1, h2, h3, -⟩ := key s
    rw [← h3]; exact Z.flat p h1 h2
  have iter : ∀ {p v : ℤ × ℤ}, v ∈ dirs → 0 < height (Strip.per c b) p → height (Strip.per c b) p < T → ∀ j,
      rot^[j] v ∈ dirs ∧ (N.succAt (Z.φ p))^[j] (Z.φ (p + v)) = Z.φ (p + rot^[j] v) := by
    intro p v hv h1 h2 j
    induction j with
    | zero => exact ⟨hv, rfl⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.2]
      exact ⟨rot_mem ih.1, (Z.ccw ih.1 ⟨.inl h2, .inl h1⟩).2⟩
  have hturn : ∀ s, (N.succAt (Z.ring s))^[Grow.turn (win c b c) s] (Z.ring (s + 1)) = Z.ring (s - 1) := fun s => by
    obtain ⟨p, v, hv, h1, h2, h3, h4, h5, -⟩ := key s
    rw [← h3, ← h4, (iter hv h1 h2 _).2, h5]
  refine ⟨fun s => ?_, fun s => ?_, hturn, fun s j hj => ?_, fun s j h0 hj hS => ?_, fun s t h _ => ?_⟩
  · obtain ⟨p, v, -, -, -, -, -, -, h, -⟩ := key s; exact h
  · obtain ⟨p, v, -, -, -, -, -, -, -, h, -⟩ := key s; rw [hdeg]; omega
  · obtain ⟨p, v, hv, h1, h2, h3, h4, -, -, -, hj'⟩ := key s
    rw [← h3, ← h4, (iter hv h1 h2 j).2]
    obtain ⟨t, s', y, e, k1, k2, -, -, -, -, k3⟩ := Z.tri_rung hb (iter hv h1 h2 j).1 ⟨.inl h2, .inl h1⟩
    rw [← e, hlow t s' y k1 k2]
    have a1 := hj' j (by omega)
    have a2 := hj' (j + 1) (by omega)
    rw [Function.iterate_succ_apply'] at a2
    omega
  · have h6 : Grow.turn (win c b c) s < 6 := by
      obtain ⟨p, v, -, -, -, -, -, -, -, h, -⟩ := key s; exact h
    obtain ⟨i, hi⟩ := (hA.supp_iff (by omega)).mp hS
    have hper := per_mul hA.per
    rcases hi with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · obtain ⟨k, rfl⟩ := Z.ring_inj hc hT e1
      rw [show s + k * (c : ℤ) + 1 = s + 1 + k * c by ring, hper] at e2
      have := (iterate_eq_iff (hA.edge s) (i := 0) (j := j)).mp e2
      rw [hdeg] at this; omega
    · obtain ⟨k, hk⟩ := Z.ring_inj hc hT e2
      obtain rfl : i = s - 1 + k * c := by linarith
      rw [hper, ← hturn s] at e1
      have := (iterate_eq_iff (hA.edge s)).mp e1
      rw [hdeg] at this; omega
  · obtain ⟨k, hk⟩ := Z.ring_inj hc hT h
    exact ⟨-k, by rw [hk]; ring⟩

/-- The end pieces, the first of deficit at least 6, and the length of the ring as a balanced walk. -/
theorem exists_ends_low : ∃ (A : Finset (Tri n)) (K₀ K₁ : Finset (Fin n)), Z.Ends K₀ K₁ ∧ Bounds N c Z.ring A ∧
    (∀ v, v ∈ K₀ ↔ (∀ f ∈ N.faces, v ∈ f.verts → f ∈ A) ∧ ∀ s, Z.ring s ≠ v) ∧
    (∀ v ∈ K₁, ∀ f ∈ N.faces, v ∈ f.verts → f ∉ A) ∧
    6 ≤ ∑ v ∈ K₀, N.deficit v := by
  obtain ⟨A, hA, hlow⟩ := Z.exists_low hb hc hT
  have hc0 : 0 < c := by omega
  have hin : ∀ s, Z.Inner (Z.ring s) := fun s => by
    obtain ⟨a1, a2⟩ := ring_ht (b := b) hc s
    rw [ht_eq] at a1 a2
    exact ⟨_, a1, by omega, rfl⟩
  have hoff : ∀ {v}, ¬ Z.Inner v → ∀ s, Z.ring s ≠ v := fun hv s h => hv (h ▸ hin s)
  -- the face of an active triangle
  have act : ∀ Δ, Active (Strip.per c b) T Δ → ∀ z ∈ [(corners Δ).1, (corners Δ).2.1, (corners Δ).2.2],
      ∃ f ∈ N.faces, Z.φ z ∈ f.verts ∧ ∃ H : ℤ, (f ∈ A ↔ H ≤ c) ∧ H ≤ height (Strip.per c b) z + c ∧ height (Strip.per c b) z ≤ H := by
    intro Δ hΔ z hz
    obtain ⟨v, hv, hT'⟩ := exists_edge hz
    have hAct := hT'.active.mp hΔ
    obtain ⟨t, s, y, e, h1, h2, h3, -, -, h4, -⟩ := Z.tri_rung hb hv hAct
    have hcc := Z.ccw hv hAct
    exact ⟨_, hcc.face, by rw [hcc.verts]; simp, _, by rw [← e]; exact hlow t s y h1 h2, h4, h3⟩
  have hnoinner : ∀ f ∈ N.faces, ¬ Z.Covers f → ∀ v ∈ f.verts, ¬ Z.Inner v := by
    rintro f hf hcv _ hv ⟨z, h0, h1, rfl⟩
    obtain ⟨-, -, -, -, h⟩ := Z.face_inner hf h0 h1 hv
    exact hcv h
  set K₀ := Finset.univ.filter fun v => ¬ Z.Inner v ∧ ∀ f ∈ N.faces, v ∈ f.verts → f ∈ A with hK₀
  set K₁ := Finset.univ.filter fun v => ¬ Z.Inner v ∧ ∀ f ∈ N.faces, v ∈ f.verts → f ∉ A with hK₁
  have m0 : ∀ {v f}, ¬ Z.Inner v → f ∈ N.faces → v ∈ f.verts → f ∈ A → v ∈ K₀ := fun hv hf hvf h => by
    simp only [hK₀, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hv, fun g hg hvg => hA.const (hoff hv) hf hg hvf hvg h⟩
  have m1 : ∀ {v f}, ¬ Z.Inner v → f ∈ N.faces → v ∈ f.verts → f ∉ A → v ∈ K₁ := fun hv hf hvf h => by
    simp only [hK₁, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hv, fun g hg hvg h' => h (hA.const (hoff hv) hg hf hvg hvf h')⟩
  have hE : Z.Ends K₀ K₁ := by
    refine ⟨?_, fun v => ⟨?_, fun hv => ?_⟩, fun Δ hΔ z hz h0 hi => ?_, fun Δ hΔ z hz h1 hi => ?_, fun f hf hcv => ?_⟩
    · rw [Finset.disjoint_left]
      intro v h0 h1
      simp only [hK₀, hK₁, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
      obtain ⟨f, hf, hv⟩ := N.exists_face_of_vertex v
      exact h1.2 f hf hv (h0.2 f hf hv)
    · rintro (h | h)
      · exact (Finset.mem_filter.mp h).2.1
      · exact (Finset.mem_filter.mp h).2.1
    · obtain ⟨f, hf, hvf⟩ := N.exists_face_of_vertex v
      by_cases h : f ∈ A
      · exact .inl (m0 hv hf hvf h)
      · exact .inr (m1 hv hf hvf h)
    · obtain ⟨f, hf, hvf, H, h2, h3, h4⟩ := act Δ hΔ z hz
      exact m0 hi hf hvf (h2.mpr (by omega))
    · obtain ⟨f, hf, hvf, H, h2, h3, h4⟩ := act Δ hΔ z hz
      exact m1 hi hf hvf fun h => by have := h2.mp h; omega
    · have hni := hnoinner f hf hcv
      by_cases h : f ∈ A
      · exact .inl fun v hv => m0 (hni v hv) hf hv h
      · exact .inr fun v hv => m1 (hni v hv) hf hv h
  have hmem : ∀ v, v ∈ K₀ ↔ (∀ f ∈ N.faces, v ∈ f.verts → f ∈ A) ∧ ∀ s, Z.ring s ≠ v := by
    intro v
    simp only [hK₀, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => ⟨h.2, hoff h.1⟩, fun h => ⟨?_, h.1⟩⟩
    rintro ⟨z, h0, h1, rfl⟩
    have hz : (c : ℤ) < height (Strip.per c b) z := by
      by_contra hle
      refine h.2 (z.1 + z.2) ?_
      have e : win c b c (z.1 + z.2) = z.2 := win_eq hc0 (by rw [ht_eq]; simpa using h0) (by rw [ht_eq]; simpa using hle)
      simp only [ring, path, e, col, add_sub_cancel_right]
    have hAct : Act (Strip.per c b) T z (1, 0) := ⟨.inl h1, .inl h0⟩
    obtain ⟨t, s, y, e, k1, k2, k3, -⟩ := Z.tri_rung hb (v := (1, 0)) (by simp) hAct
    have hcc := Z.ccw (v := (1, 0)) (by simp) hAct
    have := h.1 _ hcc.face (by rw [hcc.verts]; simp)
    rw [← e, hlow t s y k1 k2] at this
    omega
  refine ⟨A, K₀, K₁, hE, hA, hmem, fun v hv => (Finset.mem_filter.mp hv).2.2, ?_⟩
  have hs := Z.ring_sectors hb hc hT hA hlow
  have h1 := hs.sum_le_deficit hA hc0
  have h2 := sum_turn (win_stair hc0 hb.le (c : ℤ))
  have h3 : interior N A (Net.SuppEdge (row c Z.ring)) = K₀ := by
    ext v; rw [hA.mem_interior_iff hc0, hmem]
  rw [h3] at h1
  push_cast at h1
  linarith

/-- **The two ends of a tube longer than its circumference**: each end piece has deficit 6. The ring is the boundary of
a set `A` of faces; the first piece consists of the vertices off the ring with all faces in `A`, and no face at a vertex
of the second is in `A`. -/
theorem exists_ends : ∃ (A : Finset (Tri n)) (K₀ K₁ : Finset (Fin n)), Z.Ends K₀ K₁ ∧ Bounds N c Z.ring A ∧
    (∀ v, v ∈ K₀ ↔ (∀ f ∈ N.faces, v ∈ f.verts → f ∈ A) ∧ ∀ s, Z.ring s ≠ v) ∧
    (∀ v ∈ K₁, ∀ f ∈ N.faces, v ∈ f.verts → f ∉ A) ∧
    ∑ v ∈ K₀, N.deficit v = 6 ∧ ∑ v ∈ K₁, N.deficit v = 6 := by
  obtain ⟨A, K₀, K₁, hE, hA, h0, h1, h2⟩ := Z.exists_ends_low hb hc hT
  obtain ⟨w, hw, -⟩ := Z.end1
  obtain ⟨-, L₀, L₁, hL, -, -, -, h3⟩ := (Z.turn w hw).exists_ends_low hb hc hT
  rw [← ((hE.turn w hw).unique hL).1] at h3
  have hsum : ∑ v ∈ K₀, N.deficit v + ∑ v ∈ K₁, N.deficit v = 12 := by
    rw [← Finset.sum_union hE.disjoint, ← N.sum_deficit]
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
    rw [Finset.mem_union, hE.cover v, not_not] at hv
    obtain ⟨z, k1, k2, rfl⟩ := hv
    rw [Net.deficit, Z.flat z k1 k2]; norm_num
  exact ⟨A, K₀, K₁, hE, hA, h0, h1, by omega, by omega⟩

include Z in
/-- The ring is a balanced closed walk, so the shortest one has length at most `c`. -/
theorem balLen_le : N.balLen ≤ c := by
  obtain ⟨A, K₀, K₁, hE, hA, h0, h1, h2, h3⟩ := Z.exists_ends hb hc hT
  have hbal : N.Balanced (row c Z.ring) := by
    refine ⟨hA.isRow, _, hA.wind, fun ℓ => ?_⟩
    have face := fun v => N.exists_face_of_vertex v
    have flat : ∀ v, Z.Inner v → N.deficit v = 0 := by
      rintro _ ⟨z, k1, k2, rfl⟩
      rw [Net.deficit, Z.flat z k1 k2]; norm_num
    by_cases h : ℓ = 1
    · refine le_of_eq (h2 ▸ Finset.sum_congr ?_ fun _ _ => rfl)
      ext v
      rw [h0, Net.levelSet, Finset.mem_filter]
      have e : (∀ i, row c Z.ring i ≠ v) ↔ ∀ s, Z.ring s ≠ v := by
        refine ⟨fun h s hs => ?_, fun h i => h i.val⟩
        obtain ⟨i, m, rfl⟩ := exists_slot_mod (by omega : 0 < c) s
        rw [per_mul hA.per] at hs
        exact h i hs
      simp only [Finset.mem_univ, true_and, e, h]
      refine ⟨fun h => ⟨fun f hf hv => ?_, h.1⟩, fun h => ⟨h.2, fun f hf hv => if_pos (h.1 f hf hv)⟩⟩
      by_contra hfA
      have : (if f ∈ A then (1 : ℤ) else 0) = 1 := h.2 f hf hv
      rw [if_neg hfA] at this; exact zero_ne_one this
    · have hsub : ∀ v ∈ N.levelSet (row c Z.ring) (fun f => if f ∈ A then 1 else 0) ℓ, v ∉ K₀ := by
        intro v hv hv0
        obtain ⟨f, hf, hvf⟩ := face v
        have : (if f ∈ A then (1 : ℤ) else 0) = ℓ := (Finset.mem_filter.mp hv).2.2 f hf hvf
        rw [if_pos (((h0 v).mp hv0).1 f hf hvf)] at this
        exact h this.symm
      by_cases hl : ℓ = 0
      · -- the vertices of `K₁` are in this level set, and its other vertices are on the open tube
        rw [← h3]
        refine le_of_eq (Finset.sum_subset (fun v hv => ?_) fun v hv hv' => ?_).symm
        · have hni : ¬ Z.Inner v := (hE.cover v).mp (.inr hv)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => hni ?_, fun f hf hvf => ?_⟩
          · obtain ⟨a1, a2⟩ := ring_ht (b := b) hc (i.val : ℤ)
            rw [ht_eq] at a1 a2
            exact hi ▸ ⟨_, a1, by omega, rfl⟩
          · exact (if_neg (h1 v hv f hf hvf)).trans hl.symm
        · refine flat v ?_
          by_contra hni
          rcases (hE.cover v).mpr hni with k | k
          · exact hsub v hv k
          · exact hv' k
      · rw [Finset.sum_eq_zero]
        · norm_num
        · intro v hv
          obtain ⟨f, hf, hvf⟩ := face v
          have : (if f ∈ A then (1 : ℤ) else 0) = ℓ := (Finset.mem_filter.mp hv).2.2 f hf hvf
          split_ifs at this <;> omega
  exact (iInf₂_le (Net.rowLen (row c Z.ring)) ⟨c, _, hbal, rfl⟩).trans
    (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp))

end NetTube

end Chambers
