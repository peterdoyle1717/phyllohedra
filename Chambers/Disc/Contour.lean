import Chambers.Disc.Peel
import Chambers.SixNet.ThreeLe
import Chambers.SixNet.Upper.Orbit221o

/-!
# The two sides of a balanced contour

A balanced contour row `r` of a 6-net, with no pause, has a face set `F` on one side and the other faces on the other
(`R203.ContourData`). On a net with at least 5 vertices, if all the vertices off `r` on one side have total deficit at
most 5, that side has at most `(length)² − 4` faces in all (`contour_outside_le`, `contour_inside_le`).
The outside may touch itself along `r` (the walls of
`Chambers/Disc/Rim.lean` are the edges of `r`).
-/

namespace Chambers.Disc

open Classical

variable {n c : ℕ} {N : Net n} {r : Fin c → Fin n} {F : Finset (Tri n)}

theorem exists_iterate_next (i j : Fin c) : ∃ k, next^[k] i = j := by
  have hval : ∀ k, (next^[k] i).val = (i.val + k) % c := by
    intro k
    induction k with
    | zero => exact (Nat.mod_eq_of_lt i.isLt).symm
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change ((next^[k] i).val + 1) % c = _
      rw [ih, Nat.mod_add_mod, Nat.add_assoc]
  refine ⟨c - i.val + j.val, Fin.ext ?_⟩
  rw [hval, show i.val + (c - i.val + j.val) = j.val + c by have := i.isLt; omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt j.isLt]

theorem mem_off {f : Tri n} : f ∈ N.faces.toFinset \ F ↔ f ∈ N.faces ∧ f ∉ F := by
  rw [Finset.mem_sdiff, List.mem_toFinset]

theorem suppEdge_symm (u w : Fin n) (h : Net.SuppEdge r u w) : Net.SuppEdge r w u := (R185.supp_symm r u w).mp h

/-- A slot of a row with no pause is an end of a support edge. -/
theorem suppEdge_slot (hm : ∀ i, r i ≠ r (next i)) (i : Fin c) : Net.SuppEdge r (r i) (r (next i)) :=
  ⟨i, hm i, Or.inl ⟨rfl, rfl⟩⟩

/-- The frontier of the outside is the contour reversed. -/
theorem mem_frontier_off (hr : N.IsRow r) (hC : R203.ContourData N r F) {e : Fin n × Fin n} :
    e ∈ frontier N (N.faces.toFinset \ F) (Net.SuppEdge r) ↔ R205.ContourDart N r F e.2 e.1 := by
  rw [mem_frontier]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h2 := (mem_off.mp h2).2
    refine ⟨?_, h2⟩
    rcases h3 with h3 | h3
    · have hr' := N.dirEdges_symm _ h1
      exact R206.supp_of_frontier hC.2.2.1 hr' (by
        by_contra h; exact h3 (mem_off.mpr ⟨(N.faceOf_spec hr').1, h⟩)) h2
    · exact suppEdge_symm _ _ h3
  · rintro ⟨h1, h2⟩
    have he := R205.suppEdge_dir hr (suppEdge_symm _ _ h1)
    exact ⟨he, mem_off.mpr ⟨(N.faceOf_spec he).1, h2⟩, Or.inr (suppEdge_symm _ _ h1)⟩

/-- The outside of a balanced contour has boundary length between 3 and the length of the row. -/
theorem frontier_off_card (hn : 5 ≤ n) (hb : N.Balanced r) (hC : R203.ContourData N r F) :
    3 ≤ (frontier N (N.faces.toFinset \ F) (Net.SuppEdge r)).card ∧
      (frontier N (N.faces.toFinset \ F) (Net.SuppEdge r)).card ≤ Net.rowLen r := by
  have hm := R205.exists_move_of_balanced hb
  obtain ⟨d, s, hs⟩ := R221o.contourOrbit_general r F hb.1 hm hC
  obtain ⟨-, -, -, -, -, hlen, hbal⟩ := R205.dartCounts_facts hb.1 hm hC hs.1
  have h3 := Net.three_le_rowLen_of_balanced hn (hbal hb)
  have hd : Net.rowLen s = d := by
    rw [Net.rowLen, Finset.filter_true_of_mem fun i _ => hs.1.1 i, Finset.card_univ, Fintype.card_fin]
  have hcard : (frontier N (N.faces.toFinset \ F) (Net.SuppEdge r)).card = d := by
    have h : (Finset.univ : Finset (Fin d)).card = (frontier N (N.faces.toFinset \ F) (Net.SuppEdge r)).card := by
      refine Finset.card_bij (fun i _ => (s (next i), s i)) ?_ ?_ ?_
      · intro i _
        exact (mem_frontier_off hb.1 hC).mpr (R205.dart_of_count hs.1 i)
      · intro i _ j _ hij
        simp only [Prod.mk.injEq] at hij
        have h1 := hs.1.2 (s i) (s (next i))
        rw [if_pos (R205.dart_of_count hs.1 i)] at h1
        exact Finset.card_le_one.mp h1.le i (by simp) j (by simp [hij.1, hij.2])
      · intro e he
        have h1 := hs.1.2 e.2 e.1
        rw [if_pos ((mem_frontier_off hb.1 hC).mp he)] at h1
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (h1 ▸ Nat.one_pos)
        obtain ⟨-, hi1, hi2⟩ := Finset.mem_filter.mp hi
        exact ⟨i, Finset.mem_univ _, Prod.ext hi2 hi1⟩
    rw [← h, Finset.card_univ, Fintype.card_fin]
  omega

theorem conn_off (hC : R203.ContourData N r F) : Conn (N.faces.toFinset \ F) (Net.SuppEdge r) := by
  intro f hf g hg
  obtain ⟨hf1, hf2⟩ := mem_off.mp hf
  obtain ⟨hg1, hg2⟩ := mem_off.mp hg
  refine (R222.outside_connected r F hC f g hf1 hg1 hf2 hg2).mono ?_
  rintro a b ⟨⟨ha, hb, e, he, he', hs⟩, haF, hbF⟩
  exact ⟨mem_off.mpr ⟨ha, haF⟩, mem_off.mpr ⟨hb, hbF⟩, e, he, he', hs⟩

theorem rimConn_off (hr : N.IsRow r) (hm : ∀ i, r i ≠ r (next i)) (i₀ : Fin c) (hC : R203.ContourData N r F) :
    RimConn N (N.faces.toFinset \ F) (Net.SuppEdge r) := by
  set U := N.faces.toFinset \ F
  have hsupp : ∀ {a b}, Net.SuppEdge r a b → Rim N U (Net.SuppEdge r) a b := fun h =>
    ⟨R205.suppEdge_dir hr h, fun h' => h'.2.2 h⟩
  have hface : ∀ f ∈ F, ∀ a ∈ f.verts, ∀ b ∈ f.verts, Relation.ReflTransGen (Rim N U (Net.SuppEdge r)) a b :=
    fun f hf a ha b hb => rim_of_face (hC.1 f hf) (fun h => (mem_off.mp h).2 hf) ha hb
  have hsymm : Symmetric (Rim N U (Net.SuppEdge r)) := fun _ _ h => h.symm suppEdge_symm
  let P : Fin n → ℚ := fun v => if Relation.ReflTransGen (Rim N U (Net.SuppEdge r)) (r i₀) v then 1 else 0
  have hP : ∀ a b, Relation.ReflTransGen (Rim N U (Net.SuppEdge r)) a b → P a = P b := by
    intro a b h
    have : Relation.ReflTransGen (Rim N U (Net.SuppEdge r)) (r i₀) a ↔
        Relation.ReflTransGen (Rim N U (Net.SuppEdge r)) (r i₀) b :=
      ⟨fun h' => h'.trans h, fun h' => h'.trans (Relation.ReflTransGen.symmetric hsymm h)⟩
    simp only [P, this]
  have hconst := R225.contour_potential_constant r F hC i₀ P fun e he => by
    obtain ⟨-, -, h | ⟨f, hf, h1, h2⟩⟩ := Finset.mem_filter.mp he
    · exact hP _ _ (Relation.ReflTransGen.single (hsupp h))
    · exact hP _ _ (hface f hf _ h1 _ h2)
  have hreach : ∀ v, v ∉ interior N U (Net.SuppEdge r) →
      Relation.ReflTransGen (Rim N U (Net.SuppEdge r)) (r i₀) v := by
    intro v hv
    have hmem : v ∈ R224.contourVertices r F := by
      by_contra h
      refine hv (mem_interior.mpr ⟨fun f hf hvf => mem_off.mpr ⟨hf, fun hfF => h ?_⟩, fun w _ hw => h ?_⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f, hfF, hvf⟩)
      · refine Finset.mem_union_left _ ?_
        obtain ⟨i, -, ⟨h1, -⟩ | ⟨-, h1⟩⟩ := hw
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h1⟩
        · exact Finset.mem_image.mpr ⟨next i, Finset.mem_univ _, h1⟩
    have h := hconst v hmem
    by_contra hn
    simp only [P, if_neg hn, if_pos Relation.ReflTransGen.refl] at h
    exact zero_ne_one h
  refine ⟨⟨r i₀, (hsupp (suppEdge_slot hm i₀)).left⟩, fun u v hu hv => ?_⟩
  exact (Relation.ReflTransGen.symmetric hsymm (hreach u hu)).trans (hreach v hv)

/-- **The outside of a balanced contour.** If the vertices off `r` all of whose faces are off `F` have
deficit at most 5,
there are at most `(length)² − 4` faces off `F`. -/
theorem contour_outside_le (h6 : N.SixNet) (hn : 5 ≤ n) (hb : N.Balanced r) (hm : ∀ i, r i ≠ r (next i))
    (hC : R203.ContourData N r F)
    (hδ : ∑ v ∈ N.levelSet r (fun f => if f ∈ F then 1 else 0) 0, N.deficit v ≤ 5) :
    (N.faces.toFinset \ F).card + 4 ≤ Net.rowLen r ^ 2 := by
  obtain ⟨i₀, -⟩ := R205.exists_move_of_balanced hb
  obtain ⟨h3, hle⟩ := frontier_off_card hn hb hC
  obtain ⟨g, hg, hgF⟩ := hC.2.1
  have hsub : interior N (N.faces.toFinset \ F) (Net.SuppEdge r) ⊆
      N.levelSet r (fun f => if f ∈ F then 1 else 0) 0 := by
    intro v hv
    obtain ⟨h1, h2⟩ := mem_interior.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_, fun f hf hvf =>
      if_neg (mem_off.mp (h1 f hf hvf)).2⟩
    have hs := suppEdge_slot hm i
    rw [hi] at hs
    exact h2 _ (R205.suppEdge_dir hb.1 hs) hs
  have h := peel_bound_walls h6 (fun f hf => (mem_off.mp hf).1) ⟨g, mem_off.mpr ⟨hg, hgF⟩⟩ suppEdge_symm (conn_off hC)
    (rimConn_off hb.1 hm i₀ hC) h3
    ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => N.deficit_nonneg h6 v).trans hδ)
  exact h.trans (Nat.pow_le_pow_left hle 2)

/-- **The inside of a balanced contour.** If the vertices off `r` all of whose faces are in `F` have total deficit
at most 5 (all regions of `F` together), `F` has at most `(length)² − 4` faces. -/
theorem contour_inside_le (h6 : N.SixNet) (hn : 5 ≤ n) (hb : N.Balanced r) (hC : R203.ContourData N r F)
    (hδ : ∑ v ∈ N.levelSet r (fun f => if f ∈ F then 1 else 0) 1, N.deficit v ≤ 5) :
    F.card + 4 ≤ Net.rowLen r ^ 2 := by
  obtain ⟨h3, hle⟩ := frontier_off_card hn hb hC
  rcases Finset.eq_empty_or_nonempty F with hF | hF
  · rw [hF, Finset.card_empty]
    nlinarith
  · have hsub : interior N F NoWall ⊆ N.levelSet r (fun f => if f ∈ F then 1 else 0) 1 := by
      intro v hv
      have h1 := (mem_interior.mp hv).1
      have hstep : ∀ i, v = r i → r i ≠ r (next i) → False := by
        intro i hi hne
        have hs : Net.SuppEdge r (r i) (r (next i)) := ⟨i, hne, Or.inl ⟨rfl, rfl⟩⟩
        have he := R205.suppEdge_dir hb.1 hs
        have he' := N.dirEdges_symm _ he
        rcases hC.2.2.2.2 _ _ hs with h | h
        · exact h (h1 _ (N.faceOf_spec he).1 (by rw [hi]; exact fst_mem_faceOf he))
        · exact h (h1 _ (N.faceOf_spec he').1 (by rw [hi]; exact snd_mem_faceOf he'))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_, fun f hf hvf => if_pos (h1 f hf hvf)⟩
      -- from a slot at `v` go on until the row moves
      obtain ⟨j, hj⟩ := R205.exists_move_of_balanced hb
      have hall : ∀ k, r (next^[k] i) = v := by
        intro k
        induction k with
        | zero => exact hi
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          by_contra h
          exact hstep _ ih.symm fun h' => h (h'.symm.trans ih)
      obtain ⟨k, hk⟩ : ∃ k, next^[k] i = j := exists_iterate_next i j
      obtain ⟨k', hk'⟩ : ∃ k, next^[k] i = next j := exists_iterate_next i (next j)
      exact hj (by rw [← hk, hall k, hk, ← hk', hall k'])
    have hfr : (frontier N F NoWall).card ≤ (frontier N (N.faces.toFinset \ F) (Net.SuppEdge r)).card := by
      refine Finset.card_le_card_of_injOn (fun e => (e.2, e.1)) (fun e he => ?_) fun a _ b _ h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      obtain ⟨h1, h2, h4⟩ := mem_frontier.mp he
      have h4 := h4.resolve_right id
      exact (mem_frontier_off hb.1 hC).mpr ⟨R206.supp_of_frontier hC.2.2.1 h1 h2 h4, h4⟩
    have hconn : Conn (N.faces.toFinset \ F) NoWall := fun f hf g hg =>
      (conn_off hC f hf g hg).mono fun a b ⟨ha, hb', e, he, he', _⟩ => ⟨ha, hb', e, he, he', id⟩
    have h := peel_bound_of_conn h6 hC.1 hF hC.2.1 hconn
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => N.deficit_nonneg h6 v).trans hδ)
    exact h.trans (Nat.pow_le_pow_left (hfr.trans hle) 2)

end Chambers.Disc
