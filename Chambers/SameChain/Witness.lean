import Chambers.SameChain.Classes

namespace Chambers

variable {n : ℕ}

namespace EdgeSweep

variable {N : Net n} {c : ℕ} (S : EdgeSweep N c)

open Matrix

/-- Each H-node of a kept interval with its position among the interval's H-nodes. -/
def laneTable : List (DE S.T c × ℕ) :=
  N.uedges.flatMap fun ab => (((S.fiberPath ab.1 ab.2).filter DE.isH).zipIdx)

/-- The lane of a passage of the repair: lookup of its `H` key in `laneTable`, defaulting to `0`. Under
`FoldFree`, `repLane_eq` identifies it with the index of that key in `fiberPath.filter DE.isH`. -/
def repLane : S.sameChainRepair.Pass → ℕ :=
  let tbl := S.laneTable
  fun p => (tbl.lookup (DE.H p.1.1 p.1.2)).getD 0

/-- The time of a face: one more than the strip of its copy (`0` when it has no copy in a square). -/
def repTauF (f : Tri n) : ℕ :=
  match S.copy? f with
  | some (.sq t _ _) => (t : ℕ) + 1
  | _ => 0

/-- The time of gap `k` of the band `{a < b}`: gap `0` is the time of `faceOf a b`; gap `k`, `1 ≤ k ≤ passCount`, is
read from the passage in lane `k − 1`, its row if that gap is its in-gap and one more if it is its out-gap; past
the last passage, the time of `faceOf b a`. -/
def repTauG (a b : Fin n) (k : ℕ) : ℕ :=
  if k = 0 then S.repTauF (N.faceOf a b)
  else if k ≤ S.sameChainRepair.passCount a b then
    (Finset.univ.filter fun q : S.sameChainRepair.Pass => q.edge = (a, b) ∧ S.repLane q = k - 1).sup
      fun q => if inGap S.sigma q (k - 1) = k then (q.1.1 : ℕ) else (q.1.1 : ℕ) + 1
  else S.repTauF (N.faceOf b a)

/-- The repair's row `t` changes label from slot `i` to slot `next i` (a passage) exactly when the row edge `H t i` is
kept. -/
theorem pass_iff (hS : S.FoldFree) (t : Fin (S.T + 1)) (i : Fin c) :
    S.sameChainRepair.row t i ≠ S.sameChainRepair.row t (next i) ↔ S.kept (.H t i) = true := by
  rw [S.row_eq t i, S.row_eq t (next i)]
  exact (S.newLab_ends hS (.H t i)).1

theorem scJ_lookup_zipIdx {α : Type} [BEq α] [LawfulBEq α] (x : α) : ∀ (l : List α) (m : ℕ),
    (l.zipIdx m).lookup x = if x ∈ l then some (m + l.idxOf x) else none
  | [], m => by simp
  | y :: l, m => by
    rw [List.zipIdx_cons, List.lookup_cons, scJ_lookup_zipIdx x l (m + 1)]
    by_cases hxy : x = y
    · subst hxy
      simp
    · have h1 : (x == y) = false := beq_false_of_ne hxy
      have h2 : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
      simp only [h1, List.mem_cons, hxy, false_or, List.idxOf_cons, h2, cond_false]
      split_ifs <;> simp only [Option.some.injEq]
      omega

theorem scJ_lookup_flatMap {α β γ : Type} [BEq α] (x : α) (v : β) (g : γ → List (α × β)) :
    ∀ L : List γ, (∀ y ∈ L, (g y).lookup x = none ∨ (g y).lookup x = some v) →
      (∃ y ∈ L, (g y).lookup x = some v) → (L.flatMap g).lookup x = some v
  | [], _, hex => by simp at hex
  | y :: L, h, hex => by
    rw [List.flatMap_cons, List.lookup_append]
    rcases h y List.mem_cons_self with hy | hy
    · rw [hy, Option.none_or]
      refine scJ_lookup_flatMap x v g L (fun z hz => h z (List.mem_cons_of_mem _ hz)) ?_
      obtain ⟨z, hz, hzv⟩ := hex
      rcases List.mem_cons.mp hz with rfl | hz
      · rw [hy] at hzv; cases hzv
      · exact ⟨z, hz, hzv⟩
    · rw [hy, Option.some_or]

theorem scJ_onEdge_H {a b : Fin n} {t : Fin (S.T + 1)} {i : Fin c} :
    S.onEdge a b (.H t i) = true ↔
      (S.row t i = a ∧ S.row t (next i) = b) ∨ (S.row t i = b ∧ S.row t (next i) = a) := by
  simp [onEdge, ends, lab]

theorem scJ_mem_fiber_H (hS : S.FoldFree) {a b : Fin n} (hab : (a, b) ∈ N.uedges) {t : Fin (S.T + 1)}
    {i : Fin c} (he : DE.H t i ∈ S.fiberPath a b) :
    a = min (S.row t i) (S.row t (next i)) ∧ b = max (S.row t i) (S.row t (next i)) := by
  have hon := (S.scJ_onEdge_H).mp ((S.fiberPath_spec hS hab).2.2.1 _ he)
  have hlt : a < b := (N.mem_uedges.mp hab).2
  rcases hon with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact ⟨(min_eq_left hlt.le).symm, (max_eq_right hlt.le).symm⟩
  · exact ⟨(min_eq_right hlt.le).symm, (max_eq_left hlt.le).symm⟩

theorem scJ_kept_of_mem {a b : Fin n} (hab : (a, b) ∈ N.uedges) {e : DE S.T c} (he : e ∈ S.fiberPath a b) :
    S.kept e = true := by
  simp only [kept, List.any_eq_true, decide_eq_true_eq]
  exact ⟨(a, b), hab, he⟩

theorem scJ_pass_old (hS : S.FoldFree) (p : S.sameChainRepair.Pass) :
    S.kept (.H p.1.1 p.1.2) = true ∧ p.src = S.row p.1.1 p.1.2 ∧ p.dst = S.row p.1.1 (next p.1.2) := by
  have hk := (S.pass_iff hS p.1.1 p.1.2).mp p.2
  have hl := (S.newLab_ends hS (.H p.1.1 p.1.2)).2 hk
  refine ⟨hk, ?_, ?_⟩
  · show S.sameChainRepair.row p.1.1 p.1.2 = _
    rw [S.row_eq]
    exact hl.1
  · show S.sameChainRepair.row p.1.1 (next p.1.2) = _
    rw [S.row_eq]
    exact hl.2

theorem scJ_pair_eq (hS : S.FoldFree) (p : S.sameChainRepair.Pass) {ab : Fin n × Fin n} (hab : ab ∈ N.uedges)
    (he : (DE.H p.1.1 p.1.2 : DE S.T c) ∈ S.fiberPath ab.1 ab.2) : ab = p.edge := by
  obtain ⟨-, hs, hd⟩ := S.scJ_pass_old hS p
  obtain ⟨h1, h2⟩ := S.scJ_mem_fiber_H hS hab he
  rw [Pass.edge, hs, hd]
  exact Prod.ext h1 h2

theorem scJ_edge_mem (hS : S.FoldFree) (p : S.sameChainRepair.Pass) :
    p.edge ∈ N.uedges ∧ (DE.H p.1.1 p.1.2 : DE S.T c) ∈ S.fiberPath p.edge.1 p.edge.2 := by
  have hk := (S.scJ_pass_old hS p).1
  simp only [kept, List.any_eq_true, decide_eq_true_eq] at hk
  obtain ⟨ab, hab, he⟩ := hk
  have := S.scJ_pair_eq hS p hab he
  subst this
  exact ⟨hab, he⟩

/-- The `H` key of a passage `p` of the repair lies on the fiber path of its edge, and the lane of `p` is the index of
that key among the `H` nodes of the fiber path. -/
theorem repLane_eq (hS : S.FoldFree) (p : S.sameChainRepair.Pass) :
    DE.H p.1.1 p.1.2 ∈ S.fiberPath p.edge.1 p.edge.2 ∧
      S.repLane p = ((S.fiberPath p.edge.1 p.edge.2).filter DE.isH).idxOf (DE.H p.1.1 p.1.2) := by
  obtain ⟨hmem, hH⟩ := S.scJ_edge_mem hS p
  refine ⟨hH, ?_⟩
  have hl : S.laneTable.lookup (DE.H p.1.1 p.1.2) =
      some (((S.fiberPath p.edge.1 p.edge.2).filter DE.isH).idxOf (DE.H p.1.1 p.1.2)) := by
    unfold laneTable
    refine scJ_lookup_flatMap _ _ _ _ ?_ ⟨p.edge, hmem, ?_⟩
    · intro ab hab
      erw [scJ_lookup_zipIdx]
      split_ifs with hx
      · right
        have := S.scJ_pair_eq hS p hab (List.mem_filter.mp hx).1
        subst this
        rw [zero_add]
      · left
        rfl
    · erw [scJ_lookup_zipIdx, if_pos (List.mem_filter.mpr ⟨hH, rfl⟩), zero_add]
  simp only [repLane, hl, Option.getD_some]

theorem scJ_passCount (hS : S.FoldFree) {a b : Fin n} (hab : (a, b) ∈ N.uedges) :
    S.sameChainRepair.passCount a b = ((S.fiberPath a b).filter DE.isH).length := by
  have hnd : ((S.fiberPath a b).filter DE.isH).Nodup := (S.fiberPath_spec hS hab).2.1.filter _
  rw [← List.toFinset_card_of_nodup hnd, passCount]
  refine Finset.card_nbij (fun q => (DE.H q.1.1 q.1.2 : DE S.T c)) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hq
    obtain ⟨-, hH⟩ := S.scJ_edge_mem hS q
    rw [hq] at hH
    simp only [List.coe_toFinset, Set.mem_setOf_eq, List.mem_filter]
    exact ⟨hH, rfl⟩
  · intro q _ q' _ h
    simp only [DE.H.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  · intro e he
    simp only [List.coe_toFinset, Set.mem_setOf_eq, List.mem_filter] at he
    obtain ⟨he, hisH⟩ := he
    cases e with
    | H t i =>
      have hk := S.scJ_kept_of_mem hab he
      refine ⟨⟨(t, i), (S.pass_iff hS t i).mpr hk⟩, ?_, rfl⟩
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      exact (S.scJ_pair_eq hS ⟨(t, i), (S.pass_iff hS t i).mpr hk⟩ hab he).symm
    | _ => simp [DE.isH] at hisH

/-- The lane of a passage is less than the number of passages along its edge. -/
theorem repLane_lt (hS : S.FoldFree) (p : S.sameChainRepair.Pass) :
    S.repLane p < S.sameChainRepair.passCount p.edge.1 p.edge.2 := by
  obtain ⟨hmem, hH⟩ := S.scJ_edge_mem hS p
  rw [(S.repLane_eq hS p).2, S.scJ_passCount hS (a := p.edge.1) (b := p.edge.2) hmem]
  exact List.idxOf_lt_length_of_mem (List.mem_filter.mpr ⟨hH, rfl⟩)

/-- Two passages along one edge with the same lane are equal. -/
theorem repLane_inj (hS : S.FoldFree) (p q : S.sameChainRepair.Pass) (he : p.edge = q.edge)
    (hl : S.repLane p = S.repLane q) : p = q := by
  have hp := S.repLane_eq hS p
  have hq := S.repLane_eq hS q
  rw [he] at hp
  rw [hp.2, hq.2] at hl
  have h := (List.idxOf_inj (List.mem_filter.mpr ⟨hp.1, rfl⟩)).mp hl
  simp only [DE.H.injEq] at h
  exact Subtype.ext (Prod.ext h.1 h.2)

/-- A face `f` of the net is covered by the repair before time `t` exactly when `repTauF f ≤ t`. -/
theorem repTauF_spec (hS : S.FoldFree) : ∀ f ∈ N.faces, ∀ t : Fin (S.sameChainRepair.T + 1),
    (S.sameChainRepair.coveredBefore t f ↔ S.repTauF f ≤ (t : ℕ)) := by
  intro f hf t
  rw [S.repair_coveredBefore hS t hf]
  obtain ⟨t0, i0, h0, hcopy, -, huniq⟩ := S.copy_spec hS hf
  have hne : faceMatch (S.labTri (.sq t0 i0 h0)) f ≠ 0 := by
    have := List.find?_some hcopy
    simpa using this
  simp only [repTauF, hcopy]
  constructor
  · rintro ⟨s, hs, i, x, hx, hfx⟩
    rw [← S.labTri_square s i] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · cases huniq _ hfx
      omega
    · cases huniq _ hfx
      omega
  · intro h
    refine ⟨t0, by omega, i0, S.labTri (.sq t0 i0 h0), ?_, hne⟩
    rw [← S.labTri_square]
    cases h0 <;> simp

/-- For a face `f` with the directed edge `(a, b)`, `a < b`, gap `0` of the band `{a, b}` has the time of `f`. -/
theorem repTauG_left (hS : S.FoldFree) : ∀ f ∈ N.faces, ∀ a b, a < b → (a, b) ∈ f.dirEdges →
    S.repTauG a b 0 = S.repTauF f := by
  have _hS := hS
  intro f hf a b _ h
  rw [repTauG, if_pos rfl, N.faceOf_eq_of_mem hf h]

theorem scJ_next_inj {i i' : Fin c} (h : next i = next i') : i = i' := by
  have h1 := congrArg Fin.val h
  simp only [next] at h1
  have hi := i.isLt
  have hi' := i'.isLt
  apply Fin.ext
  rcases Nat.lt_or_ge (i.val + 1) c with a | a <;> rcases Nat.lt_or_ge (i'.val + 1) c with b | b
  · rw [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at h1
    omega
  · rw [Nat.mod_eq_of_lt a, show i'.val + 1 = c by omega, Nat.mod_self] at h1
    omega
  · rw [Nat.mod_eq_of_lt b, show i.val + 1 = c by omega, Nat.mod_self] at h1
    omega
  · omega

/-- The side `e` of the triangle `τ` with its two ends in the corner order of `cell`: `(corner 0, corner 1)` if `e`
is side `0`; otherwise `(corner 1, corner 2)` if `e` is side `1`; otherwise `(corner 2, corner 0)`, which is also the
value when `e` is not a side of `τ`. -/
def scJ_rot (τ : DT S.T c) (e : DE S.T c) : DV S.T c × DV S.T c :=
  if e = (S.cell τ).2.1 then ((S.cell τ).1.1, (S.cell τ).1.2.1)
  else if e = (S.cell τ).2.2.1 then ((S.cell τ).1.2.1, (S.cell τ).1.2.2)
  else ((S.cell τ).1.2.2, (S.cell τ).1.1)

theorem scJ_sq_cell (s : Fin S.T) (i : Fin c) (h : Bool) :
    (S.cell (.sq s i h)).2.1 ≠ (S.cell (.sq s i h)).2.2.1 ∧
      (S.cell (.sq s i h)).2.2.1 ≠ (S.cell (.sq s i h)).2.2.2 ∧
      (S.cell (.sq s i h)).2.1 ≠ (S.cell (.sq s i h)).2.2.2 ∧
      (S.ends (S.cell (.sq s i h)).2.1 = ((S.cell (.sq s i h)).1.1, (S.cell (.sq s i h)).1.2.1) ∨
        S.ends (S.cell (.sq s i h)).2.1 = ((S.cell (.sq s i h)).1.2.1, (S.cell (.sq s i h)).1.1)) ∧
      (S.ends (S.cell (.sq s i h)).2.2.1 = ((S.cell (.sq s i h)).1.2.1, (S.cell (.sq s i h)).1.2.2) ∨
        S.ends (S.cell (.sq s i h)).2.2.1 = ((S.cell (.sq s i h)).1.2.2, (S.cell (.sq s i h)).1.2.1)) ∧
      (S.ends (S.cell (.sq s i h)).2.2.2 = ((S.cell (.sq s i h)).1.2.2, (S.cell (.sq s i h)).1.1) ∨
        S.ends (S.cell (.sq s i h)).2.2.2 = ((S.cell (.sq s i h)).1.1, (S.cell (.sq s i h)).1.2.2)) := by
  unfold cell
  cases hd : S.diag s i <;> cases h <;> simp [ends, hd]

theorem scJ_rot_sq (s : Fin S.T) (i : Fin c) (h : Bool) :
    S.scJ_rot (.sq s i h) (S.cell (.sq s i h)).2.1 = ((S.cell (.sq s i h)).1.1, (S.cell (.sq s i h)).1.2.1) ∧
      S.scJ_rot (.sq s i h) (S.cell (.sq s i h)).2.2.1 =
        ((S.cell (.sq s i h)).1.2.1, (S.cell (.sq s i h)).1.2.2) ∧
      S.scJ_rot (.sq s i h) (S.cell (.sq s i h)).2.2.2 = ((S.cell (.sq s i h)).1.2.2, (S.cell (.sq s i h)).1.1) := by
  obtain ⟨h01, h12, h02, -⟩ := S.scJ_sq_cell s i h
  refine ⟨by simp [scJ_rot], by simp [scJ_rot, Ne.symm h01], by simp [scJ_rot, Ne.symm h02, Ne.symm h12]⟩

theorem scJ_onEdge_ends {a b : Fin n} {e : DE S.T c} {x y : DV S.T c}
    (hE : S.ends e = (x, y) ∨ S.ends e = (y, x)) :
    S.onEdge a b e = true ↔ (S.lab x = a ∧ S.lab y = b) ∨ (S.lab x = b ∧ S.lab y = a) := by
  rcases hE with hE | hE <;> simp only [onEdge, hE, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  tauto

theorem scJ_rot_ends {s : Fin S.T} {i : Fin c} {h : Bool} {e : DE S.T c} (he : e ∈ S.sides (.sq s i h)) :
    S.ends e = ((S.scJ_rot (.sq s i h) e).1, (S.scJ_rot (.sq s i h) e).2) ∨
      S.ends e = ((S.scJ_rot (.sq s i h) e).2, (S.scJ_rot (.sq s i h) e).1) := by
  obtain ⟨-, -, -, E0, E1, E2⟩ := S.scJ_sq_cell s i h
  obtain ⟨R0, R1, R2⟩ := S.scJ_rot_sq s i h
  simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · rw [R0]; exact E0
  · rw [R1]; exact E1
  · rw [R2]; rcases E2 with E2 | E2
    · exact Or.inl E2
    · exact Or.inr E2

theorem scJ_rot_dir (τ : DT S.T c) (e : DE S.T c) :
    (S.lab (S.scJ_rot τ e).1, S.lab (S.scJ_rot τ e).2) ∈ (S.labTri τ).dirEdges := by
  unfold scJ_rot labTri
  split_ifs <;> simp [Tri.dirEdges]

theorem scJ_inTri {s : Fin S.T} {i : Fin c} {h : Bool} {a b : Fin n} (hab : a ≠ b) {e e' : DE S.T c}
    (he : e ∈ S.sides (.sq s i h)) (he' : e' ∈ S.sides (.sq s i h)) (hne : e ≠ e')
    (ho : S.onEdge a b e = true) (ho' : S.onEdge a b e' = true) :
    S.lab (S.scJ_rot (.sq s i h) e).1 = S.lab (S.scJ_rot (.sq s i h) e').2 := by
  have ho1 := (S.scJ_onEdge_ends (S.scJ_rot_ends he)).mp ho
  have ho2 := (S.scJ_onEdge_ends (S.scJ_rot_ends he')).mp ho'
  obtain ⟨R0, R1, R2⟩ := S.scJ_rot_sq s i h
  simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at he he'
  rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne
    | (simp only [R0, R1, R2] at ho1 ho2 ⊢ <;> grind)

theorem scJ_copy_of_sides {s : Fin S.T} {i : Fin c} {h : Bool} {a b : Fin n} (hab : a ≠ b)
    (h0 : S.onEdge a b (S.cell (.sq s i h)).2.1 = true) (h1 : S.onEdge a b (S.cell (.sq s i h)).2.2.1 = true)
    (h2 : S.onEdge a b (S.cell (.sq s i h)).2.2.2 = true) : S.isCopy (.sq s i h) = true := by
  obtain ⟨-, -, -, E0, E1, E2⟩ := S.scJ_sq_cell s i h
  have k0 := (S.scJ_onEdge_ends E0).mp h0
  have k1 := (S.scJ_onEdge_ends E1).mp h1
  have k2 := (S.scJ_onEdge_ends E2).mp h2
  simp only [isCopy, labTri, Bool.and_eq_true, decide_eq_true_eq, ne_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rcases k0 with ⟨u, v⟩ | ⟨u, v⟩ <;> rw [u, v] <;> intro hh <;> first | exact hab hh | exact hab hh.symm
  · rcases k1 with ⟨u, v⟩ | ⟨u, v⟩ <;> rw [u, v] <;> intro hh <;> first | exact hab hh | exact hab hh.symm
  · rcases k2 with ⟨u, v⟩ | ⟨u, v⟩ <;> rw [u, v] <;> intro hh <;> first | exact hab hh | exact hab hh.symm

theorem scJ_copy_of_three {s : Fin S.T} {i : Fin c} {h : Bool} {a b : Fin n} (hab : a ≠ b) {x y z : DE S.T c}
    (hx : x ∈ S.sides (.sq s i h)) (hy : y ∈ S.sides (.sq s i h)) (hz : z ∈ S.sides (.sq s i h))
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (ox : S.onEdge a b x = true) (oy : S.onEdge a b y = true)
    (oz : S.onEdge a b z = true) : S.isCopy (.sq s i h) = true := by
  simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | exact absurd rfl hyz
    | exact absurd rfl hxz
    | exact S.scJ_copy_of_sides hab (by assumption) (by assumption) (by assumption)

theorem scJ_H_sq {t : Fin (S.T + 1)} {i₀ : Fin c} {s : Fin S.T} {i : Fin c} {h : Bool}
    (hm : DE.H t i₀ ∈ S.sides (.sq s i h)) : i₀ = i ∧
      ((h = false ∧ s.castSucc = t ∧ S.scJ_rot (.sq s i h) (.H t i₀) = (.grid t i₀, .grid t (next i₀))) ∨
       (h = true ∧ s.succ = t ∧ S.scJ_rot (.sq s i h) (.H t i₀) = (.grid t (next i₀), .grid t i₀))) := by
  simp only [sides, cell] at hm
  cases hd : S.diag s i <;> cases h <;>
    simp only [hd, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, DE.H.injEq, false_or,
      or_false] at hm <;>
    obtain ⟨rfl, rfl⟩ := hm <;> simp [scJ_rot, cell, hd]

theorem scJ_V_sq {t : Fin S.T} {i₀ : Fin c} {s : Fin S.T} {i : Fin c} {h : Bool}
    (hm : DE.V t i₀ ∈ S.sides (.sq s i h)) : s = t ∧
      ((h = S.diag s i ∧ i₀ = next i ∧
          S.scJ_rot (.sq s i h) (.V t i₀) = (.grid t.castSucc i₀, .grid t.succ i₀)) ∨
       (h ≠ S.diag s i ∧ i₀ = i ∧ S.scJ_rot (.sq s i h) (.V t i₀) = (.grid t.succ i₀, .grid t.castSucc i₀))) := by
  simp only [sides, cell] at hm
  cases hd : S.diag s i <;> cases h <;>
    simp only [hd, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, DE.V.injEq, false_or,
      or_false] at hm <;>
    obtain ⟨rfl, rfl⟩ := hm <;> simp [scJ_rot, cell, hd]

theorem scJ_Dg_sq {t : Fin S.T} {i₀ : Fin c} {s : Fin S.T} {i : Fin c} {h : Bool}
    (hm : DE.Dg t i₀ ∈ S.sides (.sq s i h)) : s = t ∧ i₀ = i := by
  simp only [sides, cell] at hm
  cases hd : S.diag s i <;> cases h <;>
    simp only [hd, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, DE.Dg.injEq, false_or,
      or_false] at hm <;>
    exact ⟨hm.1.symm, hm.2⟩

theorem scJ_Dg_rot (s : Fin S.T) (i : Fin c) :
    S.scJ_rot (.sq s i true) (.Dg s i) = (S.scJ_rot (.sq s i false) (.Dg s i)).swap := by
  cases hd : S.diag s i <;> simp [scJ_rot, cell, hd]

theorem scJ_LU_sq {s : Fin S.T} {i : Fin c} {h : Bool} (j : Fin c) :
    DE.L j ∉ S.sides (.sq s i h) ∧ DE.U j ∉ S.sides (.sq s i h) := by
  simp only [sides, cell]
  cases hd : S.diag s i <;> cases h <;> simp

theorem scJ_cross {s s' : Fin S.T} {i i' : Fin c} {h h' : Bool}
    (hne : (DT.sq s i h : DT S.T c) ≠ .sq s' i' h') {e : DE S.T c} (he : e ∈ S.sides (.sq s i h))
    (he' : e ∈ S.sides (.sq s' i' h')) :
    S.scJ_rot (.sq s' i' h') e = (S.scJ_rot (.sq s i h) e).swap := by
  cases e with
  | H t i₀ =>
    obtain ⟨rfl, H1⟩ := S.scJ_H_sq he
    obtain ⟨rfl, H2⟩ := S.scJ_H_sq he'
    rcases H1 with ⟨rfl, hs, r⟩ | ⟨rfl, hs, r⟩ <;> rcases H2 with ⟨rfl, hs', r'⟩ | ⟨rfl, hs', r'⟩
    · exact absurd (by rw [Fin.castSucc_injective _ (hs.trans hs'.symm)]) hne
    · rw [r, r']; rfl
    · rw [r, r']; rfl
    · exact absurd (by rw [Fin.succ_injective _ (hs.trans hs'.symm)]) hne
  | V t i₀ =>
    obtain ⟨rfl, H1⟩ := S.scJ_V_sq he
    obtain ⟨rfl, H2⟩ := S.scJ_V_sq he'
    rcases H1 with ⟨hh, hi, r⟩ | ⟨hh, hi, r⟩ <;> rcases H2 with ⟨hh', hi', r'⟩ | ⟨hh', hi', r'⟩
    · have := scJ_next_inj (hi.symm.trans hi')
      subst this
      exact absurd (by rw [hh, hh']) hne
    · rw [r, r']; rfl
    · rw [r, r']; rfl
    · have := hi.symm.trans hi'
      subst this
      have : h = h' := by
        cases h <;> cases h' <;> simp_all
      subst this
      exact absurd rfl hne
  | Dg t i₀ =>
    obtain ⟨rfl, rfl⟩ := S.scJ_Dg_sq he
    obtain ⟨h1, h2⟩ := S.scJ_Dg_sq he'
    subst h1 h2
    cases h <;> cases h'
    · exact absurd rfl hne
    · rw [S.scJ_Dg_rot]
    · rw [S.scJ_Dg_rot, Prod.swap_swap]
    · exact absurd rfl hne
  | L j => exact absurd he (S.scJ_LU_sq j).1
  | U j => exact absurd he (S.scJ_LU_sq j).2

theorem scJ_ne_of_onEdge {a b : Fin n} (hab : a ≠ b) {e : DE S.T c} (ho : S.onEdge a b e = true) :
    S.lab (S.ends e).1 ≠ S.lab (S.ends e).2 := by
  simp only [onEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ho
  rcases ho with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact hab
  · exact Ne.symm hab

theorem scJ_sq_of_onEdge (hV : S.ValidFamily) {a b : Fin n} (hab : a ≠ b) {τ : DT S.T c} {e : DE S.T c}
    (he : e ∈ S.sides τ) (ho : S.onEdge a b e = true) : ∃ s i h, τ = .sq s i h := by
  cases τ with
  | sq s i h => exact ⟨s, i, h, rfl⟩
  | lo i =>
    exfalso
    have hc : 0 < c := Nat.zero_lt_of_lt i.isLt
    apply S.scJ_ne_of_onEdge hab ho
    simp only [sides, cell, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp only [ends, lab, hc, dite_true] <;> exact hV.2.1 _ _
  | hi i =>
    exfalso
    have hc : 0 < c := Nat.zero_lt_of_lt i.isLt
    apply S.scJ_ne_of_onEdge hab ho
    simp only [sides, cell, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp only [ends, lab, hc, dite_true] <;>
      exact hV.2.2.1 _ _

theorem scJ_onEdge_comm {a b : Fin n} {e : DE S.T c} (ho : S.onEdge a b e = true) : S.onEdge b a e = true := by
  simp only [onEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ho ⊢
  tauto

theorem scJ_faceMatch_cases (g F : Tri n) : faceMatch g F = 1 ∨ faceMatch g F = -1 ∨ faceMatch g F = 0 := by
  obtain ⟨x, y, z⟩ := g
  obtain ⟨p, q, r⟩ := F
  simp only [faceMatch]
  split_ifs <;> simp

theorem scJ_dirEdges_of_faceMatch {g F : Tri n} {d : Fin n × Fin n} (hd : d ∈ g.dirEdges) :
    (faceMatch g F = 1 → d ∈ F.dirEdges) ∧ (faceMatch g F = -1 → d.swap ∈ F.dirEdges) := by
  obtain ⟨x, y, z⟩ := g
  obtain ⟨p, q, r⟩ := F
  simp only [Tri.dirEdges, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
  constructor
  · intro h
    simp only [faceMatch] at h
    split_ifs at h with h1 h2 <;> try (norm_num at h; done)
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1
    rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rcases hd with rfl | rfl | rfl <;> simp
  · intro h
    simp only [faceMatch] at h
    split_ifs at h with h1 h2
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h2
    rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rcases hd with rfl | rfl | rfl <;> simp

theorem scJ_start {s : Fin S.T} {i : Fin c} {h : Bool} {F : Tri n} {σ : ℤ} {a b : Fin n}
    (hσ : faceMatch (S.labTri (.sq s i h)) F = σ) (hσ0 : σ ≠ 0) (hF : F.1 ≠ F.2.1 ∧ F.2.1 ≠ F.2.2 ∧ F.2.2 ≠ F.1)
    (hFab : (a, b) ∈ F.dirEdges) {e : DE S.T c} (he : e ∈ S.sides (.sq s i h)) (ho : S.onEdge a b e = true) :
    S.lab (S.scJ_rot (.sq s i h) e).2 = if σ = 1 then b else a := by
  have hR2 := S.scJ_rot_dir (.sq s i h) e
  have hpair := (S.scJ_onEdge_ends (S.scJ_rot_ends he)).mp ho
  rcases scJ_faceMatch_cases (S.labTri (.sq s i h)) F with h1 | h1 | h1
  · rw [h1] at hσ
    subst hσ
    rw [if_pos rfl]
    have hd := (scJ_dirEdges_of_faceMatch (F := F) hR2).1 h1
    rcases hpair with ⟨-, h2⟩ | ⟨h1', h2'⟩
    · exact h2
    · exfalso
      rw [h1', h2'] at hd
      exact Tri.not_mem_swap hF hFab hd
  · rw [h1] at hσ
    subst hσ
    rw [if_neg (by norm_num)]
    have hd := (scJ_dirEdges_of_faceMatch (F := F) hR2).2 h1
    rcases hpair with ⟨h1', h2'⟩ | ⟨-, h2⟩
    · exfalso
      rw [Prod.swap_prod_mk, h1', h2'] at hd
      exact Tri.not_mem_swap hF hFab hd
    · exact h2
  · exact absurd (h1 ▸ hσ).symm hσ0

theorem scJ_countP_take_succ {α : Type} (p : α → Bool) (l : List α) (k : ℕ) (hk : k < l.length) :
    (l.take (k + 1)).countP p = (l.take k).countP p + if p l[k] then 1 else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.countP_append]
  simp [List.countP_cons]

theorem scJ_idxOf_filter {α : Type} [BEq α] [LawfulBEq α] (p : α → Bool) :
    ∀ (l : List α), l.Nodup → ∀ (k : ℕ) (hk : k < l.length), p l[k] = true →
      (l.filter p).idxOf l[k] = (l.take k).countP p
  | [], _, k, hk, _ => absurd hk (by simp)
  | y :: l, _, 0, _, hp => by
    simp only [List.getElem_cons_zero] at hp ⊢
    simp [hp]
  | y :: l, hnd, k + 1, hk, hp => by
    have hk' : k < l.length := by simpa using hk
    have hne : y ≠ l[k] := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.getElem_mem hk')
    simp only [List.getElem_cons_succ] at hp ⊢
    have ih := scJ_idxOf_filter p l (List.nodup_cons.mp hnd).2 k hk' hp
    rw [List.take_succ_cons, List.countP_cons, ← ih, List.filter_cons]
    split_ifs with hy
    · rw [List.idxOf_cons, beq_false_of_ne hne]
      rfl
    · simp

theorem scJ_orient (hS : S.FoldFree) {a b : Fin n} (q : S.sameChainRepair.Pass) (hq : q.edge = (a, b)) :
    S.row q.1.1 q.1.2 = (if S.sigma = 1 then b else a) ↔ ¬ (q.src < q.dst ↔ S.sigma = 1) := by
  obtain ⟨-, hs, -⟩ := S.scJ_pass_old hS q
  have hne : q.src ≠ q.dst := q.2
  rw [← hs]
  simp only [Pass.edge, Prod.mk.injEq] at hq
  obtain ⟨ha, hb⟩ := hq
  subst ha hb
  rcases lt_or_gt_of_ne hne with hl | hl
  · rw [min_eq_left hl.le, max_eq_right hl.le]
    by_cases hσ : S.sigma = 1 <;> simp [hσ, hl, hne]
  · rw [min_eq_right hl.le, max_eq_left hl.le]
    by_cases hσ : S.sigma = 1 <;> simp [hσ, not_lt.mpr hl.le, hne]

theorem scJ_tauG_succ (hS : S.FoldFree) (p : S.sameChainRepair.Pass) :
    S.repTauG p.edge.1 p.edge.2 (S.repLane p + 1) =
      if inGap S.sigma p (S.repLane p) = S.repLane p + 1 then (p.1.1 : ℕ) else (p.1.1 : ℕ) + 1 := by
  have hlt := S.repLane_lt hS p
  rw [repTauG, if_neg (Nat.succ_ne_zero _), if_pos (by omega), Nat.add_sub_cancel]
  apply le_antisymm
  · apply Finset.sup_le
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have := S.repLane_inj hS q p hq.1 hq.2
    subst this
    exact le_rfl
  · exact Finset.le_sup (f := fun q : S.sameChainRepair.Pass =>
      if inGap S.sigma q (S.repLane p) = S.repLane p + 1 then (q.1.1 : ℕ) else (q.1.1 : ℕ) + 1) (by simp)

theorem scJ_fiber (hS : S.FoldFree) {a b : Fin n} (hab : (a, b) ∈ N.uedges) :
    ∀ k, k ≤ (S.fiberPath a b).length → ∃ (s : Fin S.T) (i : Fin c) (h : Bool),
      (s : ℕ) + 1 = S.repTauG a b (((S.fiberPath a b).take k).countP DE.isH) ∧
      (k = (S.fiberPath a b).length → S.copy? (N.faceOf b a) = some (.sq s i h)) ∧
      ∀ hk : k < (S.fiberPath a b).length, (S.fiberPath a b)[k] ∈ S.sides (.sq s i h) ∧
        S.lab (S.scJ_rot (.sq s i h) (S.fiberPath a b)[k]).2 = (if S.sigma = 1 then b else a) ∧
        (k = 0 → S.copy? (N.faceOf a b) = some (.sq s i h)) ∧
        (0 < k → S.isCopy (.sq s i h) = false ∧ (S.fiberPath a b)[k - 1] ∈ S.sides (.sq s i h)) := by
  obtain ⟨hne, hnd, hon, ⟨τs, hcs, es, hhead, hes⟩, ⟨τe, hce, ee, hlast, hee⟩, hmid⟩ := S.fiberPath_spec hS hab
  have hlt : a < b := (N.mem_uedges.mp hab).2
  have hab' : a ≠ b := hlt.ne
  have hdab : (a, b) ∈ dirEdges N.faces := (N.mem_uedges.mp hab).1
  have hdba : (b, a) ∈ dirEdges N.faces := N.dirEdges_symm _ hdab
  obtain ⟨hFab, hFab'⟩ := N.faceOf_spec hdab
  obtain ⟨hFba, hFba'⟩ := N.faceOf_spec hdba
  obtain ⟨s0, i0, h0, hc0, hm0, -⟩ := S.copy_spec hS hFab
  obtain ⟨s1, i1, h1, hc1, hm1, -⟩ := S.copy_spec hS hFba
  rw [hc0] at hcs
  obtain rfl := Option.some.inj hcs
  rw [hc1] at hce
  obtain rfl := Option.some.inj hce
  have hσ0 : S.sigma ≠ 0 := by
    rw [← hm0]
    simpa using List.find?_some hc0
  have hlen : 0 < (S.fiberPath a b).length := List.length_pos_of_ne_nil hne
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨s0, i0, h0, ?_, fun h => absurd h (by omega), fun hk => ?_⟩
    · simp only [List.take_zero, List.countP_nil]
      rw [repTauG, if_pos rfl]
      simp only [repTauF, hc0]
    · have h0e : (S.fiberPath a b)[0] = es := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hk] at hhead
        exact Option.some.inj hhead
      have hmem : (S.fiberPath a b)[0] ∈ S.sides (.sq s0 i0 h0) := h0e ▸ hes
      exact ⟨hmem, S.scJ_start hm0 hσ0 (N.distinct _ hFab) hFab' hmem (hon _ (List.getElem_mem _)),
        fun _ => hc0, fun h => absurd h (lt_irrefl 0)⟩
  | succ k ih =>
    intro hk1
    have hk : k < (S.fiberPath a b).length := by omega
    obtain ⟨s, i, h, ht, -, hrest⟩ := ih hk.le
    obtain ⟨hmem, hlab, hk0, hkpos⟩ := hrest hk
    have honk := hon _ (List.getElem_mem hk)
    have hnext : ∃ (s' : Fin S.T) (i' : Fin c) (h' : Bool), (S.fiberPath a b)[k] ∈ S.sides (.sq s' i' h') ∧
        (DT.sq s i h : DT S.T c) ≠ .sq s' i' h' ∧
        (k + 1 = (S.fiberPath a b).length → S.copy? (N.faceOf b a) = some (.sq s' i' h')) ∧
        ∀ hk2 : k + 1 < (S.fiberPath a b).length, S.isCopy (.sq s' i' h') = false ∧
          (S.fiberPath a b)[k + 1] ∈ S.sides (.sq s' i' h') := by
      by_cases hk2 : k + 1 < (S.fiberPath a b).length
      · obtain ⟨τ', hc', hm1', hm2'⟩ := hmid k hk2
        obtain ⟨s', i', h', rfl⟩ := S.scJ_sq_of_onEdge hS.1.1 hab' hm1' honk
        refine ⟨s', i', h', hm1', ?_, fun h => absurd h (by omega), fun _ => ⟨hc', hm2'⟩⟩
        intro heq
        rcases Nat.eq_zero_or_pos k with rfl | hkp
        · have hcopy : S.isCopy (.sq s i h) = true := (S.isCopy_iff hS _).mpr ⟨_, hFab, hk0 rfl⟩
          rw [heq, hc'] at hcopy
          exact Bool.false_ne_true hcopy
        · obtain ⟨-, hprev⟩ := hkpos hkp
          rw [heq] at hprev
          have hc3 := S.scJ_copy_of_three hab' hprev hm1' hm2'
            (fun h => by have := (hnd.getElem_inj_iff).mp h; omega)
            (fun h => by have := (hnd.getElem_inj_iff).mp h; omega)
            (fun h => by have := (hnd.getElem_inj_iff).mp h; omega)
            (hon _ (List.getElem_mem _)) honk (hon _ (List.getElem_mem _))
          rw [hc'] at hc3
          exact Bool.false_ne_true hc3
      · have hke : (S.fiberPath a b)[k] = ee := by
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
          rw [← Option.some.inj hlast]
          congr 1
          omega
        refine ⟨s1, i1, h1, hke ▸ hee, ?_, fun _ => hc1, fun h => absurd h hk2⟩
        intro heq
        rcases Nat.eq_zero_or_pos k with rfl | hkp
        · have hl2 := S.scJ_start hm1 hσ0 (N.distinct _ hFba) hFba' (hke ▸ hee) (S.scJ_onEdge_comm honk)
          rw [← heq, hlab] at hl2
          by_cases hσ : S.sigma = 1
          · rw [if_pos hσ, if_pos hσ] at hl2
            exact hab' hl2.symm
          · rw [if_neg hσ, if_neg hσ] at hl2
            exact hab' hl2
        · obtain ⟨hcf, -⟩ := hkpos hkp
          have : S.isCopy (.sq s1 i1 h1) = true := (S.isCopy_iff hS _).mpr ⟨_, hFba, hc1⟩
          rw [← heq, hcf] at this
          exact Bool.false_ne_true this
    obtain ⟨s', i', h', hm', hne', hend, hmid'⟩ := hnext
    have hcross := S.scJ_cross hne' hmem hm'
    refine ⟨s', i', h', ?_, hend, fun hk2 => ?_⟩
    · rw [scJ_countP_take_succ _ _ _ hk]
      have hPmem := List.getElem_mem hk
      have hidx : DE.isH (S.fiberPath a b)[k] = true →
          ((S.fiberPath a b).filter DE.isH).idxOf (S.fiberPath a b)[k] =
            ((S.fiberPath a b).take k).countP DE.isH :=
        scJ_idxOf_filter DE.isH _ hnd k hk
      generalize (S.fiberPath a b)[k] = x at hmem hm' hcross hlab hPmem hidx honk ⊢
      cases x with
      | H t i₀ =>
        have hkept := S.scJ_kept_of_mem hab hPmem
        have hsd : S.row t i₀ ≠ S.row t (next i₀) := S.scJ_ne_of_onEdge hab' honk
        let q : S.sameChainRepair.Pass := ⟨(t, i₀), (S.pass_iff hS t i₀).mpr hkept⟩
        have hqe : q.edge = (a, b) := (S.scJ_pair_eq hS q hab hPmem).symm
        have hlane : S.repLane q = ((S.fiberPath a b).take k).countP DE.isH := by
          rw [(S.repLane_eq hS q).2, hqe]
          exact hidx rfl
        have hsucc := S.scJ_tauG_succ hS q
        rw [hqe, hlane] at hsucc
        have hor := S.scJ_orient hS q hqe
        have hgap : inGap S.sigma q (((S.fiberPath a b).take k).countP DE.isH) =
            ((S.fiberPath a b).take k).countP DE.isH + 1 ↔ (q.src < q.dst ↔ S.sigma = 1) := by
          unfold inGap
          split_ifs with hc <;> simp [hc]
        simp only [DE.isH, ↓reduceIte]
        rw [hsucc]
        obtain ⟨rfl, H1⟩ := S.scJ_H_sq hmem
        obtain ⟨hi', H2⟩ := S.scJ_H_sq hm'
        rcases H1 with ⟨rfl, hs, r⟩ | ⟨rfl, hs, r⟩ <;> rcases H2 with ⟨rfl, hs', r'⟩ | ⟨rfl, hs', r'⟩
        · exfalso
          apply hne'
          rw [← hi', Fin.castSucc_injective _ (hs.trans hs'.symm)]
        · rw [r] at hlab
          have hC : (q.src < q.dst ↔ S.sigma = 1) := by
            by_contra hC
            exact hsd ((hor.mpr hC).trans hlab.symm)
          rw [if_pos (hgap.mpr hC)]
          show (s' : ℕ) + 1 = (t : ℕ)
          rw [← hs', Fin.val_succ]
        · rw [r] at hlab
          rw [if_neg (fun hg => hor.mp hlab (hgap.mp hg))]
          show (s' : ℕ) + 1 = (t : ℕ) + 1
          rw [← hs', Fin.val_castSucc]
        · exfalso
          apply hne'
          rw [← hi', Fin.succ_injective _ (hs.trans hs'.symm)]
      | V t i₀ =>
        obtain ⟨hs1, -⟩ := S.scJ_V_sq hmem
        obtain ⟨hs2, -⟩ := S.scJ_V_sq hm'
        simp only [DE.isH, Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [hs2, ← hs1]
        exact ht
      | Dg t i₀ =>
        obtain ⟨hs1, -⟩ := S.scJ_Dg_sq hmem
        obtain ⟨hs2, -⟩ := S.scJ_Dg_sq hm'
        simp only [DE.isH, Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [hs2, ← hs1]
        exact ht
      | L j => exact absurd hmem (S.scJ_LU_sq j).1
      | U j => exact absurd hmem (S.scJ_LU_sq j).2
    · obtain ⟨hcf', hm2'⟩ := hmid' hk2
      refine ⟨hm2', ?_, fun h => absurd h (Nat.succ_ne_zero k), fun _ => ⟨hcf', by simpa using hm'⟩⟩
      have hne2 : (S.fiberPath a b)[k] ≠ (S.fiberPath a b)[k + 1] := fun h => by
        have := (hnd.getElem_inj_iff).mp h
        omega
      rw [← S.scJ_inTri hab' hm' hm2' hne2 honk (hon _ (List.getElem_mem _)), hcross, Prod.fst_swap]
      exact hlab

/-- For a face `f` with the directed edge `(b, a)`, `a < b`, the last gap of the band `{a, b}`, gap `passCount a b`, has
the time of `f`. -/
theorem repTauG_right (hS : S.FoldFree) : ∀ f ∈ N.faces, ∀ a b, a < b → (b, a) ∈ f.dirEdges →
    S.repTauG a b (S.sameChainRepair.passCount a b) = S.repTauF f := by
  intro f hf a b hlt hba
  have hab : (a, b) ∈ N.uedges :=
    N.mem_uedges.mpr ⟨N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hf hba), hlt⟩
  obtain ⟨s, i, h, ht, hend, -⟩ := S.scJ_fiber hS hab _ le_rfl
  rw [List.take_length, List.countP_eq_length_filter, ← S.scJ_passCount hS hab] at ht
  rw [← ht, ← N.faceOf_eq_of_mem hf hba]
  simp only [repTauF, hend rfl]

/-- A passage `p` of row `t`, in lane `repLane p`: its in-gap has time `t` and its out-gap time `t + 1`. -/
theorem repTauG_lane (hS : S.FoldFree) (p : S.sameChainRepair.Pass) :
    S.repTauG p.edge.1 p.edge.2 (inGap S.sigma p (S.repLane p)) = (p.1.1 : ℕ) ∧
      S.repTauG p.edge.1 p.edge.2 (outGap S.sigma p (S.repLane p)) = (p.1.1 : ℕ) + 1 := by
  obtain ⟨hmem, hH⟩ := S.scJ_edge_mem hS p
  have hk := List.idxOf_lt_length_of_mem hH
  obtain ⟨s, i, h, ht, -, hrest⟩ := S.scJ_fiber hS (a := p.edge.1) (b := p.edge.2) hmem _ hk.le
  obtain ⟨hm, hlab, -, -⟩ := hrest hk
  have hget := List.getElem_idxOf hk
  have hnd := (S.fiberPath_spec hS (a := p.edge.1) (b := p.edge.2) hmem).2.1
  have hcnt : ((S.fiberPath p.edge.1 p.edge.2).take
      ((S.fiberPath p.edge.1 p.edge.2).idxOf (DE.H p.1.1 p.1.2))).countP DE.isH = S.repLane p := by
    have h1 := scJ_idxOf_filter DE.isH _ hnd _ hk (by rw [hget]; rfl)
    rw [hget] at h1
    rw [(S.repLane_eq hS p).2]
    exact h1.symm
  replace ht := ht.trans (congrArg (S.repTauG p.edge.1 p.edge.2) hcnt)
  rw [hget] at hm hlab
  have hsucc := S.scJ_tauG_succ hS p
  have hor := S.scJ_orient hS p rfl
  have hsd : S.row p.1.1 p.1.2 ≠ S.row p.1.1 (next p.1.2) := by
    obtain ⟨-, hs', hd'⟩ := S.scJ_pass_old hS p
    rw [← hs', ← hd']
    exact p.2
  have hgap : inGap S.sigma p (S.repLane p) = S.repLane p + 1 ↔ (p.src < p.dst ↔ S.sigma = 1) := by
    unfold inGap
    split_ifs with hc <;> simp [hc]
  obtain ⟨-, H1⟩ := S.scJ_H_sq hm
  by_cases hC : (p.src < p.dst ↔ S.sigma = 1)
  · have hin : inGap S.sigma p (S.repLane p) = S.repLane p + 1 := hgap.mpr hC
    have hout : outGap S.sigma p (S.repLane p) = S.repLane p := by
      unfold outGap
      rw [if_pos hC]
    rw [hin, hout, hsucc, if_pos hin]
    refine ⟨rfl, ?_⟩
    rcases H1 with ⟨rfl, hs, r⟩ | ⟨rfl, hs, r⟩
    · rw [← ht]
      show (s : ℕ) + 1 = ((p.1.1 : Fin (S.T + 1)) : ℕ) + 1
      rw [← hs, Fin.val_castSucc]
    · exfalso
      rw [r] at hlab
      exact hor.mp hlab hC
  · have hin : inGap S.sigma p (S.repLane p) = S.repLane p := by
      unfold inGap
      rw [if_neg hC]
    have hout : outGap S.sigma p (S.repLane p) = S.repLane p + 1 := by
      unfold outGap
      rw [if_neg hC]
    rw [hin, hout, hsucc, if_neg (fun hg => hC (hgap.mp hg))]
    refine ⟨?_, rfl⟩
    rcases H1 with ⟨rfl, hs, r⟩ | ⟨rfl, hs, r⟩
    · exfalso
      rw [r] at hlab
      exact hsd ((hor.mpr hC).trans hlab.symm)
    · rw [← ht]
      show (s : ℕ) + 1 = ((p.1.1 : Fin (S.T + 1)) : ℕ)
      rw [← hs, Fin.val_succ]

/-- The band witness assembled from the repair's lanes, face times and gap times, using their specification
theorems. -/
def repBand (hS : S.FoldFree) : S.sameChainRepair.BandWitness S.sigma where
  lane := S.repLane
  tauF := S.repTauF
  tauG := S.repTauG
  lane_lt := S.repLane_lt hS
  lane_inj := S.repLane_inj hS
  tau_face := S.repTauF_spec hS
  tau_left := S.repTauG_left hS
  tau_right := S.repTauG_right hS
  tau_lane := S.repTauG_lane hS

end EdgeSweep

end Chambers
