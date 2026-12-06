import Chambers.SameChain.Witness

namespace Chambers

variable {n : ℕ}

namespace EdgeSweep

variable {N : Net n} {c : ℕ} (S : EdgeSweep N c)

open Matrix

/-- The walk `Z_v` around the class of `v`: the nodes of the kept intervals at `v`, band by band in `succAt` order,
beginning with the successor of the first neighbour in `linkOf`; band `{v, y}` is read from the copy of `faceOf y v`
to the copy of `faceOf v y`. -/
def zWalk (v : Fin n) : List (DE S.T c) :=
  let x₀ := ((linkOf N.faces v).head?.map Prod.fst).getD v
  (List.range (linkOf N.faces v).length).flatMap fun k =>
    let y := (N.succAt v)^[k + 1] x₀
    let p := S.fiberPath (min v y) (max v y)
    if N.faceOf (min v y) (max v y) = N.faceOf y v then p else p.reverse

/-- The pause stretch of a turn `p` of the repair: the grid vertices of its row from the slot after `p` to the slot
of `nextPass p`, all with new label `p.dst`. -/
def stretch (p : S.sameChainRepair.Pass) : List (DV S.T c) :=
  (List.range' 1 (S.sameChainRepair.nextOffset p)).map fun k => DV.grid p.1.1 (slotAdd p.1.2 k)

/-- A node of the kept interval of an edge of the net is kept. -/
private theorem scK_kept_of_mem {a b : Fin n} (hab : (a, b) ∈ N.uedges) {e : DE S.T c}
    (he : e ∈ S.fiberPath a b) : S.kept e = true := by
  unfold kept
  exact List.any_eq_true.mpr ⟨(a, b), hab, decide_eq_true he⟩

/-- A directed edge `(u, w)` of the net gives the edge `(min u w, max u w)`. -/
private theorem scK_uedge {u w : Fin n} (h : (u, w) ∈ dirEdges N.faces) : (min u w, max u w) ∈ N.uedges :=
  N.upair_mem_uedges h

/-- `onEdge a b e` unfolded: the old labels of the ends of `e` are `a` and `b`, in either order. -/
private theorem scK_onEdge_iff {a b : Fin n} {e : DE S.T c} :
    S.onEdge a b e = true ↔ (S.lab (S.ends e).1 = a ∧ S.lab (S.ends e).2 = b) ∨
      (S.lab (S.ends e).1 = b ∧ S.lab (S.ends e).2 = a) := by
  simp [onEdge]

/-- No directed edge of the net is a loop: a neighbour `y` of `v` is not `v`. -/
private theorem scK_ne_of_mem {v y : Fin n} (h : (v, y) ∈ dirEdges N.faces) : y ≠ v :=
  fun hy => N.not_mem_dirEdges_self v (hy ▸ h)

/-- The old labels of the ends of a node of the kept interval of `{v, y}`, for a neighbour `y` of `v`: `v` and `y`,
in either order. -/
private theorem scK_lab_of_mem (hS : S.FoldFree) {v y : Fin n} (hvy : (v, y) ∈ dirEdges N.faces) {e : DE S.T c}
    (he : e ∈ S.fiberPath (min v y) (max v y)) :
    (S.lab (S.ends e).1 = v ∧ S.lab (S.ends e).2 = y) ∨ (S.lab (S.ends e).1 = y ∧ S.lab (S.ends e).2 = v) := by
  have h := (S.fiberPath_spec hS (scK_uedge hvy)).2.2.1 e he
  rw [scK_onEdge_iff] at h
  rcases le_total v y with h' | h'
  · rwa [min_eq_left h', max_eq_right h'] at h
  · rw [min_eq_right h', max_eq_left h'] at h
    exact h.symm

/-- A node of the kept intervals of `{v, y}` and of `{v, y'}`, for neighbours `y`, `y'` of `v`, forces `y = y'`. -/
private theorem scK_other_unique (hS : S.FoldFree) {v y y' : Fin n} (hvy : (v, y) ∈ dirEdges N.faces)
    (hvy' : (v, y') ∈ dirEdges N.faces) {e : DE S.T c} (he : e ∈ S.fiberPath (min v y) (max v y))
    (he' : e ∈ S.fiberPath (min v y') (max v y')) : y = y' := by
  have hy := scK_ne_of_mem hvy
  have hy' := scK_ne_of_mem hvy'
  rcases S.scK_lab_of_mem hS hvy he with ⟨a, b⟩ | ⟨a, b⟩ <;>
    rcases S.scK_lab_of_mem hS hvy' he' with ⟨c', d'⟩ | ⟨c', d'⟩
  · exact b.symm.trans d'
  · exact absurd (c'.symm.trans a) hy'
  · exact absurd (a.symm.trans c') hy
  · exact a.symm.trans c'

/-- The band of the neighbour `y` in the walk around `v`, read as `zWalk` reads it: nonempty, without repetition,
with the nodes of the kept interval of `{v, y}`, beginning at a side of the copy of `faceOf y v`, ending at a side of the
copy of `faceOf v y`, consecutive nodes sharing a triangle. -/
private theorem scK_band (hS : S.FoldFree) {v y : Fin n} (hvy : (v, y) ∈ dirEdges N.faces)
    (B : List (DE S.T c))
    (hB : B = if N.faceOf (min v y) (max v y) = N.faceOf y v then S.fiberPath (min v y) (max v y)
      else (S.fiberPath (min v y) (max v y)).reverse) :
    B ≠ [] ∧ B.Nodup ∧ (∀ e, e ∈ B ↔ e ∈ S.fiberPath (min v y) (max v y)) ∧
    (∃ τ, S.copy? (N.faceOf y v) = some τ ∧ ∃ e, B.head? = some e ∧ e ∈ S.sides τ) ∧
    (∃ τ, S.copy? (N.faceOf v y) = some τ ∧ ∃ e, B.getLast? = some e ∧ e ∈ S.sides τ) ∧
    B.IsChain (fun e e' => ∃ τ, e ∈ S.sides τ ∧ e' ∈ S.sides τ) := by
  have hu := scK_uedge hvy
  obtain ⟨hne, hnd, -, hhead, hlast, hch⟩ := S.fiberPath_spec hS hu
  have hchain : (S.fiberPath (min v y) (max v y)).IsChain
      (fun e e' => ∃ τ, e ∈ S.sides τ ∧ e' ∈ S.sides τ) := by
    rw [List.isChain_iff_getElem]
    intro k hk
    obtain ⟨τ, -, h1, h2⟩ := hch k hk
    exact ⟨τ, h1, h2⟩
  have hyv := scK_ne_of_mem hvy
  rcases lt_or_gt_of_ne hyv with hlt | hlt
  · have hmin : min v y = y := min_eq_right hlt.le
    have hmax : max v y = v := max_eq_left hlt.le
    rw [hmin, hmax] at hne hnd hhead hlast hchain hB ⊢
    rw [if_pos rfl] at hB
    subst hB
    exact ⟨hne, hnd, fun e => Iff.rfl, hhead, hlast, hchain⟩
  · have hmin : min v y = v := min_eq_left hlt.le
    have hmax : max v y = y := max_eq_right hlt.le
    rw [hmin, hmax] at hne hnd hhead hlast hchain hB ⊢
    rw [if_neg (N.faceOf_ne_swap hvy)] at hB
    subst hB
    refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, fun e => List.mem_reverse, ?_, ?_, ?_⟩
    · obtain ⟨τ, hτ, e, he, hes⟩ := hlast
      exact ⟨τ, hτ, e, by rw [List.head?_reverse]; exact he, hes⟩
    · obtain ⟨τ, hτ, e, he, hes⟩ := hhead
      exact ⟨τ, hτ, e, by rw [List.getLast?_reverse]; exact he, hes⟩
    · rw [List.isChain_reverse]
      exact hchain.imp (fun a b ⟨τ, h1, h2⟩ => ⟨τ, h2, h1⟩)

/-- The walk around `v` as blocks: for `d` the degree of `v` and `Y k` the `(k + 1)`-st iterate of `succAt v` from the
first neighbour in `linkOf`, the walk is the concatenation of the bands of `Y 0, …, Y (d - 1)`; `Y` runs around the link
with period `d`, and `nbrPos v (Y k) = (k + 1) mod d`. -/
private theorem scK_zWalk_blocks (v : Fin n) :
    ∃ (d : ℕ) (Y : ℕ → Fin n), 3 ≤ d ∧
      S.zWalk v = (List.range d).flatMap (fun k =>
        if N.faceOf (min v (Y k)) (max v (Y k)) = N.faceOf (Y k) v then S.fiberPath (min v (Y k)) (max v (Y k))
        else (S.fiberPath (min v (Y k)) (max v (Y k))).reverse) ∧
      (∀ k, (v, Y k) ∈ dirEdges N.faces) ∧ Y d = Y 0 ∧
      (∀ k, N.succAt v (Y k) = Y (k + 1)) ∧
      (∀ k < d, N.nbrPos v (Y k) = (k + 1) % d) ∧
      (∀ y, (v, y) ∈ dirEdges N.faces → ∃ k < d, Y k = y) := by
  obtain ⟨hper, -, hcover⟩ := N.link_orbit v
  have hd3 := (N.link v).1
  refine ⟨(linkOf N.faces v).length,
    fun k => (N.succAt v)^[k + 1] (((linkOf N.faces v).head?.map Prod.fst).getD v), hd3, rfl,
    fun k => N.mem_linkSupport_iff.mp (N.iterate_mem_linkSupport v (k + 1)), ?_, ?_, ?_, ?_⟩
  · show (N.succAt v)^[(linkOf N.faces v).length + 1] _ = (N.succAt v)^[0 + 1] _
    rw [Function.iterate_succ_apply', hper]
    rfl
  · intro k
    show _ = (N.succAt v)^[k + 1 + 1] _
    rw [Function.iterate_succ_apply' _ (k + 1)]
  · intro k hk
    apply N.nbrPos_eq (Nat.mod_lt _ (by omega))
    exact Function.IsPeriodicPt.iterate_mod_apply hper (k + 1)
  · intro y hy
    obtain ⟨i, hi, hiy⟩ := hcover y (N.mem_linkSupport_iff.mpr hy)
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · refine ⟨(linkOf N.faces v).length - 1, by omega, ?_⟩
      show (N.succAt v)^[(linkOf N.faces v).length - 1 + 1] _ = y
      rw [Nat.sub_add_cancel (by omega), hper]
      exact hiy
    · refine ⟨i - 1, by omega, ?_⟩
      show (N.succAt v)^[i - 1 + 1] _ = y
      rw [Nat.sub_add_cancel hi0]
      exact hiy

/-- A concatenation of `d` nonempty blocks has length at least `d`. -/
private theorem scK_length_flatMap {α : Type} (B : ℕ → List α) (hne : ∀ k, B k ≠ []) (d : ℕ) :
    d ≤ ((List.range d).flatMap B).length := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
    have := List.length_pos_of_ne_nil (hne m)
    omega

/-- Cyclic chains: if consecutive elements of each block are related, the last element of each block is related to
the first of the next, and block `d` is block `0`, then in the concatenation of blocks `0, …, d - 1` each element is
related to the next, cyclically. -/
private theorem scK_cyclic {α : Type} (R : α → α → Prop) (B : ℕ → List α) (d : ℕ) (hd : 0 < d)
    (hne : ∀ k, B k ≠ []) (hch : ∀ k, (B k).IsChain R)
    (hjoin : ∀ k, ∀ x ∈ (B k).getLast?, ∀ y ∈ (B (k + 1)).head?, R x y) (hper : B d = B 0) :
    ∀ j (hj : j < ((List.range d).flatMap B).length) j' (hj' : j' < ((List.range d).flatMap B).length),
      j' = (j + 1) % ((List.range d).flatMap B).length →
      R ((List.range d).flatMap B)[j] ((List.range d).flatMap B)[j'] := by
  have key : ∀ m, ((List.range (m + 1)).flatMap B).IsChain R ∧
      ((List.range (m + 1)).flatMap B).getLast? = (B m).getLast? := by
    intro m
    induction m with
    | zero => simpa using hch 0
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      refine ⟨List.isChain_append.mpr ⟨ih.1, hch _, ?_⟩, List.getLast?_append_of_ne_nil _ (hne _)⟩
      rw [ih.2]
      exact hjoin m
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  obtain ⟨hc, hl⟩ := key m
  have hhead : ((List.range (m + 1)).flatMap B).head? = (B 0).head? := by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.head?_append_of_ne_nil _ (hne 0)]
  intro j hj j' hj' hjj'
  by_cases hlt : j + 1 < ((List.range (m + 1)).flatMap B).length
  · rw [Nat.mod_eq_of_lt hlt] at hjj'
    subst hjj'
    exact hc.getElem j hlt
  · have hj1 : j + 1 = ((List.range (m + 1)).flatMap B).length := by omega
    rw [hj1, Nat.mod_self] at hjj'
    subst hjj'
    have h1 : ((List.range (m + 1)).flatMap B)[j] ∈ ((List.range (m + 1)).flatMap B).getLast? := by
      rw [List.getLast?_eq_getElem?, show ((List.range (m + 1)).flatMap B).length - 1 = j by omega]
      simp
    have h2 : ((List.range (m + 1)).flatMap B)[0] ∈ ((List.range (m + 1)).flatMap B).head? := by
      rw [List.head?_eq_getElem?]
      simp
    rw [hl] at h1
    rw [hhead, ← hper] at h2
    exact hjoin m _ h1 _ h2

/-- The nodes of the walk around `v` are the nodes of the kept intervals of the edges `{v, y}` at `v`. -/
private theorem scK_zWalk_mem (hS : S.FoldFree) (v : Fin n) (e : DE S.T c) :
    e ∈ S.zWalk v ↔ ∃ y, (v, y) ∈ dirEdges N.faces ∧ e ∈ S.fiberPath (min v y) (max v y) := by
  obtain ⟨d, Y, -, hW, hY, -, -, -, hcov⟩ := S.scK_zWalk_blocks v
  rw [hW, List.mem_flatMap]
  constructor
  · rintro ⟨k, -, hk⟩
    exact ⟨Y k, hY k, ((S.scK_band hS (hY k) _ rfl).2.2.1 e).mp hk⟩
  · rintro ⟨y, hy, he⟩
    obtain ⟨k, hk, rfl⟩ := hcov y hy
    exact ⟨k, List.mem_range.mpr hk, ((S.scK_band hS (hY k) _ rfl).2.2.1 e).mpr he⟩

/-- The walk around `v` has no repetition and at least three nodes. -/
private theorem scK_zWalk_nodup (hS : S.FoldFree) (v : Fin n) :
    (S.zWalk v).Nodup ∧ 3 ≤ (S.zWalk v).length := by
  obtain ⟨d, Y, hd3, hW, hY, -, -, hpos, -⟩ := S.scK_zWalk_blocks v
  rw [hW]
  refine ⟨List.nodup_flatMap.mpr ⟨fun k _ => (S.scK_band hS (hY k) _ rfl).2.1, ?_⟩,
    le_trans hd3 (scK_length_flatMap _ (fun k => (S.scK_band hS (hY k) _ rfl).1) d)⟩
  refine List.nodup_range.imp_of_mem (fun {k k'} hk hk' hne => ?_)
  rw [List.mem_range] at hk hk'
  intro e he he'
  have h1 := ((S.scK_band hS (hY k) _ rfl).2.2.1 e).mp he
  have h2 := ((S.scK_band hS (hY k') _ rfl).2.2.1 e).mp he'
  have hyy := S.scK_other_unique hS (hY k) (hY k') h1 h2
  have hp := congrArg (N.nbrPos v) hyy
  rw [hpos k hk, hpos k' hk'] at hp
  apply hne
  rcases Nat.lt_or_ge (k + 1) d with h | h <;> rcases Nat.lt_or_ge (k' + 1) d with h' | h'
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at hp; omega
  · rw [Nat.mod_eq_of_lt h, show k' + 1 = d by omega, Nat.mod_self] at hp; omega
  · rw [Nat.mod_eq_of_lt h', show k + 1 = d by omega, Nat.mod_self] at hp; omega
  · omega

/-- Consecutive nodes of the walk around `v`, cyclically, are sides of one triangle. -/
private theorem scK_zWalk_chain (hS : S.FoldFree) (v : Fin n) :
    ∀ j (hj : j < (S.zWalk v).length) j' (hj' : j' < (S.zWalk v).length), j' = (j + 1) % (S.zWalk v).length →
      ∃ τ, (S.zWalk v)[j] ∈ S.sides τ ∧ (S.zWalk v)[j'] ∈ S.sides τ := by
  obtain ⟨d, Y, hd3, hW, hY, hper, hsucc, -, -⟩ := S.scK_zWalk_blocks v
  simp only [hW]
  refine scK_cyclic _ _ d (by omega) (fun k => (S.scK_band hS (hY k) _ rfl).1)
    (fun k => (S.scK_band hS (hY k) _ rfl).2.2.2.2.2) ?_ (by simp only [hper])
  intro k x hx y hy
  obtain ⟨τ, hτ, e, he, hes⟩ := (S.scK_band hS (hY k) _ rfl).2.2.2.2.1
  obtain ⟨τ', hτ', e', he', hes'⟩ := (S.scK_band hS (hY (k + 1)) _ rfl).2.2.2.1
  rw [← hsucc k, N.faceOf_succAt (hY k), hτ] at hτ'
  cases hτ'
  rw [he] at hx
  rw [he'] at hy
  cases hx
  cases hy
  exact ⟨τ, hes, hes'⟩

/-- No triangle has three distinct sides each with exactly one end of old label `v`: a parity count of the corners
of old label `v` (B3). -/
private theorem scK_no_three (τ : DT S.T c) (v : Fin n) {e₁ e₂ e₃ : DE S.T c}
    (h₁ : e₁ ∈ S.sides τ) (h₂ : e₂ ∈ S.sides τ) (h₃ : e₃ ∈ S.sides τ)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hP : ∀ e, e = e₁ ∨ e = e₂ ∨ e = e₃ → (S.lab (S.ends e).1 = v ↔ S.lab (S.ends e).2 ≠ v)) : False := by
  obtain ⟨hs0, hs1, hs2⟩ := S.ends_sides τ
  have hall : ∀ e ∈ S.sides τ, S.lab (S.ends e).1 = v ↔ S.lab (S.ends e).2 ≠ v := by
    simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂ h₃ ⊢
    intro e he
    apply hP
    rcases he with rfl | rfl | rfl <;>
      rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;> rcases h₃ with rfl | rfl | rfl <;>
      simp_all
  have q0 := hall (S.cell τ).2.1 (by simp [sides])
  have q1 := hall (S.cell τ).2.2.1 (by simp [sides])
  have q2 := hall (S.cell τ).2.2.2 (by simp [sides])
  rcases hs0 with h | h <;> rw [h] at q0 <;> rcases hs1 with h' | h' <;> rw [h'] at q1 <;>
    rcases hs2 with h'' | h'' <;> rw [h''] at q2 <;> simp only at q0 q1 q2 <;>
    by_cases ha : S.lab (S.cell τ).1.1 = v <;> by_cases hb : S.lab (S.cell τ).1.2.1 = v <;>
    by_cases hc : S.lab (S.cell τ).1.2.2 = v <;> simp_all

/-- Index arithmetic on a cycle of length `m ≥ 3`: the position before `k`, `k` and the position after `k` are
distinct, and the position after the one before `k` is `k`. -/
private theorem scK_mod_facts {k m : ℕ} (hk : k < m) (hm : 3 ≤ m) :
    ((k + m - 1) % m + 1) % m = k ∧ (k + m - 1) % m ≠ k ∧ (k + 1) % m ≠ k ∧ (k + m - 1) % m ≠ (k + 1) % m := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [show 0 + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega : m - 1 < m),
      show m - 1 + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega : 0 + 1 < m)]
    omega
  · rw [show k + m - 1 = (k - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k - 1 < m),
      Nat.sub_add_cancel hk0, Nat.mod_eq_of_lt hk]
    rcases Nat.lt_or_ge (k + 1) m with h | h
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [show k + 1 = m by omega, Nat.mod_self]; omega

/-- H1 (Opus `zWalk_cross`; Sol `dual_word`, fourth conjunct): node `k` of `Z_v` lies in two distinct triangles, one
shared with node `k - 1` and one with node `k + 1` (indices modulo the length of `Z_v`). -/
theorem zWalk_cross (hS : S.FoldFree) (v : Fin n) (k : ℕ) (hk : k < (S.zWalk v).length) :
    ∃ τ τ', τ ≠ τ' ∧ (S.zWalk v)[k] ∈ S.sides τ ∧ (S.zWalk v)[k] ∈ S.sides τ' ∧
      (S.zWalk v)[(k + 1) % (S.zWalk v).length]'(Nat.mod_lt _ (by omega)) ∈ S.sides τ' ∧
      (S.zWalk v)[(k + (S.zWalk v).length - 1) % (S.zWalk v).length]'(Nat.mod_lt _ (by omega)) ∈ S.sides τ := by
  obtain ⟨hnd, hlen⟩ := S.scK_zWalk_nodup hS v
  obtain ⟨hpk, hkp, hkn, hpn⟩ := scK_mod_facts hk hlen
  obtain ⟨τ, h1, h2⟩ := S.scK_zWalk_chain hS v ((k + (S.zWalk v).length - 1) % (S.zWalk v).length)
    (Nat.mod_lt _ (by omega)) k hk hpk.symm
  obtain ⟨τ', h3, h4⟩ := S.scK_zWalk_chain hS v k hk ((k + 1) % (S.zWalk v).length) (Nat.mod_lt _ (by omega)) rfl
  refine ⟨τ, τ', ?_, h2, h3, h4, h1⟩
  rintro rfl
  have hP : ∀ e ∈ S.zWalk v, S.lab (S.ends e).1 = v ↔ S.lab (S.ends e).2 ≠ v := by
    intro e he
    obtain ⟨y, hy, hey⟩ := (S.scK_zWalk_mem hS v e).mp he
    have hyv := scK_ne_of_mem hy
    rcases S.scK_lab_of_mem hS hy hey with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]; exact ⟨fun _ => hyv, fun _ => rfl⟩
    · rw [a, b]; exact ⟨fun h => absurd h hyv, fun h => absurd rfl h⟩
  refine S.scK_no_three τ v h1 h2 h4 ?_ ?_ ?_ ?_
  · exact fun h => hkp ((hnd.getElem_inj_iff).mp h)
  · exact fun h => hpn ((hnd.getElem_inj_iff).mp h)
  · exact fun h => hkn.symm ((hnd.getElem_inj_iff).mp h)
  · rintro e (rfl | rfl | rfl) <;> exact hP _ (List.getElem_mem _)

/-- A kept edge key with an end of old label `v` is a node of the kept interval of an edge `{v, y}` at `v`. -/
private theorem scK_mem_of_kept (hS : S.FoldFree) {v : Fin n} {e : DE S.T c} (hk : S.kept e = true)
    (hv : S.lab (S.ends e).1 = v ∨ S.lab (S.ends e).2 = v) :
    ∃ y, (v, y) ∈ dirEdges N.faces ∧ e ∈ S.fiberPath (min v y) (max v y) := by
  unfold kept at hk
  obtain ⟨⟨a, b⟩, hab, he⟩ := List.any_eq_true.mp hk
  have he' : e ∈ S.fiberPath a b := of_decide_eq_true he
  have hon := (S.fiberPath_spec hS hab).2.2.1 e he'
  rw [scK_onEdge_iff] at hon
  obtain ⟨hd, hlt⟩ := N.mem_uedges.mp hab
  have hvab : v = a ∨ v = b := by
    rcases hon with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hv with h | h
    · exact Or.inl (h.symm.trans h1)
    · exact Or.inr (h.symm.trans h2)
    · exact Or.inr (h.symm.trans h1)
    · exact Or.inl (h.symm.trans h2)
  rcases hvab with rfl | rfl
  · refine ⟨b, hd, ?_⟩
    rwa [min_eq_left hlt.le, max_eq_right hlt.le]
  · refine ⟨a, N.dirEdges_symm _ hd, ?_⟩
    rwa [min_eq_right hlt.le, max_eq_left hlt.le]

/-- A passage of the repair whose `H` key lies on the kept interval of `{v, y}`, `y` a neighbour of `v`, runs along
`{v, y}`. -/
private theorem scK_pass_edge (hS : S.FoldFree) {v y : Fin n} (hvy : (v, y) ∈ dirEdges N.faces)
    {p : S.sameChainRepair.Pass} (hp : DE.H p.1.1 p.1.2 ∈ S.fiberPath (min v y) (max v y)) :
    p.edge = (min v y, max v y) := by
  have hk := S.scK_kept_of_mem (scK_uedge hvy) hp
  obtain ⟨h1, h2⟩ := (S.newLab_ends hS (DE.H p.1.1 p.1.2)).2 hk
  have hl := S.scK_lab_of_mem hS hvy hp
  have hs : p.src = S.lab (DV.grid p.1.1 p.1.2) := (S.row_eq p.1.1 p.1.2).trans h1
  have hd : p.dst = S.lab (DV.grid p.1.1 (next p.1.2)) := (S.row_eq p.1.1 (next p.1.2)).trans h2
  change (S.lab (DV.grid p.1.1 p.1.2) = v ∧ S.lab (DV.grid p.1.1 (next p.1.2)) = y) ∨
    (S.lab (DV.grid p.1.1 p.1.2) = y ∧ S.lab (DV.grid p.1.1 (next p.1.2)) = v) at hl
  simp only [Pass.edge, Prod.mk.injEq]
  rcases hl with ⟨a, b⟩ | ⟨a, b⟩
  · rw [hs, hd, a, b]; exact ⟨rfl, rfl⟩
  · rw [hs, hd, a, b]; exact ⟨min_comm _ _, max_comm _ _⟩

/-- The positions of the entries of a list without repetition, in order, are `0, 1, …`. -/
private theorem scK_map_idxOf {α : Type} [DecidableEq α] {F : List α} (hF : F.Nodup) :
    F.map (fun e => F.idxOf e) = List.range F.length := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact hF.idxOf_getElem i (by simpa using h1)

/-- A list each of whose entries is a value of `f` is the image under `f` of some list. -/
private theorem scK_exists_map {α β : Type} (f : α → β) (l : List β) (h : ∀ b ∈ l, ∃ a, f a = b) :
    ∃ L : List α, L.map f = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons b l ih =>
    obtain ⟨a, ha⟩ := h b List.mem_cons_self
    obtain ⟨L, hL⟩ := ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))
    exact ⟨a :: L, by rw [List.map_cons, ha, hL]⟩

/-- The port keys at `v` of the passages of one band, the band of the neighbour `y`, listed as their `H` keys occur in
the band: each is `nbrPos v y · M + j` with `j < M`, `M = c (T + 1) + 1`, and they increase. -/
private theorem scK_band_keys (hS : S.FoldFree) {v y : Fin n} (hvy : (v, y) ∈ dirEdges N.faces)
    (Lk : List S.sameChainRepair.Pass)
    (hL : Lk.map (fun p => DE.H p.1.1 p.1.2) =
      (if N.faceOf (min v y) (max v y) = N.faceOf y v then S.fiberPath (min v y) (max v y)
        else (S.fiberPath (min v y) (max v y)).reverse).filter DE.isH) :
    (∀ p ∈ Lk, ∃ j < c * (S.T + 1) + 1,
      S.sameChainRepair.portKey S.repLane v p = N.nbrPos v y * (c * (S.T + 1) + 1) + j) ∧
    (Lk.map (S.sameChainRepair.portKey S.repLane v)).Pairwise (· < ·) := by
  have hband := S.scK_band hS hvy _ rfl
  have hmemL : ∀ p ∈ Lk, DE.H p.1.1 p.1.2 ∈ S.fiberPath (min v y) (max v y) := by
    intro p hp
    have h : DE.H p.1.1 p.1.2 ∈ Lk.map (fun p => DE.H p.1.1 p.1.2) := List.mem_map_of_mem hp
    rw [hL] at h
    exact (hband.2.2.1 _).mp (List.mem_filter.mp h).1
  have hedge : ∀ p ∈ Lk, p.edge = (min v y, max v y) := fun p hp => S.scK_pass_edge hS hvy (hmemL p hp)
  have hlt : ∀ p ∈ Lk, S.repLane p < S.sameChainRepair.passCount (min v y) (max v y) := by
    intro p hp
    have := S.repLane_lt hS p
    rwa [hedge p hp] at this
  have hlane : ∀ p ∈ Lk, S.repLane p =
      ((S.fiberPath (min v y) (max v y)).filter DE.isH).idxOf (DE.H p.1.1 p.1.2) := by
    intro p hp
    have := (S.repLane_eq hS p).2
    rwa [hedge p hp] at this
  have hkey : ∀ p ∈ Lk, S.sameChainRepair.portKey S.repLane v p = N.nbrPos v y * (c * (S.T + 1) + 1) +
      (if v < y then S.sameChainRepair.passCount (min v y) (max v y) - 1 - S.repLane p else S.repLane p) :=
    fun p hp => portKey_of_edge S.repLane (hedge p hp)
  have hpc : S.sameChainRepair.passCount (min v y) (max v y) ≤ c * (S.T + 1) :=
    S.sameChainRepair.passCount_le _ _
  have hF := ((S.fiberPath_spec hS (scK_uedge hvy)).2.1).filter DE.isH
  refine ⟨fun p hp => ⟨_, ?_, hkey p hp⟩, ?_⟩
  · have := hlt p hp
    split_ifs <;> omega
  rw [List.pairwise_map]
  have hyv := scK_ne_of_mem hvy
  -- the lanes, read along the band
  have hmapl : Lk.map S.repLane =
      (Lk.map (fun p => DE.H p.1.1 p.1.2)).map
        (fun e => ((S.fiberPath (min v y) (max v y)).filter DE.isH).idxOf e) := by
    rw [List.map_map]
    exact List.map_congr_left (fun p hp => hlane p hp)
  rcases lt_or_gt_of_ne hyv with hyv' | hyv'
  · -- `y < v`: the band is the interval itself, lanes increase
    have hmin : min v y = y := min_eq_right hyv'.le
    have hmax : max v y = v := max_eq_left hyv'.le
    rw [hmin, hmax, if_pos rfl] at hL
    rw [hmin, hmax] at hmapl hF
    have hinc : (Lk.map S.repLane).Pairwise (· < ·) := by
      rw [hmapl.trans (congrArg _ hL), scK_map_idxOf hF]
      exact List.pairwise_lt_range
    rw [List.pairwise_map] at hinc
    refine hinc.imp_of_mem (fun {p q} hp hq hpq => ?_)
    rw [hkey p hp, hkey q hq, if_neg (not_lt.mpr hyv'.le), if_neg (not_lt.mpr hyv'.le)]
    omega
  · -- `v < y`: the band is the interval reversed, lanes decrease
    have hmin : min v y = v := min_eq_left hyv'.le
    have hmax : max v y = y := max_eq_right hyv'.le
    rw [hmin, hmax, if_neg (N.faceOf_ne_swap hvy), List.filter_reverse] at hL
    rw [hmin, hmax] at hmapl hF
    have hdec : (Lk.map S.repLane).Pairwise (· > ·) := by
      rw [hmapl.trans (congrArg _ hL), List.map_reverse, scK_map_idxOf hF, List.pairwise_reverse]
      exact List.pairwise_lt_range
    rw [List.pairwise_map] at hdec
    refine hdec.imp_of_mem (fun {p q} hp hq hpq => ?_)
    have h1 := hlt p hp
    have h2 := hlt q hq
    rw [hkey p hp, hkey q hq, if_pos hyv', if_pos hyv']
    omega

/-- H2 (Opus `zWalk_keys`; Sol `dual_word`, first three and fifth conjuncts): `Z_v` has no repetition and consists of
the kept edges with an end of new label `v`; its `H` keys, in order, are those of a list of the passages of the repair
with an end at `v`, each once, whose port keys at `v` increase up to rotation. -/
theorem zWalk_keys (hS : S.FoldFree) (v : Fin n) :
    (S.zWalk v).Nodup ∧ (∀ e, e ∈ S.zWalk v ↔ S.kept e = true ∧ (S.newLab (S.ends e).1 = v ∨ S.newLab (S.ends e).2 = v)) ∧
    ∃ L : List S.sameChainRepair.Pass, L.Nodup ∧ (∀ p, p ∈ L ↔ (p.src = v ∨ p.dst = v)) ∧
      L.map (fun p => DE.H p.1.1 p.1.2) = (S.zWalk v).filter DE.isH ∧
      ∃ r, ((L.map (S.sameChainRepair.portKey S.repLane v)).rotate r).Pairwise (· < ·) := by
  have hnd := (S.scK_zWalk_nodup hS v).1
  -- membership
  have hmem : ∀ e, e ∈ S.zWalk v ↔ S.kept e = true ∧ (S.newLab (S.ends e).1 = v ∨ S.newLab (S.ends e).2 = v) := by
    intro e
    rw [S.scK_zWalk_mem hS v e]
    constructor
    · rintro ⟨y, hy, he⟩
      have hk := S.scK_kept_of_mem (scK_uedge hy) he
      obtain ⟨h1, h2⟩ := (S.newLab_ends hS e).2 hk
      refine ⟨hk, ?_⟩
      rw [h1, h2]
      rcases S.scK_lab_of_mem hS hy he with ⟨a, -⟩ | ⟨-, b⟩
      · exact Or.inl a
      · exact Or.inr b
    · rintro ⟨hk, hv⟩
      obtain ⟨h1, h2⟩ := (S.newLab_ends hS e).2 hk
      rw [h1, h2] at hv
      exact S.scK_mem_of_kept hS hk hv
  refine ⟨hnd, hmem, ?_⟩
  obtain ⟨d, Y, hd3, hW, hY, -, -, hpos, -⟩ := S.scK_zWalk_blocks v
  -- the passages of each band
  have hex : ∀ k, ∃ Lk : List S.sameChainRepair.Pass, Lk.map (fun p => DE.H p.1.1 p.1.2) =
      (if N.faceOf (min v (Y k)) (max v (Y k)) = N.faceOf (Y k) v then S.fiberPath (min v (Y k)) (max v (Y k))
        else (S.fiberPath (min v (Y k)) (max v (Y k))).reverse).filter DE.isH := by
    intro k
    apply scK_exists_map
    intro e he
    obtain ⟨he, hH⟩ := List.mem_filter.mp he
    have hk := S.scK_kept_of_mem (scK_uedge (hY k)) (((S.scK_band hS (hY k) _ rfl).2.2.1 e).mp he)
    cases e with
    | H t i => exact ⟨⟨(t, i), (S.pass_iff hS t i).mpr hk⟩, rfl⟩
    | _ => simp [DE.isH] at hH
  choose Lb hLb using hex
  have hinj : Function.Injective (fun p : S.sameChainRepair.Pass => DE.H p.1.1 p.1.2) := by
    intro p q h
    simp only [DE.H.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  have hLmap : ((List.range d).flatMap Lb).map (fun p => DE.H p.1.1 p.1.2) = (S.zWalk v).filter DE.isH := by
    rw [hW, List.map_flatMap, List.filter_flatMap]
    exact List.flatMap_congr (fun k _ => hLb k)
  refine ⟨(List.range d).flatMap Lb, ?_, ?_, hLmap, ?_⟩
  · apply List.Nodup.of_map (fun p : S.sameChainRepair.Pass => DE.H p.1.1 p.1.2)
    rw [hLmap]
    exact hnd.filter _
  · intro p
    have hk : S.kept (DE.H p.1.1 p.1.2) = true := (S.pass_iff hS p.1.1 p.1.2).mp p.2
    have hs : p.src = S.newLab (DV.grid p.1.1 p.1.2) := S.row_eq p.1.1 p.1.2
    have hd : p.dst = S.newLab (DV.grid p.1.1 (next p.1.2)) := S.row_eq p.1.1 (next p.1.2)
    have h1 : p ∈ (List.range d).flatMap Lb ↔ (DE.H p.1.1 p.1.2 : DE S.T c) ∈ S.zWalk v := by
      rw [← List.mem_map_of_injective hinj, hLmap]
      exact ⟨fun h => (List.mem_filter.mp h).1, fun h => List.mem_filter.mpr ⟨h, rfl⟩⟩
    rw [h1, hmem, hs, hd]
    exact ⟨fun h => h.2, fun h => ⟨hk, h⟩⟩
  · obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    have hkeys := fun k => S.scK_band_keys hS (hY k) (Lb k) (hLb k)
    refine ⟨((List.range m).flatMap Lb).length, ?_⟩
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append,
      show ((List.range m).flatMap Lb).length =
        (((List.range m).flatMap Lb).map (S.sameChainRepair.portKey S.repLane v)).length by simp,
      List.rotate_append_length_eq, List.pairwise_append, List.map_flatMap, List.pairwise_flatMap]
    have hlast : N.nbrPos v (Y m) = 0 := by rw [hpos m (by omega), Nat.mod_self]
    have hfront : ∀ k < m, N.nbrPos v (Y k) = k + 1 := fun k hk => by
      rw [hpos k (by omega), Nat.mod_eq_of_lt (by omega)]
    refine ⟨(hkeys m).2, ⟨fun k _ => (hkeys k).2, ?_⟩, ?_⟩
    · refine List.pairwise_lt_range.imp_of_mem (fun {k k'} hk hk' hkk' => ?_)
      rw [List.mem_range] at hk hk'
      intro x hx y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
      obtain ⟨j, hj, hpj⟩ := (hkeys k).1 p hp
      obtain ⟨j', -, hqj⟩ := (hkeys k').1 q hq
      rw [hpj, hqj, hfront k hk, hfront k' hk']
      have : (k + 1 + 1) * (c * (S.T + 1) + 1) ≤ (k' + 1) * (c * (S.T + 1) + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · intro x hx y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨k, hk, hy⟩ := List.mem_flatMap.mp hy
      rw [List.mem_range] at hk
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
      obtain ⟨j, hj, hpj⟩ := (hkeys m).1 p hp
      obtain ⟨j', -, hqj⟩ := (hkeys k).1 q hq
      rw [hpj, hqj, hlast, hfront k hk]
      have : 1 * (c * (S.T + 1) + 1) ≤ (k + 1) * (c * (S.T + 1) + 1) := Nat.mul_le_mul_right _ (by omega)
      omega

/-- A kept edge key on the edge `{y, z}` of the net has an end of new label `y` and an end of new label `z`. -/
private theorem scK_ends_lab (hS : S.FoldFree) {y z : Fin n} {e : DE S.T c} (hk : S.kept e = true)
    (h : S.onEdge (min y z) (max y z) e = true) :
    ∃ p q, (S.ends e = (p, q) ∨ S.ends e = (q, p)) ∧ S.newLab p = y ∧ S.newLab q = z := by
  obtain ⟨h1, h2⟩ := (S.newLab_ends hS e).2 hk
  rw [scK_onEdge_iff] at h
  rcases le_total y z with hyz | hyz
  · rw [min_eq_left hyz, max_eq_right hyz] at h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨(S.ends e).1, (S.ends e).2, Or.inl rfl, h1.trans ha, h2.trans hb⟩
    · exact ⟨(S.ends e).2, (S.ends e).1, Or.inr rfl, h2.trans hb, h1.trans ha⟩
  · rw [min_eq_right hyz, max_eq_left hyz] at h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨(S.ends e).2, (S.ends e).1, Or.inr rfl, h2.trans hb, h1.trans ha⟩
    · exact ⟨(S.ends e).1, (S.ends e).2, Or.inl rfl, h1.trans ha, h2.trans hb⟩

/-- A path of unkept edges from a vertex `u` whose new label is not `v` is a walk along edges whose two ends have new
labels other than `v`: each of its vertices is joined to `u`, so has the new label of `u`. -/
private theorem scK_walk_of_joined (hS : S.FoldFree) {v : Fin n} {u w : DV S.T c} (hu : S.newLab u ≠ v)
    (h : S.Joined u w) :
    Relation.ReflTransGen (fun a b => ∃ e, (S.newLab (S.ends e).1 ≠ v ∧ S.newLab (S.ends e).2 ≠ v) ∧
      (S.cx.ends e = (a, b) ∨ S.cx.ends e = (b, a))) u w := by
  have h' : Relation.ReflTransGen (fun a b => (a, b) ∈ S.joinPairs) u w := h
  induction h' with
  | refl => exact Relation.ReflTransGen.refl
  | @tail w₁ w₂ h₁ h₁₂ ih =>
    refine (ih h₁).tail ?_
    have hj₁ : S.newLab u = S.newLab w₁ := (S.label_class_iff hS u w₁).mpr h₁
    have hj₂ : S.newLab u = S.newLab w₂ := (S.label_class_iff hS u w₂).mpr (h₁.tail h₁₂)
    unfold joinPairs at h₁₂
    obtain ⟨e, -, he⟩ := List.mem_flatMap.mp h₁₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    have hends : S.ends e = (w₁, w₂) ∨ S.ends e = (w₂, w₁) := by
      rcases he with he | he
      · exact Or.inl he.symm
      · right
        rw [← Prod.swap_swap (S.ends e), ← he]
        rfl
    have hw₁ : S.newLab w₁ ≠ v := hj₁ ▸ hu
    have hw₂ : S.newLab w₂ ≠ v := hj₂ ▸ hu
    refine ⟨e, ?_, hends⟩
    rcases hends with hends | hends <;> rw [hends]
    · exact ⟨hw₁, hw₂⟩
    · exact ⟨hw₂, hw₁⟩

/-- Every iterate of `succAt v` from a neighbour of `v` is a neighbour of `v`. -/
private theorem scK_iterate_mem {v a : Fin n} (ha : (v, a) ∈ dirEdges N.faces) (k : ℕ) :
    (v, (N.succAt v)^[k] a) ∈ dirEdges N.faces := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact N.succAt_mem ih

/-- The walk around the link of `v`: from a vertex of new label `a`, a neighbour of `v`, to a vertex of new label
`(succAt v)^[k] a`, along edges whose two ends have new labels other than `v`. -/
private theorem scK_link_walk (hS : S.FoldFree) {v a : Fin n} (ha : (v, a) ∈ dirEdges N.faces) (k : ℕ) :
    ∀ u w : DV S.T c, S.newLab u = a → S.newLab w = (N.succAt v)^[k] a →
    Relation.ReflTransGen (fun a b => ∃ e, (S.newLab (S.ends e).1 ≠ v ∧ S.newLab (S.ends e).2 ≠ v) ∧
      (S.cx.ends e = (a, b) ∨ S.cx.ends e = (b, a))) u w := by
  induction k with
  | zero =>
    intro u w hu hw
    have hne : S.newLab u ≠ v := by rw [hu]; exact scK_ne_of_mem ha
    exact S.scK_walk_of_joined hS hne ((S.label_class_iff hS u w).mp (by rw [hu, hw]; rfl))
  | succ k ih =>
    intro u w hu hw
    have hvy : (v, (N.succAt v)^[k] a) ∈ dirEdges N.faces := scK_iterate_mem ha k
    have hvz : (v, N.succAt v ((N.succAt v)^[k] a)) ∈ dirEdges N.faces := N.succAt_mem hvy
    rw [Function.iterate_succ_apply'] at hw
    have hl := N.mem_linkOf_succAt (N.mem_linkSupport_iff.mpr hvy)
    obtain ⟨f, hf, -, hyz, -⟩ := N.exists_face_of_mem_linkOf hl
    have hu' := scK_uedge (N.mem_dirEdges_of_mem_face hf hyz)
    obtain ⟨hne, -, hon, -⟩ := S.fiberPath_spec hS hu'
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨p, q, hpq, hp, hq⟩ := S.scK_ends_lab hS (S.scK_kept_of_mem hu' he) (hon e he)
    have hpv : S.newLab p ≠ v := by rw [hp]; exact scK_ne_of_mem hvy
    have hqv : S.newLab q ≠ v := by rw [hq]; exact scK_ne_of_mem hvz
    have hstep : ∃ e, (S.newLab (S.ends e).1 ≠ v ∧ S.newLab (S.ends e).2 ≠ v) ∧
        (S.cx.ends e = (p, q) ∨ S.cx.ends e = (q, p)) := by
      refine ⟨e, ?_, hpq⟩
      rcases hpq with h | h <;> rw [h]
      · exact ⟨hpv, hqv⟩
      · exact ⟨hqv, hpv⟩
    have hqw : S.Joined q w := (S.label_class_iff hS q w).mp (hq.trans hw.symm)
    exact ((ih u p hu hp).tail hstep).trans (S.scK_walk_of_joined hS hqv hqw)

/-- H3, corrected (Opus `link_path`): the closing path around the link of `v`, as a chain with the right boundary. -/
theorem link_chain (hS : S.FoldFree) {v a b : Fin n} (ha : (v, a) ∈ dirEdges N.faces)
    (hb : (v, b) ∈ dirEdges N.faces) {x y : DV S.T c} (hx : S.newLab x = a) (hy : S.newLab y = b) :
    ∃ z : DE S.T c → ZMod 2, (∀ e, z e ≠ 0 → S.newLab (S.ends e).1 ≠ v ∧ S.newLab (S.ends e).2 ≠ v) ∧
      S.cx.d1 *ᵥ z = Pi.single x 1 + Pi.single y 1 := by
  obtain ⟨k, hk⟩ := N.exists_iterate_of_reflTransGen
    ((N.link v).2 a (N.mem_linkSupport_iff.mpr ha) b (N.mem_linkSupport_iff.mpr hb))
  exact S.cx.walk_chain _ (S.scK_link_walk hS ha k x y hx (hy.trans hk.symm))

/-- The offset of the next passage is at most `c`. -/
theorem scL_nextOffset_le (p : S.Pass) : S.nextOffset p ≤ c := by
  unfold nextOffset
  cases h : (List.range' 1 c).find? fun k =>
      decide (S.row p.1.1 (slotAdd p.1.2 k) ≠ S.row p.1.1 (next (slotAdd p.1.2 k))) with
  | none => simp
  | some k =>
    have hk := List.mem_of_find?_eq_some h
    rw [List.mem_range'_1] at hk
    simp only [Option.getD_some]
    omega

/-- On the slots `p + j`, `1 ≤ j ≤ nextOffset p`, the row of the passage `p` holds `p.dst`. -/
theorem scL_row_pause (p : S.Pass) : ∀ j, 1 ≤ j → j ≤ S.nextOffset p →
    S.row p.1.1 (slotAdd p.1.2 j) = p.dst := by
  obtain ⟨_, hpause⟩ := S.nextOffset_spec p
  intro j hj1 hj2
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rfl
    · rw [← ih hj (by omega), ← next_slotAdd, hpause j hj (by omega)]

/-- The offset of the next passage is less than `c`: a row does not move exactly once. -/
theorem scL_nextOffset_lt (p : S.Pass) : S.nextOffset p < c := by
  rcases (S.scL_nextOffset_le p).lt_or_eq with h | h
  · exact h
  · exfalso
    have h1 := S.scL_row_pause p c (by have := p.1.2.isLt; omega) h.ge
    rw [slotAdd_self] at h1
    exact p.2 h1

/-- `k ↦ i + k mod c` is injective on `k < c`. -/
theorem scL_slotAdd_inj {i : Fin c} {k k' : ℕ} (hk : k < c) (hk' : k' < c) (h : slotAdd i k = slotAdd i k') :
    k = k' := by
  have h' : (i.val + k) % c = (i.val + k') % c := congrArg Fin.val h
  have : k % c = k' % c := Nat.ModEq.add_left_cancel' i.val h'
  rwa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at this

/-- A slot strictly inside the pause after `q` is not a passage. -/
theorem scL_pause_not_pass (p q : S.Pass) (ht : p.1.1 = q.1.1) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < S.nextOffset q)
    (h : slotAdd q.1.2 j = p.1.2) : False := by
  have := (S.nextOffset_spec q).2 j hj1 hj2
  rw [h, ← ht] at this
  exact p.2 this

/-- The closed pauses after two distinct passages of one row share no slot. -/
theorem scL_pause_disjoint (p q : S.Pass) (hpq : p ≠ q) (ht : p.1.1 = q.1.1) {k k' : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ S.nextOffset p) (hk1' : 1 ≤ k') (hk2' : k' ≤ S.nextOffset q) :
    slotAdd p.1.2 k ≠ slotAdd q.1.2 k' := by
  intro h
  have h' : (p.1.2.val + k) % c = (q.1.2.val + k') % c := congrArg Fin.val h
  rcases lt_trichotomy k k' with hlt | rfl | hgt
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hm : (q.1.2.val + (j + 1)) % c = p.1.2.val % c :=
      Nat.ModEq.add_right_cancel' k (by
        show (q.1.2.val + (j + 1) + k) % c = (p.1.2.val + k) % c
        rw [h']; congr 1; ring)
    rw [Nat.mod_eq_of_lt p.1.2.isLt] at hm
    exact S.scL_pause_not_pass p q ht (j := j + 1) (by omega) (by omega) (Fin.ext hm)
  · have hm : p.1.2.val % c = q.1.2.val % c := Nat.ModEq.add_right_cancel' k h'
    rw [Nat.mod_eq_of_lt p.1.2.isLt, Nat.mod_eq_of_lt q.1.2.isLt] at hm
    exact hpq (Subtype.ext (Prod.ext ht (Fin.ext hm)))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    have hm : (p.1.2.val + (j + 1)) % c = q.1.2.val % c :=
      Nat.ModEq.add_right_cancel' k' (by
        show (p.1.2.val + (j + 1) + k') % c = (q.1.2.val + k') % c
        rw [← h']; congr 1; ring)
    rw [Nat.mod_eq_of_lt q.1.2.isLt] at hm
    exact S.scL_pause_not_pass q p ht.symm (j := j + 1) (by omega) (by omega) (Fin.ext hm)

/-- H4 (Sol `turn_in_class`, `turn_disjoint`): a stretch has no repetition, its vertices have new label `p.dst`, its
row is inner (`0 < t < T`), and stretches of different passages into one vertex are disjoint. -/
theorem stretch_spec (hS : S.FoldFree) (p : S.sameChainRepair.Pass) :
    (S.stretch p).Nodup ∧ (∀ x ∈ S.stretch p, S.newLab x = p.dst) ∧ 0 < (p.1.1 : ℕ) ∧ (p.1.1 : ℕ) < S.T ∧
      ∀ q : S.sameChainRepair.Pass, q ≠ p → q.dst = p.dst → List.Disjoint (S.stretch p) (S.stretch q) := by
  have hR := (S.repair_foldFreeSign hS).1.1.1
  have hlt := S.sameChainRepair.scL_nextOffset_lt p
  have hT : S.sameChainRepair.T = S.T := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold stretch
    refine List.Nodup.map_on ?_ (List.nodup_range' 1)
    intro k hk k' hk' h
    rw [List.mem_range'_1] at hk hk'
    simp only [DV.grid.injEq, true_and] at h
    exact scL_slotAdd_inj (by omega) (by omega) h
  · intro x hx
    simp only [stretch, List.mem_map, List.mem_range'_1] at hx
    obtain ⟨k, ⟨hk1, hk2⟩, rfl⟩ := hx
    rw [← S.row_eq p.1.1 (slotAdd p.1.2 k)]
    exact S.sameChainRepair.scL_row_pause p k hk1 (by omega)
  · by_contra h0
    have h00 : p.1.1 = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    exact p.2 (by rw [h00]; exact hR.2.1 _ _)
  · by_contra hTT
    have hl : p.1.1 = Fin.last _ := Fin.ext (by have := p.1.1.isLt; simp only [Fin.val_last]; omega)
    exact p.2 (by rw [hl]; exact hR.2.2.1 _ _)
  · intro q hqp _ x hxp hxq
    simp only [stretch, List.mem_map, List.mem_range'_1] at hxp hxq
    obtain ⟨k, ⟨hk1, hk2⟩, rfl⟩ := hxp
    obtain ⟨k', ⟨hk1', hk2'⟩, hx⟩ := hxq
    simp only [DV.grid.injEq] at hx
    exact S.sameChainRepair.scL_pause_disjoint p q (Ne.symm hqp) hx.1.symm hk1 (by omega) hk1' (by omega) hx.2.symm

/-- In `ZMod 2`, `a + a = 0`. -/
theorem scL_zmod2_self (a : ZMod 2) : a + a = 0 := by revert a; decide

/-- In `ZMod 2`, `a + b + (b + d) = a + d`. -/
theorem scL_zmod2_cancel (a b d : ZMod 2) : a + b + (b + d) = a + d := by revert a b d; decide

/-- With at least two slots, `next s ≠ s`. -/
theorem scL_next_ne (hc : 2 ≤ c) (s : Fin c) : next s ≠ s := by
  intro h
  have h' : (s.val + 1) % c = s.val := congrArg Fin.val h
  rcases Nat.lt_or_ge (s.val + 1) c with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h'; omega
  · have hsc : s.val + 1 = c := by have := s.isLt; omega
    rw [hsc, Nat.mod_self] at h'; omega

/-- The boundary of the row edge `H t s`: its two ends. -/
theorem scL_d1_H (hc : 2 ≤ c) (t : Fin (S.T + 1)) (s : Fin c) :
    S.cx.d1 *ᵥ Pi.single (DE.H t s) (1 : ZMod 2) =
      Pi.single (DV.grid t s) 1 + Pi.single (DV.grid t (next s)) 1 := by
  have hne : DV.grid t (next s) ≠ DV.grid t s := by
    simp only [ne_eq, DV.grid.injEq, true_and]; exact scL_next_ne hc s
  funext w
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Cx.d1, cx, ends, Pi.add_apply]
  by_cases h1 : w = DV.grid t s
  · subst h1; simp [hne.symm]
  · by_cases h2 : w = DV.grid t (next s)
    · subst h2; simp [hne]
    · simp [h1, h2]

/-- The boundary of the row path `H t (i + k)`, `0 ≤ k ≤ m`: its two ends `i` and `i + m + 1`. -/
theorem scL_d1_row (hc : 2 ≤ c) (t : Fin (S.T + 1)) (i : Fin c) (m : ℕ) :
    S.cx.d1 *ᵥ (∑ k ∈ Finset.range (m + 1), (Pi.single (DE.H t (slotAdd i k)) (1 : ZMod 2) : DE S.T c → ZMod 2)) =
      Pi.single (DV.grid t i) 1 + Pi.single (DV.grid t (slotAdd i (m + 1))) 1 := by
  induction m with
  | zero =>
    rw [Finset.sum_range_one, S.scL_d1_H hc, slotAdd_zero]; rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, Matrix.mulVec_add, ih, S.scL_d1_H hc, next_slotAdd]
    funext w
    simp only [Pi.add_apply]
    exact scL_zmod2_cancel _ _ _

/-- The value of the row path at an edge key. -/
theorem scL_row_apply (t : Fin (S.T + 1)) (i : Fin c) (m : ℕ) (e : DE S.T c) :
    (∑ k ∈ Finset.range (m + 1), (Pi.single (DE.H t (slotAdd i k)) (1 : ZMod 2) : DE S.T c → ZMod 2)) e =
      ∑ k ∈ Finset.range (m + 1), if e = DE.H t (slotAdd i k) then 1 else 0 := by
  rw [Finset.sum_apply]; simp only [Pi.single_apply]

/-- The row path, `m < c`, takes the value `1` on each of its edges. -/
theorem scL_row_one (t : Fin (S.T + 1)) (i : Fin c) {m : ℕ} (hmc : m < c) {k0 : ℕ} (hk0 : k0 ≤ m) :
    (∑ k ∈ Finset.range (m + 1), (Pi.single (DE.H t (slotAdd i k)) (1 : ZMod 2) : DE S.T c → ZMod 2)) (DE.H t (slotAdd i k0)) = 1 := by
  rw [S.scL_row_apply, Finset.sum_eq_single k0]
  · simp
  · intro k hk hne
    rw [if_neg]
    intro h
    simp only [DE.H.injEq, true_and] at h
    simp only [Finset.mem_range] at hk
    exact hne (scL_slotAdd_inj (by omega) (by omega) h).symm
  · intro h; simp only [Finset.mem_range] at h; omega

/-- H5 (new; Sol `turn_filling`'s chain): the cycle `α* + Q` of a turn: a mod 2 cycle `z` of the domain equal, on the
nodes of `Z_v` (`v = p.dst`), to the indicator of the `H` keys of `p` and `nextPass p`, and vanishing on every edge at a
vertex of the stretch of another passage into `v`. -/
theorem turn_cycle (hS : S.FoldFree) (p : S.sameChainRepair.Pass) :
    ∃ z : DE S.T c → ZMod 2, S.cx.d1 *ᵥ z = 0 ∧
      (∀ k (hk : k < (S.zWalk p.dst).length), z (S.zWalk p.dst)[k] =
        if (S.zWalk p.dst)[k] = DE.H p.1.1 p.1.2 ∨
          (S.zWalk p.dst)[k] = DE.H (S.sameChainRepair.nextPass p).1.1 (S.sameChainRepair.nextPass p).1.2 then 1 else 0) ∧
      ∀ q : S.sameChainRepair.Pass, q ≠ p → q.dst = p.dst → ∀ x ∈ S.stretch q, ∀ e : DE S.T c,
        (x = (S.ends e).1 ∨ x = (S.ends e).2) → z e = 0 := by
  have hc : 2 ≤ c := (S.bounds hS).1
  have hR := (S.repair_foldFreeSign hS).1.1.1
  have hm := S.sameChainRepair.scL_nextOffset_lt p
  have hsp := S.stretch_spec hS p
  have ha : (p.dst, p.src) ∈ dirEdges N.faces := N.dirEdges_symm _ (Pass.mem_dirEdges hR p)
  have hb : (p.dst, (S.sameChainRepair.nextPass p).dst) ∈ dirEdges N.faces := by
    have := Pass.mem_dirEdges hR (S.sameChainRepair.nextPass p)
    rwa [S.sameChainRepair.src_nextPass] at this
  have hx : S.newLab (DV.grid p.1.1 p.1.2) = p.src := (S.row_eq p.1.1 p.1.2).symm
  have hy : S.newLab (DV.grid p.1.1 (slotAdd p.1.2 (S.sameChainRepair.nextOffset p + 1))) =
      (S.sameChainRepair.nextPass p).dst := by
    rw [← S.row_eq p.1.1, ← next_slotAdd]; rfl
  obtain ⟨zQ, hzQ, hdQ⟩ := S.link_chain hS ha hb hx hy
  refine ⟨(∑ k ∈ Finset.range (S.sameChainRepair.nextOffset p + 1),
      (Pi.single (DE.H p.1.1 (slotAdd p.1.2 k)) (1 : ZMod 2) : DE S.T c → ZMod 2)) + zQ, ?_, ?_, ?_⟩
  · rw [Matrix.mulVec_add, S.scL_d1_row hc p.1.1 p.1.2, hdQ]
    funext w
    simp only [Pi.add_apply, Pi.zero_apply]
    exact scL_zmod2_self _
  · intro k hk
    obtain ⟨hkept, hv⟩ := ((S.zWalk_keys hS p.dst).2.1 _).mp (List.getElem_mem hk)
    have hQ0 : zQ (S.zWalk p.dst)[k] = 0 := by
      by_contra h
      obtain ⟨h1, h2⟩ := hzQ _ h
      rcases hv with h3 | h3
      · exact h1 h3
      · exact h2 h3
    rw [Pi.add_apply, hQ0, add_zero]
    have hnp : DE.H (S.sameChainRepair.nextPass p).1.1 (S.sameChainRepair.nextPass p).1.2 =
        DE.H p.1.1 (slotAdd p.1.2 (S.sameChainRepair.nextOffset p)) := rfl
    rw [hnp]
    split_ifs with hcase
    · rcases hcase with h | h
      · have h0 : DE.H p.1.1 p.1.2 = DE.H p.1.1 (slotAdd p.1.2 0) := by rw [slotAdd_zero]
        rw [h, h0]
        exact S.scL_row_one p.1.1 p.1.2 hm (Nat.zero_le _)
      · rw [h]
        exact S.scL_row_one p.1.1 p.1.2 hm le_rfl
    · rw [S.scL_row_apply]
      refine Finset.sum_eq_zero fun j hj => if_neg ?_
      intro hej
      simp only [Finset.mem_range] at hj
      apply hcase
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · left; rw [hej, slotAdd_zero]; rfl
      · rcases Nat.lt_or_ge j (S.sameChainRepair.nextOffset p) with hjm | hjm
        · exfalso
          have hpause := (S.sameChainRepair.nextOffset_spec p).2 j hj0 hjm
          rw [hej] at hkept
          exact ((S.pass_iff hS p.1.1 (slotAdd p.1.2 j)).mpr hkept) hpause
        · right
          rw [hej, show j = S.sameChainRepair.nextOffset p by omega]; rfl
  · intro q hqp hqv x hxq e hxe
    have hxv : S.newLab x = p.dst := ((S.stretch_spec hS q).2.1 x hxq).trans hqv
    have hQ0 : zQ e = 0 := by
      by_contra h
      obtain ⟨h1, h2⟩ := hzQ _ h
      rcases hxe with rfl | rfl
      · exact h1 hxv
      · exact h2 hxv
    rw [Pi.add_apply, hQ0, add_zero]
    by_contra hne
    rw [S.scL_row_apply] at hne
    obtain ⟨j, hj, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hej : e = DE.H p.1.1 (slotAdd p.1.2 j) := by
      by_contra h
      exact hj0 (if_neg h)
    simp only [Finset.mem_range] at hj
    subst hej
    have hdisj := hsp.2.2.2.2 q hqp hqv
    simp only [ends] at hxe
    rcases hxe with rfl | rfl
    · rcases Nat.eq_zero_or_pos j with rfl | hj0'
      · rw [slotAdd_zero, hx] at hxv
        exact p.2 hxv
      · refine hdisj ?_ hxq
        simp only [stretch, List.mem_map, List.mem_range'_1]
        exact ⟨j, ⟨hj0', by omega⟩, rfl⟩
    · rw [next_slotAdd] at hxv hxq
      rcases Nat.lt_or_ge j (S.sameChainRepair.nextOffset p) with hjm | hjm
      · refine hdisj ?_ hxq
        simp only [stretch, List.mem_map, List.mem_range'_1]
        exact ⟨j + 1, ⟨by omega, by omega⟩, rfl⟩
      · rw [show j = S.sameChainRepair.nextOffset p by omega, hy] at hxv
        exact (S.sameChainRepair.nextPass p).2 ((S.sameChainRepair.src_nextPass p).trans hxv.symm)

/-- In `ZMod 2`, `a + b = 0` gives `a = b`. -/
theorem scL_zmod2_eq {a b : ZMod 2} (h : a + b = 0) : a = b := by revert a b; decide

/-- In `ZMod 2`, `b = a + (a + b)`. -/
theorem scL_zmod2_cancel2 (a b : ZMod 2) : b = a + (a + b) := by revert a b; decide

/-- In `ZMod 2`, `a + b = 1` exactly when one of `a = 1`, `b = 1` holds. -/
theorem scL_xor (a b : ZMod 2) : decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
  revert a b; decide

/-- The indicator of a proposition, in `ZMod 2`, is `1` exactly when it holds. -/
theorem scL_dec_ite (C : Prop) [Decidable C] : decide ((if C then (1 : ZMod 2) else 0) = 1) = decide C := by
  by_cases h : C
  · rw [if_pos h, decide_eq_true h]; decide
  · rw [if_neg h, decide_eq_false h]; decide

/-- Once two distinct triangles with side `e` are known, they are all the triangles with side `e`. -/
theorem scL_two_tris (hc : 2 ≤ c) {e : DE S.T c} {τ1 τ2 : DT S.T c} (hne : τ1 ≠ τ2) (h1 : e ∈ S.sides τ1)
    (h2 : e ∈ S.sides τ2) (τ : DT S.T c) (h : e ∈ S.sides τ) : τ = τ1 ∨ τ = τ2 := by
  have hcard := (S.cx_sphere hc).two_faces e
  by_contra hn
  simp only [not_or] at hn
  have hsub : ({τ, τ1, τ2} : Finset (DT S.T c)) ⊆ Finset.univ.filter fun f => e ∈ S.cx.sides f := by
    intro σ hσ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cx, List.mem_toFinset]
    rcases hσ with rfl | rfl | rfl <;> assumption
  have h3 : ({τ, τ1, τ2} : Finset (DT S.T c)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hn.1, hn.2]), Finset.card_pair hne]
  have := Finset.card_le_card hsub
  omega

/-- Every edge key is a side of some triangle. -/
theorem scL_exists_tri (hc : 2 ≤ c) (e : DE S.T c) : ∃ σ, e ∈ S.sides σ := by
  have hcard := (S.cx_sphere hc).two_faces e
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun f => e ∈ S.cx.sides f).card)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, cx, List.mem_toFinset] at hσ
  exact ⟨σ, hσ⟩

/-- The boundary of a 2-chain `A` at an edge with the two triangles `τ1 ≠ τ2`: `A τ1 + A τ2`. -/
theorem scL_d2_apply (hc : 2 ≤ c) (A : DT S.T c → ZMod 2) {e : DE S.T c} {τ1 τ2 : DT S.T c} (hne : τ1 ≠ τ2)
    (h1 : e ∈ S.sides τ1) (h2 : e ∈ S.sides τ2) : (S.cx.d2 *ᵥ A) e = A τ1 + A τ2 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_add_of_mem τ1 τ2 (Finset.mem_univ _) (Finset.mem_univ _) hne]
  · simp [Cx.d2, cx, h1, h2]
  · intro τ _ hτ
    have hn : e ∉ S.sides τ := fun h => by
      rcases S.scL_two_tris hc hne h1 h2 τ h with h' | h'
      · exact hτ.1 h'
      · exact hτ.2 h'
    simp [Cx.d2, cx, hn]

/-- A triangle has at most one side of the form `H t i`. -/
theorem scL_one_H (τ : DT S.T c) {e e' : DE S.T c} (he : e ∈ S.sides τ) (he' : e' ∈ S.sides τ)
    (hH : e.isH = true) (hH' : e'.isH = true) : e = e' := by
  rcases τ with ⟨t, i, h⟩ | i | i
  · simp only [sides, cell] at he he'
    cases hd : S.diag t i <;> cases h <;>
      simp only [hd, List.mem_cons, List.not_mem_nil, or_false] at he he' <;>
      rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl <;>
      first | rfl | (simp [DE.isH] at hH hH')
  · simp only [sides, cell, List.mem_cons, List.not_mem_nil, or_false] at he he'
    rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl <;>
      first | rfl | (simp [DE.isH] at hH hH')
  · simp only [sides, cell, List.mem_cons, List.not_mem_nil, or_false] at he he'
    rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl <;>
      first | rfl | (simp [DE.isH] at hH hH')

/-- The two ends of a side of a triangle are corners of it (from B3). -/
theorem scL_ends_corners (τ : DT S.T c) {e : DE S.T c} (he : e ∈ S.sides τ) :
    (S.ends e).1 ∈ S.corners τ ∧ (S.ends e).2 ∈ S.corners τ := by
  obtain ⟨h1, h2, h3⟩ := S.ends_sides τ
  simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at he
  simp only [corners, List.mem_cons, List.not_mem_nil, or_false]
  rcases he with rfl | rfl | rfl
  · rcases h1 with h | h <;> rw [h] <;> simp
  · rcases h2 with h | h <;> rw [h] <;> simp
  · rcases h3 with h | h <;> rw [h] <;> simp

/-- If the boundary of `A` vanishes on every edge at an inner grid vertex, `A` is constant on its star (B4). -/
theorem scL_star_const (hc : 2 ≤ c) (A : DT S.T c → ZMod 2) {t : Fin (S.T + 1)} (ht : 0 < (t : ℕ))
    (htT : (t : ℕ) < S.T) (i : Fin c)
    (hz : ∀ e, (DV.grid t i = (S.ends e).1 ∨ DV.grid t i = (S.ends e).2) → (S.cx.d2 *ᵥ A) e = 0)
    {τ τ' : DT S.T c} (hτ : DV.grid t i ∈ S.corners τ) (hτ' : DV.grid t i ∈ S.corners τ') : A τ = A τ' := by
  have hst := S.star_connected hc ht htT i hτ hτ'
  clear hτ'
  induction hst with
  | refl => rfl
  | @tail σ σ' _ hss ih =>
    obtain ⟨e, he1, he2, hx⟩ := hss
    rw [ih]
    by_cases hσ : σ = σ'
    · rw [hσ]
    · have h := S.scL_d2_apply hc A hσ he1 he2
      rw [hz e hx] at h
      exact scL_zmod2_eq h.symm

/-- If the boundary of `A` vanishes on every edge at a vertex of the stretch of `q`, then `A` takes one value on a
triangle with side `H q` and on a triangle with side `H (nextPass q)`. -/
theorem scL_stretch_const (hS : S.FoldFree) (A : DT S.T c → ZMod 2) (q : S.sameChainRepair.Pass)
    (hz : ∀ x ∈ S.stretch q, ∀ e, (x = (S.ends e).1 ∨ x = (S.ends e).2) → (S.cx.d2 *ᵥ A) e = 0)
    {τ τ'' : DT S.T c} (hτ : DE.H q.1.1 q.1.2 ∈ S.sides τ)
    (hτ'' : DE.H (S.sameChainRepair.nextPass q).1.1 (S.sameChainRepair.nextPass q).1.2 ∈ S.sides τ'') :
    A τ = A τ'' := by
  have hc := (S.bounds hS).1
  obtain ⟨-, -, ht, htT, -⟩ := S.stretch_spec hS q
  have hmem : ∀ k, 1 ≤ k → k ≤ S.sameChainRepair.nextOffset q →
      DV.grid q.1.1 (slotAdd q.1.2 k) ∈ S.stretch q := by
    intro k h1 h2
    exact List.mem_map.mpr ⟨k, List.mem_range'_1.mpr ⟨h1, by omega⟩, rfl⟩
  have key : ∀ k, 1 ≤ k → k ≤ S.sameChainRepair.nextOffset q →
      ∀ σ, DV.grid q.1.1 (slotAdd q.1.2 k) ∈ S.corners σ → A σ = A τ := by
    intro k
    induction k with
    | zero => intro h1; omega
    | succ k ih =>
      intro h1 h2 σ hσ
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have hc1 : DV.grid q.1.1 (slotAdd q.1.2 1) ∈ S.corners τ := (S.scL_ends_corners τ hτ).2
        exact S.scL_star_const hc A ht htT _ (hz _ (hmem 1 le_rfl h2)) hσ hc1
      · obtain ⟨σ0, hσ0⟩ := S.scL_exists_tri hc (DE.H q.1.1 (slotAdd q.1.2 k))
        have hcor := S.scL_ends_corners σ0 hσ0
        have e1 : A σ0 = A τ := ih hk (by omega) σ0 hcor.1
        rw [← e1]
        have hc2 : DV.grid q.1.1 (slotAdd q.1.2 (k + 1)) ∈ S.corners σ0 := by
          have := hcor.2
          simp only [ends] at this
          rwa [next_slotAdd] at this
        exact S.scL_star_const hc A ht htT _ (hz _ (hmem (k + 1) h1 h2)) hσ hc2
  have hm1 := (S.sameChainRepair.nextOffset_spec q).1
  have hc3 : DV.grid q.1.1 (slotAdd q.1.2 (S.sameChainRepair.nextOffset q)) ∈ S.corners τ'' :=
    (S.scL_ends_corners τ'' hτ'').1
  exact (key _ hm1 le_rfl τ'' hc3).symm

/-- The `j`-th element kept by a filter sits at some index `k` of the list, and the filter of the first `k + 1`
elements is the first `j + 1` kept elements. -/
theorem scL_filter_idx {α : Type} (P : α → Bool) : ∀ (W : List α) (j : ℕ) (hj : j < (W.filter P).length),
    ∃ k, ∃ hk : k < W.length, W[k] = (W.filter P)[j] ∧ (W.take (k + 1)).filter P = (W.filter P).take (j + 1)
  | [], j, hj => by simp at hj
  | a :: W, j, hj => by
    by_cases ha : P a = true
    · cases j with
      | zero => exact ⟨0, by simp, by simp [ha], by simp [ha]⟩
      | succ j =>
        have hj' : j < (W.filter P).length := by simp [ha] at hj; omega
        obtain ⟨k, hk, h1, h2⟩ := scL_filter_idx P W j hj'
        refine ⟨k + 1, by simp; omega, ?_, ?_⟩
        · simp [ha, h1]
        · simp [ha, h2]
    · have hj' : j < (W.filter P).length := by simpa [ha] using hj
      obtain ⟨k, hk, h1, h2⟩ := scL_filter_idx P W j hj'
      refine ⟨k + 1, by simp; omega, ?_, ?_⟩
      · simp [ha, h1]
      · simp [ha, h2]

/-- A sum over a list equals the sum over the elements kept by a filter, when the others contribute `0`. -/
theorem scL_sum_filter {α : Type} (P : α → Bool) (f : α → ZMod 2) :
    ∀ l : List α, (∀ e ∈ l, P e = false → f e = 0) → (l.map f).sum = ((l.filter P).map f).sum
  | [], _ => rfl
  | a :: l, h => by
    have ih := scL_sum_filter P f l (fun e he => h e (List.mem_cons_of_mem _ he))
    by_cases ha : P a = true
    · simp [ha, ih]
    · have hfa : f a = 0 := h a List.mem_cons_self (by simpa using ha)
      simp [ha, ih, hfa]

/-- The sum over the first `k + 1` elements is the sum over the first `k` plus element `k`. -/
theorem scL_take_succ_sum {α : Type} (l : List α) (f : α → ZMod 2) (k : ℕ) (hk : k < l.length) :
    ((l.take (k + 1)).map f).sum = ((l.take k).map f).sum + f l[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- Summing `z` over the images of the first `j + 1` elements of `L` is summing `g` over them, when `z ∘ H = g`
on `L`. -/
theorem scL_sum_map_take {α β : Type} (H : α → β) (z : β → ZMod 2) (g : α → ZMod 2) (L : List α) (j : ℕ)
    (h : ∀ r ∈ L, z (H r) = g r) : (((L.map H).take (j + 1)).map z).sum = ((L.take (j + 1)).map g).sum := by
  rw [← List.map_take, List.map_map]
  congr 1
  exact List.map_congr_left fun r hr => h r (List.mem_of_mem_take hr)

/-- Along the walk `Z_v`, let `T' k` be a triangle (from H1) shared by node `k` and node `k + 1`. If the boundary
`z` of `A` vanishes at every node that is not a row edge, then `A (T' k)` is a constant plus the sum of `z` over the
nodes `0, …, k`. -/
theorem scL_walk_bits (hS : S.FoldFree) (v : Fin n) (z : DE S.T c → ZMod 2) (A : DT S.T c → ZMod 2)
    (hA : S.cx.d2 *ᵥ A = z) (hzH : ∀ e ∈ S.zWalk v, z e ≠ 0 → e.isH = true) :
    ∃ T' : ℕ → DT S.T c, ∃ c0 : ZMod 2, ∀ k (hk : k < (S.zWalk v).length),
      (S.zWalk v)[k] ∈ S.sides (T' k) ∧ A (T' k) = c0 + (((S.zWalk v).take (k + 1)).map z).sum := by
  have hc := (S.bounds hS).1
  have hnd := (S.zWalk_keys hS v).1
  rcases Nat.eq_zero_or_pos (S.zWalk v).length with h0 | h0
  · exact ⟨fun _ => DT.lo ⟨0, by omega⟩, 0, fun k hk => absurd hk (by omega)⟩
  choose τ τ' hne h1 h2 h3 h4 using S.zWalk_cross hS v
  have hstep : ∀ k (hk : k + 1 < (S.zWalk v).length),
      A (τ' (k + 1) hk) = A (τ' k (by omega)) + z (S.zWalk v)[k + 1] := by
    intro k hk
    have hk0 : k < (S.zWalk v).length := by omega
    have ha := h3 k hk0
    simp only [Nat.mod_eq_of_lt hk] at ha
    have hb := h4 (k + 1) hk
    have hmod : (k + 1 + (S.zWalk v).length - 1) % (S.zWalk v).length = k := by
      rw [show k + 1 + (S.zWalk v).length - 1 = k + (S.zWalk v).length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hk0]
    simp only [hmod] at hb
    have hz1 := S.scL_d2_apply hc A (hne (k + 1) hk) (h1 (k + 1) hk) (h2 (k + 1) hk)
    rw [hA] at hz1
    rcases S.scL_two_tris hc (hne (k + 1) hk) (h1 (k + 1) hk) (h2 (k + 1) hk) _ ha with heq | heq
    · rw [heq, hz1]
      exact scL_zmod2_cancel2 _ _
    · by_cases hz : z (S.zWalk v)[k + 1] = 0
      · rw [hz, add_zero, heq]
      · exfalso
        have hne' : τ (k + 1) hk ≠ τ' k hk0 := by rw [heq]; exact hne (k + 1) hk
        have hzk := S.scL_d2_apply hc A hne' hb (h2 k hk0)
        rw [hA, heq, ← hz1] at hzk
        have hH1 := hzH _ (List.getElem_mem hk) hz
        have hH0 := hzH _ (List.getElem_mem hk0) (by rw [hzk]; exact hz)
        have heq2 := S.scL_one_H (τ' k hk0) (h2 k hk0) ha hH0 hH1
        have := (List.Nodup.getElem_inj_iff hnd).mp heq2
        omega
  have hclosed : ∀ k (hk : k < (S.zWalk v).length),
      A (τ' k hk) = A (τ' 0 h0) + z (S.zWalk v)[0] + (((S.zWalk v).take (k + 1)).map z).sum := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [scL_take_succ_sum _ _ 0 hk, List.take_zero, List.map_nil, List.sum_nil, zero_add, add_assoc,
        scL_zmod2_self, add_zero]
    | succ k ih =>
      intro hk
      rw [hstep k hk, ih (by omega), scL_take_succ_sum _ _ (k + 1) hk]
      ring
  refine ⟨fun k => if hk : k < (S.zWalk v).length then τ' k hk else τ' 0 h0, A (τ' 0 h0) + z (S.zWalk v)[0],
    fun k hk => ?_⟩
  simp only [dif_pos hk]
  exact ⟨h2 k hk, hclosed k hk⟩

/-- H6: the repair, with the lanes `repLane`, is `Noncross`: the chords joining consecutive passages of its rows do not
cross around their common vertex. -/
theorem repair_noncross (hS : S.FoldFree) : S.sameChainRepair.Noncross S.repLane := by
  unfold Noncross
  intro v p q hpq hpv hqv
  subst hpv
  have hc : 2 ≤ c := (S.bounds hS).1
  obtain ⟨z, hz0, hzW, hzq⟩ := S.turn_cycle hS p
  obtain ⟨A, hA⟩ := (S.cx_sphere hc).cycle_bounds z hz0
  obtain ⟨-, -, L, hLnd, hLmem, hLW, r, hr⟩ := S.zWalk_keys hS p.dst
  -- `z` on the walk is nonzero only at row edges
  have hzH : ∀ e ∈ S.zWalk p.dst, z e ≠ 0 → e.isH = true := by
    intro e he hne
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    rw [hzW k hk] at hne
    split_ifs at hne with h
    · rcases h with h | h <;> rw [h] <;> rfl
    · exact absurd rfl hne
  obtain ⟨T', c0, hTc⟩ := S.scL_walk_bits hS p.dst z A hA hzH
  -- the indicator of the two ports of `p`, on passages
  obtain ⟨g, hg⟩ : ∃ g : S.sameChainRepair.Pass → ZMod 2,
      ∀ r, g r = if r = p ∨ r = S.sameChainRepair.nextPass p then 1 else 0 := ⟨_, fun _ => rfl⟩
  have hHinj : ∀ r s : S.sameChainRepair.Pass, DE.H r.1.1 r.1.2 = DE.H s.1.1 s.1.2 → r = s := by
    intro r s h
    simp only [DE.H.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  have hzL : ∀ r ∈ L, z (DE.H r.1.1 r.1.2) = g r := by
    intro r hr'
    have hmemW : DE.H r.1.1 r.1.2 ∈ S.zWalk p.dst := by
      have : DE.H r.1.1 r.1.2 ∈ (S.zWalk p.dst).filter DE.isH := by
        rw [← hLW]; exact List.mem_map.mpr ⟨r, hr', rfl⟩
      exact List.mem_of_mem_filter this
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmemW
    refine (congrArg z hkeq.symm).trans ((hzW k hk).trans ?_)
    rw [hg]
    by_cases h1 : r = p ∨ r = S.sameChainRepair.nextPass p
    · rw [if_pos h1]
      refine if_pos (h1.elim (fun h => Or.inl (hkeq.trans ?_)) (fun h => Or.inr (hkeq.trans ?_)))
      · subst h; rfl
      · subst h; rfl
    · rw [if_neg h1]
      exact if_neg (fun h => h1 (h.imp (fun h' => hHinj _ _ (hkeq.symm.trans h'))
        (fun h' => hHinj _ _ (hkeq.symm.trans h'))))
  -- the four passages and their indices in `L`
  have hpp' : p ≠ S.sameChainRepair.nextPass p := by
    intro h
    have := S.sameChainRepair.src_nextPass p
    rw [← h] at this
    exact p.2 this
  have hqq' : q ≠ S.sameChainRepair.nextPass q := by
    intro h
    have := S.sameChainRepair.src_nextPass q
    rw [← h] at this
    exact q.2 this
  have hqp' : q ≠ S.sameChainRepair.nextPass p := by
    intro h
    have := S.sameChainRepair.src_nextPass p
    rw [← h] at this
    exact q.2 (this.trans hqv.symm)
  have hq'p : S.sameChainRepair.nextPass q ≠ p := by
    intro h
    have := S.sameChainRepair.src_nextPass q
    rw [h] at this
    exact p.2 (this.trans hqv)
  have hq'p' : S.sameChainRepair.nextPass q ≠ S.sameChainRepair.nextPass p := fun h => hpq (nextPass_inj h).symm
  have hpL : p ∈ L := (hLmem p).mpr (Or.inr rfl)
  have hp'L : S.sameChainRepair.nextPass p ∈ L := (hLmem _).mpr (Or.inl (S.sameChainRepair.src_nextPass p))
  have hqL : q ∈ L := (hLmem q).mpr (Or.inr hqv)
  have hq'L : S.sameChainRepair.nextPass q ∈ L :=
    (hLmem _).mpr (Or.inl ((S.sameChainRepair.src_nextPass q).trans hqv))
  obtain ⟨ia, hia, hLa⟩ := List.mem_iff_getElem.mp hpL
  obtain ⟨ib, hib, hLb⟩ := List.mem_iff_getElem.mp hp'L
  obtain ⟨ix, hix, hLx⟩ := List.mem_iff_getElem.mp hqL
  obtain ⟨iy, hiy, hLy⟩ := List.mem_iff_getElem.mp hq'L
  have hab : ia ≠ ib := by intro h; subst h; exact hpp' (hLa.symm.trans hLb)
  have hxy' : ix ≠ iy := by intro h; subst h; exact hqq' (hLx.symm.trans hLy)
  have hxa : ix ≠ ia := by intro h; subst h; exact hpq (hLa.symm.trans hLx)
  have hxb : ix ≠ ib := by intro h; subst h; exact hqp' (hLx.symm.trans hLb)
  have hya : iy ≠ ia := by intro h; subst h; exact hq'p (hLy.symm.trans hLa)
  have hyb : iy ≠ ib := by intro h; subst h; exact hq'p' (hLy.symm.trans hLb)
  -- the bit of the gap after passage `j`
  obtain ⟨Ab, hAbdef⟩ : ∃ Ab : ℕ → ZMod 2, ∀ j, Ab j = c0 + ((L.take (j + 1)).map g).sum := ⟨_, fun _ => rfl⟩
  have hg_idx : ∀ j (hj : j < L.length), g L[j] = if j = ia ∨ j = ib then 1 else 0 := by
    intro j hj
    rw [hg]
    have e1 : L[j] = p ↔ j = ia := by rw [← hLa]; exact hLnd.getElem_inj_iff
    have e2 : L[j] = S.sameChainRepair.nextPass p ↔ j = ib := by rw [← hLb]; exact hLnd.getElem_inj_iff
    by_cases h : j = ia ∨ j = ib
    · rw [if_pos h, if_pos ((or_congr e1 e2).mpr h)]
    · rw [if_neg h, if_neg (fun h' => h ((or_congr e1 e2).mp h'))]
  have htot : (L.map g).sum = 0 := by
    rw [← List.sum_toFinset g hLnd, Finset.sum_eq_add_of_mem p (S.sameChainRepair.nextPass p)
      (List.mem_toFinset.mpr hpL) (List.mem_toFinset.mpr hp'L) hpp']
    · rw [hg, hg, if_pos (Or.inl rfl), if_pos (Or.inr rfl)]; decide
    · intro r' _ hr'
      rw [hg, if_neg (by tauto)]
  have hAb : ∀ j < L.length, decide (Ab ((j + 1) % L.length) = 1) =
      xor (decide (Ab j = 1)) (decide ((j + 1) % L.length = ia ∨ (j + 1) % L.length = ib)) := by
    intro j hj
    rcases Nat.lt_or_ge (j + 1) L.length with h | h
    · rw [Nat.mod_eq_of_lt h]
      have e : Ab (j + 1) = Ab j + g L[j + 1] := by
        rw [hAbdef, hAbdef, scL_take_succ_sum _ _ (j + 1) h]; ring
      rw [e, scL_xor, hg_idx (j + 1) h, scL_dec_ite]
    · have hj' : j + 1 = L.length := by omega
      have hL0 : 0 < L.length := by omega
      rw [hj', Nat.mod_self]
      have e0 : Ab 0 = Ab j + g L[0] := by
        rw [hAbdef, hAbdef, hj', List.take_length, htot, scL_take_succ_sum _ _ 0 hL0]; simp
      rw [e0, scL_xor, hg_idx 0 hL0, scL_dec_ite]
  -- the bit after passage `j` is the value of `A` on a triangle at its row edge
  have hconn : ∀ j (hj : j < L.length), ∃ k, ∃ hk : k < (S.zWalk p.dst).length,
      (S.zWalk p.dst)[k] = DE.H L[j].1.1 L[j].1.2 ∧ A (T' k) = Ab j := by
    intro j hj
    have hjF : j < ((S.zWalk p.dst).filter DE.isH).length :=
      lt_of_lt_of_eq hj ((List.length_map _).symm.trans (congrArg List.length hLW))
    obtain ⟨k, hk, hk1, hk2⟩ := scL_filter_idx DE.isH (S.zWalk p.dst) j hjF
    refine ⟨k, hk, ?_, ?_⟩
    · rw [hk1, List.getElem_of_eq hLW.symm]
      exact List.getElem_map _
    · rw [(hTc k hk).2, hAbdef]
      congr 1
      rw [scL_sum_filter DE.isH z _ ?_, hk2, ← hLW]
      · exact scL_sum_map_take _ z g L j hzL
      · intro e he hne
        by_contra h
        have := hzH e (List.mem_of_mem_take he) h
        rw [this] at hne
        exact absurd hne (by decide)
  obtain ⟨kx, hkx, hWx, hAx⟩ := hconn ix hix
  obtain ⟨ky, hky, hWy, hAy⟩ := hconn iy hiy
  have hsx := (hTc kx hkx).1
  rw [hWx, hLx] at hsx
  have hsy := (hTc ky hky).1
  rw [hWy, hLy] at hsy
  have hzst : ∀ x ∈ S.stretch q, ∀ e, (x = (S.ends e).1 ∨ x = (S.ends e).2) → (S.cx.d2 *ᵥ A) e = 0 := by
    intro x hx e he
    rw [hA]
    exact hzq q (Ne.symm hpq) hqv x hx e he
  have hxyAb : Ab ix = Ab iy := by
    rw [← hAx, ← hAy]
    exact S.scL_stretch_const hS A q hzst hsx hsy
  have hkeys : (List.range L.length).map
      (fun j => if hj : j < L.length then S.sameChainRepair.portKey S.repLane p.dst L[j] else 0) =
      L.map (S.sameChainRepair.portKey S.repLane p.dst) := by
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [dif_pos (by simpa using h1)]
  have hfin := not_interleave_of_parity (m := L.length)
    (fun j => if hj : j < L.length then S.sameChainRepair.portKey S.repLane p.dst L[j] else 0)
    ⟨r, by rw [hkeys]; exact hr⟩ ⟨hia, hib, hix, hiy⟩ ⟨hab, hxy', hxa, hxb, hya, hyb⟩
    (fun j => decide (Ab j = 1)) hAb (congrArg (fun a => decide (a = 1)) hxyAb)
  simpa only [dif_pos hia, dif_pos hib, dif_pos hix, dif_pos hiy, hLa, hLb, hLx, hLy] using hfin

end EdgeSweep

end Chambers
