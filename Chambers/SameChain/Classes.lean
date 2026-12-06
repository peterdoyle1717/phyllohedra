import Chambers.SameChain.Fiber

namespace Chambers

variable {n : ℕ}

namespace EdgeSweep

variable {N : Net n} {c : ℕ} (S : EdgeSweep N c)

open Matrix

/-- The ends of every unkept edge, in both orders. -/
def joinPairs : List (DV S.T c × DV S.T c) :=
  (S.allDE.filter fun e => !S.kept e).flatMap fun e => [S.ends e, (S.ends e).swap]

/-- The class of `x`: the vertices reached through unkept edges. -/
def cls (x : DV S.T c) : List (DV S.T c) := reachWithin S.joinPairs x S.allDV.length

/-- The corners of the copies. -/
def cornerList : List (DV S.T c) := (S.allDT.filter S.isCopy).flatMap S.corners

/-- The new label of `x`: the old label of the first copy corner in its class (the old label of `x` if there is
none, which `joined_corner` excludes for a fold-free sweepout). -/
def newLab (x : DV S.T c) : Fin n := ((S.cornerList.find? fun w => decide (w ∈ S.cls x)).map S.lab).getD (S.lab x)

/-- The kept nodes, all intervals at once (for evaluation). -/
def keptList : List (DE S.T c) := N.uedges.flatMap fun ab => S.fiberPath ab.1 ab.2

/-- A table of `newLab` values: the kept-edge list and the unkept adjacency pairs are computed once, then a search
from each vertex stores its label. -/
def labTable : List (DV S.T c × Fin n) :=
  let K := S.keptList
  let ps := (S.allDE.filter fun e => decide (e ∉ K)).flatMap fun e => [S.ends e, (S.ends e).swap]
  let cl := S.cornerList
  S.allDV.map fun x => (x, ((cl.find? fun w => decide (w ∈ reachWithin ps x S.allDV.length)).map S.lab).getD (S.lab x))

/-- The same-chain repair: new labels, the same steps and diagonals (`row_eq`: the labels are `newLab`). -/
def sameChainRepair : EdgeSweep N c where
  T := S.T
  row := let tbl := S.labTable; fun t i => ((tbl.lookup (DV.grid t i)).getD (S.row t i))
  diag := S.diag

/-- `x` and `y` are in one class: joined by a path of unkept edges. -/
def Joined (x y : DV S.T c) : Prop := Relation.ReflTransGen (fun u w => (u, w) ∈ S.joinPairs) x y

/-- A vertex is anchored when it is a copy corner or an end of a kept edge. -/
def Anchored (x : DV S.T c) : Prop := x ∈ S.cornerList ∨ ∃ e, S.kept e = true ∧ (x = (S.ends e).1 ∨ x = (S.ends e).2)

/-- The singleton cut `δ 1_v`, lifted to the kept edges by their old labels (Sol `singletonLift` = Opus's lift). -/
def singletonLift (v : Fin n) : DE S.T c → ZMod 2 := fun e =>
  if S.kept e = true ∧ (S.lab (S.ends e).1 = v ∨ S.lab (S.ends e).2 = v) then 1 else 0

theorem scG_mem_allDE (e : DE S.T c) : e ∈ S.allDE := by
  cases e <;> simp [allDE, List.mem_flatMap, List.mem_finRange]

theorem scG_joinPairs_swap {u w : DV S.T c} (h : (u, w) ∈ S.joinPairs) : (w, u) ∈ S.joinPairs := by
  simp only [joinPairs, List.mem_flatMap, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  obtain ⟨e, he, h | h⟩ := h
  · exact ⟨e, he, Or.inr (by rw [← h]; rfl)⟩
  · exact ⟨e, he, Or.inl (by rw [← Prod.swap_swap (S.ends e), ← h]; rfl)⟩

theorem scG_joined_symm {x y : DV S.T c} (h : S.Joined x y) : S.Joined y x :=
  Relation.ReflTransGen.symmetric (fun _ _ hab => S.scG_joinPairs_swap hab) h

theorem scG_joined_trans {x y z : DV S.T c} (h : S.Joined x y) (h' : S.Joined y z) : S.Joined x z :=
  Relation.ReflTransGen.trans h h'

theorem scG_joined_of_unkept {e : DE S.T c} (he : S.kept e = false) :
    S.Joined (S.ends e).1 (S.ends e).2 := by
  refine Relation.ReflTransGen.single ?_
  simp only [joinPairs, List.mem_flatMap, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨e, ⟨S.scG_mem_allDE e, by simp [he]⟩, Or.inl rfl⟩

theorem scG_kept_iff {e : DE S.T c} : S.kept e = true ↔ ∃ ab ∈ N.uedges, e ∈ S.fiberPath ab.1 ab.2 := by
  simp [kept, List.any_eq_true]

theorem scG_kept_lab_ne (hS : S.FoldFree) {e : DE S.T c} (he : S.kept e = true) :
    S.lab (S.ends e).1 ≠ S.lab (S.ends e).2 := by
  obtain ⟨⟨a, b⟩, hab, hmem⟩ := S.scG_kept_iff.mp he
  have hon := (S.fiberPath_spec hS hab).2.2.1 e hmem
  have hlt := (N.mem_uedges.mp hab).2
  simp only [onEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hon
  rcases hon with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact hlt.ne
  · exact hlt.ne'

theorem scG_joined_of_side (hS : S.FoldFree) {e : DE S.T c} {p q : DV S.T c}
    (he : S.ends e = (p, q) ∨ S.ends e = (q, p)) (h : S.lab p = S.lab q) : S.Joined p q := by
  have hk : S.kept e = false := by
    by_contra hk
    rw [Bool.not_eq_false] at hk
    apply S.scG_kept_lab_ne hS hk
    rcases he with he | he <;> rw [he] <;> simp [h]
  have hj := S.scG_joined_of_unkept hk
  rcases he with he | he <;> rw [he] at hj
  · exact hj
  · exact S.scG_joined_symm hj

theorem scG_ends_joined (hS : S.FoldFree) {e : DE S.T c} {p q : DV S.T c}
    (hp : p = (S.ends e).1 ∨ p = (S.ends e).2) (hq : q = (S.ends e).1 ∨ q = (S.ends e).2)
    (h : S.lab p = S.lab q) : S.Joined p q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact S.scG_joined_of_side hS (Or.inl rfl) h
  · exact S.scG_joined_of_side hS (Or.inr rfl) h
  · exact Relation.ReflTransGen.refl

theorem scG_ends_mem_corners {τ : DT S.T c} {e : DE S.T c} (he : e ∈ S.sides τ) :
    (S.ends e).1 ∈ S.corners τ ∧ (S.ends e).2 ∈ S.corners τ := by
  obtain ⟨h0, h1, h2⟩ := S.ends_sides τ
  simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at he
  simp only [corners, List.mem_cons, List.not_mem_nil, or_false]
  rcases he with rfl | rfl | rfl
  · rcases h0 with h | h <;> rw [h] <;> simp
  · rcases h1 with h | h <;> rw [h] <;> simp
  · rcases h2 with h | h <;> rw [h] <;> simp

theorem scG_corners_joined (hS : S.FoldFree) {τ : DT S.T c} {p q : DV S.T c} (hp : p ∈ S.corners τ)
    (hq : q ∈ S.corners τ) (h : S.lab p = S.lab q) : S.Joined p q := by
  obtain ⟨h0, h1, h2⟩ := S.ends_sides τ
  simp only [corners, List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact S.scG_joined_of_side hS h0 h
  · exact S.scG_joined_of_side hS h2.symm h
  · exact S.scG_joined_of_side hS h0.symm h
  · exact Relation.ReflTransGen.refl
  · exact S.scG_joined_of_side hS h1 h
  · exact S.scG_joined_of_side hS h2 h
  · exact S.scG_joined_of_side hS h1.symm h
  · exact Relation.ReflTransGen.refl

theorem scG_onEdge_ends {a b : Fin n} {e : DE S.T c} (h : S.onEdge a b e = true) :
    (S.lab (S.ends e).1 = a ∧ S.lab (S.ends e).2 = b) ∨ (S.lab (S.ends e).1 = b ∧ S.lab (S.ends e).2 = a) := by
  simpa [onEdge] using h

theorem scG_end_of_onEdge {a b w : Fin n} {e : DE S.T c} (h : S.onEdge a b e = true) (hw : w = a ∨ w = b) :
    ∃ r, (r = (S.ends e).1 ∨ r = (S.ends e).2) ∧ S.lab r = w := by
  rcases S.scG_onEdge_ends h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hw with rfl | rfl
  · exact ⟨_, Or.inl rfl, h1⟩
  · exact ⟨_, Or.inr rfl, h2⟩
  · exact ⟨_, Or.inr rfl, h2⟩
  · exact ⟨_, Or.inl rfl, h1⟩

theorem scG_lab_end_of_onEdge {a b : Fin n} {e : DE S.T c} (h : S.onEdge a b e = true) {p : DV S.T c}
    (hp : p = (S.ends e).1 ∨ p = (S.ends e).2) : S.lab p = a ∨ S.lab p = b := by
  rcases S.scG_onEdge_ends h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hp with rfl | rfl <;> simp [h1, h2]

theorem scG_end_mem_corners {τ : DT S.T c} {e : DE S.T c} (he : e ∈ S.sides τ) {p : DV S.T c}
    (hp : p = (S.ends e).1 ∨ p = (S.ends e).2) : p ∈ S.corners τ := by
  rcases hp with rfl | rfl
  exacts [(S.scG_ends_mem_corners he).1, (S.scG_ends_mem_corners he).2]

theorem scG_fiber_head (hS : S.FoldFree) {a b : Fin n} (hab : (a, b) ∈ N.uedges) :
    ∀ k (hk : k < (S.fiberPath a b).length) (h0 : 0 < (S.fiberPath a b).length) {p q : DV S.T c},
      (p = (S.ends (S.fiberPath a b)[k]).1 ∨ p = (S.ends (S.fiberPath a b)[k]).2) →
      (q = (S.ends (S.fiberPath a b)[0]).1 ∨ q = (S.ends (S.fiberPath a b)[0]).2) →
      S.lab p = S.lab q → S.Joined p q := by
  obtain ⟨-, -, hon, -, -, hstep⟩ := S.fiberPath_spec hS hab
  intro k
  induction k with
  | zero => intro hk h0 p q hp hq h; exact S.scG_ends_joined hS hp hq h
  | succ k ih =>
    intro hk h0 p q hp hq h
    obtain ⟨τ, -, hτk, hτk1⟩ := hstep k hk
    have hp' : S.lab p = a ∨ S.lab p = b := S.scG_lab_end_of_onEdge (hon _ (List.getElem_mem _)) hp
    obtain ⟨r, hr, hrl⟩ := S.scG_end_of_onEdge (hon _ (List.getElem_mem (by omega : k < _))) hp'
    exact S.scG_joined_trans
      (S.scG_corners_joined hS (S.scG_end_mem_corners hτk1 hp) (S.scG_end_mem_corners hτk hr) hrl.symm)
      (ih (by omega) h0 hr hq (hrl.trans h))

theorem scG_fiber_joined (hS : S.FoldFree) {a b : Fin n} (hab : (a, b) ∈ N.uedges) {e e' : DE S.T c}
    (he : e ∈ S.fiberPath a b) (he' : e' ∈ S.fiberPath a b) {p q : DV S.T c}
    (hp : p = (S.ends e).1 ∨ p = (S.ends e).2) (hq : q = (S.ends e').1 ∨ q = (S.ends e').2)
    (h : S.lab p = S.lab q) : S.Joined p q := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he'
  have h0 : 0 < (S.fiberPath a b).length := by omega
  have hon := (S.fiberPath_spec hS hab).2.2.1
  obtain ⟨r, hr, hrl⟩ := S.scG_end_of_onEdge (hon _ (List.getElem_mem h0))
    (S.scG_lab_end_of_onEdge (hon _ (List.getElem_mem hk)) hp)
  exact S.scG_joined_trans (S.scG_fiber_head hS hab k hk h0 hp hr hrl.symm)
    (S.scG_joined_symm (S.scG_fiber_head hS hab j hj h0 hq hr (h.symm.trans hrl.symm)))

theorem scG_copy_end_joined (hS : S.FoldFree) {a b : Fin n} (hab : (a, b) ∈ N.uedges) {τ : DT S.T c}
    (hτ : S.copy? (N.faceOf a b) = some τ ∨ S.copy? (N.faceOf b a) = some τ) {p : DV S.T c}
    (hp : p ∈ S.corners τ) {e : DE S.T c} (he : e ∈ S.fiberPath a b) {q : DV S.T c}
    (hq : q = (S.ends e).1 ∨ q = (S.ends e).2) (h : S.lab p = S.lab q) : S.Joined p q := by
  obtain ⟨-, -, hon, ⟨τ1, h1, e1, he1, hs1⟩, ⟨τ2, h2, e2, he2, hs2⟩, -⟩ := S.fiberPath_spec hS hab
  have hw := S.scG_lab_end_of_onEdge (hon _ he) hq
  obtain ⟨e0, he0, hs0⟩ : ∃ e0 ∈ S.fiberPath a b, e0 ∈ S.sides τ := by
    rcases hτ with hτ | hτ
    · rw [h1, Option.some.injEq] at hτ
      subst hτ
      exact ⟨e1, List.mem_of_mem_head? he1, hs1⟩
    · rw [h2, Option.some.injEq] at hτ
      subst hτ
      exact ⟨e2, List.mem_of_getLast? he2, hs2⟩
  obtain ⟨r, hr, hrl⟩ := S.scG_end_of_onEdge (hon _ he0) hw
  exact S.scG_joined_trans (S.scG_corners_joined hS hp (S.scG_end_mem_corners hs0 hr) (h.trans hrl.symm))
    (S.scG_fiber_joined hS hab he0 he hr hq hrl)

theorem scG_copies_joined (hS : S.FoldFree) {a b : Fin n} (hab : (a, b) ∈ N.uedges) {τ τ' : DT S.T c}
    (hτ : S.copy? (N.faceOf a b) = some τ ∨ S.copy? (N.faceOf b a) = some τ)
    (hτ' : S.copy? (N.faceOf a b) = some τ' ∨ S.copy? (N.faceOf b a) = some τ') {p q : DV S.T c}
    (hp : p ∈ S.corners τ) (hq : q ∈ S.corners τ') (h : S.lab p = S.lab q) (hw : S.lab p = a ∨ S.lab p = b) :
    S.Joined p q := by
  obtain ⟨hne, -, hon, -⟩ := S.fiberPath_spec hS hab
  obtain ⟨e0, he0⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨r, hr, hrl⟩ := S.scG_end_of_onEdge (hon _ he0) hw
  exact S.scG_joined_trans (S.scG_copy_end_joined hS hab hτ hp he0 hr hrl.symm)
    (S.scG_joined_symm (S.scG_copy_end_joined hS hab hτ' hq he0 hr (h.symm.trans hrl.symm)))

theorem scG_copy_faceMatch {f : Tri n} {τ : DT S.T c} (h : S.copy? f = some τ) :
    faceMatch (S.labTri τ) f ≠ 0 := by
  simpa using List.find?_some h

theorem scG_copy_corner_exists {f : Tri n} {τ : DT S.T c} (hτ : S.copy? f = some τ) {u : Fin n}
    (hu : u ∈ f.verts) : ∃ p ∈ S.corners τ, S.lab p = u := by
  have hv := Tri.verts_of_faceMatch (S.scG_copy_faceMatch hτ)
  rw [← hv] at hu
  simp only [labTri, Tri.verts, Finset.mem_insert, Finset.mem_singleton] at hu
  simp only [corners, List.mem_cons, List.not_mem_nil, or_false]
  rcases hu with h | h | h
  · exact ⟨_, Or.inl rfl, h.symm⟩
  · exact ⟨_, Or.inr (Or.inl rfl), h.symm⟩
  · exact ⟨_, Or.inr (Or.inr rfl), h.symm⟩

theorem scG_corner_lab_mem {f : Tri n} {τ : DT S.T c} (hτ : S.copy? f = some τ) {p : DV S.T c}
    (hp : p ∈ S.corners τ) : S.lab p ∈ f.verts := by
  have hv := Tri.verts_of_faceMatch (S.scG_copy_faceMatch hτ)
  rw [← hv]
  simp only [corners, List.mem_cons, List.not_mem_nil, or_false] at hp
  simp only [labTri, Tri.verts, Finset.mem_insert, Finset.mem_singleton]
  rcases hp with rfl | rfl | rfl <;> simp

theorem scG_link_chain (hS : S.FoldFree) (u : Fin n) (i : ℕ) {τ τ' : DT S.T c}
    (hτ : S.copy? (N.faceOf u ((N.succAt u)^[i] (((linkOf N.faces u).head?.map Prod.fst).getD u))) = some τ)
    (hτ' : S.copy? (N.faceOf u (((linkOf N.faces u).head?.map Prod.fst).getD u)) = some τ')
    {p q : DV S.T c} (hp : p ∈ S.corners τ) (hq : q ∈ S.corners τ') (hpu : S.lab p = u) (hqu : S.lab q = u) :
    S.Joined p q := by
  induction i generalizing τ p with
  | zero =>
    simp only [Function.iterate_zero, id] at hτ
    rw [hτ, Option.some.injEq] at hτ'
    subst hτ'
    exact S.scG_corners_joined hS hp hq (hpu.trans hqu.symm)
  | succ i ih =>
    have hxi : (u, (N.succAt u)^[i] (((linkOf N.faces u).head?.map Prod.fst).getD u)) ∈ dirEdges N.faces :=
      N.mem_linkSupport_iff.mp (N.iterate_mem_linkSupport u i)
    have hxi1 : (u, (N.succAt u)^[i + 1] (((linkOf N.faces u).head?.map Prod.fst).getD u)) ∈ dirEdges N.faces :=
      N.mem_linkSupport_iff.mp (N.iterate_mem_linkSupport u (i + 1))
    rw [Function.iterate_succ_apply'] at hτ hxi1
    obtain ⟨τi, hτi⟩ : ∃ τi, S.copy? (N.faceOf u ((N.succAt u)^[i]
        (((linkOf N.faces u).head?.map Prod.fst).getD u))) = some τi := by
      obtain ⟨t, j, h, hc, -⟩ := S.copy_spec hS (N.faceOf_spec hxi).1
      exact ⟨_, hc⟩
    obtain ⟨r, hr, hru⟩ := S.scG_copy_corner_exists hτi (Tri.mem_verts_of_mem_dirEdges (N.faceOf_spec hxi).2).1
    have hτi' := hτi
    rw [← N.faceOf_succAt hxi] at hτi'
    have hne : u ≠ N.succAt u ((N.succAt u)^[i] (((linkOf N.faces u).head?.map Prod.fst).getD u)) := by
      intro heq
      rw [← heq] at hxi1
      exact N.not_mem_dirEdges_self u hxi1
    have hpr : S.Joined p r := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact S.scG_copies_joined hS (N.mem_uedges.mpr ⟨hxi1, hlt⟩) (Or.inl hτ) (Or.inr hτi') hp hr
          (hpu.trans hru.symm) (Or.inl hpu)
      · exact S.scG_copies_joined hS (N.mem_uedges.mpr ⟨N.dirEdges_symm _ hxi1, hlt⟩) (Or.inr hτ) (Or.inl hτi')
          hp hr (hpu.trans hru.symm) (Or.inr hpu)
    exact S.scG_joined_trans hpr (ih hτi hr hru)

theorem scG_copy_corners_joined (hS : S.FoldFree) {f g : Tri n} (hf : f ∈ N.faces) (hg : g ∈ N.faces)
    {τ τ' : DT S.T c} (hτ : S.copy? f = some τ) (hτ' : S.copy? g = some τ') {p q : DV S.T c}
    (hp : p ∈ S.corners τ) (hq : q ∈ S.corners τ') (h : S.lab p = S.lab q) : S.Joined p q := by
  have hrep : ∀ {g : Tri n}, g ∈ N.faces → S.lab p ∈ g.verts →
      ∃ i, g = N.faceOf (S.lab p) ((N.succAt (S.lab p))^[i]
        (((linkOf N.faces (S.lab p)).head?.map Prod.fst).getD (S.lab p))) := by
    intro g hg hug
    obtain ⟨x, hx⟩ := Tri.exists_mem_dirEdges_of_mem_verts hug
    have hxd := N.mem_dirEdges_of_mem_face hg hx
    obtain ⟨-, -, hcov⟩ := N.link_orbit (S.lab p)
    obtain ⟨i, -, hi⟩ := hcov x (N.mem_linkSupport_iff.mpr hxd)
    exact ⟨i, by rw [hi, N.faceOf_eq_of_mem hg hx]⟩
  obtain ⟨i, rfl⟩ := hrep hf (S.scG_corner_lab_mem hτ hp)
  obtain ⟨j, rfl⟩ := hrep hg (by rw [h]; exact S.scG_corner_lab_mem hτ' hq)
  have hx₀ : (S.lab p, ((linkOf N.faces (S.lab p)).head?.map Prod.fst).getD (S.lab p)) ∈ dirEdges N.faces :=
    N.mem_linkSupport_iff.mp (N.linkBase_mem (S.lab p))
  obtain ⟨τ0, hτ0⟩ : ∃ τ0, S.copy? (N.faceOf (S.lab p)
      (((linkOf N.faces (S.lab p)).head?.map Prod.fst).getD (S.lab p))) = some τ0 := by
    obtain ⟨t, k, hh, hc, -⟩ := S.copy_spec hS (N.faceOf_spec hx₀).1
    exact ⟨_, hc⟩
  obtain ⟨r, hr, hru⟩ := S.scG_copy_corner_exists hτ0 (Tri.mem_verts_of_mem_dirEdges (N.faceOf_spec hx₀).2).1
  exact S.scG_joined_trans (S.scG_link_chain hS (S.lab p) i hτ hτ0 hp hr rfl hru)
    (S.scG_joined_symm (S.scG_link_chain hS (S.lab p) j hτ' hτ0 hq hr h.symm hru))

theorem scG_anchored_rep (hS : S.FoldFree) {x : DV S.T c} (hx : S.Anchored x) :
    ∃ f ∈ N.faces, ∃ τ, S.copy? f = some τ ∧ ∃ p ∈ S.corners τ, S.lab p = S.lab x ∧ S.Joined x p := by
  rcases hx with hx | ⟨e, hk, hxe⟩
  · simp only [cornerList, List.mem_flatMap, List.mem_filter] at hx
    obtain ⟨τ, ⟨-, hc⟩, hxτ⟩ := hx
    obtain ⟨f, hf, hfτ⟩ := (S.isCopy_iff hS τ).mp hc
    exact ⟨f, hf, τ, hfτ, x, hxτ, rfl, Relation.ReflTransGen.refl⟩
  · obtain ⟨⟨a, b⟩, hab, hmem⟩ := S.scG_kept_iff.mp hk
    obtain ⟨-, -, hon, ⟨τ1, h1, -⟩, -⟩ := S.fiberPath_spec hS hab
    have hdir : (a, b) ∈ dirEdges N.faces := (N.mem_uedges.mp hab).1
    obtain ⟨hfm, hfe⟩ := N.faceOf_spec hdir
    have hw := S.scG_lab_end_of_onEdge (hon _ hmem) hxe
    have hwv : S.lab x ∈ (N.faceOf a b).verts := by
      rcases hw with hw | hw <;> rw [hw]
      exacts [(Tri.mem_verts_of_mem_dirEdges hfe).1, (Tri.mem_verts_of_mem_dirEdges hfe).2]
    obtain ⟨p, hp, hpl⟩ := S.scG_copy_corner_exists h1 hwv
    exact ⟨_, hfm, τ1, h1, p, hp, hpl,
      S.scG_joined_symm (S.scG_copy_end_joined hS hab (Or.inl h1) hp hmem hxe hpl)⟩

/-- E1 (Opus `collar`; Sol `path_sides`, `forcing_connected`, `fiber_side`). -/
theorem collar (hS : S.FoldFree) {x y : DV S.T c} (hx : S.Anchored x) (hy : S.Anchored y) (h : S.lab x = S.lab y) :
    S.Joined x y := by
  obtain ⟨f, hf, τ, hτ, p, hp, hpl, hxp⟩ := S.scG_anchored_rep hS hx
  obtain ⟨g, hg, τ', hτ', q, hq, hql, hyq⟩ := S.scG_anchored_rep hS hy
  exact S.scG_joined_trans hxp (S.scG_joined_trans
    (S.scG_copy_corners_joined hS hf hg hτ hτ' hp hq (hpl.trans (h.trans hql.symm))) (S.scG_joined_symm hyq))

theorem scG_next_ne (hc : 2 ≤ c) (i : Fin c) : next i ≠ i := by
  intro h
  have h1 := congrArg Fin.val h
  simp only [next] at h1
  have hi := i.isLt
  rcases Nat.lt_or_ge (i.val + 1) c with h2 | h2
  · rw [Nat.mod_eq_of_lt h2] at h1; omega
  · rw [show i.val + 1 = c by omega, Nat.mod_self] at h1; omega

theorem scG_sides_nodup (hc : 2 ≤ c) (τ : DT S.T c) : (S.sides τ).Nodup := by
  cases τ with
  | sq t i h =>
    rcases hd : S.diag t i <;> cases h <;> simp [sides, cell, hd]
  | lo i =>
    have := scG_next_ne hc i
    simp [sides, cell, this]
  | hi i =>
    have := scG_next_ne hc i
    simp [sides, cell, Ne.symm this]

theorem scG_d2T_apply (hc : 2 ≤ c) (x : DE S.T c → ZMod 2) (τ : DT S.T c) :
    ((S.cx.d2)ᵀ *ᵥ x) τ = x (S.cell τ).2.1 + x (S.cell τ).2.2.1 + x (S.cell τ).2.2.2 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Cx.d2, cx, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, List.sum_toFinset _ (S.scG_sides_nodup hc τ)]
  simp [sides, add_assoc]

theorem scG_lift_side {v : Fin n} {e : DE S.T c} {p q : DV S.T c} (he : S.ends e = (p, q) ∨ S.ends e = (q, p)) :
    S.singletonLift v e = if S.kept e = true ∧ (S.lab p = v ∨ S.lab q = v) then 1 else 0 := by
  rcases he with he | he <;> simp only [singletonLift, he, or_comm]

theorem scG_kept_side_ne (hS : S.FoldFree) {e : DE S.T c} {p q : DV S.T c}
    (he : S.ends e = (p, q) ∨ S.ends e = (q, p)) (hk : S.kept e = true) : S.lab p ≠ S.lab q := by
  have h := S.scG_kept_lab_ne hS hk
  rcases he with he | he <;> rw [he] at h
  · exact h
  · exact Ne.symm h

theorem scG_kept_transfer (hS : S.FoldFree) {τ : DT S.T c} (hτ : S.isCopy τ = false) {s s' : DE S.T c}
    (hs : s ∈ S.sides τ) (hs' : s' ∈ S.sides τ) {p q p' q' : DV S.T c}
    (hsq : S.ends s = (p, q) ∨ S.ends s = (q, p)) (hsq' : S.ends s' = (p', q') ∨ S.ends s' = (q', p'))
    (hp : S.lab p = S.lab p') (hq : S.lab q = S.lab q') (hk : S.kept s = true) : S.kept s' = true := by
  obtain ⟨a, b, hab, hmem, hclose⟩ := S.kept_local hS hτ hs hk
  have hon := (S.fiberPath_spec hS hab).2.2.1 s hmem
  have hon' : S.onEdge a b s' = true := by
    have h1 := S.scG_onEdge_ends hon
    simp only [onEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rcases hsq with h | h <;> rcases hsq' with h' | h' <;> rw [h] at h1 <;> rw [h'] <;> simp only at h1 ⊢ <;>
      rw [← hp, ← hq] <;> tauto
  exact S.scG_kept_iff.mpr ⟨(a, b), hab, hclose s' hs' hon'⟩

theorem scG_zmod_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ZMod 2) else 0) + (if Q then 1 else 0) = 0 := by
  by_cases hP : P
  · rw [if_pos hP, if_pos (h.mp hP)]; decide
  · rw [if_neg hP, if_neg (fun hQ => hP (h.mpr hQ))]; decide

/-- E2 (Sol `singleton_cocycle`). -/
theorem singleton_cocycle (hS : S.FoldFree) (v : Fin n) : (S.cx.d2)ᵀ *ᵥ S.singletonLift v = 0 := by
  have hc := (S.bounds hS).1
  funext τ
  rw [S.scG_d2T_apply hc, Pi.zero_apply]
  obtain ⟨h0, h1, h2⟩ := S.ends_sides τ
  have hs0 : (S.cell τ).2.1 ∈ S.sides τ := by simp [sides]
  have hs1 : (S.cell τ).2.2.1 ∈ S.sides τ := by simp [sides]
  have hs2 : (S.cell τ).2.2.2 ∈ S.sides τ := by simp [sides]
  rw [S.scG_lift_side h0, S.scG_lift_side h1, S.scG_lift_side h2]
  have n0 := S.scG_kept_side_ne hS h0
  have n1 := S.scG_kept_side_ne hS h1
  have n2 := S.scG_kept_side_ne hS h2
  cases hcp : S.isCopy τ
  · have hnc : S.lab (S.cell τ).1.1 = S.lab (S.cell τ).1.2.1 ∨ S.lab (S.cell τ).1.2.1 = S.lab (S.cell τ).1.2.2 ∨
        S.lab (S.cell τ).1.2.2 = S.lab (S.cell τ).1.1 := by
      by_contra hcon
      simp only [not_or] at hcon
      have h' : S.isCopy τ = true := by simp [isCopy, labTri, hcon.1, hcon.2.1, hcon.2.2]
      rw [h'] at hcp
      exact Bool.noConfusion hcp
    rcases hnc with e | e | e
    · -- side 0 constant; sides 1 and 2 carry the same pair
      have k0 : ¬ S.kept (S.cell τ).2.1 = true := fun hk => n0 hk e
      have hk12 : S.kept (S.cell τ).2.2.1 = true ↔ S.kept (S.cell τ).2.2.2 = true :=
        ⟨S.scG_kept_transfer hS hcp hs1 hs2 h1 h2.symm e.symm rfl, S.scG_kept_transfer hS hcp hs2 hs1 h2.symm h1 e rfl⟩
      rw [if_neg (fun h => k0 h.1), zero_add]
      exact scG_zmod_iff ⟨fun ⟨k, h'⟩ => ⟨hk12.mp k, h'.elim (fun h' => Or.inr (e.trans h')) Or.inl⟩,
        fun ⟨k, h'⟩ => ⟨hk12.mpr k, h'.elim Or.inr (fun h' => Or.inl (e.symm.trans h'))⟩⟩
    · have k1 : ¬ S.kept (S.cell τ).2.2.1 = true := fun hk => n1 hk e
      have hk02 : S.kept (S.cell τ).2.1 = true ↔ S.kept (S.cell τ).2.2.2 = true :=
        ⟨S.scG_kept_transfer hS hcp hs0 hs2 h0 h2.symm rfl e, S.scG_kept_transfer hS hcp hs2 hs0 h2.symm h0 rfl e.symm⟩
      rw [if_neg (show ¬(S.kept (S.cell τ).2.2.1 = true ∧
        (S.lab (S.cell τ).1.2.1 = v ∨ S.lab (S.cell τ).1.2.2 = v)) from fun h => k1 h.1), add_zero]
      exact scG_zmod_iff ⟨fun ⟨k, h'⟩ => ⟨hk02.mp k, h'.elim Or.inr (fun h' => Or.inl (e.symm.trans h'))⟩,
        fun ⟨k, h'⟩ => ⟨hk02.mpr k, h'.elim (fun h' => Or.inr (e.trans h')) Or.inl⟩⟩
    · have k2 : ¬ S.kept (S.cell τ).2.2.2 = true := fun hk => n2 hk e
      have hk01 : S.kept (S.cell τ).2.1 = true ↔ S.kept (S.cell τ).2.2.1 = true :=
        ⟨S.scG_kept_transfer hS hcp hs0 hs1 h0 h1.symm e.symm rfl,
          S.scG_kept_transfer hS hcp hs1 hs0 h1.symm h0 e rfl⟩
      rw [if_neg (show ¬(S.kept (S.cell τ).2.2.2 = true ∧
        (S.lab (S.cell τ).1.2.2 = v ∨ S.lab (S.cell τ).1.1 = v)) from fun h => k2 h.1), add_zero]
      exact scG_zmod_iff ⟨fun ⟨k, h'⟩ => ⟨hk01.mp k, h'.elim (fun h' => Or.inr (e.trans h')) Or.inl⟩,
        fun ⟨k, h'⟩ => ⟨hk01.mpr k, h'.elim Or.inr (fun h' => Or.inl (e.symm.trans h'))⟩⟩
  · have hd : S.lab (S.cell τ).1.1 ≠ S.lab (S.cell τ).1.2.1 ∧ S.lab (S.cell τ).1.2.1 ≠ S.lab (S.cell τ).1.2.2 ∧
        S.lab (S.cell τ).1.2.2 ≠ S.lab (S.cell τ).1.1 := by
      simpa only [isCopy, labTri, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hcp
    have k0 := S.copy_sides_kept hS hcp _ hs0
    have k1 := S.copy_sides_kept hS hcp _ hs1
    have k2 := S.copy_sides_kept hS hcp _ hs2
    simp only [k0, k1, k2, true_and]
    obtain ⟨d0, d1, d2⟩ := hd
    by_cases a0 : S.lab (S.cell τ).1.1 = v <;> by_cases a1 : S.lab (S.cell τ).1.2.1 = v <;>
      by_cases a2 : S.lab (S.cell τ).1.2.2 = v <;> simp only [a0, a1, a2, or_true, or_false,
        if_true, if_false] <;> first | decide | (exfalso; apply_rules [d0, d1, d2]; simp_all)

theorem scG_zmod_eq_of_add (a b : ZMod 2) (h : a + b = 0) : a = b := by
  revert a b; decide

theorem scG_d1T_apply (hc : 2 ≤ c) (W : DV S.T c → ZMod 2) (e : DE S.T c) :
    ((S.cx.d1)ᵀ *ᵥ W) e = W (S.ends e).1 + W (S.ends e).2 := by
  have hne : (S.ends e).1 ≠ (S.ends e).2 := (S.cx_sphere hc).ends_ne e
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Cx.d1, cx]
  have hsplit : ∀ x, (if x = (S.ends e).1 ∨ x = (S.ends e).2 then (1 : ZMod 2) else 0) * W x =
      (if (S.ends e).1 = x then W x else 0) + (if (S.ends e).2 = x then W x else 0) := by
    intro x
    by_cases h1 : x = (S.ends e).1
    · subst h1; simp [hne, Ne.symm hne]
    · by_cases h2 : x = (S.ends e).2
      · subst h2; simp [h1, Ne.symm h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  rw [Finset.sum_congr rfl (fun x _ => hsplit x), Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp

theorem scG_W_unkept (hS : S.FoldFree) {v : Fin n} {W : DV S.T c → ZMod 2}
    (hW : (S.cx.d1)ᵀ *ᵥ W = S.singletonLift v) {e : DE S.T c} (he : S.kept e = false) :
    W (S.ends e).1 = W (S.ends e).2 := by
  have h := congrFun hW e
  rw [S.scG_d1T_apply (S.bounds hS).1] at h
  simp only [singletonLift, he, Bool.false_eq_true, false_and, if_false] at h
  exact scG_zmod_eq_of_add _ _ h

theorem scG_W_joined (hS : S.FoldFree) {v : Fin n} {W : DV S.T c → ZMod 2}
    (hW : (S.cx.d1)ᵀ *ᵥ W = S.singletonLift v) {x y : DV S.T c} (h : S.Joined x y) : W x = W y := by
  induction h with
  | refl => rfl
  | tail _ hst ih =>
    rw [ih]
    simp only [joinPairs, List.mem_flatMap, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hst
    obtain ⟨e, ⟨-, hk⟩, hp | hp⟩ := hst
    all_goals
      have := S.scG_W_unkept hS hW (by simpa using hk)
      have h1 := congrArg Prod.fst hp
      have h2 := congrArg Prod.snd hp
      simp only [Prod.fst_swap, Prod.snd_swap] at h1 h2
      rw [h1, h2]
    · exact this
    · exact this.symm

theorem scG_W_kept (hS : S.FoldFree) {v : Fin n} {W : DV S.T c → ZMod 2}
    (hW : (S.cx.d1)ᵀ *ᵥ W = S.singletonLift v) {e : DE S.T c} (he : S.kept e = true) {p q : DV S.T c}
    (hp : p = (S.ends e).1 ∨ p = (S.ends e).2) (hq : q = (S.ends e).1 ∨ q = (S.ends e).2) :
    W p + (if S.lab p = v then 1 else 0) = W q + (if S.lab q = v then 1 else 0) := by
  have key : W (S.ends e).1 + (if S.lab (S.ends e).1 = v then 1 else 0) =
      W (S.ends e).2 + (if S.lab (S.ends e).2 = v then 1 else 0) := by
    have h := congrFun hW e
    rw [S.scG_d1T_apply (S.bounds hS).1] at h
    have hne := S.scG_kept_lab_ne hS he
    simp only [singletonLift, he, true_and] at h
    generalize W (S.ends e).1 = a at h ⊢
    generalize W (S.ends e).2 = b at h ⊢
    by_cases h1 : S.lab (S.ends e).1 = v
    · have h2 : ¬ S.lab (S.ends e).2 = v := fun h2 => hne (h1.trans h2.symm)
      rw [if_pos (Or.inl h1)] at h
      rw [if_pos h1, if_neg h2]
      revert a b; decide
    · by_cases h2 : S.lab (S.ends e).2 = v
      · rw [if_pos (Or.inr h2)] at h
        rw [if_neg h1, if_pos h2]
        revert a b; decide
      · rw [if_neg (fun h' => h'.elim h1 h2)] at h
        rw [if_neg h1, if_neg h2]
        revert a b; decide
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · rfl
  · exact key
  · exact key.symm
  · rfl

theorem scG_upair_cases (u w : Fin n) : upair u w = (u, w) ∨ upair u w = (w, u) := by
  rcases le_total u w with h | h
  · left; simp [upair, min_eq_left h, max_eq_right h]
  · right; simp [upair, min_eq_right h, max_eq_left h]

/-- E3 (Sol `forced_potential`, stated on anchored vertices): a potential of the singleton cut takes on every
anchored vertex `x` the value `b + [lab x = v]`. -/
theorem singleton_potential (hS : S.FoldFree) (v : Fin n) :
    ∃ W : DV S.T c → ZMod 2, (S.cx.d1)ᵀ *ᵥ W = S.singletonLift v ∧
      ∃ b : ZMod 2, ∀ x, S.Anchored x → W x = b + if S.lab x = v then 1 else 0 := by
  obtain ⟨W, hW⟩ := (S.cx_sphere (S.bounds hS).1).cocycle_cobounds _ (S.singleton_cocycle hS v)
  refine ⟨W, hW, ?_⟩
  have hsame : ∀ {x y : DV S.T c}, S.Anchored x → S.Anchored y → S.lab x = S.lab y →
      W x + (if S.lab x = v then 1 else 0) = W y + (if S.lab y = v then 1 else 0) := by
    intro x y hx hy h
    rw [S.scG_W_joined hS hW (S.collar hS hx hy h), h]
  have key : ∀ {x y : DV S.T c}, S.Anchored x → S.Anchored y →
      W x + (if S.lab x = v then 1 else 0) = W y + (if S.lab y = v then 1 else 0) := by
    intro x y hx hy
    have hr := (SimpleGraph.reachable_iff_reflTransGen (S.lab x) (S.lab y)).mp (N.connected (S.lab x) (S.lab y))
    suffices ∀ w, Relation.ReflTransGen N.graph.Adj (S.lab x) w → ∀ y, S.Anchored y → S.lab y = w →
        W x + (if S.lab x = v then 1 else 0) = W y + (if S.lab y = v then 1 else 0) from this _ hr y hy rfl
    intro w hw
    induction hw with
    | refl => intro y hy h; exact hsame hx hy h.symm
    | @tail m w _ hmw ih =>
      intro y hy hyw
      have hab0 := N.upair_mem_uedges_of_adj hmw
      have hend : ∃ e, S.kept e = true ∧ ∃ p q, (p = (S.ends e).1 ∨ p = (S.ends e).2) ∧
          (q = (S.ends e).1 ∨ q = (S.ends e).2) ∧ S.lab p = m ∧ S.lab q = w := by
        rcases scG_upair_cases m w with hu | hu <;> rw [hu] at hab0
        all_goals
          obtain ⟨hne, -, hon, -⟩ := S.fiberPath_spec hS hab0
          obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
          refine ⟨e, S.scG_kept_iff.mpr ⟨_, hab0, he⟩, ?_⟩
          obtain ⟨p, hp, hpl⟩ := S.scG_end_of_onEdge (hon _ he) (w := m) (by simp)
          obtain ⟨q, hq, hql⟩ := S.scG_end_of_onEdge (hon _ he) (w := w) (by simp)
          exact ⟨p, q, hp, hq, hpl, hql⟩
      obtain ⟨e, hk, p, q, hp, hq, hpl, hql⟩ := hend
      have hpa : S.Anchored p := Or.inr ⟨e, hk, hp⟩
      have hqa : S.Anchored q := Or.inr ⟨e, hk, hq⟩
      rw [ih p hpa hpl, S.scG_W_kept hS hW hk hp hq]
      exact hsame hqa hy (hql.trans hyw.symm)
  by_cases hex : ∃ x₀, S.Anchored x₀
  · obtain ⟨x₀, hx₀⟩ := hex
    refine ⟨W x₀ + (if S.lab x₀ = v then 1 else 0), fun x hx => ?_⟩
    rw [← key hx hx₀]
    generalize W x = a
    generalize (if S.lab x = v then (1 : ZMod 2) else 0) = i
    revert a i; decide
  · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hex⟩

/-- E4 (Opus `not_joined`; Sol `forcing_distinct`): anchored vertices with different old labels are not joined.
(Proof: a potential of a singleton cut, E3, is constant on a class.) -/
theorem not_joined (hS : S.FoldFree) {x y : DV S.T c} (hx : S.Anchored x) (hy : S.Anchored y)
    (h : S.lab x ≠ S.lab y) : ¬ S.Joined x y := by
  intro hj
  obtain ⟨W, hW, b, hb⟩ := S.singleton_potential hS (S.lab x)
  have hxy := S.scG_W_joined hS hW hj
  rw [hb x hx, hb y hy, if_pos rfl, if_neg (fun e => h e.symm)] at hxy
  revert hxy
  generalize b = b'
  revert b'
  decide

/-- Every vertex of `X` is listed in `allDV`. -/
theorem scH_mem_allDV (x : DV S.T c) : x ∈ S.allDV := by
  cases x <;> simp [allDV]

/-- Every edge key of `X` is listed in `allDE`. -/
theorem scH_mem_allDE (e : DE S.T c) : e ∈ S.allDE := by
  cases e <;> simp [allDE]

/-- The pairs of `joinPairs` come in both orders. -/
theorem scH_joinPairs_swap {u w : DV S.T c} (h : (u, w) ∈ S.joinPairs) : (w, u) ∈ S.joinPairs := by
  obtain ⟨e, he, hp⟩ := List.mem_flatMap.mp h
  refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
  generalize S.ends e = p at hp ⊢
  obtain ⟨p1, p2⟩ := p
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.swap_prod_mk, Prod.mk.injEq] at hp ⊢
  tauto

/-- Being joined is symmetric. -/
theorem scH_joined_symm {x y : DV S.T c} (h : S.Joined x y) : S.Joined y x :=
  Relation.ReflTransGen.symmetric (r := fun u w => (u, w) ∈ S.joinPairs)
    (by intro a b hab; exact S.scH_joinPairs_swap hab) h

/-- The ends of an unkept edge are a pair of `joinPairs`, in both orders. -/
theorem scH_pair_of_unkept {e : DE S.T c} (hk : S.kept e = false) :
    S.ends e ∈ S.joinPairs ∧ (S.ends e).swap ∈ S.joinPairs := by
  have he : e ∈ S.allDE.filter fun e => !S.kept e :=
    List.mem_filter.mpr ⟨S.scH_mem_allDE e, by simp [hk]⟩
  exact ⟨List.mem_flatMap.mpr ⟨e, he, by simp⟩, List.mem_flatMap.mpr ⟨e, he, by simp⟩⟩

/-- For a fold-free sweepout, every vertex `v` of the Net is the old label of a copy corner: a corner of the copy
of a face at `v`. -/
theorem scH_corner_label (hS : S.FoldFree) (v : Fin n) : ∃ w ∈ S.cornerList, S.lab w = v := by
  obtain ⟨⟨y, z⟩, hp⟩ := List.exists_mem_of_length_pos
    (show 0 < (linkOf N.faces v).length by have := (N.link v).1; omega)
  obtain ⟨f, hf, hvy, -, -⟩ := N.exists_face_of_mem_linkOf hp
  have hvf : v ∈ f.verts := (Tri.mem_verts_of_mem_dirEdges hvy).1
  obtain ⟨t, i, h, hcopy, -, -⟩ := S.copy_spec hS hf
  have hcopy' : S.allDT.find? (fun τ => decide (faceMatch (S.labTri τ) f ≠ 0)) = some (.sq t i h) := hcopy
  have hτ : (DT.sq t i h : DT S.T c) ∈ S.allDT := List.mem_of_find?_eq_some hcopy'
  have hmatch : faceMatch (S.labTri (.sq t i h)) f ≠ 0 := by
    have hm := List.find?_some hcopy'
    simpa using hm
  have hcp : S.isCopy (.sq t i h) = true := (S.isCopy_iff hS _).mpr ⟨f, hf, hcopy⟩
  have hv : v ∈ (S.labTri (.sq t i h)).verts := by rw [Tri.verts_of_faceMatch hmatch]; exact hvf
  have hcl : ∀ w ∈ S.corners (.sq t i h), w ∈ S.cornerList := fun w hw =>
    List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨hτ, hcp⟩, hw⟩
  simp only [labTri, Tri.verts, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with hv | hv | hv
  · exact ⟨(S.cell (.sq t i h)).1.1, hcl _ (by simp [corners]), hv.symm⟩
  · exact ⟨(S.cell (.sq t i h)).1.2.1, hcl _ (by simp [corners]), hv.symm⟩
  · exact ⟨(S.cell (.sq t i h)).1.2.2, hcl _ (by simp [corners]), hv.symm⟩

/-- For a fold-free sweepout, an anchored vertex is joined to a copy corner (one of its own old label). -/
theorem scH_anchored_corner (hS : S.FoldFree) {z : DV S.T c} (hz : S.Anchored z) :
    ∃ w ∈ S.cornerList, S.Joined z w := by
  obtain ⟨w, hw, hlab⟩ := S.scH_corner_label hS (S.lab z)
  exact ⟨w, hw, S.collar hS hz (Or.inl hw) hlab.symm⟩

/-- E5 (Opus `joined_corner`; Sol `forcing_exhaustive`). -/
theorem joined_corner (hS : S.FoldFree) (x : DV S.T c) : ∃ w ∈ S.cornerList, S.Joined x w := by
  obtain ⟨w₀, hw₀, -⟩ := S.scH_corner_label hS (S.lab x)
  have hconn := (S.cx_sphere (S.bounds hS).1).connected w₀ x
  induction hconn with
  | refl => exact ⟨w₀, hw₀, Relation.ReflTransGen.refl⟩
  | @tail y z _ hyz ih =>
    obtain ⟨e, he⟩ := hyz
    change S.ends e = (y, z) ∨ S.ends e = (z, y) at he
    cases hk : S.kept e with
    | true =>
      refine S.scH_anchored_corner hS (Or.inr ⟨e, hk, ?_⟩)
      rcases he with he | he <;> simp [he]
    | false =>
      obtain ⟨w, hw, hyw⟩ := ih
      have hzy : (z, y) ∈ S.joinPairs := by
        rcases he with he | he
        · simpa [he] using (S.scH_pair_of_unkept hk).2
        · simpa [he] using (S.scH_pair_of_unkept hk).1
      exact ⟨w, hw, Relation.ReflTransGen.head hzy hyw⟩

/-- E6: a vertex joined to an anchored vertex `w` has new label `lab w`, the old label of `w`. -/
theorem newLab_eq (hS : S.FoldFree) {x w : DV S.T c} (hw : S.Anchored w) (h : S.Joined x w) :
    S.newLab x = S.lab w := by
  obtain ⟨w₀, hw₀, hxw₀⟩ := S.joined_corner hS x
  have hw₀cls : w₀ ∈ S.cls x :=
    reachWithin_complete (L := S.allDV) (fun p _ => S.scH_mem_allDV p.2) hxw₀
  cases hfind : S.cornerList.find? (fun w' => decide (w' ∈ S.cls x)) with
  | none =>
    rw [List.find?_eq_none] at hfind
    exact absurd (decide_eq_true hw₀cls) (hfind w₀ hw₀)
  | some w' =>
    have hw'c : w' ∈ S.cornerList := List.mem_of_find?_eq_some hfind
    have hw'cls : w' ∈ S.cls x := by
      have hm := List.find?_some hfind
      simpa using hm
    have hxw' : S.Joined x w' := reachWithin_sound hw'cls
    have hw'w : S.Joined w' w := Relation.ReflTransGen.trans (S.scH_joined_symm hxw') h
    have hlab : S.lab w' = S.lab w := by
      by_contra hne
      exact S.not_joined hS (Or.inl hw'c) hw hne hw'w
    simp only [newLab, hfind, Option.map_some, Option.getD_some]
    exact hlab

/-- Looking up `a` in the list of pairs `(x, g x)`, for `x` running through a list containing `a`, gives `g a`. -/
theorem scH_lookup_map {α β : Type} [DecidableEq α] (g : α → β) {l : List α} {a : α} (ha : a ∈ l) :
    (l.map fun x => (x, g x)).lookup a = some (g a) := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.map_cons, List.lookup_cons]
    by_cases hab : a = b
    · subst hab
      simp
    · rw [List.mem_cons] at ha
      have hb : (a == b) = false := by simpa using hab
      rw [hb]
      exact ih (ha.resolve_left hab)

/-- An edge is missing from `keptList` exactly when it is not kept. -/
theorem scH_decide_not_mem_keptList (e : DE S.T c) : decide (e ∉ S.keptList) = !S.kept e := by
  have h : e ∈ S.keptList ↔ S.kept e = true := by
    simp only [keptList, kept, List.mem_flatMap, List.any_eq_true, decide_eq_true_eq]
  cases hk : S.kept e <;> simp_all

/-- `labTable` pairs each vertex of `allDV` with its new label. -/
theorem scH_labTable_eq : S.labTable = S.allDV.map fun x => (x, S.newLab x) := by
  simp only [labTable, scH_decide_not_mem_keptList]
  rfl

/-- E7: row `t` of the repair at slot `i` is the new label of the grid vertex `(t, i)`. -/
theorem row_eq (t : Fin (S.T + 1)) (i : Fin c) : S.sameChainRepair.row t i = S.newLab (.grid t i) := by
  show (S.labTable.lookup (DV.grid t i)).getD (S.row t i) = _
  rw [S.scH_labTable_eq, scH_lookup_map _ (S.scH_mem_allDV _), Option.getD_some]

/-- E8 (Sol `label_class_iff`): two vertices have the same new label exactly when they are in one class. -/
theorem label_class_iff (hS : S.FoldFree) (x y : DV S.T c) : S.newLab x = S.newLab y ↔ S.Joined x y := by
  obtain ⟨w₁, hw₁, hxw₁⟩ := S.joined_corner hS x
  obtain ⟨w₂, hw₂, hyw₂⟩ := S.joined_corner hS y
  have h₂ : S.newLab y = S.lab w₂ := S.newLab_eq hS (Or.inl hw₂) hyw₂
  constructor
  · intro h
    have h₁ : S.newLab x = S.lab w₁ := S.newLab_eq hS (Or.inl hw₁) hxw₁
    have hw₁₂ : S.Joined w₁ w₂ := S.collar hS (Or.inl hw₁) (Or.inl hw₂) (h₁.symm.trans (h.trans h₂))
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.trans hxw₁ hw₁₂) (S.scH_joined_symm hyw₂)
  · intro h
    rw [h₂, S.newLab_eq hS (Or.inl hw₂) (Relation.ReflTransGen.trans h hyw₂)]

/-- Every edge key of `X` is in `allDE`. -/
private theorem scI_mem_allDE (e : DE S.T c) : e ∈ S.allDE := by
  cases e <;> simp [allDE]

/-- The ends of an unkept edge are joined. -/
private theorem scI_joined_of_not_kept {e : DE S.T c} (he : S.kept e = false) :
    S.Joined (S.ends e).1 (S.ends e).2 := by
  apply Relation.ReflTransGen.single
  simp only [joinPairs, List.mem_flatMap, List.mem_filter]
  refine ⟨e, ⟨S.scI_mem_allDE e, by simp [he]⟩, ?_⟩
  simp

/-- The ends of a kept edge have different old labels: it lies on the fiber of an edge `{a, b}` of the Net, `a ≠ b`,
and its ends are labelled `a` and `b`. -/
private theorem scI_lab_ne_of_kept (hS : S.FoldFree) {e : DE S.T c} (hk : S.kept e = true) :
    S.lab (S.ends e).1 ≠ S.lab (S.ends e).2 := by
  simp only [kept, List.any_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨a, b⟩, hab, he⟩ := hk
  have hon := (S.fiberPath_spec hS hab).2.2.1 e he
  have hne : a ≠ b := N.ne_of_mem_uedges hab
  simp only [onEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hon
  rcases hon with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    exact hne
  · rw [h1, h2]
    exact fun h => hne h.symm

/-- The ends of a kept edge are anchored, so they keep their old labels. -/
private theorem scI_newLab_kept (hS : S.FoldFree) {e : DE S.T c} (hk : S.kept e = true) :
    S.newLab (S.ends e).1 = S.lab (S.ends e).1 ∧ S.newLab (S.ends e).2 = S.lab (S.ends e).2 :=
  ⟨S.newLab_eq hS (Or.inr ⟨e, hk, Or.inl rfl⟩) Relation.ReflTransGen.refl,
    S.newLab_eq hS (Or.inr ⟨e, hk, Or.inr rfl⟩) Relation.ReflTransGen.refl⟩

/-- F1 (Opus `newLab_ends`; Sol `labels`). -/
theorem newLab_ends (hS : S.FoldFree) (e : DE S.T c) :
    (S.newLab (S.ends e).1 ≠ S.newLab (S.ends e).2 ↔ S.kept e = true) ∧
      (S.kept e = true → S.newLab (S.ends e).1 = S.lab (S.ends e).1 ∧ S.newLab (S.ends e).2 = S.lab (S.ends e).2) := by
  refine ⟨⟨fun hne => ?_, fun hk => ?_⟩, S.scI_newLab_kept hS⟩
  · by_contra hk
    exact hne ((S.label_class_iff hS _ _).mpr (S.scI_joined_of_not_kept (by simpa using hk)))
  · obtain ⟨h1, h2⟩ := S.scI_newLab_kept hS hk
    rw [h1, h2]
    exact S.scI_lab_ne_of_kept hS hk

/-- Every triangle of `X` is in `allDT`. -/
private theorem scI_mem_allDT (τ : DT S.T c) : τ ∈ S.allDT := by
  cases τ with
  | sq t i h => cases h <;> simp [allDT]
  | lo i => simp [allDT]
  | hi i => simp [allDT]

/-- For an edge with ends `u` and `w`, in either order: `u` and `w` have one new label, or both keep their old
labels and these differ. -/
private theorem scI_pair (hS : S.FoldFree) {e : DE S.T c} {u w : DV S.T c}
    (he : S.ends e = (u, w) ∨ S.ends e = (w, u)) :
    S.newLab u = S.newLab w ∨ (S.newLab u = S.lab u ∧ S.newLab w = S.lab w ∧ S.lab u ≠ S.lab w) := by
  obtain ⟨hiff, hk⟩ := S.newLab_ends hS e
  by_cases hkept : S.kept e = true
  · right
    obtain ⟨h1, h2⟩ := hk hkept
    have h3 := hiff.mpr hkept
    rw [h1, h2] at h3
    rcases he with he | he <;> rw [he] at h1 h2 h3
    · exact ⟨h1, h2, h3⟩
    · exact ⟨h2, h1, fun h => h3 h.symm⟩
  · left
    have h3 : S.newLab (S.ends e).1 = S.newLab (S.ends e).2 := by
      by_contra hne
      exact hkept (hiff.mp hne)
    rcases he with he | he <;> rw [he] at h3
    · exact h3
    · exact h3.symm

/-- The ends of an edge with one old label have one new label. -/
private theorem scI_eq (hS : S.FoldFree) {e : DE S.T c} {u w : DV S.T c}
    (he : S.ends e = (u, w) ∨ S.ends e = (w, u)) (h : S.lab u = S.lab w) : S.newLab u = S.newLab w := by
  rcases S.scI_pair hS he with h' | ⟨-, -, h3⟩
  · exact h'
  · exact absurd h h3

/-- The ends of an edge with near old labels have near new labels. -/
private theorem scI_near (hS : S.FoldFree) {e : DE S.T c} {u w : DV S.T c}
    (he : S.ends e = (u, w) ∨ S.ends e = (w, u)) (h : N.Near (S.lab u) (S.lab w)) :
    N.Near (S.newLab u) (S.newLab w) := by
  rcases S.scI_pair hS he with h' | ⟨h1, h2, -⟩
  · rw [h']
    exact Or.inl rfl
  · rw [h1, h2]
    exact h

/-- A corner of a copy keeps its old label. -/
private theorem scI_newLab_corner (hS : S.FoldFree) {τ : DT S.T c} (hτ : S.isCopy τ = true) {x : DV S.T c}
    (hx : x ∈ S.corners τ) : S.newLab x = S.lab x :=
  S.newLab_eq hS (Or.inl (List.mem_flatMap.mpr ⟨τ, List.mem_filter.mpr ⟨S.scI_mem_allDT τ, hτ⟩, hx⟩))
    Relation.ReflTransGen.refl

/-- On a face of the Net, the new labels of the corners of a triangle, in order, have the `faceMatch` of its old
labels: a copy keeps its labels, and any other triangle has two corners of one old label joined by a side, which
then have one new label, so both triples are degenerate. -/
private theorem scI_faceMatch (hS : S.FoldFree) (τ : DT S.T c) {f : Tri n} (hf : f ∈ N.faces) :
    faceMatch (S.newLab (S.cell τ).1.1, S.newLab (S.cell τ).1.2.1, S.newLab (S.cell τ).1.2.2) f =
      faceMatch (S.labTri τ) f := by
  obtain ⟨s1, s2, s3⟩ := S.ends_sides τ
  by_cases hc : S.isCopy τ = true
  · rw [S.scI_newLab_corner hS hc (x := (S.cell τ).1.1) (by simp [corners]),
      S.scI_newLab_corner hS hc (x := (S.cell τ).1.2.1) (by simp [corners]),
      S.scI_newLab_corner hS hc (x := (S.cell τ).1.2.2) (by simp [corners])]
    rfl
  · have hdeg : S.lab (S.cell τ).1.1 = S.lab (S.cell τ).1.2.1 ∨ S.lab (S.cell τ).1.2.1 = S.lab (S.cell τ).1.2.2 ∨
        S.lab (S.cell τ).1.2.2 = S.lab (S.cell τ).1.1 := by
      by_contra hcon
      simp only [not_or] at hcon
      apply hc
      simp [isCopy, labTri, hcon.1, hcon.2.1, hcon.2.2]
    have hd := N.distinct f hf
    have hnew : S.newLab (S.cell τ).1.1 = S.newLab (S.cell τ).1.2.1 ∨
        S.newLab (S.cell τ).1.2.1 = S.newLab (S.cell τ).1.2.2 ∨
        S.newLab (S.cell τ).1.2.2 = S.newLab (S.cell τ).1.1 := by
      rcases hdeg with h | h | h
      · exact Or.inl (S.scI_eq hS s1 h)
      · exact Or.inr (Or.inl (S.scI_eq hS s2 h))
      · exact Or.inr (Or.inr (S.scI_eq hS s3 h))
    rw [faceMatch_eq_zero_of_degenerate hd hnew]
    show 0 = faceMatch (S.lab (S.cell τ).1.1, S.lab (S.cell τ).1.2.1, S.lab (S.cell τ).1.2.2) f
    rw [faceMatch_eq_zero_of_degenerate hd hdeg]

/-- The two triangles of the repair's square `(t, i)`: the new labels of the corners of `sq t i false` and
`sq t i true`, in the order of `cell`. -/
private theorem scI_repair_square (t : Fin S.T) (i : Fin c) :
    S.sameChainRepair.square t i =
      [(S.newLab (S.cell (.sq t i false)).1.1, S.newLab (S.cell (.sq t i false)).1.2.1,
          S.newLab (S.cell (.sq t i false)).1.2.2),
        (S.newLab (S.cell (.sq t i true)).1.1, S.newLab (S.cell (.sq t i true)).1.2.1,
          S.newLab (S.cell (.sq t i true)).1.2.2)] := by
  have hd : S.sameChainRepair.diag t i = S.diag t i := rfl
  unfold square
  rw [row_eq, row_eq, row_eq, row_eq, hd]
  cases hdi : S.diag t i <;> simp [cell, squareTriangles, hdi] <;> exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- F2 (Sol `occurrences`; on faces of the Net only). -/
theorem occurrences (hS : S.FoldFree) (t : Fin S.T) (i : Fin c) {f : Tri n} (hf : f ∈ N.faces) :
    (S.sameChainRepair.square t i).map (fun x => faceMatch x f) = (S.square t i).map (fun x => faceMatch x f) := by
  rw [S.scI_repair_square t i, ← S.labTri_square t i]
  simp only [List.map_cons, List.map_nil, S.scI_faceMatch hS _ hf]

/-- A triangle whose old labels span has new labels, in the same order, that span. -/
private theorem scI_spans (hS : S.FoldFree) (τ : DT S.T c)
    (h : N.Spans (S.labTri τ).1 (S.labTri τ).2.1 (S.labTri τ).2.2) :
    N.Spans (S.newLab (S.cell τ).1.1) (S.newLab (S.cell τ).1.2.1) (S.newLab (S.cell τ).1.2.2) := by
  obtain ⟨s1, s2, s3⟩ := S.ends_sides τ
  rcases h with ⟨h12, h23⟩ | ⟨h23, h31⟩ | ⟨h31, h12⟩ | ⟨f, hf, hm⟩
  · exact Or.inl ⟨S.scI_eq hS s1 h12, S.scI_near hS s2 h23⟩
  · exact Or.inr (Or.inl ⟨S.scI_eq hS s2 h23, S.scI_near hS s3 h31⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨S.scI_eq hS s3 h31, S.scI_near hS s1 h12⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨f, hf, by rw [S.scI_faceMatch hS τ hf]; exact hm⟩))

/-- The old labels of each triangle of the square `(t, i)` form a triangle of `S`. -/
private theorem scI_labTri_mem (t : Fin S.T) (i : Fin c) (h : Bool) : S.labTri (.sq t i h) ∈ S.triangles := by
  apply S.mem_triangles (t := t) (i := i)
  rw [← S.labTri_square t i]
  cases h <;> simp

/-- Every vertex of the first row has the new label of the lower pole. -/
private theorem scI_newLab_lo (hS : S.FoldFree) (i : Fin c) : S.newLab (.grid 0 i) = S.newLab .lo := by
  have hc : 0 < c := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  refine S.scI_eq hS (e := .L i) (Or.inr rfl) ?_
  show S.row 0 i = (if h : 0 < c then S.row 0 ⟨0, h⟩ else N.v0)
  rw [dif_pos hc]
  exact hS.1.1.2.1 i ⟨0, hc⟩

/-- Every vertex of the last row has the new label of the upper pole. -/
private theorem scI_newLab_hi (hS : S.FoldFree) (i : Fin c) :
    S.newLab (.grid (Fin.last S.T) i) = S.newLab .hi := by
  have hc : 0 < c := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  refine S.scI_eq hS (e := .U i) (Or.inr rfl) ?_
  show S.row (Fin.last S.T) i = (if h : 0 < c then S.row (Fin.last S.T) ⟨0, h⟩ else N.v0)
  rw [dif_pos hc]
  exact hS.1.1.2.2.1 i ⟨0, hc⟩

/-- On a face of the Net, the triangles of the repair and of `S`, in order, have the same `faceMatch` list. -/
private theorem scI_map_triangles (hS : S.FoldFree) {f : Tri n} (hf : f ∈ N.faces) :
    S.sameChainRepair.triangles.map (fun x => faceMatch x f) = S.triangles.map (fun x => faceMatch x f) := by
  have hR : S.sameChainRepair.triangles =
      (List.finRange S.T).flatMap fun t => (List.finRange c).flatMap fun i => S.sameChainRepair.square t i := rfl
  rw [hR, triangles, List.map_flatMap, List.map_flatMap]
  congr 1
  funext t
  rw [List.map_flatMap, List.map_flatMap]
  congr 1
  funext i
  exact S.occurrences hS t i hf

/-- The number of members of a list matching `f` depends only on its `faceMatch` list. -/
private theorem scI_filter_length {L L' : List (Tri n)} {f : Tri n}
    (h : L.map (fun x => faceMatch x f) = L'.map (fun x => faceMatch x f)) :
    (L.filter fun x => faceMatch x f ≠ 0).length = (L'.filter fun x => faceMatch x f ≠ 0).length := by
  have key : ∀ M : List (Tri n), (M.filter fun x => faceMatch x f ≠ 0).length =
      ((M.map fun x => faceMatch x f).filter fun y => y ≠ 0).length := by
    intro M
    rw [List.filter_map, List.length_map]
    rfl
  rw [key, key, h]

/-- The repair has the signed counts of `S` on the faces of the Net. -/
private theorem scI_signedCount (hS : S.FoldFree) {f : Tri n} (hf : f ∈ N.faces) :
    S.sameChainRepair.signedCount f = S.signedCount f := by
  unfold signedCount
  rw [S.scI_map_triangles hS hf]

/-- The repair has the cover counts of `S` on the faces of the Net. -/
private theorem scI_coverCount (hS : S.FoldFree) {f : Tri n} (hf : f ∈ N.faces) :
    S.sameChainRepair.coverCount f = S.coverCount f :=
  scI_filter_length (S.scI_map_triangles hS hf)

/-- F3: the repair is fold-free with the sign `S.sigma` of `S`. -/
theorem repair_foldFreeSign (hS : S.FoldFree) : S.sameChainRepair.FoldFreeSign S.sigma := by
  have hS' := hS
  obtain ⟨⟨⟨hrow, -, -, hstep, hspan⟩, hdeg⟩, hcov⟩ := hS'
  refine ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, fun f hf => by rw [S.scI_coverCount hS hf]; exact hcov f hf⟩,
    fun f hf => by rw [S.scI_signedCount hS hf]; exact (S.sigma_spec hS).2 f hf⟩
  · intro t i
    rw [row_eq, row_eq]
    exact S.scI_near hS (e := .H t i) (Or.inl rfl) (hrow t i)
  · intro i j
    rw [row_eq, row_eq]
    exact (S.scI_newLab_lo hS i).trans (S.scI_newLab_lo hS j).symm
  · intro i j
    rw [row_eq, row_eq]
    exact (S.scI_newLab_hi hS i).trans (S.scI_newLab_hi hS j).symm
  · intro t i
    rw [row_eq, row_eq]
    exact S.scI_near hS (e := .V t i) (Or.inl rfl) (hstep t i)
  · intro x hx
    simp only [triangles, List.mem_flatMap, List.mem_finRange, true_and] at hx
    obtain ⟨t, i, hx⟩ := hx
    rw [S.scI_repair_square t i] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact S.scI_spans hS (.sq t i false) (hspan _ (S.scI_labTri_mem t i false))
    · exact S.scI_spans hS (.sq t i true) (hspan _ (S.scI_labTri_mem t i true))
  · rcases hdeg with h | h
    · exact Or.inl fun f hf => by rw [S.scI_signedCount hS hf]; exact h f hf
    · exact Or.inr fun f hf => by rw [S.scI_signedCount hS hf]; exact h f hf

/-- Two lists with the same `faceMatch` list on `f` both have a member matching `f`, or neither has. -/
private theorem scI_exists_iff {L L' : List (Tri n)} {f : Tri n}
    (h : L.map (fun x => faceMatch x f) = L'.map (fun x => faceMatch x f)) :
    (∃ x ∈ L, faceMatch x f ≠ 0) ↔ ∃ x ∈ L', faceMatch x f ≠ 0 := by
  have key : ∀ M : List (Tri n),
      (∃ x ∈ M, faceMatch x f ≠ 0) ↔ ∃ y ∈ M.map (fun x => faceMatch x f), y ≠ 0 := by
    intro M
    constructor
    · rintro ⟨x, hx, hne⟩
      exact ⟨faceMatch x f, List.mem_map_of_mem hx, hne⟩
    · rintro ⟨y, hy, hne⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact ⟨x, hx, hne⟩
  rw [key, key, h]

/-- F4, corrected: on the faces of the Net only (false for degenerate triangles: Sol, round 144). -/
theorem repair_coveredBefore (hS : S.FoldFree) (t : ℕ) {f : Tri n} (hf : f ∈ N.faces) :
    S.sameChainRepair.coveredBefore t f ↔ S.coveredBefore t f := by
  unfold coveredBefore
  exact exists_congr fun s => and_congr_right fun _ => exists_congr fun i =>
    scI_exists_iff (S.occurrences hS s i hf)

end EdgeSweep

end Chambers
