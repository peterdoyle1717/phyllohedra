import Chambers.Homology

/-!
# The ring of a cut

Around a vertex `v`, the faces at `v` pass from one side of a face set `A` to the other exactly across the spokes on
the boundary of `A` (N9). The cut edges of a good set `X`, each followed by the other cut edge of the face beyond it,
form one cycle through all of them (N10): the cycle through the least cut edge meets every face in an even number of
edges, so it is the cut of a vertex set, and a cut inside the cut of `X`, with `X` and its complement connected, is
the whole cut of `X`. If `X` and `X + w` are both good, the neighbours of `w` in `X` and those outside do not
interleave around `w` (N11): a walk in `X` between two neighbours of `w`, closed through `w`, bounds a face set; around
`w` the faces change side only at those two neighbours, and along a walk outside `X + w` they do not change side.
-/

namespace Chambers

variable {n : ℕ}

open Matrix

/-! ## Small facts -/

/-- `decide P = (decide Q != decide R)` says that `P` holds iff exactly one of `Q` and `R` does. -/
theorem decide_eq_bne_decide {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R] :
    decide P = (decide Q != decide R) ↔ (P ↔ ¬(Q ↔ R)) := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp [hP, hQ, hR]

/-- One step of a parity count: if `F₁` and `C₁` are `F` and `C` negated exactly when `R` holds, then `F₁ ↔ F₀`
matches `C₁` whenever `F ↔ F₀` matches `C`. -/
theorem parity_step {F F₁ F₀ C C₁ R : Prop} (hst : F₁ ↔ ¬(F ↔ R)) (ih : (F ↔ F₀) ↔ C)
    (hc : C₁ ↔ ¬(C ↔ R)) : (F₁ ↔ F₀) ↔ C₁ := by
  tauto

/-- Two distinct positions counted up to `j + 1`: the comparison changes exactly when `j + 1` is one of them. -/
theorem num_step {p₁ p₂ : ℕ} (hp : p₁ ≠ p₂) (j : ℕ) :
    ((1 ≤ p₁ ∧ p₁ ≤ j + 1) ↔ (1 ≤ p₂ ∧ p₂ ≤ j + 1)) ↔
      ¬(((1 ≤ p₁ ∧ p₁ ≤ j) ↔ (1 ≤ p₂ ∧ p₂ ≤ j)) ↔ (j + 1 = p₁ ∨ j + 1 = p₂)) := by
  omega

/-- If the chords `p₁ p₂` and `q₁ q₂` cross, the positions `q₁` and `q₂` see `p₁` and `p₂` differently. -/
theorem interleave_parity {p₁ p₂ q₁ q₂ : ℕ} (h11 : q₁ ≠ p₁) (h12 : q₁ ≠ p₂) (h21 : q₂ ≠ p₁) (h22 : q₂ ≠ p₂)
    (hI : Interleave p₁ p₂ q₁ q₂) :
    ¬ (((1 ≤ p₁ ∧ p₁ ≤ q₁) ↔ (1 ≤ p₂ ∧ p₂ ≤ q₁)) ↔ ((1 ≤ p₁ ∧ p₁ ≤ q₂) ↔ (1 ≤ p₂ ∧ p₂ ≤ q₂))) := by
  unfold Interleave at hI
  omega

/-- In `ZMod 2`, three terms adding to `0` add to `0` in every rotation. -/
theorem zmod_two_sum_rot {x y z : ZMod 2} (h : x + y + z = 0) :
    x + (y + z) = 0 ∧ y + (z + x) = 0 ∧ z + (x + y) = 0 := by
  revert h
  revert x y z
  decide

/-- In `ZMod 2`, `p + q + (q + r) = p + r`. -/
theorem zmod_two_add_add_cancel (p q r : ZMod 2) : p + q + (q + r) = p + r := by
  revert p q r
  decide

/-- In `ZMod 2`, `p + q + (r + p) + (r + q) = 0`. -/
theorem zmod_two_closed_walk (p q r : ZMod 2) : p + q + (r + p) + (r + q) = 0 := by
  revert p q r
  decide

/-- A map that sends a list into itself and is injective on it brings each point of the list back to itself. -/
theorem exists_iterate_eq_self {α : Type*} [Finite α] {f : α → α} {S : List α} (hmaps : ∀ a ∈ S, f a ∈ S)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) {a : α} (ha : a ∈ S) : ∃ q, f^[q + 1] a = a := by
  have hiter : ∀ k, f^[k] a ∈ S := by
    intro k
    induction k with
    | zero => exact ha
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hmaps _ ih
  have hcancel : ∀ i m, f^[i] a = f^[i + m] a → a = f^[m] a := by
    intro i
    induction i with
    | zero =>
      intro m h
      simpa using h
    | succ i ih =>
      intro m h
      apply ih m
      have h1 : f^[i + 1] a = f (f^[i] a) := Function.iterate_succ_apply' _ _ _
      have h2 : f^[i + 1 + m] a = f (f^[i + m] a) := by
        rw [show i + 1 + m = i + m + 1 by omega]
        exact Function.iterate_succ_apply' _ _ _
      rw [h1, h2] at h
      exact hinj _ (hiter i) _ (hiter (i + m)) h
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => f^[k] a)
  have heq' : f^[i] a = f^[j] a := heq
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · refine ⟨j - i - 1, ?_⟩
    have h' := hcancel i (j - i) (by rw [show i + (j - i) = j by omega]; exact heq')
    rw [show j - i - 1 + 1 = j - i by omega]
    exact h'.symm
  · refine ⟨i - j - 1, ?_⟩
    have h' := hcancel j (i - j) (by rw [show j + (i - j) = i by omega]; exact heq'.symm)
    rw [show i - j - 1 + 1 = i - j by omega]
    exact h'.symm

namespace Tri

/-- Two consecutive directed edges `x → y → z` of a face with distinct corners give the face up to rotation. -/
theorem eq_rot {f : Tri n} (hd : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) {x y z : Fin n}
    (h1 : (x, y) ∈ f.dirEdges) (h2 : (y, z) ∈ f.dirEdges) : f = (x, y, z) ∨ f = (y, z, x) ∨ f = (z, x, y) := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨hab, hbc, hca⟩ := hd
  simp only [dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp_all

/-- A face with distinct corners has one directed edge out of each corner. -/
theorem out_unique {f : Tri n} (hd : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) {a b c : Fin n}
    (hb : (a, b) ∈ f.dirEdges) (hc : (a, c) ∈ f.dirEdges) : b = c := by
  obtain ⟨z, hz⟩ := linkAt_of_mem_dirEdges hd hb
  obtain ⟨z', hz'⟩ := linkAt_of_mem_dirEdges hd hc
  rw [hz] at hz'
  simp only [Option.some.injEq, Prod.mk.injEq] at hz'
  exact hz'.1

/-- A face has at most one directed edge from `X` to its complement. -/
theorem out_edge_unique {f : Tri n} {X : Finset (Fin n)} {x y x' y' : Fin n} (h : (x, y) ∈ f.dirEdges)
    (h' : (x', y') ∈ f.dirEdges) (hx : x ∈ X) (hy : y ∉ X) (hx' : x' ∈ X) (hy' : y' ∉ X) :
    (x, y) = (x', y') := by
  obtain ⟨a, b, c⟩ := f
  simp only [dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h h'
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

end Tri

namespace Net

variable (N : Net n)

/-- The edge `{u, w}` is on the boundary of the face set `A`: exactly one of its two faces is in `A`. -/
def bdryOn (A : Finset (Tri n)) (u w : Fin n) : Bool := decide (N.faceOf u w ∈ A) != decide (N.faceOf w u ∈ A)

/-- N9 at one vertex: going round `v` from `faceOf v x` to `faceOf v (succAt v x)`, membership in `A` changes iff the
spoke to `succAt v x` is on the boundary of `A`. -/
theorem side_step (A : Finset (Tri n)) {v x : Fin n} (hx : (v, x) ∈ dirEdges N.faces) :
    decide (N.faceOf v (N.succAt v x) ∈ A) = (decide (N.faceOf v x ∈ A) != N.bdryOn A v (N.succAt v x)) := by
  unfold bdryOn
  rw [N.faceOf_succAt hx]
  by_cases h1 : N.faceOf v (N.succAt v x) ∈ A <;> by_cases h2 : N.faceOf v x ∈ A <;> simp [h1, h2]

/-! ## Sides of a face set -/

/-- A face with the edges `v → a → b` gives the pair `(a, b)` of the link of `v`. -/
theorem mem_linkOf_of_face {f : Tri n} (hf : f ∈ N.faces) {v a b : Fin n} (h1 : (v, a) ∈ f.dirEdges)
    (h2 : (a, b) ∈ f.dirEdges) : (a, b) ∈ linkOf N.faces v := by
  obtain ⟨z, hz⟩ := Tri.linkAt_of_mem_dirEdges (N.distinct f hf) h1
  have hzb : z = b := Tri.out_unique (N.distinct f hf) (Tri.linkAt_spec hz).2.1 h2
  rw [hzb] at hz
  exact mem_linkOf.mpr ⟨f, hf, hz⟩

/-- If no spoke at `v` is on the boundary of `A`, the faces at `v` all lie on one side of `A`. -/
theorem side_const (A : Finset (Tri n)) {v : Fin n}
    (hb : ∀ z, (v, z) ∈ dirEdges N.faces → N.bdryOn A v z = false) {f g : Tri n} (hf : f ∈ N.faces)
    (hg : g ∈ N.faces) (hvf : v ∈ f.verts) (hvg : v ∈ g.verts) : f ∈ A ↔ g ∈ A := by
  obtain ⟨x, hx⟩ := Tri.exists_mem_dirEdges_of_mem_verts hvf
  obtain ⟨y, hy⟩ := Tri.exists_mem_dirEdges_of_mem_verts hvg
  rw [← N.faceOf_eq_of_mem hf hx, ← N.faceOf_eq_of_mem hg hy]
  have key : ∀ k, (v, (N.succAt v)^[k] x) ∈ dirEdges N.faces ∧
      (N.faceOf v x ∈ A ↔ N.faceOf v ((N.succAt v)^[k] x) ∈ A) := by
    intro k
    induction k with
    | zero => exact ⟨N.mem_dirEdges_of_mem_face hf hx, Iff.rfl⟩
    | succ k ih =>
      have e : (N.succAt v)^[k + 1] x = N.succAt v ((N.succAt v)^[k] x) := Function.iterate_succ_apply' _ _ _
      have hst := N.side_step A ih.1
      rw [hb _ (N.succAt_mem ih.1), Bool.bne_false, decide_eq_decide] at hst
      rw [e]
      exact ⟨N.succAt_mem ih.1, ih.2.trans hst.symm⟩
  obtain ⟨k, hk⟩ := N.exists_iterate_of_reflTransGen ((N.link v).2 x
    (mem_linkSupport_of_mem_dirEdges N.distinct hf hx) y (mem_linkSupport_of_mem_dirEdges N.distinct hg hy))
  rw [← hk]
  exact (key k).2

/-- The cut edges `(x, y)` of `X`, `x ∈ X`, `y ∉ X`, in lexicographic order. -/
def cutList (X : Finset (Fin n)) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun x => (List.finRange n).map fun y => (x, y)).filter
    fun e => e.1 ∈ X ∧ e.2 ∉ X ∧ e ∈ dirEdges N.faces

/-- The first cut edge of `faceOf e.1 e.2` other than `e`, or `e` if there is none; for a cut edge of a good `X`
this is the ring successor (`ring_cycle`). -/
def ringSucc (X : Finset (Fin n)) (e : Fin n × Fin n) : Fin n × Fin n :=
  ((cutEdges X (N.faceOf e.1 e.2)).find? (· ≠ e)).getD e

/-- The ring of `X`: the orbit of the least cut edge under `ringSucc`, of length the number of cut edges. -/
def ring (X : Finset (Fin n)) : List (Fin n × Fin n) :=
  match N.cutList X with
  | [] => []
  | e₀ :: _ => (List.range (N.cutList X).length).map fun i => (N.ringSucc X)^[i] e₀

/-! ## The ring of a good set -/

/-- The members of `cutList X`: the directed edges from `X` to its complement. -/
theorem mem_cutList {X : Finset (Fin n)} {e : Fin n × Fin n} :
    e ∈ N.cutList X ↔ e.1 ∈ X ∧ e.2 ∉ X ∧ e ∈ dirEdges N.faces := by
  have hall : e ∈ (List.finRange n).flatMap fun x => (List.finRange n).map fun y => (x, y) :=
    List.mem_flatMap.mpr ⟨e.1, List.mem_finRange _, List.mem_map.mpr ⟨e.2, List.mem_finRange _, rfl⟩⟩
  unfold cutList
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hall, h⟩⟩

/-- `cutList X` has no repeats. -/
theorem cutList_nodup (X : Finset (Fin n)) : (N.cutList X).Nodup := by
  unfold cutList
  refine List.Nodup.filter _ (List.nodup_flatMap.mpr ⟨fun x _ => ?_, ?_⟩)
  · exact (List.nodup_finRange n).map fun y y' h => (Prod.mk.inj h).2
  · refine List.Pairwise.imp ?_ (List.nodup_finRange n)
    intro x x' hne e he he'
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp he
    obtain ⟨y', -, hy'⟩ := List.mem_map.mp he'
    exact hne (Prod.mk.inj hy').1.symm

/-- A good set has a cut edge. -/
theorem cutList_ne_nil {X : Finset (Fin n)} (hX : N.Good X) : N.cutList X ≠ [] := by
  intro h
  obtain ⟨x, hx⟩ := hX.1
  obtain ⟨y, hy⟩ := hX.2.1
  have hclosed : ∀ a b, N.graph.Adj a b → a ∈ X → b ∈ X := by
    intro a b hab ha
    by_contra hb
    have hmem : (a, b) ∈ N.cutList X := N.mem_cutList.mpr ⟨ha, hb, N.mem_dirEdges_of_adj hab⟩
    rw [h] at hmem
    simp at hmem
  have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (N.connected.preconnected x y)
  exact Finset.mem_compl.mp hy (reflTransGen_closed hclosed hr hx)

/-- The successor of the cut edge `(x, y)` whose face is `x → y → z`: `(z, y)` if `z ∈ X`, `(x, z)` if not. -/
theorem ringSucc_eq_of {X : Finset (Fin n)} {F : Tri n} (hF : F ∈ N.faces) {x y z : Fin n} (hx : x ∈ X)
    (hy : y ∉ X) (h1 : (x, y) ∈ F.dirEdges) (h2 : (y, z) ∈ F.dirEdges) :
    N.ringSucc X (x, y) = if z ∈ X then (z, y) else (x, z) := by
  have hd := N.distinct F hF
  have hxy : x ≠ y := Tri.ne_of_mem_dirEdges hd h1
  have hyz : y ≠ z := Tri.ne_of_mem_dirEdges hd h2
  have hzx : z ≠ x := by
    rintro rfl
    exact Tri.not_mem_swap hd h1 h2
  show ((cutEdges X (N.faceOf x y)).find? (· ≠ (x, y))).getD (x, y) = _
  rw [N.faceOf_eq_of_mem hF h1]
  rcases Tri.eq_rot hd h1 h2 with rfl | rfl | rfl <;> by_cases hz : z ∈ X <;>
    simp [cutEdges, Tri.dirEdges, hx, hy, hz, hzx, hyz.symm]

/-- The successor of a cut edge `(x, y)`, with `z` the third corner of the face of `x → y`. -/
theorem ringSucc_spec {X : Finset (Fin n)} {x y : Fin n} (hx : x ∈ X) (hy : y ∉ X)
    (h : (x, y) ∈ dirEdges N.faces) :
    ∃ z, (y, z) ∈ linkOf N.faces x ∧ (y, z) ∈ (N.faceOf x y).dirEdges ∧ (z, x) ∈ (N.faceOf x y).dirEdges ∧
      N.ringSucc X (x, y) = if z ∈ X then (z, y) else (x, z) := by
  have hl := N.mem_linkOf_succAt (N.mem_linkSupport_iff.mpr h)
  obtain ⟨F, hF, h1, h2, h3⟩ := N.exists_face_of_mem_linkOf hl
  rw [N.faceOf_eq_of_mem hF h1]
  exact ⟨_, hl, h2, h3, N.ringSucc_eq_of hF hx hy h1 h2⟩

/-- `ringSucc` maps cut edges to cut edges. -/
theorem ringSucc_mem {X : Finset (Fin n)} {c : Fin n × Fin n} (hc : c ∈ N.cutList X) :
    N.ringSucc X c ∈ N.cutList X := by
  obtain ⟨x, y⟩ := c
  obtain ⟨hx, hy, h⟩ := N.mem_cutList.mp hc
  obtain ⟨z, -, h2, h3, hs⟩ := N.ringSucc_spec hx hy h
  have hF := (N.faceOf_spec h).1
  rw [hs]
  split_ifs with hz
  · exact N.mem_cutList.mpr ⟨hz, hy, N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hF h2)⟩
  · exact N.mem_cutList.mpr ⟨hx, hz, N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hF h3)⟩

/-- A cut edge is not its own successor. -/
theorem ringSucc_ne {X : Finset (Fin n)} {c : Fin n × Fin n} (hc : c ∈ N.cutList X) : N.ringSucc X c ≠ c := by
  obtain ⟨x, y⟩ := c
  obtain ⟨hx, hy, h⟩ := N.mem_cutList.mp hc
  obtain ⟨z, -, h2, h3, hs⟩ := N.ringSucc_spec hx hy h
  have hd := N.distinct _ (N.faceOf_spec h).1
  rw [hs]
  split_ifs
  · intro he
    exact Tri.ne_of_mem_dirEdges hd h3 (Prod.mk.inj he).1
  · intro he
    exact Tri.ne_of_mem_dirEdges hd h2 (Prod.mk.inj he).2.symm

/-- A cut edge is not its own second successor. -/
theorem ringSucc_ringSucc_ne {X : Finset (Fin n)} {c : Fin n × Fin n} (hc : c ∈ N.cutList X) :
    N.ringSucc X (N.ringSucc X c) ≠ c := by
  obtain ⟨x, y⟩ := c
  obtain ⟨hx, hy, h⟩ := N.mem_cutList.mp hc
  obtain ⟨z, hl, h2, h3, hs⟩ := N.ringSucc_spec hx hy h
  have hF := (N.faceOf_spec h).1
  have hd := N.distinct _ hF
  have hyz : y ≠ z := Tri.ne_of_mem_dirEdges hd h2
  have hzx : z ≠ x := Tri.ne_of_mem_dirEdges hd h3
  rw [hs]
  split_ifs with hz
  · have hzy : (z, y) ∈ dirEdges N.faces := N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hF h2)
    obtain ⟨z', -, -, g3, hs'⟩ := N.ringSucc_spec hz hy hzy
    rw [hs']
    split_ifs
    · intro he
      have hzx' : z' = x := (Prod.mk.inj he).1
      rw [hzx'] at g3
      exact N.not_two_cycle hl (N.mem_linkOf_of_face (N.faceOf_spec hzy).1 g3 (N.faceOf_spec hzy).2)
    · intro he
      exact hzx (Prod.mk.inj he).1
  · have hxz : (x, z) ∈ dirEdges N.faces := N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hF h3)
    obtain ⟨z', hl', -, -, hs'⟩ := N.ringSucc_spec hx hz hxz
    rw [hs']
    split_ifs
    · intro he
      exact hyz (Prod.mk.inj he).2.symm
    · intro he
      have hzy' : z' = y := (Prod.mk.inj he).2
      rw [hzy'] at hl'
      exact N.not_two_cycle hl hl'

/-- `ringSucc` is injective on cut edges. -/
theorem ringSucc_inj {X : Finset (Fin n)} {c c' : Fin n × Fin n} (hc : c ∈ N.cutList X)
    (hc' : c' ∈ N.cutList X) (h : N.ringSucc X c = N.ringSucc X c') : c = c' := by
  have hsw : ∀ {x y : Fin n}, (x, y) ∈ N.cutList X →
      ((N.ringSucc X (x, y)).2, (N.ringSucc X (x, y)).1) ∈ (N.faceOf x y).dirEdges := by
    intro x y hxy
    obtain ⟨hx, hy, hd⟩ := N.mem_cutList.mp hxy
    obtain ⟨z, -, h2, h3, hs⟩ := N.ringSucc_spec hx hy hd
    rw [hs]
    split_ifs
    · exact h2
    · exact h3
  obtain ⟨x, y⟩ := c
  obtain ⟨x', y'⟩ := c'
  obtain ⟨hx, hy, hd⟩ := N.mem_cutList.mp hc
  obtain ⟨hx', hy', hd'⟩ := N.mem_cutList.mp hc'
  have hF := N.faceOf_spec hd
  have hF' := N.faceOf_spec hd'
  have heq : N.faceOf x y = N.faceOf x' y' :=
    N.face_unique hF.1 hF'.1 (hsw hc) (by rw [h]; exact hsw hc')
  rw [← heq] at hF'
  exact Tri.out_edge_unique hF.2 hF'.2 hx hy hx' hy'

/-- A function on directed edges that is symmetric and adds to `0` around every face is a cocycle. -/
theorem inc2T_mulVec_eq_zero (g : Fin n × Fin n → ZMod 2) (hsym : ∀ p q, g (p, q) = g (q, p))
    (hface : ∀ f ∈ N.faces, (f.dirEdges.map g).sum = 0) :
    N.inc2ᵀ *ᵥ (fun u : N.UEdge => g u.1) = 0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
  rw [N.sum_inc2_mul i g]
  have hmm : ∀ d : Fin n × Fin n, g (min d.1 d.2, max d.1 d.2) = g d := by
    rintro ⟨a, b⟩
    show g (min a b, max a b) = g (a, b)
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab, max_eq_right hab]
    · rw [min_eq_right hab, max_eq_left hab]
      exact hsym b a
  simp only [hmm]
  exact hface _ (List.getElem_mem _)

/-- If `g` is symmetric and is, on the edges of the net, the cut of `W`, then `g (u, w) = 0` exactly when `u` and `w`
are on the same side of `W`. -/
theorem cut_zero_iff {g : Fin n × Fin n → ZMod 2} (hsym : ∀ p q, g (p, q) = g (q, p)) {W : Finset (Fin n)}
    (hW : ∀ e : N.UEdge, g e.1 = if (e.1.1 ∈ W) ≠ (e.1.2 ∈ W) then 1 else 0) {u w : Fin n}
    (h : (u, w) ∈ dirEdges N.faces) : g (u, w) = 0 ↔ (u ∈ W ↔ w ∈ W) := by
  have he := hW (N.edgeOfDir h)
  rcases N.edgeOfDir_ends h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [show (N.edgeOfDir h).1 = (u, w) from Prod.ext h1 h2] at he
    rw [he]
    by_cases hu : u ∈ W <;> by_cases hw : w ∈ W <;> simp [hu, hw]
  · rw [show (N.edgeOfDir h).1 = (w, u) from Prod.ext h1 h2, ← hsym] at he
    rw [he]
    by_cases hu : u ∈ W <;> by_cases hw : w ∈ W <;> simp [hu, hw]

/-- For a good set `X`, iterating `ringSucc` from one cut edge reaches every cut edge. -/
theorem ring_reach {X : Finset (Fin n)} (hX : N.Good X) {e₀ : Fin n × Fin n} (he₀ : e₀ ∈ N.cutList X) :
    ∀ b ∈ N.cutList X, ∃ k, (N.ringSucc X)^[k] e₀ = b := by
  classical
  obtain ⟨x₀, y₀⟩ := e₀
  have hiter : ∀ k, (N.ringSucc X)^[k] (x₀, y₀) ∈ N.cutList X := by
    intro k
    induction k with
    | zero => exact he₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact N.ringSucc_mem ih
  obtain ⟨q, hq⟩ := exists_iterate_eq_self (fun a ha => N.ringSucc_mem ha)
    (fun a ha b hb h => N.ringSucc_inj ha hb h) he₀
  -- `χ`: the indicator of the orbit of `(x₀, y₀)`
  obtain ⟨χ, hχ⟩ : ∃ χ : Fin n × Fin n → ZMod 2,
      ∀ d, χ d = if ∃ k, (N.ringSucc X)^[k] (x₀, y₀) = d then 1 else 0 := ⟨_, fun _ => rfl⟩
  have hχS : ∀ d, χ d ≠ 0 → d ∈ N.cutList X := by
    intro d hd
    rw [hχ] at hd
    split_ifs at hd with h
    · obtain ⟨k, rfl⟩ := h
      exact hiter k
    · exact (hd rfl).elim
  have hχ1 : ∀ u w, u ∉ X → χ (u, w) = 0 := by
    intro u w hu
    by_contra h
    exact hu (N.mem_cutList.mp (hχS _ h)).1
  have hχ2 : ∀ u w, w ∈ X → χ (u, w) = 0 := by
    intro u w hw
    by_contra h
    exact (N.mem_cutList.mp (hχS _ h)).2.1 hw
  have hcl : ∀ d ∈ N.cutList X, χ (N.ringSucc X d) = χ d := by
    intro d hd
    rw [hχ, hχ]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨k, hk⟩
      refine ⟨k + q, N.ringSucc_inj (hiter _) hd ?_⟩
      have h1 : (N.ringSucc X)^[k + q + 1] (x₀, y₀) = N.ringSucc X ((N.ringSucc X)^[k + q] (x₀, y₀)) :=
        Function.iterate_succ_apply' _ _ _
      rw [← h1, show k + q + 1 = k + (q + 1) by omega, Function.iterate_add_apply, hq, hk]
    · rintro ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply', hk]
  -- `g`: the symmetrised indicator, a cocycle
  obtain ⟨g, hg⟩ : ∃ g : Fin n × Fin n → ZMod 2, ∀ p, g p = χ p + χ p.swap := ⟨_, fun _ => rfl⟩
  have hsym : ∀ p q, g (p, q) = g (q, p) := by
    intro p q
    simp only [hg, Prod.swap_prod_mk]
    exact add_comm _ _
  have hg0 : ∀ u w, (u ∈ X ↔ w ∈ X) → g (u, w) = 0 := by
    intro u w h
    rw [hg, Prod.swap_prod_mk]
    by_cases hu : u ∈ X
    · rw [hχ2 u w (h.mp hu), hχ2 w u hu, add_zero]
    · rw [hχ1 u w hu, hχ1 w u (fun hw => hu (h.mpr hw)), add_zero]
  have hrot : ∀ F ∈ N.faces, ∀ x y z, (x, y) ∈ F.dirEdges → (y, z) ∈ F.dirEdges → x ∈ X → y ∉ X →
      g (x, y) + g (y, z) + g (z, x) = 0 := by
    intro F hF x y z h1 h2 hx hy
    have hc := hcl _ (N.mem_cutList.mpr ⟨hx, hy, N.mem_dirEdges_of_mem_face hF h1⟩)
    rw [N.ringSucc_eq_of hF hx hy h1 h2] at hc
    simp only [hg, Prod.swap_prod_mk]
    by_cases hz : z ∈ X
    · rw [if_pos hz] at hc
      rw [hχ2 y x hx, hχ1 y z hy, hχ2 z x hx, hχ2 x z hz, hc]
      simp only [add_zero, zero_add]
      exact zmod_two_add_self _
    · rw [if_neg hz] at hc
      rw [hχ2 y x hx, hχ1 y z hy, hχ1 z y hz, hχ1 z x hz, hc]
      simp only [add_zero, zero_add]
      exact zmod_two_add_self _
  have hface : ∀ F ∈ N.faces, (F.dirEdges.map g).sum = 0 := by
    intro F hF
    obtain ⟨a, b, c⟩ := F
    have m1 : (a, b) ∈ Tri.dirEdges (a, b, c) := by simp [Tri.dirEdges]
    have m2 : (b, c) ∈ Tri.dirEdges (a, b, c) := by simp [Tri.dirEdges]
    have m3 : (c, a) ∈ Tri.dirEdges (a, b, c) := by simp [Tri.dirEdges]
    simp only [Tri.dirEdges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> by_cases hc : c ∈ X
    · simp [hg0 a b (iff_of_true ha hb), hg0 b c (iff_of_true hb hc), hg0 c a (iff_of_true hc ha)]
    · exact (zmod_two_sum_rot (hrot _ hF b c a m2 m3 hb hc)).2.2
    · exact (zmod_two_sum_rot (hrot _ hF a b c m1 m2 ha hb)).1
    · exact (zmod_two_sum_rot (hrot _ hF a b c m1 m2 ha hb)).1
    · exact (zmod_two_sum_rot (hrot _ hF c a b m3 m1 hc ha)).2.1
    · exact (zmod_two_sum_rot (hrot _ hF b c a m2 m3 hb hc)).2.2
    · exact (zmod_two_sum_rot (hrot _ hF c a b m3 m1 hc ha)).2.1
    · simp [hg0 a b (iff_of_false ha hb), hg0 b c (iff_of_false hb hc), hg0 c a (iff_of_false hc ha)]
  -- so `g` is the cut of some `W`; `W` is constant on `X` and on its complement
  obtain ⟨W, hW⟩ := N.cocycle_eq_cut (fun u => g u.1) (N.inc2T_mulVec_eq_zero g hsym hface)
  have hgW : ∀ {u w : Fin n}, (u, w) ∈ dirEdges N.faces → (g (u, w) = 0 ↔ (u ∈ W ↔ w ∈ W)) :=
    fun h => N.cut_zero_iff hsym hW h
  obtain ⟨hx₀, hy₀, hd₀⟩ := N.mem_cutList.mp he₀
  have hWX : ∀ v ∈ X, (v ∈ W ↔ x₀ ∈ W) := by
    intro v hv
    have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).mp
      (hX.2.2.1.preconnected ⟨x₀, Finset.mem_coe.mpr hx₀⟩ ⟨v, Finset.mem_coe.mpr hv⟩)
    refine reflTransGen_closed (s := fun c : ↥(X : Set (Fin n)) => (c.val ∈ W ↔ x₀ ∈ W)) ?_ hr Iff.rfl
    intro a b hab ha
    have hadj : N.graph.Adj a.val b.val := hab
    have h0 := hg0 a.val b.val (iff_of_true (Finset.mem_coe.mp a.2) (Finset.mem_coe.mp b.2))
    exact ((hgW (N.mem_dirEdges_of_adj hadj)).mp h0).symm.trans ha
  have hWXc : ∀ v, v ∉ X → (v ∈ W ↔ y₀ ∈ W) := by
    intro v hv
    have hy₀' : y₀ ∈ (X : Set (Fin n))ᶜ := by simpa using hy₀
    have hv' : v ∈ (X : Set (Fin n))ᶜ := by simpa using hv
    have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hX.2.2.2.preconnected ⟨y₀, hy₀'⟩ ⟨v, hv'⟩)
    refine reflTransGen_closed (s := fun c : ↥((X : Set (Fin n))ᶜ) => (c.val ∈ W ↔ y₀ ∈ W)) ?_ hr Iff.rfl
    intro a b hab ha
    have hadj : N.graph.Adj a.val b.val := hab
    have ha' : a.val ∉ X := fun h => a.2 (Finset.mem_coe.mpr h)
    have hb' : b.val ∉ X := fun h => b.2 (Finset.mem_coe.mpr h)
    have h0 := hg0 a.val b.val (iff_of_false ha' hb')
    exact ((hgW (N.mem_dirEdges_of_adj hadj)).mp h0).symm.trans ha
  -- `W` separates `x₀` from `y₀`, hence every cut edge is in the orbit
  have hχ₀ : χ (x₀, y₀) = 1 := by
    rw [hχ]
    exact if_pos ⟨0, rfl⟩
  have hg₀ : g (x₀, y₀) ≠ 0 := by
    rw [hg, Prod.swap_prod_mk, hχ2 y₀ x₀ hx₀, add_zero, hχ₀]
    exact one_ne_zero
  have hW₀ : ¬(x₀ ∈ W ↔ y₀ ∈ W) := fun h => hg₀ ((hgW hd₀).mpr h)
  intro b hb
  obtain ⟨x, y⟩ := b
  obtain ⟨hx, hy, hd⟩ := N.mem_cutList.mp hb
  have hgb : g (x, y) ≠ 0 := fun h0 =>
    hW₀ (((hWX x hx).symm.trans ((hgW hd).mp h0)).trans (hWXc y hy))
  rw [hg, Prod.swap_prod_mk, hχ2 y x hx, add_zero, hχ] at hgb
  by_contra hne
  exact hgb (if_neg hne)

/-- N10: the ring of a good set is one cycle through all its cut edges, of length at least 3. -/
theorem ring_cycle {X : Finset (Fin n)} (hX : N.Good X) :
    (N.ring X).Perm (N.cutList X) ∧ 3 ≤ (N.ring X).length ∧
      ∀ (i : ℕ) (hi : i < (N.ring X).length),
        N.ringSucc X (N.ring X)[i] = (N.ring X)[(i + 1) % (N.ring X).length]'(Nat.mod_lt _ (by omega)) := by
  obtain ⟨e₀, rest, hS⟩ := List.exists_cons_of_ne_nil (N.cutList_ne_nil hX)
  have he₀ : e₀ ∈ N.cutList X := by simp [hS]
  have hiter : ∀ k, (N.ringSucc X)^[k] e₀ ∈ N.cutList X := by
    intro k
    induction k with
    | zero => exact he₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact N.ringSucc_mem ih
  obtain ⟨q, hq⟩ := exists_iterate_eq_self (fun a ha => N.ringSucc_mem ha)
    (fun a ha b hb h => N.ringSucc_inj ha hb h) he₀
  have hreach : ∀ a ∈ N.cutList X, ∀ b ∈ N.cutList X, ∃ k, (N.ringSucc X)^[k] a = b := by
    intro a ha b hb
    obtain ⟨i, hi⟩ := N.ring_reach hX he₀ a ha
    obtain ⟨j, hj⟩ := N.ring_reach hX he₀ b hb
    refine ⟨j + q * i, ?_⟩
    have hp : (N.ringSucc X)^[(q + 1) * i] e₀ = e₀ := Function.IsPeriodicPt.mul_const hq i
    rw [← hi, ← Function.iterate_add_apply, show j + q * i + i = j + (q + 1) * i by ring,
      Function.iterate_add_apply, hp, hj]
  obtain ⟨hper, hinj, hcover⟩ :=
    orbit_spec (N.cutList_nodup X) he₀ (fun a ha => N.ringSucc_mem ha) hreach
  have hring : N.ring X = (List.range (N.cutList X).length).map fun i => (N.ringSucc X)^[i] e₀ := by
    simp only [Net.ring, hS]
  suffices key : ∀ R : List (Fin n × Fin n),
      R = (List.range (N.cutList X).length).map (fun i => (N.ringSucc X)^[i] e₀) →
      R.Perm (N.cutList X) ∧ 3 ≤ R.length ∧
        ∀ (i : ℕ) (hi : i < R.length), N.ringSucc X R[i] = R[(i + 1) % R.length]'(Nat.mod_lt _ (by omega)) by
    exact key _ hring
  rintro R rfl
  refine ⟨?_, ?_, ?_⟩
  · have hnd : ((List.range (N.cutList X).length).map fun i => (N.ringSucc X)^[i] e₀).Nodup :=
      List.Nodup.map_on (fun i hi j hj h => hinj (List.mem_range.mp hi) (List.mem_range.mp hj) h)
        List.nodup_range
    rw [List.perm_ext_iff_of_nodup hnd (N.cutList_nodup X)]
    intro a
    constructor
    · intro ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      exact hiter i
    · intro ha
      obtain ⟨i, hi, rfl⟩ := hcover a ha
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  · rw [List.length_map, List.length_range]
    have h0 : (N.cutList X).length ≠ 0 := by simp [hS]
    have h1 : (N.cutList X).length ≠ 1 := by
      intro h
      rw [h] at hper
      exact N.ringSucc_ne he₀ hper
    have h2 : (N.cutList X).length ≠ 2 := by
      intro h
      rw [h] at hper
      exact N.ringSucc_ringSucc_ne he₀ hper
    omega
  · intro i hi
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    rw [← Function.iterate_succ_apply' (N.ringSucc X) i e₀]
    exact (Function.IsPeriodicPt.iterate_mod_apply hper (i + 1)).symm

/-! ## Neighbours in and out of a good set -/

/-- `inc1` of the edge of `u → w` is `u + w`. -/
theorem inc1_mulVec_single {u w : Fin n} (h : (u, w) ∈ dirEdges N.faces) :
    N.inc1 *ᵥ Pi.single (N.edgeOfDir h) 1 = Pi.single u 1 + Pi.single w 1 := by
  rw [Matrix.mulVec_single_one]
  funext v
  change N.inc1 v (N.edgeOfDir h) = _
  have hne := N.dirEdge_ne h
  simp only [inc1, Pi.add_apply, Pi.single_apply, N.mem_ends_edgeOfDir h v]
  by_cases hu : v = u
  · have hw : ¬v = w := fun hw => hne (hu.symm.trans hw)
    rw [if_pos (Or.inl hu), if_pos hu, if_neg hw, add_zero]
  · by_cases hw : v = w
    · rw [if_pos (Or.inr hw), if_neg hu, if_pos hw, zero_add]
    · rw [if_neg (not_or.mpr ⟨hu, hw⟩), if_neg hu, if_neg hw, add_zero]

/-- If `X` is connected, any two of its vertices `a`, `b` bound an edge vector supported in `X`: `inc1 z = a + b`. -/
theorem exists_path_vec {X : Finset (Fin n)} (hX : (N.graph.induce (X : Set (Fin n))).Connected) {a b : Fin n}
    (ha : a ∈ X) (hb : b ∈ X) :
    ∃ z : N.UEdge → ZMod 2, (∀ e, z e ≠ 0 → e.1.1 ∈ X ∧ e.1.2 ∈ X) ∧
      N.inc1 *ᵥ z = Pi.single a 1 + Pi.single b 1 := by
  have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).mp
    (hX.preconnected ⟨a, Finset.mem_coe.mpr ha⟩ ⟨b, Finset.mem_coe.mpr hb⟩)
  suffices key : ∀ c : ↥(X : Set (Fin n)),
      Relation.ReflTransGen (N.graph.induce (X : Set (Fin n))).Adj ⟨a, Finset.mem_coe.mpr ha⟩ c →
      ∃ z : N.UEdge → ZMod 2, (∀ e, z e ≠ 0 → e.1.1 ∈ X ∧ e.1.2 ∈ X) ∧
        N.inc1 *ᵥ z = Pi.single a 1 + Pi.single c.val 1 by
    exact key _ hr
  intro c hc
  induction hc with
  | refl =>
    refine ⟨0, fun e he => (he rfl).elim, ?_⟩
    rw [Matrix.mulVec_zero]
    funext v
    simp only [Pi.zero_apply, Pi.add_apply]
    exact (zmod_two_add_self _).symm
  | @tail c d _ hcd ih =>
    obtain ⟨z, hz, hz'⟩ := ih
    have hadj : N.graph.Adj c.val d.val := hcd
    have hdir := N.mem_dirEdges_of_adj hadj
    refine ⟨z + Pi.single (N.edgeOfDir hdir) 1, fun e he => ?_, ?_⟩
    · by_cases hee : e = N.edgeOfDir hdir
      · rw [hee]
        have hc' : c.val ∈ X := Finset.mem_coe.mp c.2
        have hd' : d.val ∈ X := Finset.mem_coe.mp d.2
        rcases N.edgeOfDir_ends hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
        · exact ⟨hc', hd'⟩
        · exact ⟨hd', hc'⟩
      · apply hz e
        simpa [Pi.single_apply, hee] using he
    · rw [Matrix.mulVec_add, hz', N.inc1_mulVec_single hdir]
      funext v
      simp only [Pi.add_apply]
      exact zmod_two_add_add_cancel _ _ _

/-- Membership in the set of faces where `A` is `1`. -/
theorem mem_faceSet (A : Fin N.faces.length → ZMod 2) (k : Fin N.faces.length) :
    N.faces[k] ∈ (Finset.univ.filter fun i => A i = 1).image (fun i : Fin N.faces.length => N.faces[i]) ↔
      A k = 1 := by
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, he⟩
    rw [← N.face_index_inj he]
    exact hi
  · intro hk
    exact ⟨k, hk, rfl⟩

/-- With `A'` the set of faces where `A` is `1`, the edge `{u, y}` is on the boundary of `A'` iff `inc2 A` is `1`
on it. -/
theorem bdryOn_eq (A' : Finset (Tri n)) (A : Fin N.faces.length → ZMod 2) (hA' : ∀ k, N.faces[k] ∈ A' ↔ A k = 1)
    {u y : Fin n} (h : (u, y) ∈ dirEdges N.faces) :
    N.bdryOn A' u y = decide ((N.inc2 *ᵥ A) (N.edgeOfDir h) = 1) := by
  have hyu : (y, u) ∈ dirEdges N.faces := N.dirEdges_symm _ h
  obtain ⟨i, hi⟩ := N.exists_face_index (N.faceOf_spec h).1
  obtain ⟨j, hj⟩ := N.exists_face_index (N.faceOf_spec hyu).1
  rw [N.inc2_mulVec_edgeOfDir h A hi hj]
  unfold bdryOn
  rw [← hi, ← hj]
  simp only [hA' i, hA' j]
  generalize A i = p
  generalize A j = q
  revert p q
  decide

/-- If no spoke at a vertex of `Y` is on the boundary of `A` and `Y` is connected, the faces at the vertices of `Y`
all lie on one side of `A`. -/
theorem side_walk (A : Finset (Tri n)) {Y : Set (Fin n)} (hY : (N.graph.induce Y).Connected)
    (hb : ∀ v ∈ Y, ∀ z, (v, z) ∈ dirEdges N.faces → N.bdryOn A v z = false) {u v : Fin n} (hu : u ∈ Y)
    (hv : v ∈ Y) {f g : Tri n} (hf : f ∈ N.faces) (hg : g ∈ N.faces) (huf : u ∈ f.verts) (hvg : v ∈ g.verts) :
    f ∈ A ↔ g ∈ A := by
  have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hY.preconnected ⟨u, hu⟩ ⟨v, hv⟩)
  refine reflTransGen_closed (s := fun c : ↥Y => ∀ g ∈ N.faces, c.val ∈ g.verts → (f ∈ A ↔ g ∈ A)) ?_ hr
    (fun g' hg' hug' => N.side_const A (hb u hu) hf hg' huf hug') g hg hvg
  intro c d hcd hc g' hg' hdg'
  have hadj : N.graph.Adj c.val d.val := hcd
  obtain ⟨hF, hF'⟩ := N.faceOf_spec (N.mem_dirEdges_of_adj hadj)
  exact (hc _ hF (Tri.mem_verts_of_mem_dirEdges hF').1).trans
    (N.side_const A (hb d.val d.2) hF hg' (Tri.mem_verts_of_mem_dirEdges hF').2 hdg')

/-- If the spokes at `w` on the boundary of `A` are those to `a₁` and `a₂`, the face of `w → y` lies on the side of
`A` of the face where the count around `w` starts iff the positions of `a₁` and `a₂` are both or neither in
`[1, nbrPos w y]`. -/
theorem side_around (A : Finset (Tri n)) {w a₁ a₂ : Fin n} (h₁ : (w, a₁) ∈ dirEdges N.faces)
    (h₂ : (w, a₂) ∈ dirEdges N.faces) (hne : a₁ ≠ a₂)
    (hb : ∀ y, (w, y) ∈ dirEdges N.faces → N.bdryOn A w y = decide (y = a₁ ∨ y = a₂)) {y : Fin n}
    (hy : (w, y) ∈ dirEdges N.faces) :
    (N.faceOf w y ∈ A ↔ N.faceOf w (((linkOf N.faces w).head?.map Prod.fst).getD w) ∈ A) ↔
      ((1 ≤ N.nbrPos w a₁ ∧ N.nbrPos w a₁ ≤ N.nbrPos w y) ↔
        (1 ≤ N.nbrPos w a₂ ∧ N.nbrPos w a₂ ≤ N.nbrPos w y)) := by
  have hpne : N.nbrPos w a₁ ≠ N.nbrPos w a₂ := fun h => hne (N.nbrPos_inj h₁ h₂ h)
  have key : ∀ j, j < (linkOf N.faces w).length →
      ((N.faceOf w ((N.succAt w)^[j] (((linkOf N.faces w).head?.map Prod.fst).getD w)) ∈ A ↔
          N.faceOf w (((linkOf N.faces w).head?.map Prod.fst).getD w) ∈ A) ↔
        ((1 ≤ N.nbrPos w a₁ ∧ N.nbrPos w a₁ ≤ j) ↔ (1 ≤ N.nbrPos w a₂ ∧ N.nbrPos w a₂ ≤ j))) := by
    intro j
    induction j with
    | zero => exact fun _ => iff_of_true Iff.rfl (by omega)
    | succ j ih =>
      intro hj
      have hxj := N.mem_linkSupport_iff.mp (N.iterate_mem_linkSupport w j)
      have hxj1 := N.mem_linkSupport_iff.mp (N.iterate_mem_linkSupport w (j + 1))
      have e : (N.succAt w)^[j + 1] (((linkOf N.faces w).head?.map Prod.fst).getD w) =
          N.succAt w ((N.succAt w)^[j] (((linkOf N.faces w).head?.map Prod.fst).getD w)) :=
        Function.iterate_succ_apply' _ _ _
      have hR : ((N.succAt w)^[j + 1] (((linkOf N.faces w).head?.map Prod.fst).getD w) = a₁ ∨
            (N.succAt w)^[j + 1] (((linkOf N.faces w).head?.map Prod.fst).getD w) = a₂) ↔
          (j + 1 = N.nbrPos w a₁ ∨ j + 1 = N.nbrPos w a₂) := by
        constructor
        · rintro (h | h)
          · exact Or.inl (N.nbrPos_eq hj h).symm
          · exact Or.inr (N.nbrPos_eq hj h).symm
        · rintro (h | h)
          · left
            rw [h]
            exact (N.nbrPos_spec (N.mem_linkSupport_iff.mpr h₁)).2
          · right
            rw [h]
            exact (N.nbrPos_spec (N.mem_linkSupport_iff.mpr h₂)).2
      have hst := N.side_step A hxj
      rw [← e, hb _ hxj1, decide_eq_bne_decide, hR] at hst
      exact parity_step hst (ih (by omega)) (num_step hpne j)
  obtain ⟨hlt, hit⟩ := N.nbrPos_spec (N.mem_linkSupport_iff.mpr hy)
  have h := key _ hlt
  rwa [hit] at h

/-- N11: if `X` and `X + w` are good, the neighbours of `w` in `X` and those outside do not interleave around `w`. -/
theorem link_cut_interval {X : Finset (Fin n)} {w : Fin n} (hX : N.Good X) (hXw : N.Good (insert w X))
    (hw : w ∉ X) {a₁ a₂ b₁ b₂ : Fin n} (ha₁ : a₁ ∈ X) (ha₂ : a₂ ∈ X) (hb₁ : b₁ ∉ X) (hb₂ : b₂ ∉ X)
    (h₁ : (w, a₁) ∈ dirEdges N.faces) (h₂ : (w, a₂) ∈ dirEdges N.faces) (h₃ : (w, b₁) ∈ dirEdges N.faces)
    (h₄ : (w, b₂) ∈ dirEdges N.faces) :
    ¬ Interleave (N.nbrPos w a₁) (N.nbrPos w a₂) (N.nbrPos w b₁) (N.nbrPos w b₂) := by
  by_cases ha : a₁ = a₂
  · subst ha
    unfold Interleave
    omega
  intro hI
  -- a walk from `a₁` to `a₂` in `X`, closed through `w`, bounds a face set `A'`
  obtain ⟨z, hzX, hz⟩ := N.exists_path_vec hX.2.2.1 ha₁ ha₂
  obtain ⟨Z, hZ⟩ : ∃ Z : N.UEdge → ZMod 2, Z = z + Pi.single (N.edgeOfDir h₁) 1 + Pi.single (N.edgeOfDir h₂) 1 :=
    ⟨_, rfl⟩
  have hZ0 : N.inc1 *ᵥ Z = 0 := by
    rw [hZ, Matrix.mulVec_add, Matrix.mulVec_add, hz, N.inc1_mulVec_single h₁, N.inc1_mulVec_single h₂]
    funext v
    simp only [Pi.add_apply, Pi.zero_apply]
    exact zmod_two_closed_walk _ _ _
  have hmem : Z ∈ LinearMap.range N.inc2.mulVecLin := by
    rw [N.range_inc2, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hZ0
  obtain ⟨A, hA⟩ := LinearMap.mem_range.mp hmem
  rw [Matrix.mulVecLin_apply] at hA
  obtain ⟨A', hA'⟩ : ∃ A' : Finset (Tri n), ∀ k, N.faces[k] ∈ A' ↔ A k = 1 := ⟨_, N.mem_faceSet A⟩
  have hzero : ∀ {u y : Fin n} (h : (u, y) ∈ dirEdges N.faces), u ∉ X → z (N.edgeOfDir h) = 0 := by
    intro u y h hu
    by_contra hne
    have hz2 := hzX _ hne
    rcases N.edgeOfDir_ends h with ⟨h1, -⟩ | ⟨-, h2⟩
    · rw [h1] at hz2
      exact hu hz2.1
    · rw [h2] at hz2
      exact hu hz2.2
  have hwa₁ : w ≠ a₁ := N.dirEdge_ne h₁
  have hwa₂ : w ≠ a₂ := N.dirEdge_ne h₂
  -- around `w`, the boundary of `A'` meets the spokes to `a₁` and `a₂` only
  have hbw : ∀ y, (w, y) ∈ dirEdges N.faces → N.bdryOn A' w y = decide (y = a₁ ∨ y = a₂) := by
    intro y hy
    rw [N.bdryOn_eq A' A hA' hy, hA, hZ]
    simp only [Pi.add_apply, Pi.single_apply, N.edgeOfDir_eq_iff hy h₁, N.edgeOfDir_eq_iff hy h₂, hzero hy hw]
    by_cases hy1 : y = a₁
    · simp [hy1, ha, hwa₁, hwa₂]
    · by_cases hy2 : y = a₂
      · simp [hy2, Ne.symm ha, hwa₁, hwa₂]
      · simp [hy1, hy2, hwa₁, hwa₂]
  -- outside `X + w`, it meets no spoke
  have hbv : ∀ v, v ≠ w → v ∉ X → ∀ y, (v, y) ∈ dirEdges N.faces → N.bdryOn A' v y = false := by
    intro v hvw hvX y hy
    have hva₁ : v ≠ a₁ := fun h => hvX (h ▸ ha₁)
    have hva₂ : v ≠ a₂ := fun h => hvX (h ▸ ha₂)
    rw [N.bdryOn_eq A' A hA' hy, hA, hZ]
    simp [N.edgeOfDir_eq_iff hy h₁, N.edgeOfDir_eq_iff hy h₂, hzero hy hvX, hvw, hva₁, hva₂]
  have hside : N.faceOf w b₁ ∈ A' ↔ N.faceOf w b₂ ∈ A' := by
    have hb₁' : b₁ ∈ ((insert w X : Finset (Fin n)) : Set (Fin n))ᶜ := by
      simp [hb₁, (N.dirEdge_ne h₃).symm]
    have hb₂' : b₂ ∈ ((insert w X : Finset (Fin n)) : Set (Fin n))ᶜ := by
      simp [hb₂, (N.dirEdge_ne h₄).symm]
    refine N.side_walk A' hXw.2.2.2 ?_ hb₁' hb₂' (N.faceOf_spec h₃).1 (N.faceOf_spec h₄).1
      (Tri.mem_verts_of_mem_dirEdges (N.faceOf_spec h₃).2).2 (Tri.mem_verts_of_mem_dirEdges (N.faceOf_spec h₄).2).2
    intro v hv y hy
    have hv' : ¬v = w ∧ v ∉ X := by simpa using hv
    exact hbv v hv'.1 hv'.2 y hy
  have hs₁ := N.side_around A' h₁ h₂ ha hbw h₃
  have hs₂ := N.side_around A' h₁ h₂ ha hbw h₄
  have hp : ∀ {x y : Fin n}, (w, x) ∈ dirEdges N.faces → (w, y) ∈ dirEdges N.faces → x ∈ X → y ∉ X →
      N.nbrPos w y ≠ N.nbrPos w x := by
    intro x y hx hy hxX hyX heq
    have hxy : y = x := N.nbrPos_inj hy hx heq
    rw [hxy] at hyX
    exact hyX hxX
  exact interleave_parity (hp h₁ h₃ ha₁ hb₁) (hp h₂ h₃ ha₂ hb₁) (hp h₁ h₄ ha₁ hb₂) (hp h₂ h₄ ha₂ hb₂) hI
    ((hs₁.symm.trans (iff_congr hside Iff.rfl)).trans hs₂)

end Net

end Chambers
