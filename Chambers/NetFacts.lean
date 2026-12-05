import Chambers.NoRetreat
import Chambers.Orders

/-!
# Net facts

Facts read off the fields of a net. Every directed edge lies in exactly one face, and the two faces of an edge differ
(N1). Around a vertex `v`, `succAt v` runs through the neighbours of `v` in one cycle, and `nbrPos v` numbers them
along it (N2). Two faces on the same three vertices are equal (N3). The faces are connected through shared edges (N4).
There are three directed edges per face, `F = 2n − 4`, and `n ≥ 4` (N5).
-/

namespace Chambers

variable {n : ℕ}

/-! ## Faces and links -/

namespace Tri

/-- The ends of a directed edge of a face are vertices of the face. -/
theorem mem_verts_of_mem_dirEdges {f : Tri n} {u w : Fin n} (h : (u, w) ∈ f.dirEdges) :
    u ∈ f.verts ∧ w ∈ f.verts := by
  obtain ⟨a, b, c⟩ := f
  simp only [dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  simp only [verts, Finset.mem_insert, Finset.mem_singleton]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Every vertex of a face is the start of one of its directed edges. -/
theorem exists_mem_dirEdges_of_mem_verts {f : Tri n} {v : Fin n} (h : v ∈ f.verts) : ∃ x, (v, x) ∈ f.dirEdges := by
  obtain ⟨a, b, c⟩ := f
  simp only [verts, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨b, by simp [dirEdges]⟩
  · exact ⟨c, by simp [dirEdges]⟩
  · exact ⟨a, by simp [dirEdges]⟩

/-- A face with three distinct vertices does not run an edge both ways. -/
theorem not_mem_swap {f : Tri n} (hd : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) {u w : Fin n}
    (h1 : (u, w) ∈ f.dirEdges) (h2 : (w, u) ∈ f.dirEdges) : False := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨hab, hbc, hca⟩ := hd
  simp only [dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

end Tri

/-- A pair of the link of `v` comes from a face at `v`. -/
theorem mem_linkOf {faces : List (Tri n)} {v y z : Fin n} :
    (y, z) ∈ linkOf faces v ↔ ∃ f ∈ faces, Tri.linkAt v f = some (y, z) :=
  List.mem_filterMap

/-- If `(a, b)` is in a list of pairs, the lookup of `a` finds a pair `(a, b')` of the list. -/
theorem exists_lookup_of_mem {α β : Type*} [DecidableEq α] {l : List (α × β)} {a : α} {b : β} (h : (a, b) ∈ l) :
    ∃ b', l.lookup a = some b' ∧ (a, b') ∈ l := by
  cases hl : l.lookup a with
  | none =>
    rw [List.lookup_eq_none_iff] at hl
    exact absurd (hl _ h) (by simp)
  | some b' =>
    obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp hl
    exact ⟨b', rfl, by simp⟩

/-- The first entries of the pairs of the link of `v` are distinct, when each face has three distinct vertices and no
directed edge repeats. -/
theorem nodup_linkSupport {faces : List (Tri n)} (hd : ∀ f ∈ faces, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1)
    (hnd : (dirEdges faces).Nodup) (v : Fin n) : (linkSupport faces v).Nodup := by
  induction faces with
  | nil => simp [linkSupport, linkOf]
  | cons f fs ih =>
    have hnd' : (f.dirEdges ++ dirEdges fs).Nodup := by simpa [dirEdges] using hnd
    obtain ⟨-, hnd2, hdisj⟩ := List.nodup_append.mp hnd'
    have ih' := ih (fun g hg => hd g (List.mem_cons_of_mem _ hg)) hnd2
    cases hf : Tri.linkAt v f with
    | none => simpa [linkSupport, linkOf, hf] using ih'
    | some p =>
      obtain ⟨y, z⟩ := p
      have hlink : linkSupport (f :: fs) v = y :: linkSupport fs v := by
        simp [linkSupport, linkOf, hf]
      rw [hlink, List.nodup_cons]
      refine ⟨fun hy => ?_, ih'⟩
      obtain ⟨⟨y', z'⟩, hp, hy'⟩ := List.mem_map.mp hy
      simp only at hy'
      subst hy'
      obtain ⟨g, hg, hl⟩ := mem_linkOf.mp hp
      exact hdisj _ (Tri.linkAt_spec hf).1 _ (List.mem_flatMap.mpr ⟨g, hg, (Tri.linkAt_spec hl).1⟩) rfl

/-- If `f` maps a finite set `S` into itself and every point of `S` reaches every other by iterating `f`, then the
iterates of a point of `S` run through `S` once, in `|S|` steps, and return. -/
theorem orbit_spec {α : Type*} [DecidableEq α] {f : α → α} {S : List α} (hS : S.Nodup) {x₀ : α} (hx₀ : x₀ ∈ S)
    (hmaps : ∀ a ∈ S, f a ∈ S) (hreach : ∀ a ∈ S, ∀ b ∈ S, ∃ k, f^[k] a = b) :
    f^[S.length] x₀ = x₀ ∧ Set.InjOn (fun i => f^[i] x₀) (Set.Iio S.length) ∧
      ∀ y ∈ S, ∃ i < S.length, f^[i] x₀ = y := by
  have hper : x₀ ∈ Function.periodicPts f := by
    obtain ⟨k, hk⟩ := hreach (f x₀) (hmaps x₀ hx₀) x₀ hx₀
    refine Function.mk_mem_periodicPts (Nat.succ_pos k) ?_
    show f^[k + 1] x₀ = x₀
    rw [Function.iterate_succ_apply]
    exact hk
  have hmpos : 0 < Function.minimalPeriod f x₀ := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hiter : ∀ k, f^[k] x₀ ∈ S := by
    intro k
    induction k with
    | zero => exact hx₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hmaps _ ih
  have hcover : ∀ y ∈ S, ∃ i < Function.minimalPeriod f x₀, f^[i] x₀ = y := by
    intro y hy
    obtain ⟨k, hk⟩ := hreach x₀ hx₀ y hy
    exact ⟨k % Function.minimalPeriod f x₀, Nat.mod_lt _ hmpos, by rw [Function.iterate_mod_minimalPeriod_eq, hk]⟩
  have hinj : Set.InjOn (fun i => f^[i] x₀) (Set.Iio (Function.minimalPeriod f x₀)) :=
    Function.iterate_injOn_Iio_minimalPeriod
  have hcard : Function.minimalPeriod f x₀ = S.length := by
    have h1 : S.toFinset = (Finset.range (Function.minimalPeriod f x₀)).image (fun i => f^[i] x₀) := by
      ext y
      simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hy
        obtain ⟨i, hi, rfl⟩ := hcover y hy
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, -, rfl⟩
        exact hiter i
    have h2 := Finset.card_image_of_injOn (s := Finset.range (Function.minimalPeriod f x₀))
      (f := fun i => f^[i] x₀) (by simpa using hinj)
    rw [← h1, List.toFinset_card_of_nodup hS, Finset.card_range] at h2
    exact h2.symm
  rw [← hcard]
  exact ⟨Function.iterate_minimalPeriod, hinj, hcover⟩

/-- `((p + 1) mod d + 1) mod d ≠ p` for `p < d` and `d ≥ 3`: two steps around a cycle of length at least 3 do not
return. -/
theorem mod_add_one_add_one_ne {p d : ℕ} (hp : p < d) (hd : 3 ≤ d) : ((p + 1) % d + 1) % d ≠ p := by
  rcases Nat.lt_or_ge (p + 1) d with h1 | h1
  · rw [Nat.mod_eq_of_lt h1]
    rcases Nat.lt_or_ge (p + 1 + 1) d with h2 | h2
    · rw [Nat.mod_eq_of_lt h2]
      omega
    · rw [show p + 1 + 1 = d by omega, Nat.mod_self]
      omega
  · rw [show p + 1 = d by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega : 0 + 1 < d)]
    omega

namespace Net

variable (N : Net n)

/-- The face containing the directed edge `u → w` (`(u, u, u)` if there is none). -/
def faceOf (u w : Fin n) : Tri n := (N.faces.find? fun f => decide ((u, w) ∈ f.dirEdges)).getD (u, u, u)

/-- A directed edge of a face of the net is a directed edge of the net. -/
theorem mem_dirEdges_of_mem_face {f : Tri n} (hf : f ∈ N.faces) {e : Fin n × Fin n} (he : e ∈ f.dirEdges) :
    e ∈ dirEdges N.faces :=
  List.mem_flatMap.mpr ⟨f, hf, he⟩

/-! ## N1 -/

/-- N1: `faceOf` is a face containing the edge. -/
theorem faceOf_spec {u w : Fin n} (h : (u, w) ∈ dirEdges N.faces) :
    N.faceOf u w ∈ N.faces ∧ (u, w) ∈ (N.faceOf u w).dirEdges := by
  obtain ⟨f, hf, hfe⟩ := List.mem_flatMap.mp h
  unfold faceOf
  cases hfind : N.faces.find? (fun f => decide ((u, w) ∈ f.dirEdges)) with
  | none =>
    rw [List.find?_eq_none] at hfind
    exact absurd (decide_eq_true hfe) (hfind f hf)
  | some g =>
    have hg := List.find?_some hfind
    rw [Option.getD_some]
    exact ⟨List.mem_of_find?_eq_some hfind, of_decide_eq_true hg⟩

/-- N1: a directed edge lies in one face. -/
theorem face_unique {f g : Tri n} (hf : f ∈ N.faces) (hg : g ∈ N.faces) {u w : Fin n}
    (hfu : (u, w) ∈ f.dirEdges) (hgu : (u, w) ∈ g.dirEdges) : f = g := by
  by_contra hne
  have hsymm : Symmetric (Function.onFun List.Disjoint (Tri.dirEdges (n := n))) := by
    intro a b h
    exact h.symm
  exact (List.nodup_flatMap.mp N.dirEdges_nodup).2.forall hsymm hf hg hne hfu hgu

/-- The face of a directed edge of a face is that face. -/
theorem faceOf_eq_of_mem {f : Tri n} (hf : f ∈ N.faces) {u w : Fin n} (h : (u, w) ∈ f.dirEdges) :
    N.faceOf u w = f :=
  N.face_unique (N.faceOf_spec (N.mem_dirEdges_of_mem_face hf h)).1 hf
    (N.faceOf_spec (N.mem_dirEdges_of_mem_face hf h)).2 h

/-- N1: the two faces of an edge differ. -/
theorem faceOf_ne_swap {u w : Fin n} (h : (u, w) ∈ dirEdges N.faces) : N.faceOf u w ≠ N.faceOf w u := by
  intro heq
  have h' := N.dirEdges_symm _ h
  obtain ⟨hf, hfu⟩ := N.faceOf_spec h
  have hfw := (N.faceOf_spec h').2
  rw [← heq] at hfw
  exact Tri.not_mem_swap (N.distinct _ hf) hfu hfw

/-! ## The link of a vertex -/

/-- A pair `(y, z)` of the link of `v` comes from a face with the edges `v → y → z → v`. -/
theorem exists_face_of_mem_linkOf {v y z : Fin n} (h : (y, z) ∈ linkOf N.faces v) :
    ∃ f ∈ N.faces, (v, y) ∈ f.dirEdges ∧ (y, z) ∈ f.dirEdges ∧ (z, v) ∈ f.dirEdges := by
  obtain ⟨f, hf, hl⟩ := mem_linkOf.mp h
  exact ⟨f, hf, Tri.linkAt_spec hl⟩

/-- `x` is a first entry of the link of `v` exactly when `v → x` is a directed edge. -/
theorem mem_linkSupport_iff {v x : Fin n} : x ∈ linkSupport N.faces v ↔ (v, x) ∈ dirEdges N.faces := by
  constructor
  · intro hx
    obtain ⟨⟨y, z⟩, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨f, hf, h1, -, -⟩ := N.exists_face_of_mem_linkOf hp
    exact N.mem_dirEdges_of_mem_face hf h1
  · intro h
    obtain ⟨f, hf, he⟩ := List.mem_flatMap.mp h
    exact mem_linkSupport_of_mem_dirEdges N.distinct hf he

/-- The first entries of the link of `v` are distinct. -/
theorem linkSupport_nodup (v : Fin n) : (linkSupport N.faces v).Nodup :=
  nodup_linkSupport N.distinct N.dirEdges_nodup v

/-- A pair of the link of `v` is determined by its first entry. -/
theorem linkOf_snd_unique {v y z z' : Fin n} (h : (y, z) ∈ linkOf N.faces v) (h' : (y, z') ∈ linkOf N.faces v) :
    z = z' := by
  obtain ⟨f, hf, hl⟩ := mem_linkOf.mp h
  obtain ⟨f', hf', hl'⟩ := mem_linkOf.mp h'
  have hff' : f = f' := N.face_unique hf hf' (Tri.linkAt_spec hl).1 (Tri.linkAt_spec hl').1
  subst hff'
  rw [hl] at hl'
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hl'
  exact hl'

/-- `succAt v` follows the link: `(x, succAt v x)` is a pair of the link of `v` for every first entry `x`. -/
theorem mem_linkOf_succAt {v x : Fin n} (hx : x ∈ linkSupport N.faces v) :
    (x, N.succAt v x) ∈ linkOf N.faces v := by
  obtain ⟨⟨y, z⟩, hp, rfl⟩ := List.mem_map.mp hx
  obtain ⟨z', hz', hmem⟩ := exists_lookup_of_mem hp
  unfold succAt
  rw [hz', Option.getD_some]
  exact hmem

/-- `succAt v y = z` for a pair `(y, z)` of the link of `v`. -/
theorem succAt_eq_of_mem {v y z : Fin n} (h : (y, z) ∈ linkOf N.faces v) : N.succAt v y = z :=
  N.linkOf_snd_unique (N.mem_linkOf_succAt (List.mem_map.mpr ⟨(y, z), h, rfl⟩)) h

/-- `succAt v` maps the first entries of the link of `v` to first entries. -/
theorem succAt_mem_linkSupport {v x : Fin n} (hx : x ∈ linkSupport N.faces v) :
    N.succAt v x ∈ linkSupport N.faces v := by
  obtain ⟨f, hf, -, -, h3⟩ := N.exists_face_of_mem_linkOf (N.mem_linkOf_succAt hx)
  exact N.mem_linkSupport_iff.mpr (N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hf h3))

/-- A path along the pairs of the link of `v` is an iterate of `succAt v`. -/
theorem exists_iterate_of_reflTransGen {v x y : Fin n} (h : Relation.ReflTransGen (LinkRel N.faces v) x y) :
    ∃ k, (N.succAt v)^[k] x = y := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk, N.succAt_eq_of_mem hbc]⟩

/-- The point `nbrPos` counts from, the first entry of the first pair of the link, is a first entry of the link. -/
theorem linkBase_mem (v : Fin n) :
    ((linkOf N.faces v).head?.map Prod.fst).getD v ∈ linkSupport N.faces v := by
  have h3 := (N.link v).1
  cases hL : linkOf N.faces v with
  | nil => rw [hL] at h3; simp at h3
  | cons p L => simp [linkSupport, hL]

/-- The iterates of `succAt v` from the first entry of the link run through the neighbours of `v` once, in
`deg v` steps, and return. -/
theorem link_orbit (v : Fin n) :
    (N.succAt v)^[(linkOf N.faces v).length] (((linkOf N.faces v).head?.map Prod.fst).getD v) =
        ((linkOf N.faces v).head?.map Prod.fst).getD v ∧
      Set.InjOn (fun i => (N.succAt v)^[i] (((linkOf N.faces v).head?.map Prod.fst).getD v))
        (Set.Iio (linkOf N.faces v).length) ∧
      ∀ y ∈ linkSupport N.faces v, ∃ i < (linkOf N.faces v).length,
        (N.succAt v)^[i] (((linkOf N.faces v).head?.map Prod.fst).getD v) = y := by
  have h := orbit_spec (N.linkSupport_nodup v) (N.linkBase_mem v) (fun a ha => N.succAt_mem_linkSupport ha)
    (fun a ha b hb => N.exists_iterate_of_reflTransGen ((N.link v).2 a ha b hb))
  simpa only [linkSupport, List.length_map] using h

/-- The iterates of `succAt v` from the first entry of the link stay among the first entries. -/
theorem iterate_mem_linkSupport (v : Fin n) (i : ℕ) :
    (N.succAt v)^[i] (((linkOf N.faces v).head?.map Prod.fst).getD v) ∈ linkSupport N.faces v := by
  induction i with
  | zero => exact N.linkBase_mem v
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact N.succAt_mem_linkSupport ih

/-- `nbrPos v w`, for a neighbour `w`, is below the degree and is a number of steps of `succAt v` from the first
entry of the link to `w`. -/
theorem nbrPos_spec {v w : Fin n} (hw : w ∈ linkSupport N.faces v) :
    N.nbrPos v w < (linkOf N.faces v).length ∧
      (N.succAt v)^[N.nbrPos v w] (((linkOf N.faces v).head?.map Prod.fst).getD v) = w := by
  obtain ⟨-, -, hcover⟩ := N.link_orbit v
  obtain ⟨i, hi, hiw⟩ := hcover w hw
  unfold nbrPos
  simp only
  cases hfind : (List.range (linkOf N.faces v).length).find?
      (fun j => decide ((N.succAt v)^[j] (((linkOf N.faces v).head?.map Prod.fst).getD v) = w)) with
  | none =>
    rw [List.find?_range_eq_none] at hfind
    have := hfind i hi
    simp [hiw] at this
  | some j =>
    rw [List.find?_range_eq_some] at hfind
    obtain ⟨hj, hjr, -⟩ := hfind
    exact ⟨List.mem_range.mp hjr, of_decide_eq_true hj⟩

/-- `nbrPos v w` is the number of steps of `succAt v`, below the degree, from the first entry of the link to `w`. -/
theorem nbrPos_eq {v w : Fin n} {i : ℕ} (hi : i < (linkOf N.faces v).length)
    (h : (N.succAt v)^[i] (((linkOf N.faces v).head?.map Prod.fst).getD v) = w) : N.nbrPos v w = i := by
  obtain ⟨-, hinj, -⟩ := N.link_orbit v
  have hw : w ∈ linkSupport N.faces v := h ▸ N.iterate_mem_linkSupport v i
  obtain ⟨hlt, hit⟩ := N.nbrPos_spec hw
  exact hinj hlt hi (hit.trans h.symm)

/-! ## N2 -/

/-- N2: `succAt v` takes neighbours of `v` to neighbours. -/
theorem succAt_mem {v x : Fin n} (h : (v, x) ∈ dirEdges N.faces) : (v, N.succAt v x) ∈ dirEdges N.faces :=
  N.mem_linkSupport_iff.mp (N.succAt_mem_linkSupport (N.mem_linkSupport_iff.mpr h))

/-- N2: the face of `v → x` is the face of `succAt v x → v`. -/
theorem faceOf_succAt {v x : Fin n} (h : (v, x) ∈ dirEdges N.faces) :
    N.faceOf (N.succAt v x) v = N.faceOf v x := by
  obtain ⟨f, hf, h1, -, h3⟩ := N.exists_face_of_mem_linkOf (N.mem_linkOf_succAt (N.mem_linkSupport_iff.mpr h))
  rw [N.faceOf_eq_of_mem hf h3, N.faceOf_eq_of_mem hf h1]

/-- N2: the position of a neighbour is below the degree. -/
theorem nbrPos_lt {v x : Fin n} (h : (v, x) ∈ dirEdges N.faces) : N.nbrPos v x < (linkOf N.faces v).length :=
  (N.nbrPos_spec (N.mem_linkSupport_iff.mpr h)).1

/-- N2: positions are injective on the neighbours. -/
theorem nbrPos_inj {v x y : Fin n} (hx : (v, x) ∈ dirEdges N.faces) (hy : (v, y) ∈ dirEdges N.faces)
    (h : N.nbrPos v x = N.nbrPos v y) : x = y := by
  have hx' := (N.nbrPos_spec (N.mem_linkSupport_iff.mpr hx)).2
  have hy' := (N.nbrPos_spec (N.mem_linkSupport_iff.mpr hy)).2
  rw [h] at hx'
  exact hx'.symm.trans hy'

/-- N2: `succAt` adds one to the position, modulo the degree. -/
theorem nbrPos_succAt {v x : Fin n} (h : (v, x) ∈ dirEdges N.faces) :
    N.nbrPos v (N.succAt v x) = (N.nbrPos v x + 1) % (linkOf N.faces v).length := by
  obtain ⟨hlt, hit⟩ := N.nbrPos_spec (N.mem_linkSupport_iff.mpr h)
  obtain ⟨hper, -, -⟩ := N.link_orbit v
  have hd : 0 < (linkOf N.faces v).length := by have := (N.link v).1; omega
  apply N.nbrPos_eq (Nat.mod_lt _ hd)
  rw [Function.IsPeriodicPt.iterate_mod_apply hper, Function.iterate_succ_apply', hit]

/-- N2: the degree is the number of neighbours. -/
theorem length_linkOf (v : Fin n) :
    (linkOf N.faces v).length = ((List.finRange n).filter fun x => (v, x) ∈ dirEdges N.faces).length := by
  have hperm : (linkSupport N.faces v).Perm ((List.finRange n).filter fun x => (v, x) ∈ dirEdges N.faces) := by
    rw [List.perm_ext_iff_of_nodup (N.linkSupport_nodup v) ((List.nodup_finRange n).filter _)]
    intro x
    rw [N.mem_linkSupport_iff, List.mem_filter]
    simp [List.mem_finRange]
  rw [← hperm.length_eq, linkSupport, List.length_map]

/-! ## N3 -/

/-- Two steps of `succAt v` do not return: the link of `v` has no pairs `(y, z)` and `(z, y)` both. -/
theorem not_two_cycle {v y z : Fin n} (h : (y, z) ∈ linkOf N.faces v) (h' : (z, y) ∈ linkOf N.faces v) : False := by
  have hy : (v, y) ∈ dirEdges N.faces :=
    N.mem_linkSupport_iff.mp (List.mem_map.mpr ⟨(y, z), h, rfl⟩)
  have hz : (v, z) ∈ dirEdges N.faces :=
    N.mem_linkSupport_iff.mp (List.mem_map.mpr ⟨(z, y), h', rfl⟩)
  have h1 := N.nbrPos_succAt hy
  have h2 := N.nbrPos_succAt hz
  rw [N.succAt_eq_of_mem h] at h1
  rw [N.succAt_eq_of_mem h', h1] at h2
  exact mod_add_one_add_one_ne (N.nbrPos_lt hy) (N.link v).1 h2.symm

/-- N3: two faces on the same three vertices are equal. -/
theorem face_eq_of_verts {f g : Tri n} (hf : f ∈ N.faces) (hg : g ∈ N.faces) (h : f.verts = g.verts) : f = g := by
  obtain ⟨a, b, c⟩ := f
  have hdg := N.distinct g hg
  have ha : a ∈ g.verts := by rw [← h]; simp [Tri.verts]
  obtain ⟨y, z, hyz⟩ := Tri.linkAt_isSome ha
  obtain ⟨h1, h2, h3⟩ := Tri.linkAt_spec hyz
  have hay : a ≠ y := Tri.ne_of_mem_dirEdges hdg h1
  have hyz' : y ≠ z := Tri.ne_of_mem_dirEdges hdg h2
  have hza : z ≠ a := Tri.ne_of_mem_dirEdges hdg h3
  have hy : y ∈ Tri.verts (a, b, c) := by rw [h]; exact (Tri.mem_verts_of_mem_dirEdges h1).2
  have hz : z ∈ Tri.verts (a, b, c) := by rw [h]; exact (Tri.mem_verts_of_mem_dirEdges h3).1
  simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton] at hy hz
  have hfa : (b, c) ∈ linkOf N.faces a := mem_linkOf.mpr ⟨(a, b, c), hf, by simp [Tri.linkAt]⟩
  have hga : (y, z) ∈ linkOf N.faces a := mem_linkOf.mpr ⟨g, hg, hyz⟩
  rcases hy with rfl | rfl | rfl
  · exact absurd rfl hay
  · rcases hz with rfl | rfl | rfl
    · exact absurd rfl hza
    · exact absurd rfl hyz'
    · exact N.face_unique hf hg (by simp [Tri.dirEdges]) h1
  · rcases hz with rfl | rfl | rfl
    · exact absurd rfl hza
    · exact (N.not_two_cycle hfa hga).elim
    · exact absurd rfl hyz'

/-! ## N4 -/

/-- Two faces sharing an edge, which they run in opposite directions. -/
def DualAdj (f g : Tri n) : Prop := f ∈ N.faces ∧ g ∈ N.faces ∧ ∃ e ∈ f.dirEdges, (e.2, e.1) ∈ g.dirEdges

/-- Adjacency of faces is symmetric. -/
theorem dualAdj_symm {f g : Tri n} (h : N.DualAdj f g) : N.DualAdj g f := by
  obtain ⟨hf, hg, e, he, he'⟩ := h
  exact ⟨hg, hf, (e.2, e.1), he', he⟩

/-- Consecutive faces around `v` share the spoke between them. -/
theorem dualAdj_of_mem_linkOf {v y z : Fin n} (h : (y, z) ∈ linkOf N.faces v) :
    N.DualAdj (N.faceOf v y) (N.faceOf v z) := by
  obtain ⟨f, hf, h1, -, h3⟩ := N.exists_face_of_mem_linkOf h
  have hvz : (v, z) ∈ dirEdges N.faces := N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hf h3)
  rw [N.faceOf_eq_of_mem hf h1]
  exact ⟨hf, (N.faceOf_spec hvz).1, (z, v), h3, (N.faceOf_spec hvz).2⟩

/-- Faces around `v` along a path in the link of `v` are connected. -/
theorem dual_reach_of_link {v x y : Fin n} (h : Relation.ReflTransGen (LinkRel N.faces v) x y) :
    Relation.ReflTransGen N.DualAdj (N.faceOf v x) (N.faceOf v y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (N.dualAdj_of_mem_linkOf hbc)

/-- Two faces at a vertex are connected. -/
theorem dual_reach_of_vertex {v : Fin n} {f g : Tri n} (hf : f ∈ N.faces) (hg : g ∈ N.faces) (hvf : v ∈ f.verts)
    (hvg : v ∈ g.verts) : Relation.ReflTransGen N.DualAdj f g := by
  obtain ⟨x, hx⟩ := Tri.exists_mem_dirEdges_of_mem_verts hvf
  obtain ⟨y, hy⟩ := Tri.exists_mem_dirEdges_of_mem_verts hvg
  have h := N.dual_reach_of_link ((N.link v).2 x (mem_linkSupport_of_mem_dirEdges N.distinct hf hx) y
    (mem_linkSupport_of_mem_dirEdges N.distinct hg hy))
  rwa [N.faceOf_eq_of_mem hf hx, N.faceOf_eq_of_mem hg hy] at h

/-- N4: the dual graph is connected. -/
theorem dual_connected {f g : Tri n} (hf : f ∈ N.faces) (hg : g ∈ N.faces) :
    Relation.ReflTransGen N.DualAdj f g := by
  have key : ∀ u w, Relation.ReflTransGen N.graph.Adj u w → ∀ f ∈ N.faces, ∀ g ∈ N.faces, u ∈ f.verts →
      w ∈ g.verts → Relation.ReflTransGen N.DualAdj f g := by
    intro u w huw
    induction huw with
    | refl => exact fun f hf g hg hu hw => N.dual_reach_of_vertex hf hg hu hw
    | tail _ hbc ih =>
      intro f hf g hg hu hw
      obtain ⟨h, hh, hb, hc⟩ := N.exists_face_of_adj hbc
      exact (ih f hf h hh hu hb).trans (N.dual_reach_of_vertex hh hg hc hw)
  exact key _ _ ((SimpleGraph.reachable_iff_reflTransGen _ _).mp (N.connected.preconnected f.1 g.1)) f hf g hg
    (by simp [Tri.verts]) (by simp [Tri.verts])

/-! ## N5 -/

/-- Three directed edges per face, for any list of faces. -/
theorem length_dirEdges_eq (faces : List (Tri n)) : (dirEdges faces).length = 3 * faces.length := by
  induction faces with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨a, b, c⟩ := f
    simp only [dirEdges, List.flatMap_cons, List.length_append, Tri.dirEdges, List.length_cons,
      List.length_nil] at ih ⊢
    omega

/-- N5: three directed edges per face. -/
theorem length_dirEdges : (dirEdges N.faces).length = 3 * N.faces.length := length_dirEdges_eq N.faces

/-- The directed edges come in pairs `u → w`, `w → u`: their number is even. -/
theorem exists_length_dirEdges_eq_two_mul : ∃ m, (dirEdges N.faces).length = 2 * m := by
  have hloop : ∀ e ∈ dirEdges N.faces, e.1 ≠ e.2 := by
    intro e he
    obtain ⟨f, hf, hfe⟩ := List.mem_flatMap.mp he
    exact Tri.ne_of_mem_dirEdges (N.distinct f hf) hfe
  have hperm : ((dirEdges N.faces).filter fun e => decide (e.1 < e.2)).map Prod.swap |>.Perm
      ((dirEdges N.faces).filter fun e => !decide (e.1 < e.2)) := by
    rw [List.perm_ext_iff_of_nodup ((N.dirEdges_nodup.filter _).map Prod.swap_injective)
      (N.dirEdges_nodup.filter _)]
    intro e
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro ⟨e', ⟨he', hlt⟩, rfl⟩
      exact ⟨N.dirEdges_symm _ he', not_lt.mpr hlt.le⟩
    · rintro ⟨he, hnlt⟩
      refine ⟨e.swap, ⟨N.dirEdges_symm _ he, ?_⟩, Prod.swap_swap e⟩
      exact lt_of_le_of_ne (not_lt.mp hnlt) (hloop e he).symm
  refine ⟨((dirEdges N.faces).filter fun e => decide (e.1 < e.2)).length, ?_⟩
  rw [List.length_eq_length_filter_add (fun e => decide (e.1 < e.2)), ← hperm.length_eq, List.length_map]
  omega

/-- N5: `F = 2n - 4`. -/
theorem faces_add_four : N.faces.length + 4 = 2 * n := by
  have h1 := N.length_dirEdges
  obtain ⟨m, hm⟩ := N.exists_length_dirEdges_eq_two_mul
  have he := N.euler
  rw [hm, Nat.mul_div_cancel_left m (by norm_num : 0 < 2)] at he
  omega

/-- No directed edge is a loop. -/
theorem not_mem_dirEdges_self (v : Fin n) : (v, v) ∉ dirEdges N.faces := by
  intro h
  obtain ⟨f, hf, hfe⟩ := List.mem_flatMap.mp h
  exact Tri.ne_of_mem_dirEdges (N.distinct f hf) hfe rfl

/-- N5: a net has at least four vertices. -/
theorem four_le (N : Net n) : 4 ≤ n := by
  obtain ⟨v⟩ := N.connected.nonempty
  have h3 := (N.link v).1
  rw [N.length_linkOf v] at h3
  have hlt : ((List.finRange n).filter fun x => (v, x) ∈ dirEdges N.faces).length < (List.finRange n).length := by
    rw [List.length_filter_lt_length_iff_exists]
    exact ⟨v, List.mem_finRange v, by simpa using N.not_mem_dirEdges_self v⟩
  rw [List.length_finRange] at hlt
  omega

end Net

end Chambers
