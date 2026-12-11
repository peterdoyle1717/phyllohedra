import Chambers.Seq.Serialization

/-!
# Walks and paths of elementary moves over a list of faces, on any vertex type (round 236, Opus seat)

`SeqStep`, `IsWalk` and `SeqPath` of `Chambers.Seq` use only `N.faces`; here they are restated over a list of
oriented faces `fs : List (V × V × V)` on any type `V` with decidable equality, and shown to agree with the originals
when `fs = N.faces`. Nothing of a net's link, Euler or connectedness fields is used.
-/

namespace Chambers.Lat

variable {V : Type*} [DecidableEq V]

/-- An oriented triangle on `V`. -/
abbrev GTri (V : Type*) := V × V × V

/-- The directed edges `a → b → c → a`. -/
def triEdges : GTri V → List (V × V)
  | (a, b, c) => [(a, b), (b, c), (c, a)]

/-- The directed edges of a face list. -/
def gDirEdges (fs : List (GTri V)) : List (V × V) := fs.flatMap triEdges

/-- How the triangle `(x, y, z)` meets the oriented face `(p, q, r)`: `1`, `-1` or `0` (as `faceMatch`). -/
def gFaceMatch : GTri V → GTri V → ℤ
  | (x, y, z), (p, q, r) =>
    if (x, y, z) ∈ [(p, q, r), (q, r, p), (r, p, q)] then 1
    else if (x, y, z) ∈ [(p, r, q), (r, q, p), (q, p, r)] then -1
    else 0

/-- A single vertex, or a cyclic list of length at least two whose consecutive pairs are directed edges of `fs`. (Faces
with distinct corners allow no lazy step.) -/
def IsWalk (fs : List (GTri V)) (w : List V) : Prop :=
  w.length = 1 ∨ (2 ≤ w.length ∧ ∀ i : Fin w.length,
    (w.get i, w.get ⟨(i.val + 1) % w.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) ∈ gDirEdges fs)

/-- One elementary move over the faces `fs` (as `SeqStep`). -/
inductive Step (fs : List (GTri V)) : List V → List V → List (GTri V) → Prop
  | rotate (w w' : List V) (k : ℕ) (h : w' = w.rotate k) : Step fs w w' []
  | spikePt (u v : V) : Step fs [u] [u, v] []
  | unspikePt (u v : V) : Step fs [u, v] [u] []
  | spike (u v : V) (p : List V) (hp : p ≠ []) : Step fs (u :: p) (u :: v :: u :: p) []
  | unspike (u v : V) (p : List V) (hp : p ≠ []) : Step fs (u :: v :: u :: p) (u :: p) []
  | ins (u v w : V) (p : List V) (hf : ∃ f ∈ fs, gFaceMatch (u, w, v) f ≠ 0) :
      Step fs (u :: w :: p) (u :: v :: w :: p) [(u, w, v)]
  | del (u v w : V) (p : List V) (hf : ∃ f ∈ fs, gFaceMatch (u, v, w) f ≠ 0) :
      Step fs (u :: v :: w :: p) (u :: w :: p) [(u, v, w)]

/-- The length of a walk: `0` for a point, the number of its vertices otherwise. -/
def gWalkLen (w : List V) : ℕ := if w.length = 1 then 0 else w.length

/-- A path of elementary moves, every walk of length at most `L` (as `SeqPath`). -/
inductive Path (fs : List (GTri V)) (L : ℕ) : List V → List V → List (GTri V) → Prop
  | refl (w : List V) (hw : IsWalk fs w) (hl : gWalkLen w ≤ L) : Path fs L w w []
  | cons (w w' w'' : List V) (xs ys : List (GTri V)) (hw : IsWalk fs w) (hl : gWalkLen w ≤ L)
      (h : Step fs w w' xs) (p : Path fs L w' w'' ys) : Path fs L w w'' (xs ++ ys)

namespace Path

variable {fs : List (GTri V)} {L : ℕ}

theorem trans {w w' w'' : List V} {xs ys : List (GTri V)} (h : Path fs L w w' xs) (h' : Path fs L w' w'' ys) :
    Path fs L w w'' (xs ++ ys) := by
  induction h with
  | refl _ _ _ => exact h'
  | cons w₁ w₂ w₃ as bs hw hl hs _ ih =>
    rw [List.append_assoc]
    exact .cons _ _ _ _ _ hw hl hs (ih h')

theorem single {w w' : List V} {xs : List (GTri V)} (hw : IsWalk fs w) (hl : gWalkLen w ≤ L)
    (hw' : IsWalk fs w') (hl' : gWalkLen w' ≤ L) (h : Step fs w w' xs) : Path fs L w w' xs := by
  have := Path.cons w w' w' xs [] hw hl h (.refl w' hw' hl')
  rwa [List.append_nil] at this

/-- A path with a larger bound. -/
theorem mono {L' : ℕ} (hLL : L ≤ L') {w w' : List V} {xs : List (GTri V)} (h : Path fs L w w' xs) :
    Path fs L' w w' xs := by
  induction h with
  | refl w hw hl => exact .refl w hw (hl.trans hLL)
  | cons w w' w'' xs ys hw hl hs _ ih => exact .cons _ _ _ _ _ hw (hl.trans hLL) hs ih

end Path

/-! ## Agreement with `Chambers.Seq` when the faces are those of a net -/

section Bridge

variable {n : ℕ} (N : Net n)

theorem gDirEdges_eq : gDirEdges N.faces = dirEdges N.faces := by
  unfold gDirEdges dirEdges
  congr 1

theorem gFaceMatch_eq (x f : Tri n) : gFaceMatch x f = faceMatch x f := by
  rcases x with ⟨a, b, c⟩; rcases f with ⟨p, q, r⟩; rfl

theorem isWalk_iff (w : List (Fin n)) : IsWalk N.faces w ↔ N.IsWalk w := by
  unfold IsWalk Net.IsWalk; rw [gDirEdges_eq]

theorem step_iff {w w' : List (Fin n)} {xs : List (Tri n)} : Step N.faces w w' xs ↔ SeqStep N w w' xs := by
  constructor
  · intro h
    cases h with
    | rotate w w' k h => exact .rotate w w' k h
    | spikePt u v => exact .spikePt u v
    | unspikePt u v => exact .unspikePt u v
    | spike u v p hp => exact .spike u v p hp
    | unspike u v p hp => exact .unspike u v p hp
    | ins u v w p hf =>
      obtain ⟨f, hf, h⟩ := hf
      exact .ins u v w p ⟨f, hf, by rwa [← gFaceMatch_eq]⟩
    | del u v w p hf =>
      obtain ⟨f, hf, h⟩ := hf
      exact .del u v w p ⟨f, hf, by rwa [← gFaceMatch_eq]⟩
  · intro h
    cases h with
    | rotate w w' k h => exact .rotate w w' k h
    | spikePt u v => exact .spikePt u v
    | unspikePt u v => exact .unspikePt u v
    | spike u v p hp => exact .spike u v p hp
    | unspike u v p hp => exact .unspike u v p hp
    | ins u v w p hf =>
      obtain ⟨f, hf, h⟩ := hf
      exact .ins u v w p ⟨f, hf, by rwa [gFaceMatch_eq]⟩
    | del u v w p hf =>
      obtain ⟨f, hf, h⟩ := hf
      exact .del u v w p ⟨f, hf, by rwa [gFaceMatch_eq]⟩

theorem walkLen_eq (w : List (Fin n)) : gWalkLen w = walkLen w := rfl

/-- `Path` over `N.faces` is `SeqPath`. -/
theorem path_iff {L : ℕ} {w w' : List (Fin n)} {xs : List (Tri n)} :
    Path N.faces L w w' xs ↔ SeqPath N L w w' xs := by
  constructor
  · intro h
    induction h with
    | refl w hw hl => exact .refl w ((isWalk_iff N w).1 hw) hl
    | cons w w' w'' xs ys hw hl hs _ ih =>
      exact .cons w w' w'' xs ys ((isWalk_iff N w).1 hw) hl ((step_iff N).1 hs) ih
  · intro h
    induction h with
    | refl w hw hl => exact .refl w ((isWalk_iff N w).2 hw) hl
    | cons w w' w'' xs ys hw hl hs _ ih =>
      exact .cons w w' w'' xs ys ((isWalk_iff N w).2 hw) hl ((step_iff N).2 hs) ih

end Bridge

end Chambers.Lat

/-!
# The lattice `kN` by weights

A vertex of `kN` is a weight `w : Fin n → ℕ` with sum `k` supported on a face of `N`. The small faces of a face
`(a, b, c)` are the up triangles `(u + e a, u + e b, u + e c)` for the weights `u = i a + j b + l c` with
`i + j + l = k - 1`, and the down triangles `(w + e a + e b, w + e b + e c, w + e c + e a)` for the weights with sum
`k - 2`. No link, Euler or connectedness of `kN` is asked; its two facts are proved: no directed edge twice
(`latDirEdges_nodup`), and every directed edge reversed (`latDirEdges_symm`).
-/

namespace Chambers.Lat

variable {n : ℕ}

/-- The unit weight at `v`. -/
def ee (v : Fin n) : Fin n → ℕ := Pi.single v 1

/-- The pairs `(i, j)` with `i + j ≤ m`. -/
def pairs (m : ℕ) : List (ℕ × ℕ) := (List.range (m + 1) ×ˢ List.range (m + 1)).filter fun p => p.1 + p.2 ≤ m

theorem mem_pairs {m : ℕ} {p : ℕ × ℕ} : p ∈ pairs m ↔ p.1 + p.2 ≤ m := by
  rcases p with ⟨i, j⟩
  simp only [pairs, List.mem_filter, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨List.mem_product.2 ⟨List.mem_range.2 (by omega),
      List.mem_range.2 (by omega)⟩, h⟩

theorem pairs_nodup (m : ℕ) : (pairs m).Nodup :=
  ((List.nodup_range).product (List.nodup_range)).filter _

/-- The weight `i a + j b + (m - i - j) c`. -/
def wt (m : ℕ) (a b c : Fin n) (p : ℕ × ℕ) : Fin n → ℕ := p.1 • ee a + p.2 • ee b + (m - p.1 - p.2) • ee c

theorem wt_apply (m : ℕ) (a b c : Fin n) (p : ℕ × ℕ) (v : Fin n) :
    wt m a b c p v = (if v = a then p.1 else 0) + (if v = b then p.2 else 0) + (if v = c then m - p.1 - p.2 else 0) := by
  simp [wt, ee, Pi.single_apply]

/-- The up (`false`) or down (`true`) small triangle of the face `f` at the pair `p` (`p` of sum at most
`k - 1`, or `k - 2` for a down one). -/
def tri (k : ℕ) (f : Tri n) (t : Bool) (p : ℕ × ℕ) : GTri (Fin n → ℕ) :=
  match f with
  | (a, b, c) =>
    if t then
      let w := wt (k - 2) a b c p
      (w + ee a + ee b, w + ee b + ee c, w + ee c + ee a)
    else
      let u := wt (k - 1) a b c p
      (u + ee a, u + ee b, u + ee c)

/-- The small faces of the face `f` (for `1 ≤ k`). -/
def smallFaces (k : ℕ) (f : Tri n) : List (GTri (Fin n → ℕ)) :=
  (pairs (k - 1)).map (tri k f false) ++ (if 2 ≤ k then (pairs (k - 2)).map (tri k f true) else [])

/-- The faces of `kN`, for `1 ≤ k`. (At `k = 0` the formula keeps the unit triangle of each face.) -/
def latFaces (fs : List (Tri n)) (k : ℕ) : List (GTri (Fin n → ℕ)) := fs.flatMap (smallFaces k)

/-- The `i`-th directed edge of a triangle. -/
def edgeAt {V : Type*} (x : GTri V) (i : Fin 3) : V × V :=
  match x, i with
  | (a, b, _), 0 => (a, b)
  | (_, b, c), 1 => (b, c)
  | (a, _, c), 2 => (c, a)

theorem triEdges_eq {V : Type*} [DecidableEq V] (x : GTri V) : triEdges x = (List.finRange 3).map (edgeAt x) := by
  rcases x with ⟨a, b, c⟩; rfl

/-- Index of a directed edge of `kN`: the face, the up/down flag, the pair and the edge of the small triangle. -/
abbrev Idx (n : ℕ) := Tri n × Bool × (ℕ × ℕ) × Fin 3

def dec (k : ℕ) (x : Idx n) : (Fin n → ℕ) × (Fin n → ℕ) := edgeAt (tri k x.1 x.2.1 x.2.2.1) x.2.2.2

/-- The index list of one face. -/
def idxF (k : ℕ) (f : Tri n) : List (Idx n) :=
  ((pairs (k - 1)).flatMap fun p => (List.finRange 3).map fun i => (f, false, p, i)) ++
    (if 2 ≤ k then (pairs (k - 2)).flatMap fun p => (List.finRange 3).map fun i => (f, true, p, i) else [])

def idx (fs : List (Tri n)) (k : ℕ) : List (Idx n) := fs.flatMap (idxF k)

theorem latDirEdges_eq (fs : List (Tri n)) (k : ℕ) : gDirEdges (latFaces fs k) = (idx fs k).map (dec k) := by
  simp only [gDirEdges, latFaces, idx, List.flatMap_assoc, List.map_flatMap]
  congr 1
  funext f
  simp only [smallFaces, idxF, List.flatMap_append, List.map_append]
  congr 1
  · simp only [List.flatMap_map, List.map_flatMap, List.map_map, triEdges_eq]
    rfl
  · split_ifs
    · simp only [List.flatMap_map, List.map_flatMap, List.map_map, triEdges_eq]
      rfl
    · rfl

/-! ## The two facts -/

theorem ee_apply (v w : Fin n) : ee v w = if w = v then 1 else 0 := by
  simp [ee, Pi.single_apply]

/-- Two unit shifts of a weight determine it: from `U + P = U' + P'` and `U + Q = U' + Q'` with `P ≠ Q`. -/
theorem shift_eq {U U' : Fin n → ℕ} {P Q P' Q' : Fin n} (hPQ : P ≠ Q) (h1 : U + ee P = U' + ee P')
    (h2 : U + ee Q = U' + ee Q') : P = P' ∧ Q = Q' ∧ U = U' := by
  have hP : P = P' := by
    by_contra hne
    have a1 := congrFun h1 P
    have a2 := congrFun h2 P
    simp only [Pi.add_apply, ee, Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hPQ] at a1 a2
    omega
  have hQ : Q = Q' := by
    by_contra hne
    have b1 := congrFun h1 Q
    have b2 := congrFun h2 Q
    simp only [Pi.add_apply, ee, Pi.single_eq_same, Pi.single_eq_of_ne hne,
      Pi.single_eq_of_ne (Ne.symm hPQ)] at b1 b2
    omega
  subst hP hQ
  exact ⟨rfl, rfl, add_right_cancel h1⟩

/-- The third vertex of a face, opposite its `i`-th edge. -/
def third (f : Tri n) (i : Fin 3) : Fin n :=
  match f, i with
  | (_, _, c), 0 => c
  | (a, _, _), 1 => a
  | (_, b, _), 2 => b

/-- The forward and the backward edge of `kN` along the `i`-th edge of `f`, at the weight `U` (of sum `k - 1`). -/
def fwdE (f : Tri n) (i : Fin 3) (U : Fin n → ℕ) : (Fin n → ℕ) × (Fin n → ℕ) :=
  (U + ee (edgeAt f i).1, U + ee (edgeAt f i).2)

def bwdE (f : Tri n) (i : Fin 3) (U : Fin n → ℕ) : (Fin n → ℕ) × (Fin n → ℕ) :=
  (U + ee (edgeAt f i).2, U + ee (edgeAt f i).1)

/-- The edge of `f` that the down edge `i` runs backward. -/
def dn : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 0
  | 2 => 1

theorem dn_injective : Function.Injective dn := by decide

/-- The weight of an index (sum `k - 1` if the index is in `idx`): `u` for an up triangle, `w + e R` for a down one. -/
def keyW (k : ℕ) (x : Idx n) : Fin n → ℕ :=
  match x with
  | ((a, b, c), false, p, _) => wt (k - 1) a b c p
  | ((a, b, c), true, p, i) => wt (k - 2) a b c p + ee (third (a, b, c) (dn i))

/-- The edge of `f` of an index. -/
def keyE (x : Idx n) : Fin 3 := if x.2.1 then dn x.2.2.2 else x.2.2.2

theorem dec_up (k : ℕ) (f : Tri n) (p : ℕ × ℕ) (i : Fin 3) :
    dec k (f, false, p, i) = fwdE f i (keyW k (f, false, p, i)) := by
  rcases f with ⟨a, b, c⟩
  fin_cases i <;> rfl

theorem dec_down (k : ℕ) (f : Tri n) (p : ℕ × ℕ) (i : Fin 3) :
    dec k (f, true, p, i) = bwdE f (dn i) (keyW k (f, true, p, i)) := by
  rcases f with ⟨a, b, c⟩
  fin_cases i <;>
  · simp only [dec, tri, keyW, bwdE, edgeAt, third, dn, if_true]
    ext v <;> simp only [Pi.add_apply] <;> omega

/-- A face list with three distinct corners per face, no directed edge twice, and no two faces `(P, Q, R)` and
`(Q, P, R)` (a fold along an edge). -/
structure Good (fs : List (Tri n)) : Prop where
  distinct : ∀ f ∈ fs, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1
  nodup : (dirEdges fs).Nodup
  noFold : ∀ f ∈ fs, ∀ g ∈ fs, ∀ i j : Fin 3, edgeAt g j = (edgeAt f i).swap → third g j ≠ third f i

theorem edgeAt_mem (f : Tri n) (i : Fin 3) : edgeAt f i ∈ Tri.dirEdges f := by
  rcases f with ⟨a, b, c⟩
  fin_cases i <;> simp [edgeAt, Tri.dirEdges]

theorem mem_dirEdges_iff (f : Tri n) (e : Fin n × Fin n) : e ∈ Tri.dirEdges f ↔ ∃ i, edgeAt f i = e := by
  rcases f with ⟨a, b, c⟩
  constructor
  · intro h
    simp only [Tri.dirEdges, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
  · rintro ⟨i, rfl⟩; exact edgeAt_mem _ i

/-- A directed edge lies in one face, at one place. -/
theorem edge_unique {fs : List (Tri n)} (hG : Good fs) {f g : Tri n} (hf : f ∈ fs) (hg : g ∈ fs) {i j : Fin 3}
    (h : edgeAt f i = edgeAt g j) : f = g ∧ i = j := by
  have hnd := List.nodup_flatMap.1 hG.nodup
  have hfg : f = g := by
    by_contra hne
    have hd := (hnd.2.forall (fun a b h => List.Disjoint.symm h)) hf hg hne
    exact hd (edgeAt_mem f i) (h ▸ edgeAt_mem g j)
  subst hfg
  refine ⟨rfl, ?_⟩
  obtain ⟨h1, h2, h3⟩ := hG.distinct f hf
  rcases f with ⟨a, b, c⟩
  simp only at h1 h2 h3
  fin_cases i <;> fin_cases j <;> simp_all [edgeAt]

theorem edgeAt_ne (f : Tri n) (hd : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) (i : Fin 3) :
    (edgeAt f i).1 ≠ (edgeAt f i).2 ∧ third f i ≠ (edgeAt f i).1 ∧ third f i ≠ (edgeAt f i).2 := by
  rcases f with ⟨a, b, c⟩
  obtain ⟨h1, h2, h3⟩ := hd
  simp only at h1 h2 h3
  fin_cases i <;> simp [edgeAt, third, h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]

/-- The corners of `f` are the two ends of an edge and the third vertex. -/
theorem corners (f : Tri n) (i : Fin 3) (v : Fin n) :
    (v = f.1 ∨ v = f.2.1 ∨ v = f.2.2) ↔ (v = (edgeAt f i).1 ∨ v = (edgeAt f i).2 ∨ v = third f i) := by
  rcases f with ⟨a, b, c⟩
  fin_cases i <;> simp [edgeAt, third] <;> tauto

theorem wt_support {m : ℕ} {a b c v : Fin n} (p : ℕ × ℕ) (h : 0 < wt m a b c p v) : v = a ∨ v = b ∨ v = c := by
  rw [wt_apply] at h
  by_contra hv
  push Not at hv
  simp [hv.1, hv.2.1, hv.2.2] at h

theorem keyW_support (k : ℕ) (x : Idx n) (v : Fin n) (h : 0 < keyW k x v) :
    v = x.1.1 ∨ v = x.1.2.1 ∨ v = x.1.2.2 := by
  rcases x with ⟨⟨a, b, c⟩, t, p, i⟩
  cases t
  · exact wt_support p h
  · simp only [keyW, Pi.add_apply, ee_apply] at h
    by_cases h' : 0 < wt (k - 2) a b c p v
    · exact wt_support p h'
    · have : v = third (a, b, c) (dn i) := by
        by_contra hne; rw [if_neg hne] at h; omega
      rw [this]; fin_cases i <;> simp [third, dn]

theorem keyW_third (k : ℕ) (f : Tri n) (p : ℕ × ℕ) (i : Fin 3) : 1 ≤ keyW k (f, true, p, i) (third f (dn i)) := by
  rcases f with ⟨a, b, c⟩
  simp [keyW, ee_apply]

/-- The index of a directed edge of `kN` is determined by the edge. -/
theorem mem_idx {fs : List (Tri n)} {k : ℕ} {x : Idx n} : x ∈ idx fs k ↔
    x.1 ∈ fs ∧ ((x.2.1 = false ∧ x.2.2.1 ∈ pairs (k - 1)) ∨ (x.2.1 = true ∧ 2 ≤ k ∧ x.2.2.1 ∈ pairs (k - 2))) := by
  rcases x with ⟨f, t, p, i⟩
  by_cases hk : 2 ≤ k <;> simp [idx, idxF, hk] <;> aesop

/-- The edge of an index, in the forward or backward form. -/
def decF (k : ℕ) (x : Idx n) : (Fin n → ℕ) × (Fin n → ℕ) :=
  if x.2.1 then bwdE x.1 (keyE x) (keyW k x) else fwdE x.1 (keyE x) (keyW k x)

theorem dec_eq_decF (k : ℕ) (x : Idx n) : dec k x = decF k x := by
  rcases x with ⟨f, t, p, i⟩
  cases t
  · exact dec_up k f p i
  · exact dec_down k f p i

/-- From the edge, the face, the up/down flag, the edge of the face and the weight. -/
theorem key_of_dec {fs : List (Tri n)} (hG : Good fs) (k : ℕ) {x y : Idx n} (hx : x ∈ idx fs k)
    (hy : y ∈ idx fs k) (h : dec k x = dec k y) :
    x.2.1 = y.2.1 ∧ x.1 = y.1 ∧ keyE x = keyE y ∧ keyW k x = keyW k y := by
  rw [dec_eq_decF, dec_eq_decF] at h
  have hxf := (mem_idx.1 hx).1
  have hyf := (mem_idx.1 hy).1
  obtain ⟨hPQ, -, -⟩ := edgeAt_ne x.1 (hG.distinct _ hxf) (keyE x)
  obtain ⟨hPQ', hR1, hR2⟩ := edgeAt_ne y.1 (hG.distinct _ hyf) (keyE y)
  -- the fold case, with `x` forward and `y` backward
  have fold : ∀ x y : Idx n, x ∈ idx fs k → y ∈ idx fs k → x.2.1 = false → y.2.1 = true →
      fwdE x.1 (keyE x) (keyW k x) = bwdE y.1 (keyE y) (keyW k y) → False := by
    intro x y hx hy htx hty h
    have hxf := (mem_idx.1 hx).1
    have hyf := (mem_idx.1 hy).1
    obtain ⟨hPQ, -, -⟩ := edgeAt_ne x.1 (hG.distinct _ hxf) (keyE x)
    obtain ⟨-, hR1, hR2⟩ := edgeAt_ne y.1 (hG.distinct _ hyf) (keyE y)
    simp only [fwdE, bwdE, Prod.mk.injEq] at h
    obtain ⟨e1, e2, eU⟩ := shift_eq hPQ h.1 h.2
    have hsw : edgeAt y.1 (keyE y) = (edgeAt x.1 (keyE x)).swap := Prod.ext e2.symm e1.symm
    have h3 : 1 ≤ keyW k y (third y.1 (keyE y)) := by
      rcases y with ⟨g, t, p, j⟩
      simp only at hty
      subst hty
      exact keyW_third k g p j
    rw [← eU] at h3
    have hc := (corners x.1 (keyE x) _).1 (keyW_support k x _ h3)
    rcases hc with hc | hc | hc
    · exact hR2 (hc.trans e1)
    · exact hR1 (hc.trans e2)
    · exact hG.noFold _ hxf _ hyf _ _ hsw hc
  rcases x with ⟨f, t, p, i⟩
  rcases y with ⟨g, t', p', j⟩
  cases t <;> cases t'
  · simp only [decF, fwdE, Bool.false_eq_true, if_false, Prod.mk.injEq] at h
    obtain ⟨e1, e2, eU⟩ := shift_eq hPQ h.1 h.2
    obtain ⟨hfg, hij⟩ := edge_unique hG hxf hyf (Prod.ext e1 e2)
    exact ⟨rfl, hfg, hij, eU⟩
  · simp only [decF, Bool.false_eq_true, if_false, if_true] at h
    exact (fold _ _ hx hy rfl rfl h).elim
  · simp only [decF, Bool.false_eq_true, if_false, if_true] at h
    exact (fold _ _ hy hx rfl rfl h.symm).elim
  · simp only [decF, bwdE, if_true, Prod.mk.injEq] at h
    obtain ⟨e1, e2, eU⟩ := shift_eq (Ne.symm hPQ) h.1 h.2
    obtain ⟨hfg, hij⟩ := edge_unique hG hxf hyf (Prod.ext e2 e1)
    exact ⟨rfl, hfg, hij, eU⟩

theorem wt_inj {m : ℕ} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) {p q : ℕ × ℕ}
    (h : wt m a b c p = wt m a b c q) : p = q := by
  have ha := congrFun h a
  have hb := congrFun h b
  simp [wt_apply, hab, hbc, hca, Ne.symm hab, Ne.symm hbc, Ne.symm hca] at ha hb
  exact Prod.ext ha hb

/-- The index of a directed edge of `kN` is determined by the edge. -/
theorem dec_injOn {fs : List (Tri n)} (hG : Good fs) (k : ℕ) :
    ∀ x ∈ idx fs k, ∀ y ∈ idx fs k, dec k x = dec k y → x = y := by
  intro x hx y hy h
  obtain ⟨ht, hf, hi, hU⟩ := key_of_dec hG k hx hy h
  have hxf := (mem_idx.1 hx).1
  rcases x with ⟨⟨a, b, c⟩, t, p, i⟩
  rcases y with ⟨g, t', p', j⟩
  simp only at ht hf hi hU hxf
  subst ht hf
  obtain ⟨h1, h2, h3⟩ := hG.distinct _ hxf
  simp only at h1 h2 h3
  cases t
  · simp only [keyE, keyW, Bool.false_eq_true, if_false] at hi hU
    rw [wt_inj h1 h2 h3 hU, hi]
  · simp only [keyE, keyW, if_true] at hi hU
    have hij := dn_injective hi
    subst hij
    rw [wt_inj h1 h2 h3 (add_right_cancel hU)]


theorem faces_nodup {fs : List (Tri n)} (hnd0 : (dirEdges fs).Nodup) : fs.Nodup := by
  have hnd := (List.nodup_flatMap.1 hnd0).2
  refine hnd.imp ?_
  intro a b h hab
  subst hab
  exact h (edgeAt_mem a 0) (edgeAt_mem a 0)

theorem block_nodup (f : Tri n) (t : Bool) (m : ℕ) :
    ((pairs m).flatMap fun p => (List.finRange 3).map fun i => (f, t, p, i)).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun p _ => (List.nodup_finRange 3).map ?_, (pairs_nodup m).imp ?_⟩
  · intro i j h; simpa using h
  · intro p q hpq x hx hy
    simp only [List.mem_map, List.mem_finRange, true_and] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, hj⟩ := hy
    simp only [Prod.mk.injEq] at hj
    exact hpq hj.2.2.1.symm

theorem idxF_nodup (k : ℕ) (f : Tri n) : (idxF k f).Nodup := by
  unfold idxF
  rw [List.nodup_append]
  refine ⟨block_nodup f false _, ?_, ?_⟩
  · split_ifs
    · exact block_nodup f true _
    · exact List.nodup_nil
  · intro x hx y hy hxy
    subst hxy
    split_ifs at hy
    · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hx hy
      obtain ⟨p, -, i, rfl⟩ := hx
      obtain ⟨q, -, j, hj⟩ := hy
      simp at hj
    · simp at hy

theorem idx_nodup {fs : List (Tri n)} (hG : Good fs) (k : ℕ) : (idx fs k).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun f _ => idxF_nodup k f, (faces_nodup hG.nodup).imp ?_⟩
  intro f g hfg x hx hy
  have h1 := (mem_idx (fs := [f]) (k := k) (x := x)).1 (by simpa [idx] using hx)
  have h2 := (mem_idx (fs := [g]) (k := k) (x := x)).1 (by simpa [idx] using hy)
  simp only [List.mem_singleton] at h1 h2
  exact hfg (h1.1.symm.trans h2.1)

/-- **First fact.** No directed edge of `kN` occurs twice. -/
theorem latDirEdges_nodup {fs : List (Tri n)} (hG : Good fs) (k : ℕ) : (gDirEdges (latFaces fs k)).Nodup := by
  rw [latDirEdges_eq]
  exact (idx_nodup hG k).map_on (dec_injOn hG k)

/-! ### Every directed edge reversed -/

/-- A weight supported on the corners of `(a, b, c)` with sum `m` is `wt m a b c (U a, U b)`. -/
theorem wt_of {m : ℕ} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) {U : Fin n → ℕ}
    (hs : ∀ v, 0 < U v → v = a ∨ v = b ∨ v = c) (hm : U a + U b + U c = m) : wt m a b c (U a, U b) = U := by
  funext v
  rw [wt_apply]
  by_cases ha : v = a
  · subst ha; simp [hab, Ne.symm hca]
  by_cases hb : v = b
  · subst hb; simp [hbc, Ne.symm hab]
  by_cases hc : v = c
  · subst hc; simp [hca, Ne.symm hbc]; omega
  simp only [ha, hb, hc, if_false]
  have := hs v
  omega

theorem wt_sum {m : ℕ} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) {p : ℕ × ℕ} (hp : p ∈ pairs m) :
    wt m a b c p a + wt m a b c p b + wt m a b c p c = m := by
  rw [mem_pairs] at hp
  simp [wt_apply, hab, hbc, hca, Ne.symm hab, Ne.symm hbc, Ne.symm hca]
  omega

theorem sum_corners (U : Fin n → ℕ) (f : Tri n) (i : Fin 3) :
    U f.1 + U f.2.1 + U f.2.2 = U (edgeAt f i).1 + U (edgeAt f i).2 + U (third f i) := by
  rcases f with ⟨a, b, c⟩
  fin_cases i <;> simp [edgeAt, third] <;> omega

/-- An up edge of `kN`, from its weight. -/
theorem mk_up {fs : List (Tri n)} (hG : Good fs) (k : ℕ) {g : Tri n} (hg : g ∈ fs) (j : Fin 3) {U : Fin n → ℕ}
    (hs : ∀ v, 0 < U v → v = g.1 ∨ v = g.2.1 ∨ v = g.2.2) (hm : U g.1 + U g.2.1 + U g.2.2 = k - 1) :
    ∃ y ∈ idx fs k, dec k y = fwdE g j U := by
  obtain ⟨h1, h2, h3⟩ := hG.distinct g hg
  rcases g with ⟨a, b, c⟩
  simp only at h1 h2 h3 hs hm
  refine ⟨((a, b, c), false, (U a, U b), j), mem_idx.2 ⟨hg, Or.inl ⟨rfl, mem_pairs.2 (by simp only; omega)⟩⟩, ?_⟩
  rw [dec_up]
  simp only [keyW]
  rw [wt_of h1 h2 h3 hs hm]

/-- A down edge of `kN`, from its weight. -/
theorem mk_down {fs : List (Tri n)} (hG : Good fs) (k : ℕ) {f : Tri n} (hf : f ∈ fs) (i : Fin 3) {U : Fin n → ℕ}
    (hs : ∀ v, 0 < U v → v = f.1 ∨ v = f.2.1 ∨ v = f.2.2) (hm : U f.1 + U f.2.1 + U f.2.2 = k - 1)
    (hR : 1 ≤ U (third f i)) : ∃ y ∈ idx fs k, dec k y = bwdE f i U := by
  obtain ⟨h1, h2, h3⟩ := hG.distinct f hf
  obtain ⟨i', rfl⟩ : ∃ i', dn i' = i := by fin_cases i <;> [exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨0, rfl⟩]
  set R := third f (dn i') with hRdef
  let U' : Fin n → ℕ := fun v => U v - ee R v
  have hU : U' + ee R = U := by
    funext v
    simp only [U', Pi.add_apply, ee_apply]
    split_ifs with h
    · subst h; omega
    · omega
  have hRc : R = f.1 ∨ R = f.2.1 ∨ R = f.2.2 := hs R (by omega)
  rcases f with ⟨a, b, c⟩
  simp only at h1 h2 h3 hs hm hRc
  have hs' : ∀ v, 0 < U' v → v = a ∨ v = b ∨ v = c := fun v hv => hs v (by simp only [U'] at hv; omega)
  have hm' : U' a + U' b + U' c = k - 2 := by
    simp only [U', ee_apply]
    rcases hRc with h | h | h <;> rw [h] at hR ⊢ <;>
      simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3] <;> omega
  have hk : 2 ≤ k := by
    rcases hRc with h | h | h <;> rw [h] at hR <;> omega
  refine ⟨((a, b, c), true, (U' a, U' b), i'),
    mem_idx.2 ⟨hf, Or.inr ⟨rfl, hk, mem_pairs.2 (by simp only; omega)⟩⟩, ?_⟩
  rw [dec_down]
  simp only [keyW]
  rw [wt_of h1 h2 h3 hs' hm', ← hRdef, hU]

theorem keyW_sum {fs : List (Tri n)} (hG : Good fs) {k : ℕ} {x : Idx n} (hx : x ∈ idx fs k) :
    keyW k x x.1.1 + keyW k x x.1.2.1 + keyW k x x.1.2.2 = k - 1 := by
  obtain ⟨hf, h⟩ := mem_idx.1 hx
  obtain ⟨h1, h2, h3⟩ := hG.distinct _ hf
  rcases x with ⟨⟨a, b, c⟩, t, p, i⟩
  simp only at h1 h2 h3 h ⊢
  rcases h with ⟨rfl, hp⟩ | ⟨rfl, hk, hp⟩
  · exact wt_sum h1 h2 h3 hp
  · have hw := wt_sum h1 h2 h3 hp
    simp only [keyW, Pi.add_apply, ee_apply]
    fin_cases i <;> simp [third, dn, h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3] <;> omega

/-- **Second fact.** Every directed edge of `kN` occurs reversed. -/
theorem latDirEdges_symm {fs : List (Tri n)} (hG : Good fs) (hsymm : ∀ e ∈ dirEdges fs, e.swap ∈ dirEdges fs)
    (k : ℕ) : ∀ E ∈ gDirEdges (latFaces fs k), E.swap ∈ gDirEdges (latFaces fs k) := by
  intro E hE
  rw [latDirEdges_eq, List.mem_map] at hE ⊢
  obtain ⟨x, hx, rfl⟩ := hE
  have hf := (mem_idx.1 hx).1
  have hs := keyW_support k x
  have hm := keyW_sum hG hx
  rw [dec_eq_decF]
  rcases x with ⟨f, t, p, i⟩
  simp only at hf hs hm
  cases t
  · simp only [decF, Bool.false_eq_true, if_false]
    set U := keyW k (f, false, p, i)
    set j := keyE (f, false, p, i)
    by_cases hR : 1 ≤ U (third f j)
    · obtain ⟨y, hy, hd⟩ := mk_down hG k hf j hs hm hR
      exact ⟨y, hy, by rw [hd]; rfl⟩
    · -- the reversed edge lies on the face across
      have he : (edgeAt f j).swap ∈ dirEdges fs := hsymm _ (List.mem_flatMap.2 ⟨f, hf, edgeAt_mem f j⟩)
      obtain ⟨g, hg, hge⟩ := List.mem_flatMap.1 he
      obtain ⟨j', hj'⟩ := (mem_dirEdges_iff g _).1 hge
      obtain ⟨-, hR1, hR2⟩ := edgeAt_ne g (hG.distinct g hg) j'
      have hsupp : ∀ v, 0 < U v → v = (edgeAt f j).1 ∨ v = (edgeAt f j).2 := by
        intro v hv
        rcases (corners f j v).1 (hs v hv) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · subst h; omega
      have hs' : ∀ v, 0 < U v → v = g.1 ∨ v = g.2.1 ∨ v = g.2.2 := by
        intro v hv
        refine (corners g j' v).2 ?_
        rw [hj']
        rcases hsupp v hv with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
      have h0 : U (third g j') = 0 := by
        by_contra h0
        rcases hsupp _ (Nat.pos_of_ne_zero h0) with h | h
        · exact hR2 (by rw [hj']; exact h)
        · exact hR1 (by rw [hj']; exact h)
      have hm' : U g.1 + U g.2.1 + U g.2.2 = k - 1 := by
        rw [sum_corners U g j', hj', h0]
        rw [sum_corners U f j] at hm
        simp only [Prod.fst_swap, Prod.snd_swap]
        omega
      obtain ⟨y, hy, hd⟩ := mk_up hG k hg j' hs' hm'
      refine ⟨y, hy, ?_⟩
      rw [hd]
      simp only [fwdE, hj', Prod.fst_swap, Prod.snd_swap, Prod.swap_prod_mk]
  · simp only [decF, if_true]
    obtain ⟨y, hy, hd⟩ := mk_up hG k hf (keyE (f, true, p, i)) hs hm
    exact ⟨y, hy, by rw [hd]; rfl⟩


/-! ## Every net is good: no fold, from the link field -/

theorem linkAt_spec {v x y : Fin n} {h : Tri n} (hl : Tri.linkAt v h = some (x, y)) :
    (v, x) ∈ Tri.dirEdges h ∧ (x, y) ∈ Tri.dirEdges h := by
  rcases h with ⟨a, b, c⟩
  simp only [Tri.linkAt] at hl
  split_ifs at hl with h1 h2 h3
  · simp only [Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl; subst h1; simp [Tri.dirEdges]
  · simp only [Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl; subst h2; simp [Tri.dirEdges]
  · simp only [Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl; subst h3; simp [Tri.dirEdges]

theorem face_unique (N : Net n) {h h' : Tri n} (hh : h ∈ N.faces) (hh' : h' ∈ N.faces) {d : Fin n × Fin n}
    (hd : d ∈ Tri.dirEdges h) (hd' : d ∈ Tri.dirEdges h') : h = h' := by
  have hnd := (List.nodup_flatMap.1 N.dirEdges_nodup).2
  by_contra hne
  exact (hnd.forall (fun a b h => List.Disjoint.symm h)) hh hh' hne hd hd'

/-- The directed edges of a face, from one of its edges and the third vertex. -/
theorem dirEdges_of (f : Tri n) (i : Fin 3) :
    Tri.dirEdges f = [edgeAt f i, ((edgeAt f i).2, third f i), (third f i, (edgeAt f i).1)] ∨
    Tri.dirEdges f = [((edgeAt f i).2, third f i), (third f i, (edgeAt f i).1), edgeAt f i] ∨
    Tri.dirEdges f = [(third f i, (edgeAt f i).1), edgeAt f i, ((edgeAt f i).2, third f i)] := by
  rcases f with ⟨a, b, c⟩
  fin_cases i <;> simp [Tri.dirEdges, edgeAt, third]

theorem mem_tri_dirEdges (f : Tri n) (i : Fin 3) (e : Fin n × Fin n) :
    e ∈ Tri.dirEdges f ↔ e = edgeAt f i ∨ e = ((edgeAt f i).2, third f i) ∨ e = (third f i, (edgeAt f i).1) := by
  rcases dirEdges_of f i with h | h | h <;> rw [h] <;> simp <;> tauto

/-- A net has no fold: no faces `(P, Q, R)` and `(Q, P, R)`. -/
theorem net_noFold (N : Net n) : ∀ f ∈ N.faces, ∀ g ∈ N.faces, ∀ i j : Fin 3,
    edgeAt g j = (edgeAt f i).swap → third g j ≠ third f i := by
  intro f hf g hg i j hsw hR
  set P := (edgeAt f i).1
  set Q := (edgeAt f i).2
  set R := third f i
  obtain ⟨hPQ, hRP, hRQ⟩ := edgeAt_ne f (N.distinct f hf) i
  have hfE : ∀ e, e ∈ Tri.dirEdges f ↔ e = (P, Q) ∨ e = (Q, R) ∨ e = (R, P) := fun e =>
    mem_tri_dirEdges f i e
  have hgE : ∀ e, e ∈ Tri.dirEdges g ↔ e = (Q, P) ∨ e = (P, R) ∨ e = (R, Q) := by
    intro e
    rw [mem_tri_dirEdges g j e, hsw, hR]
    rfl
  -- pairs of the link of `P` starting at `Q` or `R`
  have hclos : ∀ x y, LinkRel N.faces P x y → (x = Q ∨ x = R) → (y = Q ∨ y = R) ∧ ∃ h, h ∈ N.faces ∧
      (h = f ∨ h = g) ∧ Tri.linkAt P h = some (x, y) := by
    intro x y hxy hx
    obtain ⟨h, hh, hl⟩ := List.mem_filterMap.1 hxy
    obtain ⟨h1, h2⟩ := linkAt_spec hl
    rcases hx with rfl | rfl
    · have : h = f := face_unique N hh hf h1 ((hfE _).2 (Or.inl rfl))
      subst this
      rcases (hfE _).1 h2 with e | e | e <;> simp only [Prod.mk.injEq] at e
      · exact absurd e.1.symm hPQ
      · exact ⟨Or.inr e.2, h, hh, Or.inl rfl, hl⟩
      · exact absurd e.1 hRQ.symm
    · have : h = g := face_unique N hh hg h1 ((hgE _).2 (Or.inr (Or.inl rfl)))
      subst this
      rcases (hgE _).1 h2 with e | e | e <;> simp only [Prod.mk.injEq] at e
      · exact absurd e.1 hRQ
      · exact absurd e.1 hRP
      · exact ⟨Or.inl e.2, h, hh, Or.inr rfl, hl⟩
  have hreach : ∀ y, Relation.ReflTransGen (LinkRel N.faces P) Q y → y = Q ∨ y = R := by
    intro y hy
    induction hy with
    | refl => exact Or.inl rfl
    | tail _ hst ih => exact (hclos _ _ hst ih).1
  -- `Q` is in the link support of `P`
  have hQ : Q ∈ linkSupport N.faces P := by
    have hfl : Tri.linkAt P f = some (Q, R) := by
      rcases f with ⟨a, b, c⟩
      obtain ⟨h1, h2, h3⟩ := N.distinct _ hf
      simp only at h1 h2 h3
      fin_cases i <;> simp [Tri.linkAt, P, Q, R, edgeAt, third, h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
    exact List.mem_map.2 ⟨(Q, R), List.mem_filterMap.2 ⟨f, hf, hfl⟩, rfl⟩
  -- every pair of the link of `P` comes from `f` or `g`
  have hfrom : ∀ h ∈ N.faces, (Tri.linkAt P h).isSome → h = f ∨ h = g := by
    intro h hh hs
    obtain ⟨⟨x, y⟩, hxy⟩ := Option.isSome_iff_exists.1 hs
    have hx : x ∈ linkSupport N.faces P := List.mem_map.2 ⟨(x, y), List.mem_filterMap.2 ⟨h, hh, hxy⟩, rfl⟩
    have hxQR := hreach x ((N.link P).2 Q hQ x hx)
    obtain ⟨-, h', hh', hfg, hl'⟩ := hclos x y (List.mem_filterMap.2 ⟨h, hh, hxy⟩) hxQR
    obtain ⟨e1, -⟩ := linkAt_spec hxy
    obtain ⟨e1', -⟩ := linkAt_spec hl'
    rw [face_unique N hh hh' e1 e1']
    exact hfg
  -- so the link of `P` has at most two pairs
  have hlen : (linkOf N.faces P).length ≤ 2 := by
    have hsub : linkOf N.faces P = (N.faces.filter fun h => decide (h = f ∨ h = g)).filterMap (Tri.linkAt P) := by
      unfold linkOf
      rw [List.filterMap_filter]
      apply List.filterMap_congr
      intro h hh
      by_cases hc : h = f ∨ h = g
      · simp [hc]
      · simp only [hc, decide_false, Bool.false_eq_true, if_false]
        cases hl : Tri.linkAt P h with
        | none => rfl
        | some p => exact absurd (hfrom h hh (by simp [hl])) hc
    rw [hsub]
    refine (List.length_filterMap_le _ _).trans ?_
    have hnd : (N.faces.filter fun h => decide (h = f ∨ h = g)).Nodup :=
      (faces_nodup N.dirEdges_nodup).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    calc (List.filter (fun h => decide (h = f ∨ h = g)) N.faces).toFinset.card ≤ ({f, g} : Finset (Tri n)).card := by
          apply Finset.card_le_card
          intro h hh
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hh
          simp [hh.2]
      _ ≤ 2 := Finset.card_le_two
  have := (N.link P).1
  omega

/-- Every net is good. -/
theorem net_good (N : Net n) : Good N.faces := ⟨N.distinct, N.dirEdges_nodup, net_noFold N⟩

/-- **The two facts for `kN`, `N` a net.** -/
theorem lat_facts (N : Net n) (k : ℕ) :
    (gDirEdges (latFaces N.faces k)).Nodup ∧
      ∀ E ∈ gDirEdges (latFaces N.faces k), E.swap ∈ gDirEdges (latFaces N.faces k) :=
  ⟨latDirEdges_nodup (net_good N) k, latDirEdges_symm (net_good N) (fun e he => N.dirEdges_symm e he) k⟩

end Chambers.Lat

/-!
# Lemma 2 (the rounding count) and the step bound of Lemma 1

Threshold `j ∈ {0, …, k - 1}` sends a crossing at position `m` (lattice distance from its left end) to its right
end when `j < m`. Two consecutive crossings on different edges of a face `A` with common vertex `z` go to different
vertices unless both go to `z`. With `z` the left end of both, that is "`j < m` or `j < m'`"; with `z` the right end
of both, "not both `j < m` and `j < m'`".
-/

namespace Chambers.Lat

/-- Lemma 2, `z` the left end of both crossings: they differ at `max m m'` thresholds, `m` and `m'` being their
distances from `z`. -/
theorem round_count_left {k m m' : ℕ} (hm : m ≤ k) (hm' : m' ≤ k) :
    ((Finset.range k).filter fun j => j < m ∨ j < m').card = max m m' := by
  have : ((Finset.range k).filter fun j => j < m ∨ j < m') = Finset.range (max m m') := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

/-- Lemma 2, `z` the right end of both crossings (positions `m`, `m'` from the left ends): they differ at
`max (k - m) (k - m')` thresholds, `k - m` and `k - m'` being their distances from `z`. -/
theorem round_count_right {k m m' : ℕ} (hm : m ≤ k) (hm' : m' ≤ k) :
    ((Finset.range k).filter fun j => ¬(j < m ∧ j < m')).card = max (k - m) (k - m') := by
  have : ((Finset.range k).filter fun j => ¬(j < m ∧ j < m')) = Finset.Ico (min m m') k := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico]
  omega

/-- On the window thresholds `J = {1, …, k - 2}`: a crossing at distance `y ≥ 1` from `v` (its left end) leaves
`v` at no more than `y - 1` of them (Lemma 4(a)). -/
theorem window_count {k y : ℕ} :
    ((Finset.Icc 1 (k - 2)).filter fun j => j < y).card ≤ y - 1 := by
  have : ((Finset.Icc 1 (k - 2)).filter fun j => j < y) ⊆ Finset.Ico 1 y := by
    intro j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
  exact (Finset.card_le_card this).trans (by simp)

/-! ## The step bound: a walk of `kN` of `m` steps moves the weights by at most `2 m` in `ℓ¹` -/

variable {n : ℕ}

/-- Twice the hex distance between two weights. -/
def l1 (X Y : Fin n → ℕ) : ℤ := ∑ v, |(X v : ℤ) - Y v|

theorem l1_triangle (X Y Z : Fin n → ℕ) : l1 X Z ≤ l1 X Y + l1 Y Z := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ => abs_sub_le _ _ _

theorem l1_shift (U : Fin n → ℕ) {P Q : Fin n} (hPQ : P ≠ Q) : l1 (U + ee P) (U + ee Q) = 2 := by
  unfold l1
  have : ∀ v, |((U + ee P) v : ℤ) - (U + ee Q) v| = (if v = P then 1 else 0) + (if v = Q then 1 else 0) := by
    intro v
    simp only [Pi.add_apply, ee_apply]
    by_cases h1 : v = P <;> by_cases h2 : v = Q <;> simp [h1, h2] at * <;> simp_all
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num

/-- Every directed edge of `kN` moves the weights by exactly `2` in `ℓ¹`: its ends are at hex distance `1/k`. -/
theorem l1_edge {fs : List (Tri n)} (hG : Good fs) (k : ℕ) {E : (Fin n → ℕ) × (Fin n → ℕ)}
    (hE : E ∈ gDirEdges (latFaces fs k)) : l1 E.1 E.2 = 2 := by
  rw [latDirEdges_eq, List.mem_map] at hE
  obtain ⟨x, hx, rfl⟩ := hE
  obtain ⟨hPQ, -, -⟩ := edgeAt_ne x.1 (hG.distinct _ (mem_idx.1 hx).1) (keyE x)
  rw [dec_eq_decF]
  unfold decF
  split_ifs
  · exact l1_shift _ (Ne.symm hPQ)
  · exact l1_shift _ hPQ

/-- The base of Lemma 1: a walk of `kN` with `m` steps from `X` to `Y` has `l1 X Y ≤ 2 m`. In a closed face, where
`l1 / 2` is the lattice distance, the walk takes at least that many steps. -/
theorem l1_walk {fs : List (Tri n)} (hG : Good fs) (k : ℕ) :
    ∀ (X : Fin n → ℕ) (l : List (Fin n → ℕ)), List.IsChain (fun A B => (A, B) ∈ gDirEdges (latFaces fs k)) (X :: l) →
      l1 X ((X :: l).getLast (List.cons_ne_nil _ _)) ≤ 2 * l.length := by
  intro X l
  induction l generalizing X with
  | nil => intro _; simp [l1]
  | cons Y l ih =>
    intro h
    rw [List.isChain_cons_cons] at h
    have h1 := l1_edge hG k h.1
    have h2 := ih Y h.2
    simp only [List.getLast_cons_cons, List.length_cons] at h2 ⊢
    have := l1_triangle X Y ((Y :: l).getLast (List.cons_ne_nil _ _))
    simp only at h1
    push_cast
    linarith

end Chambers.Lat

#print axioms Chambers.Lat.lat_facts
#print axioms Chambers.Lat.path_iff
#print axioms Chambers.Lat.round_count_left
#print axioms Chambers.Lat.round_count_right
#print axioms Chambers.Lat.window_count
#print axioms Chambers.Lat.l1_walk
