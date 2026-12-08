import Chambers.RowChain
import Chambers.Trim
import Chambers.SameChain.Target

/-!
# Balanced rows and the lower bound of the 6-net theorem

Definitions: the deficit `6 − deg v`; the integer chain of a cyclic row; winding chains; level sets; balanced rows;
the least length of a balanced row (`balLen`). Theorem: on a net with every degree at most 6, every sweepout by edge
loops has a balanced row (`exists_balanced_row`), so `balLen N ≤ cDisc N` (`balLen_le_cDisc`).
-/

set_option maxHeartbeats 2000000

namespace Chambers

variable {n : ℕ}

namespace Net

variable (N : Net n)

/-- The deficit of a vertex: `6` minus its degree, the degree being the number of faces at `v` (the length of the
link of `v`). An integer; nonnegative on a 6-net. -/
def deficit (v : Fin n) : ℤ := 6 - ((linkOf N.faces v).length : ℤ)

/-- The integer 1-chain on ordered pairs of a cyclic row `r` of `c` slots: the sum over the slots `i` of
`edgeVec (r i) (r (next i))`. A pause (`r i = r (next i)`) contributes `0`. For an `EdgeSweep`, `walkChain (S.row t)`
is `S.rowChain t` (definitionally). -/
def walkChain {c : ℕ} (r : Fin c → Fin n) (e : Fin n × Fin n) : ℤ := ∑ i : Fin c, edgeVec (r i) (r (next i)) e

/-- `Q` is a winding chain of the cyclic row `r`: an integer value on triangles whose boundary, summed over the faces
of `N` (each face in its given winding, each face once), is the chain of `r` on every ordered pair. Only the values of
`Q` on faces of `N` matter. -/
def IsWinding {c : ℕ} (r : Fin c → Fin n) (Q : Tri n → ℤ) : Prop :=
  ∀ e : Fin n × Fin n, ∑ f ∈ N.faces.toFinset, Q f * f.bdry e = walkChain r e

/-- The level set of `ℓ`: the vertices `v` in no slot of `r` such that every face of `N` at `v` has `Q`-value `ℓ`. -/
def levelSet {c : ℕ} (r : Fin c → Fin n) (Q : Tri n → ℤ) (ℓ : ℤ) : Finset (Fin n) :=
  Finset.univ.filter fun v => (∀ i, r i ≠ v) ∧ ∀ f ∈ N.faces, v ∈ f.verts → Q f = ℓ

/-- A balanced row: a row (consecutive slots, cyclically, equal or adjacent) with a winding chain `Q` such that for
every integer `ℓ` the vertices of the level set of `ℓ` have total deficit at most 6. -/
def Balanced {c : ℕ} (r : Fin c → Fin n) : Prop :=
  N.IsRow r ∧ ∃ Q : Tri n → ℤ, N.IsWinding r Q ∧ ∀ ℓ : ℤ, ∑ v ∈ N.levelSet r Q ℓ, N.deficit v ≤ 6

/-- The length of a cyclic row: the number of slots `i` with `r i ≠ r (next i)` (pauses not counted). It is zero for
zero slots. For `0 < c` and `N.IsRow r`, it equals the hex length of the row curve (`Net.hexLen_rowCurve`). -/
def rowLen {c : ℕ} (r : Fin c → Fin n) : ℕ := (Finset.univ.filter fun i => r i ≠ r (next i)).card

/-- The least length of a balanced row, over all numbers of slots (`⊤` if there is none). A closed walk with no lazy
step is a row without pauses, of length its number of steps; so this is the least length of a balanced closed walk. -/
noncomputable def balLen : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ∃ (c : ℕ) (r : Fin c → Fin n), N.Balanced r ∧ Net.rowLen r = k), (k : ℕ∞)

end Net

namespace SixNetLower

/-! ## Boundaries (copied from the private lemmas of `RowChain.lean`) -/

theorem edgeVec_self (u : Fin n) (e : Fin n × Fin n) : edgeVec u u e = 0 := by simp [edgeVec]

theorem edgeVec_swap (u v : Fin n) (e : Fin n × Fin n) : edgeVec u v e = -edgeVec v u e := by
  unfold edgeVec; ring

theorem bdry_mk (a b c : Fin n) (e : Fin n × Fin n) :
    Tri.bdry (a, b, c) e = edgeVec a b e + edgeVec b c e + edgeVec c a e := by
  simp only [Tri.bdry, Tri.dirEdges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem bdry_degenerate {a b c : Fin n} (h : a = b ∨ b = c ∨ c = a) (e : Fin n × Fin n) :
    Tri.bdry (a, b, c) e = 0 := by
  rw [bdry_mk]
  rcases h with h | h | h
  · rw [h, edgeVec_self, edgeVec_swap c b]; ring
  · rw [h, edgeVec_self, edgeVec_swap c a]; ring
  · rw [h, edgeVec_self, edgeVec_swap b a]; ring

theorem bdry_of_faceMatch {x f : Tri n} (h : faceMatch x f ≠ 0) (e : Fin n × Fin n) :
    x.bdry e = faceMatch x f * f.bdry e := by
  obtain ⟨a, b, d⟩ := x
  obtain ⟨p, q, r⟩ := f
  simp only [faceMatch] at h ⊢
  split_ifs at h ⊢ with h1 h2
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1
    rcases h1 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3] <;> simp only [bdry_mk] <;>
      ring
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h2
    rcases h2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3] <;> simp only [bdry_mk] <;>
      linarith [edgeVec_swap p r e, edgeVec_swap r q e, edgeVec_swap q p e]
  · exact absurd rfl h

theorem bdry_eq_sum (N : Net n) {x : Tri n} (hx : N.Spans x.1 x.2.1 x.2.2) (e : Fin n × Fin n) :
    x.bdry e = ∑ f ∈ N.faces.toFinset, faceMatch x f * f.bdry e := by
  obtain ⟨a, b, d⟩ := x
  simp only [Net.Spans] at hx
  have hdeg : (a = b ∨ b = d ∨ d = a) → Tri.bdry (a, b, d) e =
      ∑ f ∈ N.faces.toFinset, faceMatch (a, b, d) f * f.bdry e := by
    intro hd
    rw [bdry_degenerate hd, eq_comm]
    refine Finset.sum_eq_zero fun f hf => ?_
    rw [faceMatch_eq_zero_of_degenerate (N.distinct f (List.mem_toFinset.mp hf)) hd, zero_mul]
  rcases hx with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨f, hf, hfm⟩
  · exact hdeg (Or.inl h)
  · exact hdeg (Or.inr (Or.inl h))
  · exact hdeg (Or.inr (Or.inr h))
  · rw [Finset.sum_eq_single f, bdry_of_faceMatch hfm]
    · intro g hg hgf
      have hzero : faceMatch (a, b, d) g = 0 := by
        by_contra hne
        exact hgf (N.face_eq_of_verts (List.mem_toFinset.mp hg) hf
          ((Tri.verts_of_faceMatch hne).symm.trans (Tri.verts_of_faceMatch hfm)))
      rw [hzero, zero_mul]
    · intro hf'
      exact absurd (List.mem_toFinset.mpr hf) hf'

theorem list_sum_finset_sum {α β M : Type*} [AddCommMonoid M] (l : List α) (F : Finset β)
    (G : α → β → M) : (l.map fun x => ∑ f ∈ F, G x f).sum = ∑ f ∈ F, (l.map fun x => G x f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

theorem next_val' {c : ℕ} (i : Fin c) : (next i).val = if i.val + 1 = c then 0 else i.val + 1 := by
  show (i.val + 1) % c = _
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by have := i.isLt; omega)

theorem next_injective {c : ℕ} : Function.Injective (next : Fin c → Fin c) := by
  intro i j h
  have h' := congrArg Fin.val h
  rw [next_val', next_val'] at h'
  apply Fin.ext
  have := i.isLt
  have := j.isLt
  split_ifs at h' <;> omega

theorem sum_next {M : Type*} [AddCommMonoid M] {c : ℕ} (g : Fin c → M) : ∑ i, g (next i) = ∑ i, g i :=
  (Finite.injective_iff_bijective.mp next_injective).sum_comp g

theorem squareTriangles_bdry (A B C D : Fin n) (d : Bool) (e : Fin n × Fin n) :
    ((squareTriangles A B C D d).map fun x => x.bdry e).sum =
      edgeVec A B e - edgeVec D C e + (edgeVec B C e - edgeVec A D e) := by
  cases d <;> simp [squareTriangles, bdry_mk] <;>
    linarith [edgeVec_swap B D e, edgeVec_swap D A e, edgeVec_swap C D e, edgeVec_swap C A e]

variable {N : Net n} {c : ℕ} (S : EdgeSweep N c)

/-- The signed number of triangles of step `s` on `f`. -/
def stepSum (s : Fin S.T) (f : Tri n) : ℤ := ∑ i : Fin c, ((S.square s i).map (faceMatch · f)).sum

theorem step_bdry (s : Fin S.T) (e : Fin n × Fin n) :
    ∑ i : Fin c, ((S.square s i).map fun x => x.bdry e).sum = S.rowChain s.castSucc e - S.rowChain s.succ e := by
  have hV : ∑ i : Fin c, edgeVec (S.row s.castSucc (next i)) (S.row s.succ (next i)) e =
      ∑ i : Fin c, edgeVec (S.row s.castSucc i) (S.row s.succ i) e :=
    sum_next fun j => edgeVec (S.row s.castSucc j) (S.row s.succ j) e
  simp only [EdgeSweep.square, squareTriangles_bdry]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hV, sub_self, add_zero]
  rfl

theorem step_bdry_faces (hS : S.ValidFamily) (s : Fin S.T) (e : Fin n × Fin n) :
    ∑ i : Fin c, ((S.square s i).map fun x => x.bdry e).sum =
      ∑ f ∈ N.faces.toFinset, stepSum S s f * f.bdry e := by
  have hspan : ∀ i, ∀ x ∈ S.square s i, N.Spans x.1 x.2.1 x.2.2 := fun i x hx =>
    hS.2.2.2.2 x (S.mem_triangles hx)
  calc ∑ i : Fin c, ((S.square s i).map fun x => x.bdry e).sum
      = ∑ i : Fin c, ((S.square s i).map fun x => ∑ f ∈ N.faces.toFinset, faceMatch x f * f.bdry e).sum :=
        Finset.sum_congr rfl fun i _ =>
          congrArg List.sum (List.map_congr_left fun x hx => bdry_eq_sum N (hspan i x hx) e)
    _ = ∑ i : Fin c, ∑ f ∈ N.faces.toFinset, ((S.square s i).map fun x => faceMatch x f * f.bdry e).sum :=
        Finset.sum_congr rfl fun i _ => list_sum_finset_sum _ _ _
    _ = ∑ f ∈ N.faces.toFinset, ∑ i : Fin c, ((S.square s i).map fun x => faceMatch x f * f.bdry e).sum :=
        Finset.sum_comm
    _ = ∑ f ∈ N.faces.toFinset, stepSum S s f * f.bdry e := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [stepSum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [List.sum_map_mul_right]

/-! ## The winding chains of the rows -/

/-- Minus the signed number of triangles on `f` in the first `min k S.T` steps. Under `S.ValidFamily`, this is a winding
chain of row `k` when `k ≤ S.T` (`qt_winding`). -/
def qt (k : ℕ) (f : Tri n) : ℤ := -∑ j ∈ Finset.range k, if h : j < S.T then stepSum S ⟨j, h⟩ f else 0

theorem qt_zero (f : Tri n) : qt S 0 f = 0 := by simp [qt]

theorem qt_succ {k : ℕ} (hk : k < S.T) (f : Tri n) : qt S (k + 1) f = qt S k f - stepSum S ⟨k, hk⟩ f := by
  simp only [qt, Finset.sum_range_succ, dif_pos hk]
  ring

theorem walkChain_row (t : Fin (S.T + 1)) : Net.walkChain (S.row t) = S.rowChain t := rfl

theorem qt_winding (hS : S.ValidFamily) : ∀ (k : ℕ) (hk : k < S.T + 1), N.IsWinding (S.row ⟨k, hk⟩) (qt S k) := by
  intro k
  induction k with
  | zero =>
    intro hk e
    have h0 : Net.walkChain (S.row ⟨0, hk⟩) e = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [show S.row ⟨0, hk⟩ (next i) = S.row ⟨0, hk⟩ i from hS.2.1 (next i) i, edgeVec_self]
    rw [h0]
    exact Finset.sum_eq_zero fun f _ => by rw [qt_zero, zero_mul]
  | succ k ih =>
    intro hk e
    have ih' := ih (by omega) e
    have hstep := (step_bdry S ⟨k, by omega⟩ e).symm.trans (step_bdry_faces S hS ⟨k, by omega⟩ e)
    have hcs : S.rowChain (Fin.castSucc ⟨k, by omega⟩) e = Net.walkChain (S.row ⟨k, by omega⟩) e := rfl
    have hsu : S.rowChain (Fin.succ ⟨k, by omega⟩) e = Net.walkChain (S.row ⟨k + 1, hk⟩) e := rfl
    rw [hcs, hsu] at hstep
    show ∑ f ∈ N.faces.toFinset, qt S (k + 1) f * f.bdry e = _
    simp only [qt_succ S (show k < S.T by omega), sub_mul, Finset.sum_sub_distrib]
    rw [ih', ← hstep]
    ring

/-- A face with a vertex on neither row of step `s` gets no triangle of that step. -/
theorem stepSum_eq_zero_of_vertex {s : Fin S.T} {f : Tri n} {v : Fin n} (hv : v ∈ f.verts)
    (h0 : ∀ i, S.row s.castSucc i ≠ v) (h1 : ∀ i, S.row s.succ i ≠ v) : stepSum S s f = 0 := by
  refine Finset.sum_eq_zero fun i _ => List.sum_eq_zero fun z hz => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  by_contra hne
  have hxv : v ∈ x.verts := by rw [Tri.verts_of_faceMatch hne]; exact hv
  have hcor : ∀ y ∈ x.verts, y = S.row s.castSucc i ∨ y = S.row s.castSucc (next i) ∨
      y = S.row s.succ (next i) ∨ y = S.row s.succ i := by
    intro y hy
    simp only [EdgeSweep.square, squareTriangles] at hx
    split at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      rcases hx with rfl | rfl <;> simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton] at hy <;> tauto
  rcases hcor v hxv with h | h | h | h
  · exact h0 i h.symm
  · exact h0 _ h.symm
  · exact h1 _ h.symm
  · exact h1 i h.symm

theorem qt_last (f : Tri n) : qt S S.T f = -S.signedCount f := by
  rw [EdgeSweep.signedCount_eq_sum, qt, Fin.sum_univ_eq_sum_range
    (fun j => if h : j < S.T then stepSum S ⟨j, h⟩ f else 0) S.T |>.symm]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dif_pos s.isLt, stepSum, sum_map_flatMap, Fin.sum_univ_def]


/-! ## Deficits -/

theorem linkAt_none {v : Fin n} {f : Tri n} (h : v ∉ f.verts) : Tri.linkAt v f = none := by
  obtain ⟨a, b, c⟩ := f
  simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton, not_or] at h
  simp only [Tri.linkAt]
  rw [if_neg (Ne.symm h.1), if_neg (Ne.symm h.2.1), if_neg (Ne.symm h.2.2)]

theorem link_len (L : List (Tri n)) (v : Fin n) :
    ((L.filterMap (Tri.linkAt v)).length : ℤ) = (L.map fun f => if v ∈ f.verts then (1 : ℤ) else 0).sum := by
  induction L with
  | nil => simp
  | cons f L ih =>
    rw [List.filterMap_cons, List.map_cons, List.sum_cons, ← ih]
    by_cases hv : v ∈ f.verts
    · obtain ⟨y, z, hyz⟩ := Tri.linkAt_isSome hv
      rw [hyz, if_pos hv]
      simp only [List.length_cons]
      push_cast
      ring
    · rw [linkAt_none hv, if_neg hv, zero_add]

theorem card_verts {f : Tri n} (hd : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) : f.verts.card = 3 := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨h1, h2, h3⟩ := hd
  simp only [Tri.verts]
  rw [Finset.card_insert_of_notMem (by simp [h1, Ne.symm h3]), Finset.card_pair h2]

end SixNetLower

namespace Net

variable (N : Net n)

/-- The degrees add up to three times the number of faces. -/
theorem sum_link_length : ∑ v : Fin n, ((linkOf N.faces v).length : ℤ) = 3 * N.faces.length := by
  simp only [linkOf, SixNetLower.link_len]
  rw [← SixNetLower.list_sum_finset_sum]
  have h : ∀ f ∈ N.faces, (∑ v : Fin n, if v ∈ f.verts then (1 : ℤ) else 0) = 3 := by
    intro f hf
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, SixNetLower.card_verts (N.distinct f hf)]
    norm_num
  rw [List.map_congr_left h, List.map_const', List.sum_replicate, nsmul_eq_mul, mul_comm]

/-- The deficits add up to 12 (Euler's formula through `F = 2n − 4`). -/
theorem sum_deficit : ∑ v : Fin n, N.deficit v = 12 := by
  have h1 := N.sum_link_length
  have h2 := N.faces_add_four
  simp only [deficit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1]
  omega

theorem deficit_le_three (v : Fin n) : N.deficit v ≤ 3 := by
  have := (N.link v).1
  unfold deficit
  omega

theorem deficit_nonneg (h6 : N.SixNet) (v : Fin n) : 0 ≤ N.deficit v := by
  have := h6 v
  unfold deficit
  omega

/-- On a 6-net, two vertex sets each of total deficit at least 7 meet. -/
theorem inter_nonempty (h6 : N.SixNet) {A B : Finset (Fin n)} (hA : 7 ≤ ∑ v ∈ A, N.deficit v)
    (hB : 7 ≤ ∑ v ∈ B, N.deficit v) : (A ∩ B).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hu := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := N.deficit)
  rw [h, Finset.sum_empty, add_zero] at hu
  have hle : ∑ v ∈ A ∪ B, N.deficit v ≤ ∑ v, N.deficit v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => N.deficit_nonneg h6 v)
  rw [N.sum_deficit] at hle
  omega

end Net

namespace SixNetLower

variable {N : Net n} {c : ℕ}

/-- The lower bound, row form: on a 6-net, every sweepout by edge loops has a balanced row. -/
theorem exists_balanced_row (h6 : N.SixNet) (S : EdgeSweep N c) (hS : S.IsSweep) :
    ∃ t, N.Balanced (S.row t) := by
  by_contra hno
  push Not at hno
  have hV := hS.1
  have hc : 0 < c := by
    by_contra h
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ N.faces_ne_nil
    have h0 := S.signedCount_eq_zero_of_le_one (by omega) hf
    rcases hS.2 with h1 | h1 <;> rw [h1 f hf] at h0 <;> exact absurd h0 (by decide)
  have heavy : ∀ (k : ℕ) (hk : k < S.T + 1),
      ∃ ℓ, 7 ≤ ∑ v ∈ N.levelSet (S.row ⟨k, hk⟩) (qt S k) ℓ, N.deficit v := by
    intro k hk
    by_contra h
    push Not at h
    exact hno ⟨k, hk⟩ ⟨hV.1 _, qt S k, qt_winding S hV k hk, fun ℓ => by have := h ℓ; omega⟩
  have key : ∀ (k : ℕ) (hk : k < S.T + 1), 7 ≤ ∑ v ∈ N.levelSet (S.row ⟨k, hk⟩) (qt S k) 0, N.deficit v := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hsub : Finset.univ.erase (S.row ⟨0, hk⟩ ⟨0, hc⟩) ⊆ N.levelSet (S.row ⟨0, hk⟩) (qt S 0) 0 := by
        intro v hv
        have hva := Finset.ne_of_mem_erase hv
        simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun i h => hva ?_, fun f _ _ => qt_zero S f⟩
        rw [← h]
        exact hV.2.1 i ⟨0, hc⟩
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => N.deficit_nonneg h6 v)
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), N.sum_deficit] at h1
      have := N.deficit_le_three (S.row ⟨0, hk⟩ ⟨0, hc⟩)
      omega
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      obtain ⟨ℓ, hℓ⟩ := heavy (k + 1) hk
      obtain ⟨v, hv⟩ := N.inter_nonempty h6 ih' hℓ
      rw [Finset.mem_inter] at hv
      simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨⟨h0, hq0⟩, ⟨h1, hq1⟩⟩ := hv
      obtain ⟨f, hf, hvf⟩ := N.exists_face_of_vertex v
      have hz := stepSum_eq_zero_of_vertex S (s := ⟨k, by omega⟩) hvf h0 h1
      have hq := qt_succ S (show k < S.T by omega) f
      rw [hz, sub_zero, hq0 f hf hvf, hq1 f hf hvf] at hq
      rw [hq] at hℓ
      exact hℓ
  have hT := key S.T (Nat.lt_succ_self _)
  have hempty : N.levelSet (S.row ⟨S.T, Nat.lt_succ_self _⟩) (qt S S.T) 0 = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
    simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨f, hf, hvf⟩ := N.exists_face_of_vertex v
    have h := hv.2 f hf hvf
    rw [qt_last] at h
    rcases hS.2 with h1 | h1 <;> rw [h1 f hf] at h <;> exact absurd h (by decide)
  rw [hempty, Finset.sum_empty] at hT
  omega

theorem rowLen_le {c : ℕ} (r : Fin c → Fin n) : Net.rowLen r ≤ c :=
  (Finset.card_filter_le _ _).trans (by simp)

end SixNetLower

/-- The lower bound of the 6-net theorem: on a net with every degree at most 6, the least length of a balanced row is
at most the discrete circumference. -/
theorem Net.balLen_le_cDisc (N : Net n) (h6 : N.SixNet) : N.balLen ≤ cDisc N := by
  refine le_iInf₂ fun c ⟨S, hS⟩ => ?_
  obtain ⟨t, ht⟩ := SixNetLower.exists_balanced_row h6 S hS
  calc N.balLen ≤ (Net.rowLen (S.row t) : ℕ∞) := iInf₂_le _ ⟨c, S.row t, ht, rfl⟩
    _ ≤ c := by exact_mod_cast SixNetLower.rowLen_le _

/-- TARGET, not proved here: the upper bound of the 6-net theorem in fold-free form. On a net with every degree at most
6, some fold-free sweepout by edge loops is no longer than the least length of a balanced row. Its hand proof needs a
shortest balanced walk bounding a region of deficit at least 6 (proved by hand so far only for lengths at most 7) and
a fold-free peeling sweepout of that region's contour. -/
def SixNetUpper (N : Net n) : Prop := N.SixNet → cFF N ≤ N.balLen

/-- The discrete half of the 6-net theorem, conditional on the named target `SixNetUpper`: then
`cNR N = cDisc N = balLen N`. The lower bound is `Net.balLen_le_cDisc`; `cNR = cFF` is the committed `cNR_eq_cFF`. -/
theorem sixNet_discreteHalf_of_upper (N : Net n) (h6 : N.SixNet) (hU : SixNetUpper N) :
    cNR N = cDisc N ∧ cDisc N = N.balLen := by
  have h1 := cDisc_le_cFF N
  have h2 := hU h6
  have h3 := N.balLen_le_cDisc h6
  have e1 : cDisc N = N.balLen := le_antisymm (h1.trans h2) h3
  refine ⟨?_, e1⟩
  rw [cNR_eq_cFF]
  exact le_antisymm (h2.trans h3) h1

end Chambers
