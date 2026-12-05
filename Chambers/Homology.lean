import Chambers.NetFacts
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Cycles and cuts over `ZMod 2`

The chain complex of a net over `ZMod 2`: vertices, edges `{a < b}` and faces, with the incidence matrices `inc1`
(`∂₁`, vertex–edge) and `inc2` (`∂₂`, edge–face). Then `∂₁ ∂₂ = 0`, `∂₁` has rank `n − 1` (N6), `∂₂` has rank
`F − 1` and `im ∂₂ = ker ∂₁` (N7), and a set of edges meeting every face boundary evenly is the cut of a vertex set
(N8). Each comes from a kernel and a count of dimensions: the kernels of `∂₁ᵀ` and of `∂₂` are the constants, by the
connectedness of the edge graph and of the faces, and the dimensions add up by Euler's formula. No spanning tree is
used.
-/

namespace Chambers

variable {n : ℕ}

open Matrix

/-- In `ZMod 2` every element is its own negative. -/
theorem zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

/-- In `ZMod 2` a sum vanishes exactly when the two terms are equal. -/
theorem zmod_two_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b; decide

/-- Over `ZMod 2`, the indicators at `v` of the three sides of a triangle with distinct corners add to `0`. -/
theorem tri_indicator_sum {a b c v : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (if v = a ∨ v = b then (1 : ZMod 2) else 0) +
      ((if v = b ∨ v = c then (1 : ZMod 2) else 0) + (if v = c ∨ v = a then (1 : ZMod 2) else 0)) = 0 := by
  split_ifs with h1 h2 h3 h3 h2 h3 h3 <;> simp only [ne_eq, Fin.ext_iff, not_or] at * <;> first | decide | omega

namespace Net

variable (N : Net n)

/-- The edges `{a < b}` of the net. -/
abbrev UEdge := {e : Fin n × Fin n // e.1 < e.2 ∧ e ∈ dirEdges N.faces}

/-- `∂₁` over `ZMod 2`: vertex–edge incidence. -/
def inc1 : Matrix (Fin n) N.UEdge (ZMod 2) := fun v e => if v = e.1.1 ∨ v = e.1.2 then 1 else 0

/-- `∂₂` over `ZMod 2`: edge–face incidence, faces by their index in `N.faces`. -/
def inc2 : Matrix N.UEdge (Fin N.faces.length) (ZMod 2) := fun e i =>
  if e.1 ∈ N.faces[i].dirEdges ∨ (e.1.2, e.1.1) ∈ N.faces[i].dirEdges then 1 else 0

/-! ## Edges of directed edges -/

/-- Two vertices joined in the edge graph are joined by a directed edge. -/
theorem mem_dirEdges_of_adj {u w : Fin n} (h : N.graph.Adj u w) : (u, w) ∈ dirEdges N.faces := by
  rcases (SimpleGraph.fromRel_adj _ u w).mp h with ⟨-, h | h⟩
  · exact h
  · exact N.dirEdges_symm _ h

/-- The ends of a directed edge differ. -/
theorem dirEdge_ne {u w : Fin n} (h : (u, w) ∈ dirEdges N.faces) : u ≠ w := by
  rintro rfl
  exact N.not_mem_dirEdges_self u h

/-- With `u → w`, the pair `(min u w, max u w)` is a directed edge. -/
theorem minmax_dirEdge {u w : Fin n} (h : (u, w) ∈ dirEdges N.faces) :
    (min u w, max u w) ∈ dirEdges N.faces := by
  rcases le_total u w with huw | huw
  · rwa [min_eq_left huw, max_eq_right huw]
  · rw [min_eq_right huw, max_eq_left huw]
    exact N.dirEdges_symm _ h

/-- The edge `{u, w}` of the directed edge `u → w`. -/
def edgeOfDir {u w : Fin n} (h : (u, w) ∈ dirEdges N.faces) : N.UEdge :=
  ⟨(min u w, max u w), min_lt_max.mpr (N.dirEdge_ne h), N.minmax_dirEdge h⟩

/-- The ends of `edgeOfDir` are `u` and `w`, in one order or the other. -/
theorem edgeOfDir_ends {u w : Fin n} (h : (u, w) ∈ dirEdges N.faces) :
    ((N.edgeOfDir h).1.1 = u ∧ (N.edgeOfDir h).1.2 = w) ∨
      ((N.edgeOfDir h).1.1 = w ∧ (N.edgeOfDir h).1.2 = u) := by
  rcases le_total u w with huw | huw
  · exact Or.inl ⟨min_eq_left huw, max_eq_right huw⟩
  · exact Or.inr ⟨min_eq_right huw, max_eq_left huw⟩

/-- An edge whose pair is `(u, w)` or `(w, u)` is the edge of `u → w`. -/
theorem eq_edgeOfDir {u w : Fin n} (h : (u, w) ∈ dirEdges N.faces) {e : N.UEdge}
    (he : e.1 = (u, w) ∨ e.1 = (w, u)) : e = N.edgeOfDir h := by
  apply Subtype.ext
  have hlt : e.1.1 < e.1.2 := e.2.1
  rcases he with he | he <;> rw [he] at hlt ⊢
  · simp [edgeOfDir, min_eq_left hlt.le, max_eq_right hlt.le]
  · simp [edgeOfDir, min_eq_right hlt.le, max_eq_left hlt.le]

/-- Every edge is the edge of its own pair. -/
theorem edgeOfDir_self (e : N.UEdge) : N.edgeOfDir e.2.2 = e :=
  (N.eq_edgeOfDir e.2.2 (Or.inl rfl)).symm

/-- Two directed edges give the same edge iff they have the same two ends. -/
theorem edgeOfDir_eq_iff {u w u' w' : Fin n} (h : (u, w) ∈ dirEdges N.faces) (h' : (u', w') ∈ dirEdges N.faces) :
    N.edgeOfDir h = N.edgeOfDir h' ↔ (u = u' ∧ w = w') ∨ (u = w' ∧ w = u') := by
  constructor
  · intro heq
    have h1 := N.edgeOfDir_ends h
    have h2 := N.edgeOfDir_ends h'
    rw [heq] at h1
    rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact Or.inl ⟨a1.symm.trans b1, a2.symm.trans b2⟩
    · exact Or.inr ⟨a1.symm.trans b1, a2.symm.trans b2⟩
    · exact Or.inr ⟨a2.symm.trans b2, a1.symm.trans b1⟩
    · exact Or.inl ⟨a2.symm.trans b2, a1.symm.trans b1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Subtype.ext (by simp [edgeOfDir, min_comm, max_comm])

/-- `v` is an end of the edge of `u → w` iff it is `u` or `w`. -/
theorem mem_ends_edgeOfDir {u w : Fin n} (h : (u, w) ∈ dirEdges N.faces) (v : Fin n) :
    (v = (N.edgeOfDir h).1.1 ∨ v = (N.edgeOfDir h).1.2) ↔ (v = u ∨ v = w) := by
  rcases N.edgeOfDir_ends h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  exact or_comm

/-! ## Faces by index -/

/-- No face is listed twice. -/
theorem nodup_faces : N.faces.Nodup := by
  refine (List.nodup_flatMap.mp N.dirEdges_nodup).2.imp ?_
  intro f g hfg heq
  subst heq
  obtain ⟨a, b, c⟩ := f
  exact hfg (show (a, b) ∈ Tri.dirEdges (a, b, c) by simp [Tri.dirEdges]) (by simp [Tri.dirEdges])

/-- A face has one index. -/
theorem face_index_inj {i j : Fin N.faces.length} (h : N.faces[i] = N.faces[j]) : i = j :=
  Fin.ext (N.nodup_faces.getElem_inj_iff.mp h)

/-- Every face has an index. -/
theorem exists_face_index {f : Tri n} (hf : f ∈ N.faces) : ∃ i : Fin N.faces.length, N.faces[i] = f := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  exact ⟨⟨i, hi⟩, rfl⟩

/-! ## Rows and columns of the incidence matrices -/

/-- The column of `inc2` at the edge of `u → w`: the faces `faceOf u w` and `faceOf w u`. -/
theorem inc2_edgeOfDir {u w : Fin n} (h : (u, w) ∈ dirEdges N.faces) (i : Fin N.faces.length) :
    N.inc2 (N.edgeOfDir h) i = if N.faces[i] = N.faceOf u w ∨ N.faces[i] = N.faceOf w u then 1 else 0 := by
  have hmem : N.faces[i] ∈ N.faces := List.getElem_mem _
  have hrev := N.dirEdges_symm _ h
  have e1 : (u, w) ∈ N.faces[i].dirEdges ↔ N.faces[i] = N.faceOf u w :=
    ⟨fun h1 => (N.faceOf_eq_of_mem hmem h1).symm, fun h1 => by rw [h1]; exact (N.faceOf_spec h).2⟩
  have e2 : (w, u) ∈ N.faces[i].dirEdges ↔ N.faces[i] = N.faceOf w u :=
    ⟨fun h1 => (N.faceOf_eq_of_mem hmem h1).symm, fun h1 => by rw [h1]; exact (N.faceOf_spec hrev).2⟩
  have key : ((N.edgeOfDir h).1 ∈ N.faces[i].dirEdges ∨
      ((N.edgeOfDir h).1.2, (N.edgeOfDir h).1.1) ∈ N.faces[i].dirEdges) ↔
      (N.faces[i] = N.faceOf u w ∨ N.faces[i] = N.faceOf w u) := by
    rcases N.edgeOfDir_ends h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [show (N.edgeOfDir h).1 = (u, w) from Prod.ext h1 h2]
      exact or_congr e1 e2
    · rw [show (N.edgeOfDir h).1 = (w, u) from Prod.ext h1 h2]
      exact (or_congr e2 e1).trans or_comm
  exact if_congr key rfl rfl

/-- `inc2 *ᵥ A` at the edge of `u → w` is the sum of `A` over the two faces of the edge. -/
theorem inc2_mulVec_edgeOfDir {u w : Fin n} (h : (u, w) ∈ dirEdges N.faces) (A : Fin N.faces.length → ZMod 2)
    {i j : Fin N.faces.length} (hi : N.faces[i] = N.faceOf u w) (hj : N.faces[j] = N.faceOf w u) :
    (N.inc2 *ᵥ A) (N.edgeOfDir h) = A i + A j := by
  have hij : i ≠ j := by
    rintro rfl
    exact N.faceOf_ne_swap h (hi.symm.trans hj)
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_eq_add i j hij]
  · rw [N.inc2_edgeOfDir h, N.inc2_edgeOfDir h, if_pos (Or.inl hi), if_pos (Or.inr hj), one_mul, one_mul]
  · rintro k ⟨hki, hkj⟩
    rw [N.inc2_edgeOfDir h, if_neg, zero_mul]
    rintro (hk | hk)
    · exact hki (N.face_index_inj (hk.trans hi.symm))
    · exact hkj (N.face_index_inj (hk.trans hj.symm))

/-- `inc1ᵀ *ᵥ W` at an edge is the sum of `W` over its two ends. -/
theorem inc1T_mulVec_apply (W : Fin n → ZMod 2) (e : N.UEdge) : (N.inc1ᵀ *ᵥ W) e = W e.1.1 + W e.1.2 := by
  have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2.1
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, inc1]
  rw [Fintype.sum_eq_add e.1.1 e.1.2 hne]
  · simp [hne.symm]
  · rintro x ⟨hx1, hx2⟩
    simp [hx1, hx2]

/-- The row of `inc2` at a face: a sum over the edges of the face is a sum over its three directed edges. -/
theorem sum_inc2_mul (i : Fin N.faces.length) (φ : Fin n × Fin n → ZMod 2) :
    ∑ e : N.UEdge, N.inc2 e i * φ e.1 =
      (N.faces[i].dirEdges.map fun d => φ (min d.1 d.2, max d.1 d.2)).sum := by
  have hmemi : N.faces[i] ∈ N.faces := List.getElem_mem _
  have hmem : N.faces[i] ∈ N.faces := List.getElem_mem _
  have hd := N.distinct _ hmem
  rcases hfi : N.faces[i] with ⟨a, b, c⟩
  rw [hfi] at hmem hd
  obtain ⟨hab, hbc, hca⟩ := hd
  have h1 : (a, b) ∈ dirEdges N.faces := N.mem_dirEdges_of_mem_face hmem (by simp [Tri.dirEdges])
  have h2 : (b, c) ∈ dirEdges N.faces := N.mem_dirEdges_of_mem_face hmem (by simp [Tri.dirEdges])
  have h3 : (c, a) ∈ dirEdges N.faces := N.mem_dirEdges_of_mem_face hmem (by simp [Tri.dirEdges])
  have hsupp : ∀ e : N.UEdge, N.inc2 e i ≠ 0 →
      e = N.edgeOfDir h1 ∨ e = N.edgeOfDir h2 ∨ e = N.edgeOfDir h3 := by
    intro e he
    have hor : e.1 ∈ N.faces[i].dirEdges ∨ (e.1.2, e.1.1) ∈ N.faces[i].dirEdges := by
      by_contra hc
      exact he (if_neg hc)
    rw [hfi] at hor
    simp only [Tri.dirEdges, List.mem_cons, List.not_mem_nil, or_false] at hor
    have sw : ∀ p q : Fin n, (e.1.2, e.1.1) = (p, q) → e.1 = (q, p) := fun p q hpq => by
      rw [Prod.mk.injEq] at hpq
      exact Prod.ext hpq.2 hpq.1
    rcases hor with (h | h | h) | (h | h | h)
    · exact Or.inl (N.eq_edgeOfDir h1 (Or.inl h))
    · exact Or.inr (Or.inl (N.eq_edgeOfDir h2 (Or.inl h)))
    · exact Or.inr (Or.inr (N.eq_edgeOfDir h3 (Or.inl h)))
    · exact Or.inl (N.eq_edgeOfDir h1 (Or.inr (sw _ _ h)))
    · exact Or.inr (Or.inl (N.eq_edgeOfDir h2 (Or.inr (sw _ _ h))))
    · exact Or.inr (Or.inr (N.eq_edgeOfDir h3 (Or.inr (sw _ _ h))))
  have hone : ∀ {p q : Fin n} (hpq : (p, q) ∈ dirEdges N.faces), (p, q) ∈ N.faces[i].dirEdges →
      N.inc2 (N.edgeOfDir hpq) i = 1 := by
    intro p q hpq hf
    rw [N.inc2_edgeOfDir hpq]
    exact if_pos (Or.inl (N.faceOf_eq_of_mem hmemi hf).symm)
  have ha1 : N.inc2 (N.edgeOfDir h1) i = 1 := hone h1 (by rw [hfi]; simp [Tri.dirEdges])
  have ha2 : N.inc2 (N.edgeOfDir h2) i = 1 := hone h2 (by rw [hfi]; simp [Tri.dirEdges])
  have ha3 : N.inc2 (N.edgeOfDir h3) i = 1 := hone h3 (by rw [hfi]; simp [Tri.dirEdges])
  have hne12 : N.edgeOfDir h1 ≠ N.edgeOfDir h2 := by
    rw [Ne, N.edgeOfDir_eq_iff]
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact hab h
    · exact hca h.symm
  have hne13 : N.edgeOfDir h1 ≠ N.edgeOfDir h3 := by
    rw [Ne, N.edgeOfDir_eq_iff]
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact hca h.symm
    · exact hbc h
  have hne23 : N.edgeOfDir h2 ≠ N.edgeOfDir h3 := by
    rw [Ne, N.edgeOfDir_eq_iff]
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact hbc h
    · exact hab h.symm
  rw [← Finset.sum_subset (Finset.subset_univ {N.edgeOfDir h1, N.edgeOfDir h2, N.edgeOfDir h3})]
  · rw [Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23, ha1, ha2, ha3]
    simp [Tri.dirEdges, edgeOfDir]
  · intro e _ he
    by_contra hne
    have := hsupp e (left_ne_zero_of_mul hne)
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    tauto

/-! ## N6–N8 -/

/-- `∂₁ ∂₂ = 0`. -/
theorem inc1_mul_inc2 : N.inc1 * N.inc2 = 0 := by
  ext v i
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hcomm : ∑ e : N.UEdge, N.inc1 v e * N.inc2 e i =
      ∑ e : N.UEdge, N.inc2 e i * (if v = e.1.1 ∨ v = e.1.2 then (1 : ZMod 2) else 0) :=
    Finset.sum_congr rfl fun e _ => mul_comm _ _
  rw [hcomm, N.sum_inc2_mul i (fun p => if v = p.1 ∨ v = p.2 then (1 : ZMod 2) else 0)]
  have hmem : N.faces[i] ∈ N.faces := List.getElem_mem _
  obtain ⟨hab, hbc, hca⟩ := N.distinct _ hmem
  rcases hfi : N.faces[i] with ⟨a, b, c⟩
  rw [hfi] at hab hbc hca
  have hmm : ∀ p q : Fin n, (v = min p q ∨ v = max p q) ↔ (v = p ∨ v = q) := fun p q => by
    rcases le_total p q with hpq | hpq
    · rw [min_eq_left hpq, max_eq_right hpq]
    · rw [min_eq_right hpq, max_eq_left hpq, or_comm]
  simp only [Tri.dirEdges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hmm]
  exact tri_indicator_sum hab hbc hca

/-- The kernel of `∂₁ᵀ` is the constants: a vertex function equal at the two ends of every edge is constant. -/
theorem ker_inc1T : LinearMap.ker N.inc1ᵀ.mulVecLin = Submodule.span (ZMod 2) {1} := by
  ext W
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · intro hW
    obtain ⟨v₀⟩ := N.connected.nonempty
    refine ⟨W v₀, funext fun v => ?_⟩
    have hadj : ∀ u w, N.graph.Adj u w → W u = W w := by
      intro u w huw
      have hd := N.mem_dirEdges_of_adj huw
      have h0 := congrFun hW (N.edgeOfDir hd)
      rw [N.inc1T_mulVec_apply, Pi.zero_apply] at h0
      rcases N.edgeOfDir_ends hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, zmod_two_add_eq_zero_iff] at h0
      · exact h0
      · exact h0.symm
    have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (N.connected.preconnected v₀ v)
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact reflTransGen_closed (s := fun x => W v₀ = W x) (fun a b hab ha => ha.trans (hadj a b hab)) hr rfl
  · rintro ⟨a, rfl⟩
    funext e
    rw [N.inc1T_mulVec_apply]
    simp [zmod_two_add_self]

/-- The kernel of `∂₂` is the constants: a face function equal across every edge is constant. -/
theorem ker_inc2 : LinearMap.ker N.inc2.mulVecLin = Submodule.span (ZMod 2) {1} := by
  ext A
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · intro hA
    have hF : 0 < N.faces.length := List.length_pos_of_ne_nil N.faces_ne_nil
    let i₀ : Fin N.faces.length := ⟨0, hF⟩
    refine ⟨A i₀, funext fun j => ?_⟩
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    have hstep : ∀ f g, N.DualAdj f g → ∀ k : Fin N.faces.length, N.faces[k] = f →
        ∀ l : Fin N.faces.length, N.faces[l] = g → A k = A l := by
      rintro f g ⟨hf, hg, d, hd, hd'⟩ k hk l hl
      have hdir : d ∈ dirEdges N.faces := N.mem_dirEdges_of_mem_face hf hd
      have hk' : N.faces[k] = N.faceOf d.1 d.2 := hk.trans (N.faceOf_eq_of_mem hf hd).symm
      have hl' : N.faces[l] = N.faceOf d.2 d.1 := hl.trans (N.faceOf_eq_of_mem hg hd').symm
      have h0 := congrFun hA (N.edgeOfDir hdir)
      rw [N.inc2_mulVec_edgeOfDir hdir A hk' hl', Pi.zero_apply, zmod_two_add_eq_zero_iff] at h0
      exact h0
    have hr := N.dual_connected (List.getElem_mem _ : N.faces[i₀] ∈ N.faces)
      (List.getElem_mem _ : N.faces[j] ∈ N.faces)
    refine reflTransGen_closed (s := fun g => ∀ k : Fin N.faces.length, N.faces[k] = g → A i₀ = A k)
      ?_ hr ?_ j rfl
    · intro f g hfg hf k hk
      obtain ⟨m, hm⟩ := N.exists_face_index hfg.1
      exact (hf m hm).trans (hstep f g hfg m hm k hk)
    · intro k hk
      rw [N.face_index_inj hk]
  · rintro ⟨a, rfl⟩
    funext e
    obtain ⟨i, hi⟩ := N.exists_face_index (N.faceOf_spec e.2.2).1
    obtain ⟨j, hj⟩ := N.exists_face_index (N.faceOf_spec (N.dirEdges_symm _ e.2.2)).1
    have h := N.inc2_mulVec_edgeOfDir e.2.2 (a • 1) hi hj
    rw [N.edgeOfDir_self] at h
    rw [h]
    simp [zmod_two_add_self]

/-- Twice the number of edges is three times the number of faces. -/
theorem two_mul_card_uedge : 2 * Fintype.card N.UEdge = 3 * N.faces.length := by
  rw [← N.length_dirEdges]
  have hcard : Fintype.card N.UEdge = ((dirEdges N.faces).filter fun e => decide (e.1 < e.2)).length := by
    rw [Fintype.card_subtype, ← List.toFinset_card_of_nodup (N.dirEdges_nodup.filter _)]
    congr 1
    ext e
    simp [and_comm]
  have hloop : ∀ e ∈ dirEdges N.faces, e.1 ≠ e.2 := fun e he => N.dirEdge_ne he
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
  rw [hcard, List.length_eq_length_filter_add (fun e => decide (e.1 < e.2)) (l := dirEdges N.faces),
    ← hperm.length_eq, List.length_map]
  omega

/-- N6. -/
theorem rank_inc1 : N.inc1.rank = n - 1 := by
  rw [← Matrix.rank_transpose]
  have h := LinearMap.finrank_range_add_finrank_ker N.inc1ᵀ.mulVecLin
  have h1 : (1 : Fin n → ZMod 2) ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, by have := N.four_le; omega⟩
    simp at this
  rw [N.ker_inc1T, finrank_span_singleton h1, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  unfold Matrix.rank
  omega

/-- N7, first half: `ker ∂₂` is `{0, 1}`. -/
theorem rank_inc2 : N.inc2.rank = N.faces.length - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker N.inc2.mulVecLin
  have h1 : (1 : Fin N.faces.length → ZMod 2) ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, List.length_pos_of_ne_nil N.faces_ne_nil⟩
    simp at this
  rw [N.ker_inc2, finrank_span_singleton h1, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  unfold Matrix.rank
  omega

/-- N7: `im ∂₂ = ker ∂₁`. -/
theorem range_inc2 : LinearMap.range N.inc2.mulVecLin = LinearMap.ker N.inc1.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, N.inc1_mul_inc2, Matrix.mulVecLin_zero]
  · have h1 := LinearMap.finrank_range_add_finrank_ker N.inc1.mulVecLin
    have h2 : Module.finrank (ZMod 2) (LinearMap.range N.inc1.mulVecLin) = n - 1 := N.rank_inc1
    have h3 : Module.finrank (ZMod 2) (LinearMap.range N.inc2.mulVecLin) = N.faces.length - 1 := N.rank_inc2
    rw [Module.finrank_fintype_fun_eq_card] at h1
    have h4 := N.two_mul_card_uedge
    have h5 := N.faces_add_four
    have h6 := N.four_le
    omega

/-- N8: a set of edges meeting every face boundary evenly is the cut of a vertex set. -/
theorem cocycle_eq_cut (x : N.UEdge → ZMod 2) (hx : N.inc2ᵀ.mulVec x = 0) :
    ∃ W : Finset (Fin n), ∀ e : N.UEdge, x e = if (e.1.1 ∈ W) ≠ (e.1.2 ∈ W) then 1 else 0 := by
  have hle : LinearMap.range N.inc1ᵀ.mulVecLin ≤ LinearMap.ker N.inc2ᵀ.mulVecLin := by
    rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, ← Matrix.transpose_mul, N.inc1_mul_inc2,
      Matrix.transpose_zero, Matrix.mulVecLin_zero]
  have heq : LinearMap.range N.inc1ᵀ.mulVecLin = LinearMap.ker N.inc2ᵀ.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    have h1 : Module.finrank (ZMod 2) (LinearMap.range N.inc1ᵀ.mulVecLin) = n - 1 := by
      have := N.rank_inc1
      rw [← Matrix.rank_transpose] at this
      exact this
    have h2 := LinearMap.finrank_range_add_finrank_ker N.inc2ᵀ.mulVecLin
    have h3 : Module.finrank (ZMod 2) (LinearMap.range N.inc2ᵀ.mulVecLin) = N.faces.length - 1 := by
      have := N.rank_inc2
      rw [← Matrix.rank_transpose] at this
      exact this
    rw [Module.finrank_fintype_fun_eq_card] at h2
    have h4 := N.two_mul_card_uedge
    have h5 := N.faces_add_four
    have h6 := N.four_le
    omega
  have hxk : x ∈ LinearMap.ker N.inc2ᵀ.mulVecLin := hx
  rw [← heq] at hxk
  obtain ⟨W', hW'⟩ := hxk
  refine ⟨Finset.univ.filter fun v => W' v = 1, fun e => ?_⟩
  rw [← hW', Matrix.mulVecLin_apply, N.inc1T_mulVec_apply]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  generalize W' e.1.1 = a
  generalize W' e.1.2 = b
  revert a b
  decide

end Net

end Chambers
