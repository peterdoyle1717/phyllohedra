import Chambers.NetFacts

/-!
# Rows as boundaries

A row of a sweepout is a closed edge path, an integer 1-chain on ordered pairs. In a fold-free sweepout of sign `σ`,
row `t` is `-σ` times the boundary of the faces covered by the steps before `t`, each face in its given winding
(Lemma B).
-/

namespace Chambers

variable {n : ℕ}

/-- The directed edge `u → v` as an integer 1-chain on ordered pairs: `[e = (u, v)] - [e = (v, u)]`, zero when
`u = v`. -/
def edgeVec (u v : Fin n) (e : Fin n × Fin n) : ℤ :=
  (if e = (u, v) then 1 else 0) - (if e = (v, u) then 1 else 0)

/-- The boundary of `f` in its given winding: the sum of its three directed edges. -/
def Tri.bdry (f : Tri n) (e : Fin n × Fin n) : ℤ := (f.dirEdges.map fun d => edgeVec d.1 d.2 e).sum

/-! ## Boundaries of triangles -/

private theorem edgeVec_self (u : Fin n) (e : Fin n × Fin n) : edgeVec u u e = 0 := by
  simp [edgeVec]

private theorem edgeVec_swap (u v : Fin n) (e : Fin n × Fin n) : edgeVec u v e = -edgeVec v u e := by
  unfold edgeVec
  ring

private theorem Tri.bdry_mk (a b c : Fin n) (e : Fin n × Fin n) :
    Tri.bdry (a, b, c) e = edgeVec a b e + edgeVec b c e + edgeVec c a e := by
  simp only [Tri.bdry, Tri.dirEdges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- A triangle with two equal corners has boundary `0`. -/
private theorem Tri.bdry_degenerate {a b c : Fin n} (h : a = b ∨ b = c ∨ c = a) (e : Fin n × Fin n) :
    Tri.bdry (a, b, c) e = 0 := by
  rw [Tri.bdry_mk]
  rcases h with h | h | h
  · rw [h, edgeVec_self, edgeVec_swap c b]
    ring
  · rw [h, edgeVec_self, edgeVec_swap c a]
    ring
  · rw [h, edgeVec_self, edgeVec_swap b a]
    ring

/-- A triangle matching a face has the face's boundary times the match. -/
private theorem Tri.bdry_of_faceMatch {x f : Tri n} (h : faceMatch x f ≠ 0) (e : Fin n × Fin n) :
    x.bdry e = faceMatch x f * f.bdry e := by
  obtain ⟨a, b, d⟩ := x
  obtain ⟨p, q, r⟩ := f
  simp only [faceMatch] at h ⊢
  split_ifs at h ⊢ with h1 h2
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1
    rcases h1 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3] <;> simp only [Tri.bdry_mk] <;>
      ring
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h2
    rcases h2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3] <;> simp only [Tri.bdry_mk] <;>
      linarith [edgeVec_swap p r e, edgeVec_swap r q e, edgeVec_swap q p e]
  · exact absurd rfl h

/-- A triangle matching a face has the face's vertices. -/
private theorem Tri.verts_of_faceMatch {x f : Tri n} (h : faceMatch x f ≠ 0) : x.verts = f.verts := by
  obtain ⟨a, b, d⟩ := x
  obtain ⟨p, q, r⟩ := f
  simp only [faceMatch] at h
  split_ifs at h with h1 h2
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1
    ext y
    simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton]
    rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> tauto
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h2
    ext y
    simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton]
    rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> tauto
  · exact absurd rfl h

/-- No face occurs twice in the list of faces. -/
private theorem Net.faces_nodup (N : Net n) : N.faces.Nodup := by
  refine (List.nodup_flatMap.mp N.dirEdges_nodup).2.imp fun {f g} hfg heq => ?_
  subst heq
  obtain ⟨a, b, d⟩ := f
  exact hfg (show (a, b) ∈ Tri.dirEdges (a, b, d) by simp [Tri.dirEdges])
    (show (a, b) ∈ Tri.dirEdges (a, b, d) by simp [Tri.dirEdges])

/-- A spanning triangle's boundary is the sum over the faces of its match times the face's boundary. -/
private theorem Net.bdry_eq_sum (N : Net n) {x : Tri n} (hx : N.Spans x.1 x.2.1 x.2.2) (e : Fin n × Fin n) :
    x.bdry e = ∑ f ∈ N.faces.toFinset, faceMatch x f * f.bdry e := by
  obtain ⟨a, b, d⟩ := x
  simp only [Net.Spans] at hx
  have hdeg : (a = b ∨ b = d ∨ d = a) → Tri.bdry (a, b, d) e =
      ∑ f ∈ N.faces.toFinset, faceMatch (a, b, d) f * f.bdry e := by
    intro hd
    rw [Tri.bdry_degenerate hd, eq_comm]
    refine Finset.sum_eq_zero fun f hf => ?_
    rw [faceMatch_eq_zero_of_degenerate (N.distinct f (List.mem_toFinset.mp hf)) hd, zero_mul]
  rcases hx with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨f, hf, hfm⟩
  · exact hdeg (Or.inl h)
  · exact hdeg (Or.inr (Or.inl h))
  · exact hdeg (Or.inr (Or.inr h))
  · rw [Finset.sum_eq_single f, Tri.bdry_of_faceMatch hfm]
    · intro g hg hgf
      have hzero : faceMatch (a, b, d) g = 0 := by
        by_contra hne
        exact hgf (N.face_eq_of_verts (List.mem_toFinset.mp hg) hf
          ((Tri.verts_of_faceMatch hne).symm.trans (Tri.verts_of_faceMatch hfm)))
      rw [hzero, zero_mul]
    · intro hf'
      exact absurd (List.mem_toFinset.mpr hf) hf'

/-! ## Sums -/

private theorem sum_map_flatMap {α β M : Type*} [AddCommMonoid M] (l : List α) (g : α → List β) (φ : β → M) :
    ((l.flatMap g).map φ).sum = (l.map fun a => ((g a).map φ).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

private theorem sum_finRange {M : Type*} [AddCommMonoid M] {m : ℕ} (g : Fin m → M) :
    ((List.finRange m).map g).sum = ∑ i, g i := by
  rw [← List.sum_toFinset g (List.nodup_finRange m)]
  congr 1
  ext i
  simp

private theorem list_sum_finset_sum {α β M : Type*} [AddCommMonoid M] (l : List α) (F : Finset β)
    (G : α → β → M) : (l.map fun x => ∑ f ∈ F, G x f).sum = ∑ f ∈ F, (l.map fun x => G x f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

private theorem next_val {c : ℕ} (i : Fin c) : (next i).val = if i.val + 1 = c then 0 else i.val + 1 := by
  show (i.val + 1) % c = _
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by have := i.isLt; omega)

private theorem next_injective {c : ℕ} : Function.Injective (next : Fin c → Fin c) := by
  intro i j h
  have h' := congrArg Fin.val h
  rw [next_val, next_val] at h'
  apply Fin.ext
  have := i.isLt
  have := j.isLt
  split_ifs at h' <;> omega

/-- Reindexing a sum over the slots by `next`. -/
private theorem sum_next {M : Type*} [AddCommMonoid M] {c : ℕ} (g : Fin c → M) : ∑ i, g (next i) = ∑ i, g i :=
  (Finite.injective_iff_bijective.mp next_injective).sum_comp g

/-- The boundary of the two triangles of a square: its four sides, for either diagonal. -/
private theorem squareTriangles_bdry (A B C D : Fin n) (d : Bool) (e : Fin n × Fin n) :
    ((squareTriangles A B C D d).map fun x => x.bdry e).sum =
      edgeVec A B e - edgeVec D C e + (edgeVec B C e - edgeVec A D e) := by
  cases d <;> simp [squareTriangles, Tri.bdry_mk] <;>
    linarith [edgeVec_swap B D e, edgeVec_swap D A e, edgeVec_swap C D e, edgeVec_swap C A e]

namespace EdgeSweep

variable {N : Net n} {c : ℕ} (S : EdgeSweep N c)

/-- The 1-chain of row `t`: the sum of its `c` steps (a pause contributes `0`). -/
def rowChain (t : Fin (S.T + 1)) (e : Fin n × Fin n) : ℤ := ∑ i : Fin c, edgeVec (S.row t i) (S.row t (next i)) e

/-- The boundary of the faces covered by the steps before `t`. -/
def coveredBdry (t : ℕ) (e : Fin n × Fin n) : ℤ :=
  (N.faces.map fun f => if S.coveredBefore t f then f.bdry e else 0).sum

/-! ## One step -/

/-- The signed number of triangles of step `s` on `f`. -/
private def stepSum (s : Fin S.T) (f : Tri n) : ℤ := ∑ i : Fin c, ((S.square s i).map (faceMatch · f)).sum

/-- The number of triangles of step `s` on `f`, either orientation. -/
private def stepCount (s : Fin S.T) (f : Tri n) : ℕ :=
  ∑ i : Fin c, ((S.square s i).filter fun x => faceMatch x f ≠ 0).length

private theorem signedCount_eq (f : Tri n) : S.signedCount f = ∑ s : Fin S.T, S.stepSum s f := by
  rw [signedCount, triangles, sum_map_flatMap, sum_finRange]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sum_map_flatMap, sum_finRange]
  rfl

private theorem coverCount_eq (f : Tri n) : S.coverCount f = ∑ s : Fin S.T, S.stepCount s f := by
  rw [coverCount, triangles, List.filter_flatMap, List.length_flatMap, sum_finRange]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [List.filter_flatMap, List.length_flatMap, sum_finRange]
  rfl

private theorem stepCount_eq_zero_iff {s : Fin S.T} {f : Tri n} :
    S.stepCount s f = 0 ↔ ∀ i, ∀ x ∈ S.square s i, faceMatch x f = 0 := by
  simp [stepCount, Finset.sum_eq_zero_iff, List.filter_eq_nil_iff]

private theorem stepSum_eq_zero {s : Fin S.T} {f : Tri n} (h : S.stepCount s f = 0) : S.stepSum s f = 0 := by
  rw [stepCount_eq_zero_iff] at h
  refine Finset.sum_eq_zero fun i _ => List.sum_eq_zero fun z hz => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  exact h i x hx

private theorem coveredBefore_iff {t : ℕ} {f : Tri n} :
    S.coveredBefore t f ↔ ∃ s : Fin S.T, s.val < t ∧ S.stepCount s f ≠ 0 := by
  unfold coveredBefore
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [Ne, stepCount_eq_zero_iff]
  constructor
  · rintro ⟨i, x, hx, hne⟩ h
    exact hne (h i x hx)
  · intro h
    by_contra h'
    exact h fun i x hx => by
      by_contra hne
      exact h' ⟨i, x, hx, hne⟩

/-- A face of a fold-free sweep of sign `σ` is covered at one step, with sign `σ`. -/
private theorem step_identity {σ : ℤ} (h : S.FoldFreeSign σ) {f : Tri n} (hf : f ∈ N.faces) (s : Fin S.T)
    (b : ℤ) :
    S.stepSum s f * b =
      σ * ((if S.coveredBefore (s.val + 1) f then b else 0) - (if S.coveredBefore s.val f then b else 0)) := by
  have hcount : ∑ s : Fin S.T, S.stepCount s f = 1 := by
    rw [← coverCount_eq]
    exact h.1.2 f hf
  have hsum : ∑ s : Fin S.T, S.stepSum s f = σ := by
    rw [← signedCount_eq]
    exact h.2 f hf
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hcount]; exact one_ne_zero)
  have hother : ∀ s, s ≠ s₀ → S.stepCount s f = 0 := by
    intro s hs
    have h1 : S.stepCount s₀ f + ∑ x ∈ Finset.univ.erase s₀, S.stepCount x f = 1 :=
      (Finset.add_sum_erase Finset.univ (fun s => S.stepCount s f) (Finset.mem_univ s₀)).trans hcount
    have h2 : ∑ x ∈ Finset.univ.erase s₀, S.stepCount x f = 0 := by omega
    exact (Finset.sum_eq_zero_iff.mp h2) s (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩)
  have hcov : ∀ t : ℕ, S.coveredBefore t f ↔ s₀.val < t := by
    intro t
    rw [coveredBefore_iff]
    constructor
    · rintro ⟨s, hst, hs⟩
      by_cases hss : s = s₀
      · subst hss
        exact hst
      · exact absurd (hother s hss) hs
    · intro ht
      exact ⟨s₀, ht, hs₀⟩
  have hstep : S.stepSum s₀ f = σ := by
    rw [← hsum, Finset.sum_eq_single s₀]
    · intro s _ hs
      exact S.stepSum_eq_zero (hother s hs)
    · intro h'
      exact absurd (Finset.mem_univ s₀) h'
  simp only [hcov]
  by_cases hss : s = s₀
  · have hval : s₀.val = s.val := by rw [hss]
    rw [← hss] at hstep
    rw [hstep, if_pos (show s₀.val < s.val + 1 by omega), if_neg (show ¬ s₀.val < s.val by omega)]
    ring
  · rw [S.stepSum_eq_zero (hother s hss)]
    have hne : s₀.val ≠ s.val := fun h => hss (Fin.ext h.symm)
    by_cases hlt : s₀.val < s.val
    · rw [if_pos (show s₀.val < s.val + 1 by omega), if_pos hlt]
      ring
    · rw [if_neg (show ¬ s₀.val < s.val + 1 by omega), if_neg hlt]
      ring

private theorem coveredBdry_eq (t : ℕ) (e : Fin n × Fin n) :
    S.coveredBdry t e = ∑ f ∈ N.faces.toFinset, if S.coveredBefore t f then f.bdry e else 0 :=
  (List.sum_toFinset _ N.faces_nodup).symm

/-- The boundary of the triangles of step `s` is the difference of rows `s` and `s + 1`. -/
private theorem step_bdry (s : Fin S.T) (e : Fin n × Fin n) :
    ∑ i : Fin c, ((S.square s i).map fun x => x.bdry e).sum = S.rowChain s.castSucc e - S.rowChain s.succ e := by
  have hV : ∑ i : Fin c, edgeVec (S.row s.castSucc (next i)) (S.row s.succ (next i)) e =
      ∑ i : Fin c, edgeVec (S.row s.castSucc i) (S.row s.succ i) e :=
    sum_next fun j => edgeVec (S.row s.castSucc j) (S.row s.succ j) e
  simp only [square, squareTriangles_bdry]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hV, sub_self, add_zero]
  rfl

/-- The boundary of the triangles of step `s`, face by face. -/
private theorem step_bdry_faces (hS : S.ValidFamily) (s : Fin S.T) (e : Fin n × Fin n) :
    ∑ i : Fin c, ((S.square s i).map fun x => x.bdry e).sum =
      ∑ f ∈ N.faces.toFinset, S.stepSum s f * f.bdry e := by
  have hspan : ∀ i, ∀ x ∈ S.square s i, N.Spans x.1 x.2.1 x.2.2 := fun i x hx =>
    hS.2.2.2.2 x (List.mem_flatMap.mpr ⟨s, List.mem_finRange s, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hx⟩⟩)
  calc ∑ i : Fin c, ((S.square s i).map fun x => x.bdry e).sum
      = ∑ i : Fin c, ((S.square s i).map fun x => ∑ f ∈ N.faces.toFinset, faceMatch x f * f.bdry e).sum :=
        Finset.sum_congr rfl fun i _ =>
          congrArg List.sum (List.map_congr_left fun x hx => N.bdry_eq_sum (hspan i x hx) e)
    _ = ∑ i : Fin c, ∑ f ∈ N.faces.toFinset, ((S.square s i).map fun x => faceMatch x f * f.bdry e).sum :=
        Finset.sum_congr rfl fun i _ => list_sum_finset_sum _ _ _
    _ = ∑ f ∈ N.faces.toFinset, ∑ i : Fin c, ((S.square s i).map fun x => faceMatch x f * f.bdry e).sum :=
        Finset.sum_comm
    _ = ∑ f ∈ N.faces.toFinset, S.stepSum s f * f.bdry e := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [stepSum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [List.sum_map_mul_right]

/-- G1 (Lemma B): in a fold-free sweep of sign `σ`, row `t` is `-σ` times the boundary of what it has covered. -/
theorem rowChain_eq {σ : ℤ} (h : S.FoldFreeSign σ) (t : Fin (S.T + 1)) :
    S.rowChain t = fun e => -σ * S.coveredBdry t e := by
  have hS : S.ValidFamily := h.1.1.1
  funext e
  have key : ∀ m (hm : m ≤ S.T), S.rowChain ⟨m, Nat.lt_succ_of_le hm⟩ e = -σ * S.coveredBdry m e := by
    intro m hm
    induction m with
    | zero =>
      have h0 : S.rowChain ⟨0, Nat.lt_succ_of_le hm⟩ e = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [show S.row ⟨0, Nat.lt_succ_of_le hm⟩ (next i) = S.row ⟨0, Nat.lt_succ_of_le hm⟩ i from
          hS.2.1 (next i) i, edgeVec_self]
      have h1 : S.coveredBdry 0 e = 0 := by
        refine List.sum_eq_zero fun z hz => ?_
        obtain ⟨f, -, rfl⟩ := List.mem_map.mp hz
        rw [if_neg]
        rintro ⟨s, hs, -⟩
        exact Nat.not_lt_zero _ hs
      rw [h0, h1, mul_zero]
    | succ m ih =>
      have ih' := ih (by omega)
      have hstep := (S.step_bdry ⟨m, by omega⟩ e).symm.trans (S.step_bdry_faces hS ⟨m, by omega⟩ e)
      have hfaces : ∑ f ∈ N.faces.toFinset, S.stepSum ⟨m, by omega⟩ f * f.bdry e =
          σ * (S.coveredBdry (m + 1) e - S.coveredBdry m e) := by
        rw [S.coveredBdry_eq, S.coveredBdry_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun f hf => S.step_identity h (List.mem_toFinset.mp hf) _ (f.bdry e)
      have hcs : S.rowChain (Fin.castSucc ⟨m, by omega⟩) e = S.rowChain ⟨m, by omega⟩ e := rfl
      have hsu : S.rowChain (Fin.succ ⟨m, by omega⟩) e = S.rowChain ⟨m + 1, Nat.lt_succ_of_le hm⟩ e := rfl
      rw [hcs, hsu] at hstep
      linarith
  exact key t.val (Nat.lt_succ_iff.mp t.isLt)

end EdgeSweep

end Chambers
