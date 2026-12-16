import Chambers.SixNet.Lower
import Chambers.SixNet.Upper.EulerEnd225

/-!
# Regions of faces and their rims (spec notes/g1-specs/2026-12-16-peeling-r1.md)

`A` is a set of faces of a net `N`, and `W` a symmetric relation on vertices: the *walls*, edges that count as cut open.
The *frontier* of `A` is the set of directed edges with the face on their left in `A` and either the face on their right
off `A` or a wall; its number of elements is the total boundary length (a wall with `A` on both sides counts
twice). A vertex is *interior* when all its faces
are in `A` and no wall ends at it. A *rim edge* is an edge of the net that is not an open edge of `A`.

`RimConn N A W`: some vertex is not interior, and the vertices that are not interior are joined by rim edges. This is
the only topology the peeling bound uses. The count (`rim_count`): then `|A| + 2 ≤ 2 |interior| + |frontier|`.
-/

namespace Chambers.Disc

open Classical PC Matrix

variable {n : ℕ} {N : Net n} {A C : Finset (Tri n)} {W : Fin n → Fin n → Prop}

/-- The directed edges with the face on their left in `A`, and the face on their right off `A` or the edge a wall. -/
noncomputable def frontier (N : Net n) (A : Finset (Tri n)) (W : Fin n → Fin n → Prop) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => e ∈ dirEdges N.faces ∧ N.faceOf e.1 e.2 ∈ A ∧ (N.faceOf e.2 e.1 ∉ A ∨ W e.1 e.2)

/-- The vertices all of whose faces are in `A` and at which no wall ends. -/
noncomputable def interior (N : Net n) (A : Finset (Tri n)) (W : Fin n → Fin n → Prop) : Finset (Fin n) :=
  Finset.univ.filter fun v => (∀ f ∈ N.faces, v ∈ f.verts → f ∈ A) ∧ ∀ w, (v, w) ∈ dirEdges N.faces → ¬ W v w

/-- Two faces of `A` with a common edge that is not a wall. -/
def Step (A : Finset (Tri n)) (W : Fin n → Fin n → Prop) (f g : Tri n) : Prop :=
  f ∈ A ∧ g ∈ A ∧ ∃ e ∈ f.dirEdges, (e.2, e.1) ∈ g.dirEdges ∧ ¬ W e.1 e.2

/-- The faces of `A` are connected through edges that are not walls. -/
def Conn (A : Finset (Tri n)) (W : Fin n → Fin n → Prop) : Prop :=
  ∀ f ∈ A, ∀ g ∈ A, Relation.ReflTransGen (Step A W) f g

/-- `u → w` is an edge of the net that is not an open edge of `A`: a face beside it is off `A`, or it is a wall. -/
def Rim (N : Net n) (A : Finset (Tri n)) (W : Fin n → Fin n → Prop) (u w : Fin n) : Prop :=
  (u, w) ∈ dirEdges N.faces ∧ ¬ (N.faceOf u w ∈ A ∧ N.faceOf w u ∈ A ∧ ¬ W u w)

/-- Some vertex is not interior, and any two such vertices are joined by a path of rim edges. -/
def RimConn (N : Net n) (A : Finset (Tri n)) (W : Fin n → Fin n → Prop) : Prop :=
  (∃ v, v ∉ interior N A W) ∧
    ∀ u v, u ∉ interior N A W → v ∉ interior N A W → Relation.ReflTransGen (Rim N A W) u v

/-! ## Basic facts -/

theorem mem_frontier {e : Fin n × Fin n} : e ∈ frontier N A W ↔
    e ∈ dirEdges N.faces ∧ N.faceOf e.1 e.2 ∈ A ∧ (N.faceOf e.2 e.1 ∉ A ∨ W e.1 e.2) := by
  simp [frontier]

theorem mem_interior {v : Fin n} : v ∈ interior N A W ↔
    (∀ f ∈ N.faces, v ∈ f.verts → f ∈ A) ∧ ∀ w, (v, w) ∈ dirEdges N.faces → ¬ W v w := by
  simp [interior]

theorem Rim.symm (hW : ∀ u w, W u w → W w u) {u w : Fin n} (h : Rim N A W u w) : Rim N A W w u :=
  ⟨N.dirEdges_symm _ h.1, fun h' => h.2 ⟨h'.2.1, h'.1, fun hw => h'.2.2 (hW _ _ hw)⟩⟩

/-- The left end of an edge is on the face to the left of the edge. -/
theorem fst_mem_faceOf {u w : Fin n} (h : (u, w) ∈ dirEdges N.faces) : u ∈ (N.faceOf u w).verts :=
  (Tri.mem_verts_of_mem_dirEdges (N.faceOf_spec h).2).1

theorem snd_mem_faceOf {u w : Fin n} (h : (u, w) ∈ dirEdges N.faces) : w ∈ (N.faceOf u w).verts :=
  (Tri.mem_verts_of_mem_dirEdges (N.faceOf_spec h).2).2

/-- A rim edge has no interior end. -/
theorem Rim.left {u w : Fin n} (h : Rim N A W u w) : u ∉ interior N A W := fun hu => by
  obtain ⟨h1, h2⟩ := mem_interior.mp hu
  exact h.2 ⟨h1 _ (N.faceOf_spec h.1).1 (fst_mem_faceOf h.1),
    h1 _ (N.faceOf_spec (N.dirEdges_symm _ h.1)).1 (snd_mem_faceOf (N.dirEdges_symm _ h.1)), h2 _ h.1⟩

theorem Rim.right (hW : ∀ u w, W u w → W w u) {u w : Fin n} (h : Rim N A W u w) : w ∉ interior N A W :=
  (h.symm hW).left

theorem rim_of_frontier {e : Fin n × Fin n} (h : e ∈ frontier N A W) : Rim N A W e.1 e.2 := by
  obtain ⟨h1, -, h3⟩ := mem_frontier.mp h
  exact ⟨h1, fun h' => h3.elim (fun h => h h'.2.1) h'.2.2⟩

/-! ## The directed edges of the faces of `A` -/

/-- The directed edges whose left face is in `A`. -/
noncomputable def leftEdges (N : Net n) (A : Finset (Tri n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => e ∈ dirEdges N.faces ∧ N.faceOf e.1 e.2 ∈ A

theorem card_dirEdges_filter {f : Tri n} (hd : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) :
    (Finset.univ.filter fun e => e ∈ f.dirEdges).card = 3 := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨h1, h2, h3⟩ := hd
  have : (Finset.univ.filter fun e => e ∈ Tri.dirEdges (a, b, c)) = {(a, b), (b, c), (c, a)} := by
    ext e; simp [Tri.dirEdges]
  simp only at h1 h2 h3
  rw [this, Finset.card_insert_of_notMem (by simp [h1, h3.symm]), Finset.card_pair (by simp [h2])]

/-- A sum over the directed edges of the faces of `A`, face by face. -/
theorem sum_leftEdges (hA : ∀ f ∈ A, f ∈ N.faces) (φ : Fin n × Fin n → ℕ) :
    ∑ e ∈ leftEdges N A, φ e = ∑ f ∈ A, ∑ e ∈ Finset.univ.filter (fun e => e ∈ f.dirEdges), φ e := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := leftEdges N A) (t := A) (g := fun e => N.faceOf e.1 e.2)
    (fun e he => (Finset.mem_filter.mp he).2.2)]
  refine Finset.sum_congr rfl fun f hf => Finset.sum_congr ?_ fun _ _ => rfl
  ext e
  simp only [leftEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨h1, -⟩, rfl⟩
    exact (N.faceOf_spec h1).2
  · intro h
    have h1 := N.faceOf_eq_of_mem (hA f hf) h
    exact ⟨⟨N.mem_dirEdges_of_mem_face (hA f hf) h, h1 ▸ hf⟩, h1⟩

theorem card_leftEdges (hA : ∀ f ∈ A, f ∈ N.faces) : (leftEdges N A).card = 3 * A.card := by
  have h := sum_leftEdges hA (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [h, Finset.sum_congr rfl fun f hf => card_dirEdges_filter (N.distinct f (hA f hf)), Finset.sum_const, smul_eq_mul,
    mul_comm]

/-! ## The count -/

/-- The edges of the net that are rim edges of `A`. -/
abbrev RimEdge (N : Net n) (A : Finset (Tri n)) (W : Fin n → Fin n → Prop) := {e : N.UEdge // Rim N A W e.1.1 e.1.2}

/-- The edges of the net that are not rim edges: each gives two directed edges. -/
theorem two_mul_card_rimEdge (hA : ∀ f ∈ A, f ∈ N.faces) (hW : ∀ u w, W u w → W w u) :
    2 * Fintype.card (RimEdge N A W) + 3 * A.card = 3 * N.faces.length + (frontier N A W).card := by
  set S : Finset (Fin n × Fin n) := leftEdges N A \ frontier N A W with hS
  have hmem (e : Fin n × Fin n) : e ∈ S ↔ e ∈ dirEdges N.faces ∧ ¬ Rim N A W e.1 e.2 := by
    simp only [hS, Finset.mem_sdiff, leftEdges, Finset.mem_filter, Finset.mem_univ, true_and, mem_frontier, Rim]
    tauto
  have hsub : frontier N A W ⊆ leftEdges N A := fun e he => by
    obtain ⟨h1, h2, -⟩ := mem_frontier.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
  have hc : S.card + (frontier N A W).card = 3 * A.card := by
    rw [hS, Finset.card_sdiff_add_card_eq_card hsub, card_leftEdges hA]
  have hlt : (S.filter fun e => e.1 < e.2).card = Fintype.card {e : N.UEdge // ¬ Rim N A W e.1.1 e.1.2} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun e => ⟨⟨e.1, (Finset.mem_filter.mp e.2).2,
      ((hmem _).mp (Finset.mem_filter.mp e.2).1).1⟩,
      ((hmem _).mp (Finset.mem_filter.mp e.2).1).2⟩,
      fun e => ⟨e.1.1, Finset.mem_filter.mpr ⟨(hmem _).mpr ⟨e.1.2.2, e.2⟩, e.1.2.1⟩⟩, fun _ => rfl, fun _ => rfl⟩
  have hgt : (S.filter fun e => ¬ e.1 < e.2).card = (S.filter fun e => e.1 < e.2).card := by
    refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
    · intro e he
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
      obtain ⟨h3, h4⟩ := (hmem _).mp h1
      exact Finset.mem_filter.mpr ⟨(hmem _).mpr ⟨N.dirEdges_symm _ h3, fun h => h4 (h.symm hW)⟩,
        lt_of_le_of_ne (not_lt.mp h2) (N.dirEdge_ne h3).symm⟩
    · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩
    · intro e he
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
      obtain ⟨h3, h4⟩ := (hmem _).mp h1
      exact ⟨(e.2, e.1), Finset.mem_filter.mpr ⟨(hmem _).mpr ⟨N.dirEdges_symm _ h3, fun h => h4 (h.symm hW)⟩,
        not_lt.mpr h2.le⟩, rfl⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun e => e.1 < e.2)
  have hcompl := Fintype.card_subtype_compl (fun e : N.UEdge => Rim N A W e.1.1 e.1.2)
  have hle := Fintype.card_subtype_le (fun e : N.UEdge => Rim N A W e.1.1 e.1.2)
  have hall := N.two_mul_card_uedge
  simp only [RimEdge]
  omega

/-- An edge that is not a rim edge is not on a face off `A`. -/
theorem d2Q_eq_zero {e : N.UEdge} (he : ¬ Rim N A W e.1.1 e.1.2) {i : Fin N.faces.length} (hi : N.faces[i] ∉ A) :
    R209.d2Q N e i = 0 := by
  have h : N.faceOf e.1.1 e.1.2 ∈ A ∧ N.faceOf e.1.2 e.1.1 ∈ A := by
    by_contra hn
    exact he ⟨e.2.2, fun h => hn ⟨h.1, h.2.1⟩⟩
  obtain ⟨j, hj⟩ := N.exists_face_index (N.faceOf_spec e.2.2).1
  obtain ⟨k, hk⟩ := N.exists_face_index (N.faceOf_spec (N.dirEdges_symm _ e.2.2)).1
  have hs := R209.d2Q_apply N (Pi.single i 1) e j k hj hk
  rw [Matrix.mulVec_single_one] at hs
  have hij : j ≠ i := by rintro rfl; exact hi (hj ▸ h.1)
  have hik : k ≠ i := by rintro rfl; exact hi (hk ▸ h.2)
  rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik, sub_zero] at hs
  exact hs

/-- **The count.** A nonempty set `A` of faces whose rim is connected has `|A| + 2 ≤ 2 |interior| + |frontier|`. -/
theorem rim_count (hA : ∀ f ∈ A, f ∈ N.faces) (hne : A.Nonempty) (hW : ∀ u w, W u w → W w u) (hR : RimConn N A W) :
    A.card + 2 ≤ 2 * (interior N A W).card + (frontier N A W).card := by
  let X := {v : Fin n // v ∉ interior N A W}
  let R := {i : Fin N.faces.length // N.faces[i] ∉ A}
  let M₁ : Matrix X (RimEdge N A W) ℚ := fun v e => R209.d1Q N v.1 e.1
  let M₂ : Matrix (RimEdge N A W) R ℚ := fun e i => R209.d2Q N e.1 i.1
  obtain ⟨⟨v₀, hv₀⟩, hconn⟩ := hR
  -- the two families are orthogonal
  have hzero : M₁ * M₂ = 0 := by
    ext v i
    have h := congrFun (congrFun (R209.d1Q_mul_d2Q (N := N)) v.1) i.1
    rw [Matrix.mul_apply, Matrix.zero_apply] at h ⊢
    rw [← h]
    refine Fintype.sum_of_injective (Subtype.val : RimEdge N A W → N.UEdge) Subtype.val_injective _ _ ?_ fun _ => rfl
    intro e he
    have hn : ¬ Rim N A W e.1.1 e.1.2 := fun h => he ⟨⟨e, h⟩, rfl⟩
    rw [d2Q_eq_zero hn i.2, mul_zero]
  -- functions on `X` constant along rim edges are constant
  have hr₁ : M₁.rank + 1 = Fintype.card X := by
    have hker : LinearMap.ker M₁ᵀ.mulVecLin = Submodule.span ℚ {1} := by
      ext P
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
      have happ (e : RimEdge N A W) : (M₁ᵀ *ᵥ P) e = P ⟨e.1.1.1, e.2.left⟩ - P ⟨e.1.1.2, e.2.right hW⟩ := by
        have ha : ∀ v : X, (v.1 = e.1.1.1 ↔ v = ⟨e.1.1.1, e.2.left⟩) := fun v =>
          ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
        have hb : ∀ v : X, (v.1 = e.1.1.2 ↔ v = ⟨e.1.1.2, e.2.right hW⟩) := fun v =>
          ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M₁, R209.d1Q, ha, hb, sub_mul, ite_mul, one_mul,
          zero_mul, Finset.sum_sub_distrib]
        refine congrArg₂ _ ?_ ?_ <;>
          rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) (fun b _ hb => if_neg hb), if_pos rfl]
      constructor
      · intro hP
        have hstep : ∀ u w, Rim N A W u w → ∀ (hu : u ∉ interior N A W) (hw : w ∉ interior N A W),
            P ⟨u, hu⟩ = P ⟨w, hw⟩ := by
          intro u w h hu hw
          rcases lt_or_gt_of_ne (N.dirEdge_ne h.1) with hlt | hlt
          · have := congrFun hP ⟨⟨(u, w), hlt, h.1⟩, h⟩
            rw [happ] at this
            exact sub_eq_zero.mp this
          · have := congrFun hP ⟨⟨(w, u), hlt, N.dirEdges_symm _ h.1⟩, h.symm hW⟩
            rw [happ] at this
            exact (sub_eq_zero.mp this).symm
        refine ⟨P ⟨v₀, hv₀⟩, funext fun v => ?_⟩
        have hall : ∀ w, Relation.ReflTransGen (Rim N A W) v₀ w → ∀ hw : w ∉ interior N A W,
            P ⟨v₀, hv₀⟩ = P ⟨w, hw⟩ := by
          intro w h
          induction h with
          | refl => intro _; rfl
          | tail _ hab ih => intro hw; exact (ih hab.left).trans (hstep _ _ hab _ _)
        simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        exact hall v.1 (hconn _ _ hv₀ v.2) v.2
      · rintro ⟨a, rfl⟩
        funext e
        rw [happ]
        simp
    have hone : (1 : X → ℚ) ≠ 0 := fun h => by simpa using congrFun h ⟨v₀, hv₀⟩
    have h := LinearMap.finrank_range_add_finrank_ker M₁ᵀ.mulVecLin
    rw [hker, finrank_span_singleton hone, Module.finrank_fintype_fun_eq_card] at h
    rw [← Matrix.rank_transpose]
    exact h
  -- the boundaries of the faces off `A` are independent
  have hr₂ : M₂.rank = Fintype.card R := by
    have hker : LinearMap.ker M₂.mulVecLin = ⊥ := by
      refine le_antisymm (fun q hq => ?_) bot_le
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hq
      let B : Fin N.faces.length → ℚ := fun i => if h : N.faces[i] ∉ A then q ⟨i, h⟩ else 0
      have hB : B ∈ LinearMap.ker (R209.d2Q N).mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        funext e
        have hsum : (R209.d2Q N *ᵥ B) e = ∑ i : R, R209.d2Q N e i.1 * q i := by
          symm
          refine Fintype.sum_of_injective (Subtype.val : R → Fin N.faces.length) Subtype.val_injective _ _ ?_ ?_
          · intro i hi
            have hn : ¬ N.faces[i] ∉ A := fun h => hi ⟨⟨i, h⟩, rfl⟩
            simp only [B, dif_neg hn, mul_zero]
          · intro i
            simp only [B, dif_pos i.2]
        rw [hsum, Pi.zero_apply]
        by_cases he : Rim N A W e.1.1 e.1.2
        · exact congrFun hq ⟨e, he⟩
        · exact Finset.sum_eq_zero fun i _ => by rw [d2Q_eq_zero he i.2, zero_mul]
      rw [R209.ker_d2Q, Submodule.mem_span_singleton] at hB
      obtain ⟨a, ha⟩ := hB
      obtain ⟨f, hf⟩ := hne
      obtain ⟨j, hj⟩ := N.exists_face_index (hA f hf)
      have ha0 : a = 0 := by
        have h := congrFun ha j
        have hn : ¬ N.faces[j] ∉ A := by rw [hj]; exact fun h => h hf
        simpa only [B, dif_neg hn, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] using h
      rw [Submodule.mem_bot]
      funext i
      have h := congrFun ha i.1
      simp only [B, dif_pos i.2, ha0, Pi.smul_apply, smul_eq_mul, zero_mul] at h
      exact h.symm
    have h := LinearMap.finrank_range_add_finrank_ker M₂.mulVecLin
    rw [hker, finrank_bot, Module.finrank_fintype_fun_eq_card, add_zero] at h
    exact h
  have hle := Matrix.rank_add_rank_le_card_of_mul_eq_zero hzero
  rw [hr₂] at hle
  have hE := two_mul_card_rimEdge (N := N) hA hW
  have hX : Fintype.card X + (interior N A W).card = n := by
    have h := Fintype.card_subtype_compl (fun v : Fin n => v ∈ interior N A W)
    have h' := Finset.card_le_univ (interior N A W)
    rw [Fintype.card_coe, Fintype.card_fin] at h
    rw [Fintype.card_fin] at h'
    change Fintype.card {v : Fin n // v ∉ interior N A W} + _ = n
    omega
  have hRc : Fintype.card R + A.card = N.faces.length := by
    have h := Fintype.card_subtype_compl (fun i : Fin N.faces.length => N.faces[i] ∈ A)
    have h' := Fintype.card_subtype_le (fun i : Fin N.faces.length => N.faces[i] ∈ A)
    have hc : Fintype.card {i : Fin N.faces.length // N.faces[i] ∈ A} = A.card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr (Equiv.ofBijective (fun i => (⟨N.faces[i.1], i.2⟩ : A)) ⟨fun i j h => ?_, fun f => ?_⟩)
      · exact Subtype.ext (N.face_index_inj (congrArg Subtype.val h))
      · obtain ⟨i, hi⟩ := N.exists_face_index (hA f.1 f.2)
        exact ⟨⟨i, by rw [hi]; exact f.2⟩, Subtype.ext hi⟩
    rw [Fintype.card_fin] at h h'
    change Fintype.card {i : Fin N.faces.length // ¬ N.faces[i] ∈ A} + _ = _
    omega
  have hF := N.faces_add_four
  omega

end Chambers.Disc
