import Chambers.Grow.Gap

/-!
# Subtracting the faces between two paths (spec notes/g1-specs/2026-12-16-strip-r1.md, R)

`Ccw N x y z`: the vertices `x, y, z` are the corners, counterclockwise, of a face of `N`. The *rung* at the lattice
point `(s, y)` is the edge to `(s, y + 1)`; its two triangles are `(s, y), (s + 1, y + 1), (s, y + 1)` and
`(s − 1, y), (s, y), (s, y + 1)`. If the triangles of the rungs between the paths `Y₁ ≤ Y₂` go to different faces, all
in `C`, and `C` is on the left of the walk along `Y₁`, then `C` without these faces is on the left of the walk along
`Y₂` (`Bounds.sub_rungs`). -/

namespace Chambers.Grow

open Classical PC Chambers.Disc

variable {n c b : ℕ} {N : Net n} {x y z : Fin n}

/-- `x, y, z` are the corners, counterclockwise, of a face of `N`. -/
def Ccw (N : Net n) (x y z : Fin n) : Prop := (x, y) ∈ dirEdges N.faces ∧ N.succAt x y = z

namespace Ccw

theorem rot (h : Ccw N x y z) : Ccw N y z x := by
  obtain ⟨h1, rfl⟩ := h
  exact ⟨dir_next h1, succAt_next h1⟩

theorem face (h : Ccw N x y z) : N.faceOf x y ∈ N.faces := (N.faceOf_spec h.1).1

theorem faceOf_rot (h : Ccw N x y z) : N.faceOf y z = N.faceOf x y := by
  obtain ⟨h1, rfl⟩ := h
  exact faceOf_next h1

theorem verts (h : Ccw N x y z) : (N.faceOf x y).verts = {x, y, z} := by
  obtain ⟨h1, rfl⟩ := h
  exact verts_faceOf h1

theorem match_one (h : Ccw N x y z) : faceMatch (x, y, z) (N.faceOf x y) = 1 := by
  obtain ⟨h1, rfl⟩ := h
  exact faceMatch_faceOf h1

theorem indicator (h : Ccw N x y z) {f : Tri n} (hf : f ∈ N.faces) :
    faceMatch (x, y, z) f = if f = N.faceOf x y then 1 else 0 :=
  R183.positive_match_indicator h.face h.match_one f hf

theorem ne (h : Ccw N x y z) : x ≠ y := ne_of_dir h.1

/-- The boundary of the face is the sum of its three steps. -/
theorem bdry (h : Ccw N x y z) (e : Fin n × Fin n) :
    (N.faceOf x y).bdry e = edgeVec x y e + edgeVec y z e + edgeVec z x e := by
  obtain ⟨h1, rfl⟩ := h
  rcases faceOf_cases h1 with k | k | k <;> rw [k, SixNetLower.bdry_mk] <;> ring

end Ccw

/-- The two triangles of the rung at `(s, y)`. -/
def rungFace (N : Net n) (Φ : ℤ → ℤ → Fin n) : Bool × ℤ × ℤ → Tri n
  | (true, s, y) => N.faceOf (Φ s y) (Φ (s + 1) (y + 1))
  | (false, s, y) => N.faceOf (Φ (s - 1) y) (Φ s y)

/-- The two triangles of the rung at `(s, y)` go to faces of `N`. -/
def Rung (N : Net n) (Φ : ℤ → ℤ → Fin n) (s y : ℤ) : Prop :=
  Ccw N (Φ s y) (Φ (s + 1) (y + 1)) (Φ s (y + 1)) ∧ Ccw N (Φ (s - 1) y) (Φ s y) (Φ s (y + 1))

/-- The rungs, with a choice of one of the two triangles, between the paths `Y₁` and `Y₂` in the columns
`0, …, c − 1`. -/
noncomputable def between (c : ℕ) (Y₁ Y₂ : ℤ → ℤ) : Finset (Bool × ℤ × ℤ) :=
  (Finset.univ : Finset Bool) ×ˢ
    ((Finset.Ico (0 : ℤ) c).biUnion fun s => (Finset.Ico (Y₁ s) (Y₂ s)).image fun y => (s, y))

theorem mem_between {Y₁ Y₂ : ℤ → ℤ} {t : Bool} {s y : ℤ} :
    (t, s, y) ∈ between c Y₁ Y₂ ↔ (0 ≤ s ∧ s < c) ∧ Y₁ s ≤ y ∧ y < Y₂ s := by
  simp only [between, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Ico,
    Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨a, h1, b, h2, rfl, rfl⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨s, h1, y, h2, rfl, rfl⟩

theorem sum_between {M : Type*} [AddCommMonoid M] {Y₁ Y₂ : ℤ → ℤ} (g : Bool × ℤ × ℤ → M) :
    ∑ i ∈ between c Y₁ Y₂, g i =
      ∑ s ∈ Finset.Ico (0 : ℤ) c, ∑ y ∈ Finset.Ico (Y₁ s) (Y₂ s), (g (true, s, y) + g (false, s, y)) := by
  rw [between, Finset.sum_product, Fintype.sum_bool]
  have h : ∀ t : Bool, ∑ p ∈ (Finset.Ico (0 : ℤ) c).biUnion fun s => (Finset.Ico (Y₁ s) (Y₂ s)).image fun y => (s, y),
      g (t, p) = ∑ s ∈ Finset.Ico (0 : ℤ) c, ∑ y ∈ Finset.Ico (Y₁ s) (Y₂ s), g (t, s, y) := by
    intro t
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun s _ => Finset.sum_image fun a _ b _ h => (Prod.mk.inj h).2
    · intro s _ s' _ hs
      rw [Function.onFun, Finset.disjoint_left]
      rintro p h1 h2
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨y', -, h3⟩ := Finset.mem_image.mp h2
      exact hs (Prod.mk.inj h3).1.symm
  rw [h, h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_add_distrib.symm

theorem card_between {Y₁ Y₂ : ℤ → ℤ} (h : ∀ s, Y₁ s ≤ Y₂ s) :
    ((between c Y₁ Y₂).card : ℤ) = 2 * ∑ s ∈ Finset.Ico (0 : ℤ) c, (Y₂ s - Y₁ s) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, sum_between, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have := h s
  simp only [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
  push_cast
  rw [Int.toNat_of_nonneg (by omega)]; ring

theorem sum_Ico_eq {M : Type*} [AddCommMonoid M] (g : ℤ → M) (c : ℕ) :
    ∑ s ∈ Finset.Ico (0 : ℤ) c, g s = ∑ i ∈ Finset.range c, g i := by
  symm
  refine Finset.sum_bij (fun i _ => (i : ℤ)) (fun i hi => ?_) (fun i _ j _ h => Int.ofNat_inj.mp h)
    (fun s hs => ?_) fun i _ => rfl
  · have := Finset.mem_range.mp hi
    simp only [Finset.mem_Ico]; omega
  · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hs
    exact ⟨s.toNat, Finset.mem_range.mpr (by omega), by simp only; omega⟩

theorem sum_Ico_shift {g : ℤ → ℤ} (h : ∀ s, g (s + c) = g s) (t : ℤ) :
    ∑ s ∈ Finset.Ico (0 : ℤ) c, g (s + t) = ∑ s ∈ Finset.Ico (0 : ℤ) c, g s := by
  rw [sum_Ico_eq (fun s => g (s + t)), sum_Ico_eq g, ← sum_period h t]
  exact Finset.sum_congr rfl fun i _ => by rw [add_comm]

/-- **The chain identity.** The boundaries of the triangles between two paths add up to the difference of the chains of
the walks along them. -/
theorem chain_between {Y₁ Y₂ : ℤ → ℤ} {Φ : ℤ → ℤ → Fin n} (h₁ : Stair c b Y₁) (h₂ : Stair c b Y₂)
    (hle : ∀ s, Y₁ s ≤ Y₂ s) (hper : ∀ s y, Φ (s + c) (y + b) = Φ s y) (e : Fin n × Fin n) :
    ∑ s ∈ Finset.Ico (0 : ℤ) c, ∑ y ∈ Finset.Ico (Y₁ s) (Y₂ s),
      ((edgeVec (Φ s y) (Φ (s + 1) (y + 1)) e + edgeVec (Φ (s + 1) (y + 1)) (Φ s (y + 1)) e +
        edgeVec (Φ s (y + 1)) (Φ s y) e) + (edgeVec (Φ (s - 1) y) (Φ s y) e + edgeVec (Φ s y) (Φ s (y + 1)) e +
        edgeVec (Φ s (y + 1)) (Φ (s - 1) y) e)) =
      Net.walkChain (row c (path Φ Y₁)) e - Net.walkChain (row c (path Φ Y₂)) e := by
  set g : ℤ → ℤ → ℤ := fun s y => edgeVec (Φ s y) (Φ (s + 1) (y + 1)) e with hg
  set k : ℤ → ℤ → ℤ := fun s y => edgeVec (Φ (s - 1) y) (Φ s y) e with hk
  have hgp : ∀ s y, g (s + c) (y + b) = g s y := fun s y => by
    simp only [hg]; rw [hper, show s + (c : ℤ) + 1 = s + 1 + c by ring, show y + (b : ℤ) + 1 = y + 1 + b by ring, hper]
  have hkp : ∀ s y, k (s + c) (y + b) = k s y := fun s y => by
    simp only [hk]; rw [hper, show s + (c : ℤ) - 1 = s - 1 + c by ring, hper]
  have hterm : ∀ s y, (edgeVec (Φ s y) (Φ (s + 1) (y + 1)) e + edgeVec (Φ (s + 1) (y + 1)) (Φ s (y + 1)) e +
        edgeVec (Φ s (y + 1)) (Φ s y) e) + (edgeVec (Φ (s - 1) y) (Φ s y) e + edgeVec (Φ s y) (Φ s (y + 1)) e +
        edgeVec (Φ s (y + 1)) (Φ (s - 1) y) e) = g s y + k s y - g (s - 1) y - k (s + 1) (y + 1) := by
    intro s y
    simp only [hg, hk, sub_add_cancel, add_sub_cancel_right]
    have a1 := SixNetLower.edgeVec_swap (Φ (s + 1) (y + 1)) (Φ s (y + 1)) e
    have a2 := SixNetLower.edgeVec_swap (Φ s (y + 1)) (Φ s y) e
    have a3 := SixNetLower.edgeVec_swap (Φ s (y + 1)) (Φ (s - 1) y) e
    linarith
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  -- partial sums in a column, from the upper path
  set G : (ℤ → ℤ) → ℤ → ℤ := fun Z s => ∑ y ∈ Finset.Ico (Y₁ s) (Z s), g s y with hG
  set K : (ℤ → ℤ) → ℤ → ℤ := fun Z s => ∑ y ∈ Finset.Ico (Y₁ s) (Z s), k s y with hK
  have hIco : ∀ (f : ℤ → ℤ) (p q : ℤ), ∑ y ∈ Finset.Ico p q, f (y + b) = ∑ y ∈ Finset.Ico (p + b) (q + b), f y := by
    intro f p q
    refine Finset.sum_bij (fun y _ => y + b) (fun y hy => ?_) (fun _ _ _ _ h => by simpa using h) (fun y hy => ?_)
      fun _ _ => rfl
    · simp only [Finset.mem_Ico] at hy ⊢; omega
    · simp only [Finset.mem_Ico] at hy ⊢; exact ⟨y - b, by omega, by ring⟩
  have hIco1 : ∀ (f : ℤ → ℤ) (p q : ℤ), ∑ y ∈ Finset.Ico p q, f (y + 1) = ∑ y ∈ Finset.Ico (p + 1) (q + 1), f y := by
    intro f p q
    refine Finset.sum_bij (fun y _ => y + 1) (fun y hy => ?_) (fun _ _ _ _ h => by simpa using h) (fun y hy => ?_)
      fun _ _ => rfl
    · simp only [Finset.mem_Ico] at hy ⊢; omega
    · simp only [Finset.mem_Ico] at hy ⊢; exact ⟨y - 1, by omega, by ring⟩
  have s1 := sum_Ico_shift (c := c) (g := fun s => ∑ y ∈ Finset.Ico (Y₁ (s + 1)) (Y₂ (s + 1)), g s y) (fun s => by
    simp only
    rw [show s + (c : ℤ) + 1 = s + 1 + c by ring, h₁.per, h₂.per, ← hIco]
    exact Finset.sum_congr rfl fun y _ => hgp s y) (-1)
  have s2 := sum_Ico_shift (c := c) (g := fun s => ∑ y ∈ Finset.Ico (Y₁ s) (Y₂ s), k s y) (fun s => by
    simp only
    rw [h₁.per, h₂.per, ← hIco]
    exact Finset.sum_congr rfl fun y _ => hkp s y) 1
  simp only [← sub_eq_add_neg, sub_add_cancel] at s1
  rw [s1, ← s2]
  have hwalk : ∀ {Z : ℤ → ℤ}, Stair c b Z → Net.walkChain (row c (path Φ Z)) e =
      ∑ s ∈ Finset.Ico (0 : ℤ) c, edgeVec (Φ s (Z s)) (Φ (s + 1) (Z (s + 1))) e := by
    intro Z hZ
    rw [walkChain_row fun s => by unfold path; rw [hZ.per, hper],
      sum_Ico_eq fun s => edgeVec (Φ s (Z s)) (Φ (s + 1) (Z (s + 1))) e]
    rfl
  rw [hwalk h₁, hwalk h₂, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hIco1 (fun y => k (s + 1) y)]
  -- one column: the ends of the four sums
  have hstep : ∀ {f : ℤ → ℤ} {p q : ℤ}, p ≤ q → ∑ y ∈ Finset.Ico p (q + 1), f y = ∑ y ∈ Finset.Ico p q, f y + f q :=
    fun {f p q} h => by rw [← Finset.insert_Ico_right_eq_Ico_add_one h, Finset.sum_insert (by simp), add_comm]
  have hstep' : ∀ {f : ℤ → ℤ} {p q : ℤ}, p < q → ∑ y ∈ Finset.Ico p q, f y = f p + ∑ y ∈ Finset.Ico (p + 1) q, f y :=
    fun {f p q} h => by rw [← Finset.insert_Ico_add_one_left_eq_Ico h, Finset.sum_insert (by simp)]
  have hgs : ∀ y, edgeVec (Φ s y) (Φ (s + 1) (y + 1)) e = g s y := fun _ => rfl
  have hks : ∀ y, edgeVec (Φ s y) (Φ (s + 1) y) e = k (s + 1) y := fun y => by simp only [hk, add_sub_cancel_right]
  have l0 := hle s
  have l1 := hle (s + 1)
  rcases h₁.step s with e1 | e1 <;> rcases h₂.step s with e2 | e2 <;> rw [e1, e2] at l1 <;> simp only [e1, e2, hgs, hks]
  · rcases l0.lt_or_eq with h | h
    · rw [hstep' (f := fun y => k (s + 1) y) h, hstep (f := fun y => k (s + 1) y) (by omega : Y₁ s + 1 ≤ Y₂ s)]
      ring
    · rw [h]; simp
  · rw [hstep (f := fun y => g s y) l0, hstep' (f := fun y => k (s + 1) y) (by omega : Y₁ s < Y₂ s + 1)]
    ring
  · rw [hstep' (f := fun y => g s y) (by omega : Y₁ s < Y₂ s),
      hstep (f := fun y => k (s + 1) y) (by omega : Y₁ s + 1 ≤ Y₂ s)]
    ring
  · rcases l0.lt_or_eq with h | h
    · rw [hstep' (f := fun y => g s y) h, hstep (f := fun y => g s y) (by omega : Y₁ s + 1 ≤ Y₂ s)]
      ring
    · rw [h]; simp

/-- The faces between two paths. -/
noncomputable def used (N : Net n) (c : ℕ) (Φ : ℤ → ℤ → Fin n) (Y₁ Y₂ : ℤ → ℤ) : Finset (Tri n) :=
  (between c Y₁ Y₂).image (rungFace N Φ)

/-- **Subtracting the faces between two paths.** -/
theorem Bounds.sub_rungs {Y₁ Y₂ : ℤ → ℤ} {Φ : ℤ → ℤ → Fin n} {C : Finset (Tri n)} (h : Bounds N c (path Φ Y₁) C)
    (h₁ : Stair c b Y₁) (h₂ : Stair c b Y₂) (hle : ∀ s, Y₁ s ≤ Y₂ s)
    (hper : ∀ s y, Φ (s + c) (y + b) = Φ s y) (hr : ∀ s y, Y₁ s ≤ y → y < Y₂ s → Rung N Φ s y)
    (hinj : Set.InjOn (rungFace N Φ) (between c Y₁ Y₂)) (hC : used N c Φ Y₁ Y₂ ⊆ C) :
    Bounds N c (path Φ Y₂) (C \ used N c Φ Y₁ Y₂) := by
  refine ⟨fun s => by unfold path; rw [h₂.per, hper], fun s => ?_, fun f hf => h.sub f (Finset.mem_sdiff.mp hf).1,
    fun e => ?_⟩
  · -- the steps of the lower path
    have k0 := h.edge s
    unfold path at k0 ⊢
    have l0 := hle s
    have l1 := hle (s + 1)
    rcases h₂.step s with e2 | e2 <;> rw [e2] at l1 ⊢
    · rcases l1.lt_or_eq with h' | h'
      · rcases l0.lt_or_eq with h'' | h''
        · have := (hr s (Y₂ s - 1) (by omega) (by omega)).1.rot.1
          rw [sub_add_cancel] at this
          exact N.dirEdges_symm _ this
        · exfalso
          rcases h₁.step s with e1 | e1 <;> omega
      · rcases h₁.step s with e1 | e1
        · have h4 : Y₁ s = Y₂ s := by omega
          rwa [h', h4] at k0
        · have k' := (hr s (Y₁ s) le_rfl (by omega)).1.rot.1
          rw [show Y₁ s + 1 = Y₂ s by omega] at k'
          exact N.dirEdges_symm _ k'
    · rcases l1.lt_or_eq with h' | h'
      · have := (hr (s + 1) (Y₂ s) (by omega) (by omega)).2.rot.rot.1
        rw [add_sub_cancel_right] at this
        exact N.dirEdges_symm _ this
      · rcases h₁.step s with e1 | e1
        · omega
        · have : Y₁ s = Y₂ s := by omega
          rw [e1, this] at k0; exact k0
  · -- the winding
    have hmem : ∀ i ∈ between c Y₁ Y₂, rungFace N Φ i ∈ N.faces := fun i hi =>
      h.sub _ (hC (Finset.mem_image_of_mem _ hi))
    have hsum : ∑ f ∈ used N c Φ Y₁ Y₂, f.bdry e =
        Net.walkChain (row c (path Φ Y₁)) e - Net.walkChain (row c (path Φ Y₂)) e := by
      rw [← chain_between h₁ h₂ hle hper, used, Finset.sum_image hinj, sum_between]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y hy => ?_
      obtain ⟨y1, y2⟩ := Finset.mem_Ico.mp hy
      obtain ⟨r1, r2⟩ := hr s y y1 y2
      rw [rungFace, rungFace, r1.bdry, r2.bdry]
    have hw := h.wind e
    have key : ∀ D ⊆ N.faces.toFinset, ∑ f ∈ N.faces.toFinset, (if f ∈ D then (1 : ℤ) else 0) * f.bdry e =
        ∑ f ∈ D, f.bdry e := by
      intro D hD
      rw [← Finset.sum_subset hD fun f _ hf => by rw [if_neg hf, zero_mul]]
      exact Finset.sum_congr rfl fun f hf => by rw [if_pos hf, one_mul]
    have hCs : C ⊆ N.faces.toFinset := fun f hf => List.mem_toFinset.mpr (h.sub f hf)
    rw [key C hCs] at hw
    rw [key _ (Finset.sdiff_subset.trans hCs)]
    have := Finset.sum_sdiff (f := fun f : Tri n => f.bdry e) hC
    linarith

theorem card_used {Y₁ Y₂ : ℤ → ℤ} {Φ : ℤ → ℤ → Fin n} (hle : ∀ s, Y₁ s ≤ Y₂ s)
    (hinj : Set.InjOn (rungFace N Φ) (between c Y₁ Y₂)) :
    ((used N c Φ Y₁ Y₂).card : ℤ) = 2 * ∑ s ∈ Finset.Ico (0 : ℤ) c, (Y₂ s - Y₁ s) := by
  rw [used, Finset.card_image_of_injOn hinj, card_between hle]

end Chambers.Grow
