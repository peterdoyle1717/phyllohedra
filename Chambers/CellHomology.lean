import Chambers.NoRetreat
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod

namespace Chambers

variable {n : ℕ}

/-- A cell complex of dimension 2 by its incidences: the two ends of each edge, and the sides of each face. -/
structure Cx (V E F : Type) where
  ends : E → V × V
  sides : F → Finset E

namespace Cx

open Matrix

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (X : Cx V E F)

/-- The endpoint-incidence matrix over `ZMod 2`: `1` when the vertex is an end of the edge. It is the boundary of
the edge when its two ends differ. -/
def d1 : Matrix V E (ZMod 2) := fun v e => if v = (X.ends e).1 ∨ v = (X.ends e).2 then 1 else 0

/-- The boundary of faces, over `ZMod 2`. -/
def d2 : Matrix E F (ZMod 2) := fun e f => if e ∈ X.sides f then 1 else 0

/-- The facts of a triangulated 2-sphere used here: nonempty, no loops, `∂∂ = 0`, two faces at each edge, connected,
dually connected, and Euler characteristic 2. -/
structure Sphere : Prop where
  nonemptyV : Nonempty V
  nonemptyF : Nonempty F
  ends_ne : ∀ e, (X.ends e).1 ≠ (X.ends e).2
  boundary : X.d1 * X.d2 = 0
  two_faces : ∀ e, (Finset.univ.filter fun f => e ∈ X.sides f).card = 2
  connected : ∀ u w : V, Relation.ReflTransGen (fun a b => ∃ e, X.ends e = (a, b) ∨ X.ends e = (b, a)) u w
  dual_connected : ∀ f g : F, Relation.ReflTransGen (fun f g => ∃ e, e ∈ X.sides f ∧ e ∈ X.sides g) f g
  euler : Fintype.card V + Fintype.card F = Fintype.card E + 2

/-- In `ZMod 2` a sum of two elements vanishes exactly when the two are equal. -/
theorem scA_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b; decide

/-- In `ZMod 2` every element added to itself gives `0`. -/
theorem scA_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

/-- On a sphere, `d1ᵀ *ᵥ W` at an edge is the sum of `W` over the two ends of the edge, which differ by
`ends_ne`. -/
theorem scA_d1T_mulVec_apply {V₁ E₁ F₁ : Type} [Fintype V₁] [Fintype E₁] [Fintype F₁] [DecidableEq V₁]
    [DecidableEq E₁] {X : Cx V₁ E₁ F₁} (h : X.Sphere) (W : V₁ → ZMod 2) (e : E₁) :
    (X.d1ᵀ *ᵥ W) e = W (X.ends e).1 + W (X.ends e).2 := by
  have hne := h.ends_ne e
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, d1]
  rw [Fintype.sum_eq_add (X.ends e).1 (X.ends e).2 hne]
  · simp [hne.symm]
  · rintro x ⟨hx1, hx2⟩
    simp [hx1, hx2]

/-- On a sphere, the kernel of `d1ᵀ` is the constants: a vertex function equal at the two ends of every edge is
constant, since the edges connect the vertices (`connected`). -/
theorem scA_ker_d1T {V₁ E₁ F₁ : Type} [Fintype V₁] [Fintype E₁] [Fintype F₁] [DecidableEq V₁]
    [DecidableEq E₁] {X : Cx V₁ E₁ F₁} (h : X.Sphere) :
    LinearMap.ker X.d1ᵀ.mulVecLin = Submodule.span (ZMod 2) {1} := by
  ext W
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · intro hW
    obtain ⟨v₀⟩ := h.nonemptyV
    refine ⟨W v₀, funext fun v => ?_⟩
    have hadj : ∀ a b, (∃ e, X.ends e = (a, b) ∨ X.ends e = (b, a)) → W a = W b := by
      rintro a b ⟨e, he | he⟩
      · have h0 := congrFun hW e
        rw [scA_d1T_mulVec_apply h, Pi.zero_apply, he, scA_add_eq_zero_iff] at h0
        exact h0
      · have h0 := congrFun hW e
        rw [scA_d1T_mulVec_apply h, Pi.zero_apply, he, scA_add_eq_zero_iff] at h0
        exact h0.symm
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact reflTransGen_closed (s := fun x => W v₀ = W x) (fun a b hab ha => ha.trans (hadj a b hab))
      (h.connected v₀ v) rfl
  · rintro ⟨a, rfl⟩
    funext e
    rw [scA_d1T_mulVec_apply h]
    simp [scA_add_self]

/-- On a sphere, `d1` has rank `|V| − 1`: rank–nullity for `d1ᵀ`, whose kernel is the constants, and the rank of
the transpose. -/
theorem scA_rank_d1 {V₁ E₁ F₁ : Type} [Fintype V₁] [Fintype E₁] [Fintype F₁] [DecidableEq V₁]
    [DecidableEq E₁] {X : Cx V₁ E₁ F₁} (h : X.Sphere) : X.d1.rank = Fintype.card V₁ - 1 := by
  rw [← Matrix.rank_transpose]
  have hrn := LinearMap.finrank_range_add_finrank_ker X.d1ᵀ.mulVecLin
  have h1 : (1 : V₁ → ZMod 2) ≠ 0 := by
    obtain ⟨v⟩ := h.nonemptyV
    intro h0
    have := congrFun h0 v
    simp at this
  rw [scA_ker_d1T h, finrank_span_singleton h1, Module.finrank_fintype_fun_eq_card] at hrn
  unfold Matrix.rank
  omega

/-- On a sphere, if two distinct faces `f`, `g` have the edge `e` as a side, they are its only two faces
(`two_faces`), and `d2 *ᵥ A` at `e` is `A f + A g`. -/
theorem scA_d2_mulVec_apply {X : Cx V E F} (h : X.Sphere) (A : F → ZMod 2) {e : E} {f g : F}
    (hf : e ∈ X.sides f) (hg : e ∈ X.sides g) (hfg : f ≠ g) :
    (X.d2 *ᵥ A) e = A f + A g := by
  have hsub : ({f, g} : Finset F) ⊆ Finset.univ.filter fun k => e ∈ X.sides k := by
    intro k hk
    rw [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_filter]
    rcases hk with rfl | rfl
    · exact ⟨Finset.mem_univ _, hf⟩
    · exact ⟨Finset.mem_univ _, hg⟩
  have hEq : ({f, g} : Finset F) = Finset.univ.filter fun k => e ∈ X.sides k :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [h.two_faces e, Finset.card_pair hfg]))
  simp only [Matrix.mulVec, dotProduct, d2]
  rw [Fintype.sum_eq_add f g hfg]
  · rw [if_pos hf, if_pos hg, one_mul, one_mul]
  · rintro k ⟨hkf, hkg⟩
    have hk : k ∉ ({f, g} : Finset F) := by
      rw [Finset.mem_insert, Finset.mem_singleton]
      rintro (hk | hk)
      · exact hkf hk
      · exact hkg hk
    rw [hEq, Finset.mem_filter] at hk
    rw [if_neg (fun hk' => hk ⟨Finset.mem_univ _, hk'⟩), zero_mul]

/-- On a sphere, the kernel of `d2` is the constants: a face function equal across every edge is constant, since
the faces are dually connected (`dual_connected`). -/
theorem scA_ker_d2 {X : Cx V E F} (h : X.Sphere) :
    LinearMap.ker X.d2.mulVecLin = Submodule.span (ZMod 2) {1} := by
  ext A
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · intro hA
    obtain ⟨f₀⟩ := h.nonemptyF
    refine ⟨A f₀, funext fun g => ?_⟩
    have hadj : ∀ f g, (∃ e, e ∈ X.sides f ∧ e ∈ X.sides g) → A f = A g := by
      rintro f g ⟨e, hf, hg⟩
      by_cases hfg : f = g
      · rw [hfg]
      · have h0 := congrFun hA e
        rw [scA_d2_mulVec_apply h A hf hg hfg, Pi.zero_apply, scA_add_eq_zero_iff] at h0
        exact h0
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact reflTransGen_closed (s := fun x => A f₀ = A x) (fun a b hab ha => ha.trans (hadj a b hab))
      (h.dual_connected f₀ g) rfl
  · rintro ⟨a, rfl⟩
    funext e
    obtain ⟨f, g, hfg, hfgEq⟩ := Finset.card_eq_two.mp (h.two_faces e)
    have hf : e ∈ X.sides f := by
      have hmem : f ∈ Finset.univ.filter fun k => e ∈ X.sides k := by
        rw [hfgEq]
        exact Finset.mem_insert_self _ _
      exact (Finset.mem_filter.mp hmem).2
    have hg : e ∈ X.sides g := by
      have hmem : g ∈ Finset.univ.filter fun k => e ∈ X.sides k := by
        rw [hfgEq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (Finset.mem_filter.mp hmem).2
    rw [scA_d2_mulVec_apply h _ hf hg hfg]
    simp [scA_add_self]

/-- On a sphere, `d2` has rank `|F| − 1`: rank–nullity, its kernel being the constants. -/
theorem scA_rank_d2 {X : Cx V E F} (h : X.Sphere) : X.d2.rank = Fintype.card F - 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker X.d2.mulVecLin
  have h1 : (1 : F → ZMod 2) ≠ 0 := by
    obtain ⟨f⟩ := h.nonemptyF
    intro h0
    have := congrFun h0 f
    simp at this
  rw [scA_ker_d2 h, finrank_span_singleton h1, Module.finrank_fintype_fun_eq_card] at hrn
  unfold Matrix.rank
  omega

/-- On a sphere, the image of `d2` is the kernel of `d1`: it lies in the kernel by `boundary`, and both have
dimension `|F| − 1`, by the two ranks, rank–nullity for `d1` and `euler`. -/
theorem scA_range_d2 {X : Cx V E F} (h : X.Sphere) :
    LinearMap.range X.d2.mulVecLin = LinearMap.ker X.d1.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, h.boundary, Matrix.mulVecLin_zero]
  · have h1 := LinearMap.finrank_range_add_finrank_ker X.d1.mulVecLin
    have h2 : Module.finrank (ZMod 2) (LinearMap.range X.d1.mulVecLin) = Fintype.card V - 1 :=
      scA_rank_d1 h
    have h3 : Module.finrank (ZMod 2) (LinearMap.range X.d2.mulVecLin) = Fintype.card F - 1 :=
      scA_rank_d2 h
    rw [Module.finrank_fintype_fun_eq_card] at h1
    have h4 := h.euler
    have h5 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr h.nonemptyV
    have h6 : 0 < Fintype.card F := Fintype.card_pos_iff.mpr h.nonemptyF
    omega

/-- A1 (Opus §3; the proof of `Net.range_inc2`). -/
theorem Sphere.cycle_bounds {X : Cx V E F} (h : X.Sphere) (z : E → ZMod 2) (hz : X.d1 *ᵥ z = 0) :
    ∃ A : F → ZMod 2, X.d2 *ᵥ A = z := by
  have hk : z ∈ LinearMap.ker X.d1.mulVecLin := hz
  rw [← scA_range_d2 h] at hk
  obtain ⟨A, hA⟩ := hk
  exact ⟨A, hA⟩

/-- On a sphere, the image of `d1ᵀ` is the kernel of `d2ᵀ`: it lies in the kernel by the transpose of `boundary`,
and both have dimension `|V| − 1`, by the two ranks, the rank of the transpose, rank–nullity for `d2ᵀ` and
`euler`. -/
theorem scA_range_d1T {X : Cx V E F} (h : X.Sphere) :
    LinearMap.range X.d1ᵀ.mulVecLin = LinearMap.ker X.d2ᵀ.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, ← Matrix.transpose_mul, h.boundary,
      Matrix.transpose_zero, Matrix.mulVecLin_zero]
  · have h1 : Module.finrank (ZMod 2) (LinearMap.range X.d1ᵀ.mulVecLin) = Fintype.card V - 1 := by
      have := scA_rank_d1 h
      rw [← Matrix.rank_transpose] at this
      exact this
    have h2 := LinearMap.finrank_range_add_finrank_ker X.d2ᵀ.mulVecLin
    have h3 : Module.finrank (ZMod 2) (LinearMap.range X.d2ᵀ.mulVecLin) = Fintype.card F - 1 := by
      have := scA_rank_d2 h
      rw [← Matrix.rank_transpose] at this
      exact this
    rw [Module.finrank_fintype_fun_eq_card] at h2
    have h4 := h.euler
    have h5 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr h.nonemptyV
    have h6 : 0 < Fintype.card F := Fintype.card_pos_iff.mpr h.nonemptyF
    omega

/-- A2 (Opus §3; the proof of `Net.cocycle_eq_cut`). -/
theorem Sphere.cocycle_cobounds {X : Cx V E F} (h : X.Sphere) (x : E → ZMod 2) (hx : X.d2ᵀ *ᵥ x = 0) :
    ∃ W : V → ZMod 2, X.d1ᵀ *ᵥ W = x := by
  have hk : x ∈ LinearMap.ker X.d2ᵀ.mulVecLin := hx
  rw [← scA_range_d1T h] at hk
  obtain ⟨W, hW⟩ := hk
  exact ⟨W, hW⟩

/-- In `ZMod 2`, `a + a = 0`. -/
theorem scB_zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

/-- In `ZMod 2`, `p + q + (q + r) = p + r`. -/
theorem scB_zmod_two_add_add_cancel (p q r : ZMod 2) : p + q + (q + r) = p + r := by
  revert p q r; decide

/-- The boundary of the indicator of an edge whose ends are `a ≠ b`, in either order, is `a + b`. (The binders
repeat the section's full list of instances, so that `walk_chain`, proved through this lemma, uses them all.) -/
theorem scB_d1_single {V E F : Type} [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E]
    [DecidableEq F] (X : Cx V E F) {e : E} {a b : V} (hab : a ≠ b)
    (he : X.ends e = (a, b) ∨ X.ends e = (b, a)) :
    X.d1 *ᵥ Pi.single e 1 = Pi.single a 1 + Pi.single b 1 := by
  rw [Matrix.mulVec_single_one]
  funext v
  rw [Matrix.col_apply]
  have hends : (v = (X.ends e).1 ∨ v = (X.ends e).2) ↔ (v = a ∨ v = b) := by
    rcases he with he | he
    · rw [he]
    · rw [he]; exact Or.comm
  simp only [d1, Pi.add_apply, Pi.single_apply]
  by_cases hva : v = a
  · have hvb : ¬ v = b := fun hvb => hab (hva.symm.trans hvb)
    rw [if_pos (hends.mpr (Or.inl hva)), if_pos hva, if_neg hvb, add_zero]
  · by_cases hvb : v = b
    · rw [if_pos (hends.mpr (Or.inr hvb)), if_neg hva, if_pos hvb, zero_add]
    · rw [if_neg (fun h => (hends.mp h).elim hva hvb), if_neg hva, if_neg hvb, add_zero]

/-- A3 (new; the generic form of `Net.exists_path_vec`): a walk along edges of an edge set `P` from `x` to `y`
gives a chain supported in `P` with boundary `x + y`. -/
theorem walk_chain (P : E → Prop) {x y : V}
    (h : Relation.ReflTransGen (fun a b => ∃ e, P e ∧ (X.ends e = (a, b) ∨ X.ends e = (b, a))) x y) :
    ∃ z : E → ZMod 2, (∀ e, z e ≠ 0 → P e) ∧ X.d1 *ᵥ z = Pi.single x 1 + Pi.single y 1 := by
  induction h with
  | refl =>
    refine ⟨0, fun e he => (he rfl).elim, ?_⟩
    rw [Matrix.mulVec_zero]
    funext v
    simp only [Pi.zero_apply, Pi.add_apply]
    exact (scB_zmod_two_add_self _).symm
  | @tail b c _ hbc ih =>
    obtain ⟨z, hz, hz'⟩ := ih
    obtain ⟨e, hPe, he⟩ := hbc
    by_cases hbc' : b = c
    · subst hbc'
      exact ⟨z, hz, hz'⟩
    · refine ⟨z + Pi.single e 1, fun e' he' => ?_, ?_⟩
      · by_cases hee : e' = e
        · rw [hee]; exact hPe
        · apply hz e'
          simpa [Pi.single_apply, hee] using he'
      · rw [Matrix.mulVec_add, hz', scB_d1_single X hbc' he]
        funext v
        simp only [Pi.add_apply]
        exact scB_zmod_two_add_add_cancel _ _ _

end Cx

/-- One pass of the search over the pairs `p :: ps` from `R` is the pass over `ps` from the list after `p`. -/
theorem scB_reachPass_cons {α : Type} [DecidableEq α] (p : α × α) (ps : List (α × α)) (R : List α) :
    reachPass (p :: ps) R = reachPass ps (if p.1 ∈ R ∧ p.2 ∉ R then p.2 :: R else R) := rfl

/-- One pass of the search keeps every element already listed. -/
theorem scB_reachPass_mono {α : Type} [DecidableEq α] (ps : List (α × α)) :
    ∀ R : List α, ∀ z ∈ R, z ∈ reachPass ps R := by
  induction ps with
  | nil => intro R z hz; exact hz
  | cons p ps ih =>
    intro R z hz
    rw [scB_reachPass_cons]
    apply ih
    split_ifs
    · exact List.mem_cons_of_mem _ hz
    · exact hz

/-- One pass of the search lists the target of every pair whose source is already listed. -/
theorem scB_reachPass_step {α : Type} [DecidableEq α] (ps : List (α × α)) :
    ∀ R : List α, ∀ p ∈ ps, p.1 ∈ R → p.2 ∈ reachPass ps R := by
  induction ps with
  | nil => intro R p hp; exact absurd hp (by simp)
  | cons q ps ih =>
    intro R p hp h1
    rw [scB_reachPass_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · apply scB_reachPass_mono
      split_ifs with hq
      · exact List.mem_cons_self
      · by_contra hn
        exact hq ⟨h1, hn⟩
    · apply ih _ p hp
      split_ifs
      · exact List.mem_cons_of_mem _ h1
      · exact h1

/-- Everything one pass of the search lists was listed before or is the target of one of the pairs. -/
theorem scB_reachPass_new {α : Type} [DecidableEq α] (ps : List (α × α)) :
    ∀ R : List α, ∀ z ∈ reachPass ps R, z ∈ R ∨ ∃ p ∈ ps, p.2 = z := by
  induction ps with
  | nil => intro R z hz; exact Or.inl hz
  | cons q ps ih =>
    intro R z hz
    rw [scB_reachPass_cons] at hz
    rcases ih _ z hz with h | ⟨p, hp, hpz⟩
    · split_ifs at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr ⟨q, List.mem_cons_self, rfl⟩
        · exact Or.inl h
      · exact Or.inl h
    · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hpz⟩

/-- The start `x` is found by the search in any number of passes. -/
theorem scB_self_mem_reachWithin {α : Type} [DecidableEq α] (ps : List (α × α)) (x : α) (k : ℕ) :
    x ∈ reachWithin ps x k := by
  induction k with
  | zero => exact List.mem_singleton_self x
  | succ k ih => exact scB_reachPass_mono ps _ x ih

/-- When `L` lists the target of every pair: after `k` passes, the search from `x` has found everything reachable
from `x` along the pairs, or it has found at least `k` distinct elements of `L`. -/
theorem scB_reach_count {α : Type} [DecidableEq α] {ps : List (α × α)} {L : List α} (hL : ∀ p ∈ ps, p.2 ∈ L)
    (x : α) (k : ℕ) :
    (∀ y, Relation.ReflTransGen (fun a b => (a, b) ∈ ps) x y → y ∈ reachWithin ps x k) ∨
      k ≤ ((reachWithin ps x k).toFinset ∩ L.toFinset).card := by
  induction k with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ k ih =>
    have hR : reachWithin ps x (k + 1) = reachPass ps (reachWithin ps x k) := rfl
    rcases ih with ih | ih
    · left
      intro y hy
      rw [hR]
      exact scB_reachPass_mono ps _ y (ih y hy)
    · by_cases hnew : ∃ z ∈ reachWithin ps x (k + 1), z ∉ reachWithin ps x k
      · right
        obtain ⟨z, hz1, hz0⟩ := hnew
        have hzL : z ∈ L := by
          rw [hR] at hz1
          rcases scB_reachPass_new ps _ z hz1 with h | ⟨p, hp, rfl⟩
          · exact absurd h hz0
          · exact hL p hp
        have hsub : (reachWithin ps x k).toFinset ∩ L.toFinset ⊆
            (reachWithin ps x (k + 1)).toFinset ∩ L.toFinset := by
          intro w hw
          simp only [Finset.mem_inter, List.mem_toFinset] at hw ⊢
          rw [hR]
          exact ⟨scB_reachPass_mono ps _ w hw.1, hw.2⟩
        have hss : (reachWithin ps x k).toFinset ∩ L.toFinset ⊂
            (reachWithin ps x (k + 1)).toFinset ∩ L.toFinset := by
          rw [Finset.ssubset_iff_of_subset hsub]
          refine ⟨z, ?_, ?_⟩
          · simp only [Finset.mem_inter, List.mem_toFinset]
            exact ⟨hz1, hzL⟩
          · simp only [Finset.mem_inter, List.mem_toFinset]
            exact fun h => hz0 h.1
        have := Finset.card_lt_card hss
        omega
      · left
        simp only [not_exists, not_and, not_not] at hnew
        have hclosed : ∀ a b, (fun a b => (a, b) ∈ ps) a b → a ∈ reachWithin ps x k →
            b ∈ reachWithin ps x k := by
          intro a b hab ha
          apply hnew b
          rw [hR]
          exact scB_reachPass_step ps _ (a, b) hab ha
        intro y hy
        rw [hR]
        exact scB_reachPass_mono ps _ y
          (reflTransGen_closed (s := fun w => w ∈ reachWithin ps x k) hclosed hy
            (scB_self_mem_reachWithin ps x k))

/-- A4 (Opus §3): completeness of the committed search `reachWithin`. -/
theorem reachWithin_complete {α : Type} [DecidableEq α] {ps : List (α × α)} {L : List α} (hL : ∀ p ∈ ps, p.2 ∈ L)
    {x y : α} (h : Relation.ReflTransGen (fun a b => (a, b) ∈ ps) x y) : y ∈ reachWithin ps x L.length := by
  rcases scB_reach_count hL x L.length with h' | h'
  · exact h' y h
  · have hsub : (reachWithin ps x L.length).toFinset ∩ L.toFinset ⊆ L.toFinset := Finset.inter_subset_right
    have hcard := List.toFinset_card_le L
    have heq : (reachWithin ps x L.length).toFinset ∩ L.toFinset = L.toFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    rcases h.cases_tail with rfl | ⟨c, -, hcy⟩
    · exact scB_self_mem_reachWithin ps _ _
    · have hy : y ∈ (reachWithin ps x L.length).toFinset ∩ L.toFinset := by
        rw [heq, List.mem_toFinset]
        exact hL (c, y) hcy
      rw [Finset.mem_inter, List.mem_toFinset] at hy
      exact hy.1

/-- A function strictly increasing on `0, …, m - 1` keeps betweenness there: for `a, b, q < m`,
`min (g a) (g b) < g q < max (g a) (g b)` iff `min a b < q < max a b`. -/
theorem scB_between_iff {g : ℕ → ℕ} {m : ℕ} (hg : ∀ i j, i < j → j < m → g i < g j) {a b q : ℕ}
    (ha : a < m) (hb : b < m) (hq : q < m) :
    (min (g a) (g b) < g q ∧ g q < max (g a) (g b)) ↔ (min a b < q ∧ q < max a b) := by
  have hlt : ∀ i j, i < m → j < m → (g i < g j ↔ i < j) := by
    intro i j hi hj
    refine ⟨fun h => ?_, fun h => hg i j h hj⟩
    by_contra hji
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hji) with hji | hji
    · exact Nat.lt_asymm h (hg j i hji hi)
    · rw [hji] at h
      exact lt_irrefl _ h
  rw [min_lt_iff, lt_max_iff, min_lt_iff, lt_max_iff, hlt a q ha hq, hlt b q hb hq, hlt q a hq ha,
    hlt q b hq hb]

/-- For `lo < hi`, the truth value of `lo ≤ i < hi` changes from `i` to `i + 1` exactly when `i + 1` is `lo` or
`hi`. -/
theorem scB_decide_succ {lo hi : ℕ} (h : lo < hi) (i : ℕ) :
    decide (lo ≤ i + 1 ∧ i + 1 < hi) = xor (decide (lo ≤ i ∧ i < hi)) (decide (i + 1 = lo ∨ i + 1 = hi)) := by
  by_cases h1 : i + 1 = lo
  · rw [decide_eq_true (show i + 1 = lo ∨ i + 1 = hi from Or.inl h1),
      decide_eq_false (show ¬(lo ≤ i ∧ i < hi) by omega),
      decide_eq_true (show lo ≤ i + 1 ∧ i + 1 < hi by omega)]
    rfl
  · by_cases h2 : i + 1 = hi
    · rw [decide_eq_true (show i + 1 = lo ∨ i + 1 = hi from Or.inr h2),
        decide_eq_true (show lo ≤ i ∧ i < hi by omega),
        decide_eq_false (show ¬(lo ≤ i + 1 ∧ i + 1 < hi) by omega)]
      rfl
    · rw [decide_eq_false (show ¬(i + 1 = lo ∨ i + 1 = hi) by omega), Bool.xor_false]
      exact decide_eq_decide.mpr (by omega)

/-- A5 (new): on a cycle of `m` nodes whose keys, rotated, increase, with a bit on each gap that flips exactly at
nodes `ia` and `ib`, two nodes `ix`, `iy` whose following gaps carry the same bit have keys not interleaving those
of `ia`, `ib`. (`A k` is the bit of the gap after node `k`.) -/
theorem not_interleave_of_parity {m : ℕ} (key : ℕ → ℕ)
    (hinc : ∃ r, (((List.range m).map key).rotate r).Pairwise (· < ·)) {ia ib ix iy : ℕ}
    (hm : ia < m ∧ ib < m ∧ ix < m ∧ iy < m)
    (hd : ia ≠ ib ∧ ix ≠ iy ∧ ix ≠ ia ∧ ix ≠ ib ∧ iy ≠ ia ∧ iy ≠ ib) (A : ℕ → Bool)
    (hA : ∀ k < m, A ((k + 1) % m) = xor (A k) (decide ((k + 1) % m = ia ∨ (k + 1) % m = ib)))
    (hxy : A ix = A iy) : ¬ Interleave (key ia) (key ib) (key ix) (key iy) := by
  obtain ⟨r, hr⟩ := hinc
  obtain ⟨ha, hb, hx, hy⟩ := hm
  obtain ⟨hab, -, hxa, hxb, hya, hyb⟩ := hd
  have hm0 : 0 < m := by omega
  -- positions `0, …, m - 1` in the rotated order: position `i` holds node `nd i = (i + s) % m`
  have hlen : ((List.range m).map key).length = m := by simp
  obtain ⟨s, hs⟩ : ∃ s, s = r % m := ⟨_, rfl⟩
  have hsm : s < m := hs ▸ Nat.mod_lt _ hm0
  have hrs : (((List.range m).map key).rotate s).Pairwise (· < ·) := by
    have hrot := List.rotate_mod ((List.range m).map key) r
    rw [hlen, ← hs] at hrot
    rw [hrot]
    exact hr
  obtain ⟨nd, hnd⟩ : ∃ nd : ℕ → ℕ, ∀ i, nd i = (i + s) % m := ⟨_, fun _ => rfl⟩
  have hnd_cases : ∀ i, i < m → (i + s < m ∧ nd i = i + s) ∨ (m ≤ i + s ∧ nd i = i + s - m) := by
    intro i hi
    rw [hnd]
    by_cases h : i + s < m
    · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
    · refine Or.inr ⟨by omega, ?_⟩
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hnd_lt : ∀ i, i < m → nd i < m := by
    intro i hi
    rcases hnd_cases i hi with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hinj : ∀ i j, i < m → j < m → nd i = nd j → i = j := by
    intro i j hi hj h
    rcases hnd_cases i hi with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases hnd_cases j hj with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  have hsurj : ∀ j, j < m → ∃ i, i < m ∧ nd i = j := by
    intro j hj
    by_cases h : s ≤ j
    · refine ⟨j - s, by omega, ?_⟩
      rcases hnd_cases (j - s) (by omega) with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
    · refine ⟨j + m - s, by omega, ?_⟩
      rcases hnd_cases (j + m - s) (by omega) with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
  have hstep : ∀ i, i + 1 < m → (nd i + 1) % m = nd (i + 1) := by
    intro i hi
    have h1 := hnd_cases i (by omega)
    have h2 := hnd_cases (i + 1) hi
    by_cases h : nd i + 1 < m
    · rw [Nat.mod_eq_of_lt h]
      omega
    · have h3 : nd i + 1 = m := by
        have := hnd_lt i (by omega)
        omega
      rw [h3, Nat.mod_self]
      omega
  -- the keys increase along the positions
  have hg : ∀ i j, i < j → j < m → key (nd i) < key (nd j) := by
    intro i j hij hj
    have hp := List.pairwise_iff_getElem.mp hrs i j
      (by simp only [List.length_rotate, List.length_map, List.length_range]; omega)
      (by simp only [List.length_rotate, List.length_map, List.length_range]; omega) hij
    simp only [List.getElem_rotate, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range] at hp
    rw [hnd, hnd]
    exact hp
  -- the positions of the four nodes
  obtain ⟨pa, hpa, rfl⟩ := hsurj ia ha
  obtain ⟨pb, hpb, rfl⟩ := hsurj ib hb
  obtain ⟨px, hpx, rfl⟩ := hsurj ix hx
  obtain ⟨py, hpy, rfl⟩ := hsurj iy hy
  have hab' : pa ≠ pb := fun h => hab (congrArg nd h)
  have hxa' : px ≠ pa := fun h => hxa (congrArg nd h)
  have hxb' : px ≠ pb := fun h => hxb (congrArg nd h)
  have hya' : py ≠ pa := fun h => hya (congrArg nd h)
  have hyb' : py ≠ pb := fun h => hyb (congrArg nd h)
  -- the bit along the positions flips exactly at positions `pa` and `pb`
  have hB : ∀ i, i + 1 < m → A (nd (i + 1)) = xor (A (nd i)) (decide (i + 1 = pa ∨ i + 1 = pb)) := by
    intro i hi
    have h := hA (nd i) (hnd_lt i (by omega))
    rw [hstep i hi] at h
    rw [h]
    congr 1
    exact decide_eq_decide.mpr ⟨fun h' => h'.imp (hinj _ _ hi hpa) (hinj _ _ hi hpb),
      fun h' => h'.imp (congrArg nd) (congrArg nd)⟩
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = min pa pb := ⟨_, rfl⟩
  obtain ⟨up, hup⟩ : ∃ up, up = max pa pb := ⟨_, rfl⟩
  have hloup : lo < up := by omega
  have hflip : ∀ q, (q = pa ∨ q = pb) ↔ (q = lo ∨ q = up) := by
    intro q
    omega
  -- so it is a constant, changed on the positions `lo ≤ i < up`
  have hclosed : ∀ i, i < m →
      A (nd i) = xor (xor (A (nd 0)) (decide (lo = 0))) (decide (lo ≤ i ∧ i < up)) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [decide_eq_decide.mpr (show (lo ≤ 0 ∧ 0 < up) ↔ lo = 0 by omega), Bool.xor_assoc, Bool.xor_self,
        Bool.xor_false]
    | succ i ih =>
      intro hi
      rw [hB i hi, ih (by omega), scB_decide_succ hloup i, decide_eq_decide.mpr (hflip (i + 1)),
        Bool.xor_assoc]
  have hdec : decide (lo ≤ px ∧ px < up) = decide (lo ≤ py ∧ py < up) := by
    have h := (hclosed px hpx).symm.trans (hxy.trans (hclosed py hpy))
    exact Bool.xor_right_inj.mp h
  have hiff : (lo ≤ px ∧ px < up) ↔ (lo ≤ py ∧ py < up) := decide_eq_decide.mp hdec
  intro hI
  apply hI
  rw [scB_between_iff hg hpa hpb hpx, scB_between_iff hg hpa hpb hpy, ← hlo, ← hup]
  omega

end Chambers
