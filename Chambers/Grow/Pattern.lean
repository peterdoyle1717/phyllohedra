import Chambers.Grow.Push
import Chambers.Grow.Stair

/-!
# The turns of the starting walk (spec notes/g1-specs/2026-12-16-growth-r1.md, L5)

The numbers `k s` of faces on the left at the slots of the starting walk are 2, 3 and 4, the 2s and 4s alternating:
they are the turns of a lattice path. A slot with `k s = 1`, or an arc 2, 3, …, 3, 2, would give a balanced walk of
the same number of slots with a pause, shorter than the shortest; and the sum of the `k s` over a period is at most `3
c`, by counting corners. -/

namespace Chambers.Grow

open Classical PC Chambers.Disc

variable {n c : ℕ} {N : Net n} {ρ : ℤ → Fin n} {A : Finset (Tri n)} {k : ℤ → ℕ} {s : ℤ}

/-- The third vertex of the face on the left of the step `t`. -/
noncomputable def apex (N : Net n) (ρ : ℤ → Fin n) (t : ℤ) : Fin n := N.succAt (ρ t) (ρ (t + 1))

theorem Bounds.apex_per (h : Bounds N c ρ A) (t : ℤ) : apex N ρ (t + c) = apex N ρ t := by
  unfold apex; rw [h.per, show t + (c : ℤ) + 1 = t + 1 + c by ring, h.per]

namespace Sectors

variable (h : Bounds N c ρ A) (hs : Sectors N c ρ A k)
include h hs

theorem apex_prev (t : ℤ) : apex N ρ (t - 1) = (N.succAt (ρ t))^[k t - 1] (ρ (t + 1)) := by
  have h0 := h.edge (t - 1)
  rw [sub_add_cancel] at h0
  have h1 : N.succAt (ρ t) (apex N ρ (t - 1)) = ρ (t - 1) := by
    unfold apex; rw [sub_add_cancel]; exact succAt_next h0
  have h2 : (ρ t, apex N ρ (t - 1)) ∈ dirEdges N.faces := by
    unfold apex; rw [sub_add_cancel]; exact dir_next h0
  have h3 := hs.turn t
  obtain ⟨m, hm⟩ : ∃ m, k t = m + 1 := ⟨k t - 1, by have := hs.pos t; omega⟩
  rw [hm, Function.iterate_succ_apply'] at h3
  rw [hm, Nat.add_sub_cancel]
  exact R229o.succAt_inj h2 (iterate_dir (h.edge t) m) (h1.trans h3.symm)

theorem apex_two {t : ℤ} (hk : k t = 2) : apex N ρ (t - 1) = apex N ρ t := by
  rw [hs.apex_prev h, hk]; rfl

theorem apex_three {t : ℤ} (hk : k t = 3) : N.succAt (ρ t) (apex N ρ t) = apex N ρ (t - 1) := by
  rw [hs.apex_prev h, hk]; rfl

theorem per (hc : 0 < c) (t : ℤ) : k (t + c) = k t := by
  have e1 := h.per t
  have e2 : ρ (t + c + 1) = ρ (t + 1) := by rw [show t + (c : ℤ) + 1 = t + 1 + c by ring, h.per]
  have e3 : ρ (t + c - 1) = ρ (t - 1) := by rw [show t + (c : ℤ) - 1 = t - 1 + c by ring, h.per]
  have h1 := hs.turn t
  have h2 := hs.turn (t + c)
  rw [e1, e2, e3] at h2
  have hsupp : Net.SuppEdge (row c ρ) (ρ t) (ρ (t - 1)) := by
    have := h.supp_step hc (t - 1)
    rw [sub_add_cancel] at this
    exact suppEdge_symm _ _ this
  rcases lt_trichotomy (k (t + c)) (k t) with hlt | heq | hgt
  · exact absurd (by rw [h2]; exact hsupp) (hs.free t _ (hs.pos _) hlt)
  · exact heq
  · have := hs.free (t + c) _ (hs.pos t) hgt
    rw [e1, e2, h1] at this
    exact absurd hsupp this

/-! ## No slot with one face, no arc 2, 3, …, 3, 2 -/

omit hs in
/-- The slots `s, …, s + J − 1` (modulo `c`) moved to the apexes. -/
noncomputable def lift (N : Net n) (c : ℕ) (ρ : ℤ → Fin n) (s : ℤ) (J : ℕ) : ℤ → Fin n := fun t =>
  if (t - s) % c < J then apex N ρ t else ρ t

omit hs h in
theorem lift_eq {J : ℕ} {i : ℤ} (h0 : 0 ≤ i) (h1 : i < c) :
    lift N c ρ s J (s + i) = if i < J then apex N ρ (s + i) else ρ (s + i) := by
  unfold lift
  rw [show s + i - s = i by ring, Int.emod_eq_of_lt h0 h1]

omit hs in
theorem lift_per (J : ℕ) (t : ℤ) : lift N c ρ s J (t + c) = lift N c ρ s J t := by
  unfold lift
  rw [h.apex_per, h.per, show t + (c : ℤ) - s = t - s + c by ring, Int.add_emod_right]

omit hs in
theorem lift_succ {J : ℕ} (hJ : J < c) :
    lift N c ρ s (J + 1) = push c (lift N c ρ s J) (s + J) (apex N ρ (s + J)) := by
  funext t
  have hc : (c : ℤ) ≠ 0 := by omega
  have hr0 := Int.emod_nonneg (t - s) hc
  have hdiv := Int.emod_add_mul_ediv (t - s) c
  by_cases ht : (t - s) % c = J
  · have e1 : (c : ℤ) ∣ t - (s + J) := ⟨(t - s) / c, by rw [ht] at hdiv; linarith⟩
    have e2 : t = s + J + (t - s) / c * c := by rw [ht] at hdiv; linarith
    unfold lift push
    rw [if_pos (by rw [ht]; push_cast; omega), if_pos e1]
    conv_lhs => rw [e2]
    exact per_mul h.apex_per _ _
  · have e1 : ¬ (c : ℤ) ∣ t - (s + J) := fun ⟨m, hm⟩ => ht (by
      rw [show t - s = J + c * m by linarith, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)])
    rw [push_of_not e1]
    unfold lift
    have : (t - s) % c < ((J + 1 : ℕ) : ℤ) ↔ (t - s) % c < J := by push_cast; omega
    simp only [this]

/-- Moving the slots of an arc that starts with two faces on the left passes over faces. -/
theorem lift_pushed (hc : 2 ≤ c) (h2 : k s = 2) : ∀ J : ℕ, 0 < J → J ≤ c →
    (∀ i : ℕ, 0 < i → i < J → k (s + i) = 2 ∨ k (s + i) = 3) →
    ∃ M, Pushed N c ρ A (lift N c ρ s J) M ∧ ∃ f ∈ N.faces, ρ (s - 1) ∈ f.verts ∧ M f ≠ 0 := by
  intro J
  have hlift0 : lift N c ρ s 0 = ρ := funext fun t => by
    unfold lift; rw [if_neg]; have := Int.emod_nonneg (t - s) (by omega : (c : ℤ) ≠ 0); push_cast; omega
  have hap : ∀ t, (ρ t, apex N ρ t) ∈ dirEdges N.faces := fun t => N.succAt_mem (h.edge t)
  induction J with
  | zero => intro h0; omega
  | succ J ih =>
    intro _ hJc hk
    rw [lift_succ h (by omega)]
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · rw [hlift0]
      simp only [Nat.cast_zero, add_zero]
      have h3 := hs.turn s
      rw [h2] at h3
      have h1' : Flap N (ρ s) (apex N ρ s) (ρ (s - 1)) := .inr ⟨hap s, h3⟩
      have h2' : Flap N (ρ s) (ρ (s + 1)) (apex N ρ s) := .inr ⟨h.edge s, rfl⟩
      refine ⟨_, h.pushed.push hc ⟨s, rfl⟩ (hap s) (h.edge s) h1' h2'
        (.inr (.inl (ne_of_dir (dir_next (h.edge s))))), N.faceOf (ρ s) (apex N ρ s), (N.faceOf_spec (hap s)).1, ?_, ?_⟩
      · rw [verts_faceOf (hap s)]
        change ρ (s - 1) ∈ ({ρ s, apex N ρ s, N.succAt (ρ s) (N.succAt (ρ s) (ρ (s + 1)))} : Finset (Fin n))
        rw [← h3]; simp
      · have a1 := faceMatch_faceOf (hap s)
        have a2 := h2'.nonneg (N.faceOf_spec (hap s)).1
        have a3 : N.succAt (ρ s) (apex N ρ s) = ρ (s - 1) := h3
        rw [a3] at a1
        simp only [Pushed.mult]
        omega
    · obtain ⟨M, hM, f, hf, hvf, hMf⟩ := ih hJ (by omega) fun i h0 h1 => hk i h0 (by omega)
      set σ := lift N c ρ s J with hσ
      have e0 : σ (s + J) = ρ (s + J) := by rw [hσ, lift_eq (by omega) (by omega), if_neg (by omega)]
      have e1 : σ (s + J - 1) = apex N ρ (s + J - 1) := by
        rw [show s + (J : ℤ) - 1 = s + (J - 1) by ring, hσ, lift_eq (by omega) (by omega), if_pos (by omega)]
      have hk' := hk J hJ (by omega)
      have hF1 : Flap N (σ (s + J)) (apex N ρ (s + J)) (σ (s + J - 1)) := by
        rw [e0, e1]
        rcases hk' with h' | h'
        · exact .inl (hs.apex_two h h').symm
        · exact .inr ⟨hap _, hs.apex_three h h'⟩
      have hw : (σ (s + J), apex N ρ (s + J)) ∈ dirEdges N.faces := by rw [e0]; exact hap _
      have key : (σ (s + J), σ (s + J + 1)) ∈ dirEdges N.faces ∧ Flap N (σ (s + J)) (σ (s + J + 1)) (apex N ρ (s + J)) ∧
          (σ (s + J + 1) ≠ apex N ρ (s + J) ∨ ∃ f ∈ N.faces, σ (s + J) ∈ f.verts ∧ M f ≠ 0) := by
        by_cases hJ1 : J + 1 < c
        · have e2 : σ (s + J + 1) = ρ (s + J + 1) := by
            rw [show s + (J : ℤ) + 1 = s + (J + 1) by ring, hσ, lift_eq (by omega) (by omega), if_neg (by omega)]
          rw [e2, e0]
          exact ⟨h.edge _, .inr ⟨h.edge _, rfl⟩, .inl (ne_of_dir (dir_next (h.edge _)))⟩
        · have hJ2 : s + (J : ℤ) + 1 = s + 0 + c := by omega
          have e2 : σ (s + J + 1) = apex N ρ (s + J) := by
            rw [hJ2, hσ, lift_per h, lift_eq (by omega) (by omega), if_pos (by omega), add_zero, ← hs.apex_two h h2,
              ← h.apex_per]
            congr 1; omega
          have e3 : ρ (s + J) = ρ (s - 1) := by rw [← h.per (s - 1)]; congr 1; omega
          rw [e2]
          exact ⟨hw, .inl rfl, .inr ⟨f, hf, by rw [e0, e3]; exact hvf, hMf⟩⟩
      refine ⟨_, hM.push hc ⟨_, e0.symm⟩ hw key.1 hF1 key.2.1 (.inr key.2.2), f, hf, hvf, ?_⟩
      have a0 := hM.nonneg f hf
      have a1 := hF1.nonneg hf
      have a2 := key.2.1.nonneg hf
      unfold Pushed.mult
      omega

variable (h6 : N.SixNet) (hl : N.balLen = c) (hδ : ∑ v ∈ interior N A (Net.SuppEdge (row c ρ)), N.deficit v = 6)
include h6 hl hδ

theorem ne_one (hc : 2 ≤ c) (t : ℤ) : k t ≠ 1 := by
  intro h1
  have h3 := hs.turn t
  rw [h1] at h3
  have h3' : apex N ρ t = ρ (t - 1) := h3
  have hP := h.pushed.push hc ⟨t, rfl⟩ (w := apex N ρ t) (N.succAt_mem (h.edge t)) (h.edge t) (.inl h3')
    (.inr ⟨h.edge t, rfl⟩) (.inr (.inl (ne_of_dir (dir_next (h.edge t)))))
  refine hP.ne h (by omega) h6 hδ hl (t - 1) ?_
  rw [sub_add_cancel, push_self, push_of_not, h3']
  rw [show t - 1 - t = -1 by ring, Int.dvd_neg]
  intro h'
  have := Int.le_of_dvd one_pos h'
  omega

theorem no_arc (hc : 2 ≤ c) {m : ℕ} (hm : 0 < m) (hmc : m ≤ c) (h2 : k s = 2)
    (h3 : ∀ j : ℕ, 0 < j → j < m → k (s + j) = 3) : k (s + m) ≠ 2 := by
  intro h4
  rcases hmc.lt_or_eq with hlt | rfl
  · obtain ⟨M, hM, -⟩ := hs.lift_pushed h hc h2 (m + 1) (by omega) (by omega) fun i h0 h1 => by
      rcases (Nat.lt_succ_iff.mp h1).lt_or_eq with h5 | rfl
      · exact .inr (h3 i h0 h5)
      · exact .inl h4
    refine hM.ne h (by omega) h6 hδ hl (s + (m - 1 : ℤ)) ?_
    rw [show s + (m - 1 : ℤ) + 1 = s + m by ring, lift_eq (by omega) (by omega), lift_eq (by omega) (by omega),
      if_pos (by push_cast; omega), if_pos (by push_cast; omega), ← hs.apex_two h h4]
    congr 1; ring
  · obtain ⟨M, hM, -⟩ := hs.lift_pushed h hc h2 m (by omega) le_rfl fun i h0 h1 => .inr (h3 i h0 h1)
    refine hM.ne h (by omega) h6 hδ hl (s - 1) ?_
    rw [sub_add_cancel, ← lift_per h, show s - 1 + (m : ℤ) = s + (m - 1) by ring, lift_eq (by omega) (by omega),
      if_pos (by omega), show s + ((m : ℤ) - 1) = s - 1 + m by ring, h.apex_per, hs.apex_two h h2]
    have := lift_eq (N := N) (ρ := ρ) (s := s) (c := m) (J := m) (i := 0) le_rfl (by omega)
    rw [add_zero] at this
    rw [this, if_pos (by omega)]

omit hs hδ h6 hl in
/-- The vertices that are not interior to `A` are joined by rim edges. -/
theorem rimConn (hc : 0 < c) : RimConn N A (Net.SuppEdge (row c ρ)) := by
  set W := Net.SuppEdge (row c ρ) with hW
  have hsymm : Symmetric (Rim N A W) := fun _ _ h => h.symm suppEdge_symm
  have hstep : ∀ t, Rim N A W (ρ t) (ρ (t + 1)) := fun t => ⟨h.edge t, fun h' => h'.2.2 (h.supp_step hc t)⟩
  have hwalk : ∀ t, Relation.ReflTransGen (Rim N A W) (ρ t) (ρ 0) := by
    intro t
    induction t using Int.induction_on with
    | zero => exact .refl
    | succ t ih => exact .head (hsymm (hstep t)) ih
    | pred t ih => exact .head (by have := hstep (-(t : ℤ) - 1); rwa [sub_add_cancel] at this) ih
  have hreach : ∀ v, v ∉ interior N A W → Relation.ReflTransGen (Rim N A W) v (ρ 0) := by
    intro v
    have hr := (SimpleGraph.reachable_iff_reflTransGen v (ρ 0)).mp (N.connected.preconnected _ _)
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ => .refl
    | @head v w hvw _ ih =>
      intro hv
      have hd : (v, w) ∈ dirEdges N.faces := by
        rcases ((SimpleGraph.fromRel_adj _ _ _).mp hvw).2 with h' | h'
        · exact h'
        · exact N.dirEdges_symm _ h'
      by_cases hon : ∃ t, ρ t = v
      · obtain ⟨t, rfl⟩ := hon
        exact hwalk t
      · push Not at hon
        have hoff : N.faceOf v w ∉ A := by
          intro hA
          refine hv ((h.mem_interior_iff hc).mpr ⟨fun f hf hvf => ?_, hon⟩)
          have := R180.winding_star_constant N (row c ρ) (fun f => if f ∈ A then 1 else 0)
            (fun a b hab => R180.winding_differences h.wind hab) v
            (fun i => hon i.val) hf (N.faceOf_spec hd).1 hvf (fst_mem_faceOf hd)
          simp only [if_pos hA] at this
          by_contra hfA
          rw [if_neg hfA] at this
          exact zero_ne_one this
        have hrim : Rim N A W v w := ⟨hd, fun h' => hoff h'.1⟩
        exact .head hrim (ih (hrim.right suppEdge_symm))
  refine ⟨⟨ρ 0, (hstep 0).left⟩, fun u v hu hv => ?_⟩
  exact (hreach u hu).trans (Relation.ReflTransGen.symmetric hsymm (hreach v hv))

omit hδ hl h6 in
/-- The sectors and the interior deficit of `A`: Gauss-Bonnet, as an inequality. -/
theorem sum_le_deficit (hc : 0 < c) : 6 + ((∑ i ∈ Finset.range c, k i : ℕ) : ℤ) ≤
    (∑ v ∈ interior N A (Net.SuppEdge (row c ρ)), N.deficit v) + 3 * c := by
  set W := Net.SuppEdge (row c ρ) with hW
  have hne : A.Nonempty := ⟨_, hs.mem 0 0 (hs.pos 0)⟩
  have h1 := corners_count (W := W) h.sub
  have h2 := rim_count h.sub hne suppEdge_symm (rimConn h hc)
  have h3 : (frontier N A W).card ≤ c := frontier_le h.isRow h.wind
  have hinj : (Finset.univ.sigma fun i : Fin c => (Finset.univ : Finset (Fin (k i.val)))).card ≤
      (A.sigma fun f => outer N A W f).card := by
    have hdir : ∀ (i : Fin c) (j : ℕ), (ρ i.val, (N.succAt (ρ i.val))^[j] (ρ (i.val + 1))) ∈ dirEdges N.faces :=
      fun i j => iterate_dir (h.edge i.val) j
    refine Finset.card_le_card_of_injOn
      (fun x => ⟨N.faceOf (ρ x.1.val) ((N.succAt (ρ x.1.val))^[x.2.val] (ρ (x.1.val + 1))), ρ x.1.val⟩) ?_ ?_
    · rintro ⟨i, j⟩ -
      refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨hs.mem _ _ j.isLt,
        Finset.mem_sdiff.mpr ⟨fst_mem_faceOf (hdir i j), ?_⟩⟩)
      intro hi
      exact ((h.mem_interior_iff hc).mp hi).2 i.val rfl
    · -- two corners of one face at one vertex are the same slot and the same place in its sector
      have hcore : ∀ (i i' : Fin c) (j j' : ℕ), j ≤ j' → j' < k i'.val → ρ i.val = ρ i'.val →
          N.faceOf (ρ i.val) ((N.succAt (ρ i.val))^[j] (ρ (i.val + 1))) =
            N.faceOf (ρ i'.val) ((N.succAt (ρ i'.val))^[j'] (ρ (i'.val + 1))) → i = i' ∧ j = j' := by
        intro i i' j j' hjj hj' hρ hf
        have e1 := (N.faceOf_spec (hdir i j)).2
        have e2 := (N.faceOf_spec (hdir i' j')).2
        have hd := hdir i' j'
        rw [hf, ← hρ] at e1
        rw [← hρ] at e2 hd
        have e3 : (N.succAt (ρ i.val))^[j] (ρ (i.val + 1)) = (N.succAt (ρ i.val))^[j'] (ρ (i'.val + 1)) := by
          have hdis := N.distinct _ (N.faceOf_spec hd).1
          generalize N.faceOf (ρ i.val) ((N.succAt (ρ i.val))^[j'] (ρ (i'.val + 1))) = f at e1 e2 hdis
          obtain ⟨p, q, r⟩ := f
          simp only [Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at e1 e2 hdis
          grind
        obtain ⟨m, rfl⟩ : ∃ m, j' = j + m := ⟨j' - j, by omega⟩
        rw [Function.iterate_add_apply] at e3
        have hx' : (ρ i.val, ρ (i'.val + 1)) ∈ dirEdges N.faces := by rw [hρ]; exact h.edge i'.val
        have e4 := iterate_cancel (h.edge i.val) (iterate_dir hx' m) j e3
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · obtain ⟨q, hq⟩ := hs.once i.val i'.val hρ e4
          refine ⟨Fin.ext ?_, rfl⟩
          have a1 := i.isLt
          have a2 := i'.isLt
          have hq0 : q = 0 := by
            by_contra h0
            rcases lt_or_gt_of_ne h0 with h' | h' <;> nlinarith
          rw [hq0] at hq; omega
        · refine absurd ?_ (hs.free i'.val m hm (by omega))
          rw [← hρ, ← e4]
          exact h.supp_step hc i.val
      rintro ⟨i, j⟩ - ⟨i', j'⟩ - heq
      simp only [Sigma.mk.injEq, heq_eq_eq] at heq
      obtain ⟨hf, hρ⟩ := heq
      rcases le_total j.val j'.val with hle | hle
      · obtain ⟨rfl, h'⟩ := hcore i i' j j' hle j'.isLt hρ hf
        rw [Fin.ext h']
      · obtain ⟨rfl, h'⟩ := hcore i' i j' j hle j.isLt hρ.symm hf.symm
        rw [Fin.ext h']
  rw [Finset.card_sigma, Finset.card_sigma] at hinj
  simp only [Finset.card_univ, Fintype.card_fin] at hinj
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => k i) c] at hinj
  zify at hinj h2 h3 ⊢
  linarith

omit hl h6 in
/-- The sectors are at most `3 c` corners of faces of `A` in all. -/
theorem sum_le (hc : 0 < c) : ∑ i ∈ Finset.range c, k i ≤ 3 * c := by
  have := sum_le_deficit h hs hc
  rw [hδ] at this
  omega

/-- **The turns of the starting walk** are those of a lattice path with `b` up steps in a period. -/
theorem exists_turns (hc : 2 ≤ c) : ∃ (Y : ℤ → ℤ) (b : ℕ), b ≤ c ∧ (∀ s, Y (s + 1) = Y s ∨ Y (s + 1) = Y s + 1) ∧
    (∀ s, Y (s + c) = Y s + b) ∧ ∀ s, (k s : ℤ) = 3 + (Y s - Y (s - 1)) - (Y (s + 1) - Y s) := by
  obtain ⟨Y, b, hb, h1, h2, h3⟩ := exists_stair (e := fun s => (k s : ℤ) - 3) (c := c) (by omega)
    (fun s => by simp only [hs.per h (by omega) s])
    (fun s => by have := hs.pos s; have := hs.ne_one h h6 hl hδ hc s; simp only; omega)
    (by
      have := hs.sum_le h hδ (by omega)
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      zify at this; linarith)
    (fun s m hm hmc h2 h3 h4 => by
      simp only at h2 h3 h4
      exact hs.no_arc (s := s) h h6 hl hδ hc hm hmc (by omega) (fun j h0 h1 => by have := h3 j h0 h1; omega) (by omega))
  exact ⟨Y, b, hb, h1, h2, fun s => by have := h3 s; simp only at this; linarith⟩

end Sectors

end Chambers.Grow
