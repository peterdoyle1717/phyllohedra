import Chambers.Tube.Pair

/-!
# The spliced net (spec notes/g1-specs/2026-12-16-splice-r2.md, §4, (S), (K), (D), (N))

For a `Pair` with the names in `Fin m` the triples of names satisfy `Corners`, so they are the corner triples of a net
(`Pair.exists_net`): the links at the points of the strip are hexagons, those at the vertices of the end pieces are
carried over from the two nets, and the deficits add to 6 + 0 + 6. -/

namespace Chambers

open Classical Tube Net NetTube

variable {n n' m : ℕ} {N : Net n} {N' : Net n'} {τ : ℤ × ℤ} {T T' S : ℕ} {ε ε' : ℤ} {K K₁ : Finset (Fin n)}
  {K' K₁' : Finset (Fin n')} {Z : NetTube N τ T ε} {Z' : NetTube N' τ T' ε'} {w : ℤ × ℤ} {lab : ℤ × ℤ → Fin m}
  {cap : Fin n → Fin m} {cap' : Fin n' → Fin m}

namespace Tube

/-- The edge vectors as a set. -/
def dirSet : Finset (ℤ × ℤ) := dirs.toFinset

theorem mem_dirSet {v : ℤ × ℤ} : v ∈ dirSet ↔ v ∈ dirs := List.mem_toFinset

theorem card_dirSet : dirSet.card = 6 := by decide

/-- Every edge vector is reached from every other by turning. -/
theorem exists_turns {v v' : ℤ × ℤ} (hv : v ∈ dirs) (hv' : v' ∈ dirs) : ∃ i : ℕ, rot^[i] v = v' := by
  have key : ∀ v ∈ dirSet, ∀ v' ∈ dirSet, ∃ i ∈ Finset.range 6, rot^[i] v = v' := by decide
  obtain ⟨i, -, h⟩ := key v (mem_dirSet.mpr hv) v' (mem_dirSet.mpr hv')
  exact ⟨i, h⟩

theorem iterate_rot_mem {v : ℤ × ℤ} (hv : v ∈ dirs) (i : ℕ) : rot^[i] v ∈ dirs := by
  induction i with
  | zero => exact hv
  | succ i ih => rw [Function.iterate_succ_apply']; exact rot_mem ih

end Tube

namespace Pair

variable (P : Pair Z Z' K K₁ K' K₁' S w lab cap cap')
include P

omit P in
/-- The relation of the spliced net. -/
abbrev Rel (_ : Pair Z Z' K K₁ K' K₁' S w lab cap cap') : Fin m → Fin m → Fin m → Prop :=
  SpliceRel N N' ε ε' τ K K' S lab cap cap'

theorem nbrs_mid {z : ℤ × ℤ} (h0 : 0 < height τ z) (h1 : height τ z < S) :
    nbrs P.Rel (lab z) = dirSet.image fun v => lab (z + v) := by
  ext x
  rw [mem_nbrs, Finset.mem_image]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨v, hv, e, -⟩ := (P.rel_mid h0 h1).mp hy
    exact ⟨v, mem_dirSet.mpr hv, e⟩
  · rintro ⟨v, hv, e⟩
    exact ⟨_, (P.rel_mid h0 h1).mpr ⟨v, mem_dirSet.mp hv, e, rfl⟩⟩

theorem card_mid {z : ℤ × ℤ} (h0 : 0 < height τ z) (h1 : height τ z < S) : (nbrs P.Rel (lab z)).card = 6 := by
  rw [P.nbrs_mid h0 h1, Finset.card_image_of_injOn, card_dirSet]
  intro v hv v' hv' he
  exact P.star (mem_dirSet.mp hv) (mem_dirSet.mp hv') h0 h1 he

theorem loc_mid {z : ℤ × ℤ} (h0 : 0 < height τ z) (h1 : height τ z < S) : Loc P.Rel (lab z) where
  next {x y y'} h h' := by
    obtain ⟨v, hv, e1, e2⟩ := (P.rel_mid h0 h1).mp h
    obtain ⟨v', hv', e1', e2'⟩ := (P.rel_mid h0 h1).mp h'
    obtain rfl := P.star hv hv' h0 h1 (e1.trans e1'.symm)
    exact e2.symm.trans e2'
  prev {x y} h := by
    obtain ⟨v, hv, e1, -⟩ := (P.rel_mid h0 h1).mp h
    have e : rot (rot^[5] v) = v := by
      simp only [rot, Function.iterate_succ, Function.iterate_zero, Function.comp, id]
      ext <;> simp
    exact ⟨_, (P.rel_mid h0 h1).mpr ⟨rot^[5] v, iterate_rot_mem hv 5, rfl, by rw [e, e1]⟩⟩
  succ {x y} h := by
    obtain ⟨v, hv, -, e2⟩ := (P.rel_mid h0 h1).mp h
    exact ⟨_, (P.rel_mid h0 h1).mpr ⟨rot v, rot_mem hv, e2, rfl⟩⟩
  three := by rw [P.card_mid h0 h1]; norm_num
  link x hx y hy := by
    rw [P.nbrs_mid h0 h1] at hx hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hy
    rw [mem_dirSet] at hv hv'
    obtain ⟨i, rfl⟩ := exists_turns hv hv'
    clear hy hx hv'
    induction i with
    | zero => exact .refl
    | succ i ih =>
      refine ih.tail ((P.rel_mid h0 h1).mpr ⟨_, iterate_rot_mem hv i, rfl, ?_⟩)
      rw [Function.iterate_succ_apply']

/-- The name of a neighbour. -/
theorem exists_name {v x : Fin n} (hv : v ∈ K) (hx : x ∈ nbrs (N.srel ε) v) :
    ∃ X, Side.Name Z K lab cap v x X ∧ X ∈ nbrs P.Rel (cap v) := by
  obtain ⟨y, hy⟩ := mem_nbrs.mp hx
  obtain ⟨X, Y, h1, h2, h3⟩ := P.s.cap_of_srel hv hy
  exact ⟨X, h1, mem_nbrs.mpr ⟨Y, h3.imp_right .inl⟩⟩

theorem card_cap {v : Fin n} (hv : v ∈ K) : (nbrs P.Rel (cap v)).card = (linkOf N.faces v).length := by
  rw [← card_nbrs_srel Z.eps v]
  symm
  refine Finset.card_bij (fun x hx => (P.exists_name hv hx).choose) (fun x hx => (P.exists_name hv hx).choose_spec.2)
    (fun x hx x' hx' he => ?_) fun X hX => ?_
  · have h1 := (P.exists_name hv hx).choose_spec.1
    have h2 := (P.exists_name hv hx').choose_spec.1
    simp only at he
    rw [he] at h1
    exact P.s.name_inj h1 h2
  · obtain ⟨Y, hY⟩ := mem_nbrs.mp hX
    obtain ⟨x, y, h1, h2, h3⟩ := (P.rel_cap hv).mp hY
    have hx : x ∈ nbrs (N.srel ε) v := mem_nbrs.mpr ⟨y, h1⟩
    exact ⟨x, hx, P.s.name_unique (P.exists_name hv hx).choose_spec.1 h2⟩

theorem loc_cap {v : Fin n} (hv : v ∈ K) : Loc P.Rel (cap v) where
  next {X Y Y'} h h' := by
    obtain ⟨x, y, h1, h2, h3⟩ := (P.rel_cap hv).mp h
    obtain ⟨x', y', h1', h2', h3'⟩ := (P.rel_cap hv).mp h'
    obtain rfl := P.s.name_inj h2 h2'
    obtain rfl := srel_next Z.eps h1 h1'
    exact P.s.name_unique h3 h3'
  prev {X Y} h := by
    obtain ⟨x, y, h1, h2, h3⟩ := (P.rel_cap hv).mp h
    obtain ⟨z, hz⟩ := srel_prev Z.eps h1
    obtain ⟨W, hW, -⟩ := P.exists_name hv (mem_nbrs.mpr ⟨_, hz⟩)
    exact ⟨W, (P.rel_cap hv).mpr ⟨z, x, hz, hW, h2⟩⟩
  succ {X Y} h := by
    obtain ⟨x, y, h1, h2, h3⟩ := (P.rel_cap hv).mp h
    have hd := N.dirEdges_symm _ (srel_dir Z.eps (srel_rot (srel_rot h1)))
    obtain ⟨z, hz⟩ := (mem_dir_iff Z.eps).mp hd
    obtain ⟨X', Y', k1, k2, k3⟩ := P.s.cap_of_srel hv hz
    exact ⟨Y', (P.rel_cap hv).mpr ⟨y, z, hz, h3, k2⟩⟩
  three := by rw [P.card_cap hv]; exact (N.link v).1
  link X hX Y hY := by
    obtain ⟨X₁, hX₁⟩ := mem_nbrs.mp hX
    obtain ⟨Y₁, hY₁⟩ := mem_nbrs.mp hY
    obtain ⟨x, x₁, h1, h2, -⟩ := (P.rel_cap hv).mp hX₁
    obtain ⟨y, y₁, h1', h2', -⟩ := (P.rel_cap hv).mp hY₁
    have h := srel_link Z.eps (mem_nbrs.mpr ⟨_, h1⟩) (mem_nbrs.mpr ⟨_, h1'⟩)
    clear hY hY₁ h1'
    induction h generalizing Y with
    | refl => rw [P.s.name_unique h2 h2']
    | @tail b d _ hbd ih =>
      obtain ⟨B, hB, -⟩ := P.exists_name hv (mem_nbrs.mpr ⟨_, hbd⟩)
      exact (ih B hB).tail ((P.rel_cap hv).mpr ⟨b, d, hbd, hB, h2'⟩)

theorem loc (x : Fin m) : Loc P.Rel x := by
  rcases P.surj x with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨z, h0, h1, rfl⟩
  · exact P.loc_cap hv
  · have := P.symm.loc_cap hv
    rwa [Rel, P.rel_symm] at this
  · exact P.loc_mid h0 h1

/-! ## Connectivity -/

omit P in
/-- The steps from a vertex to a neighbour. -/
abbrev Joined (P : Pair Z Z' K K₁ K' K₁' S w lab cap cap') : Fin m → Fin m → Prop :=
  Relation.ReflTransGen fun x y => y ∈ nbrs P.Rel x

theorem nbrs_symm {x y : Fin m} (h : y ∈ nbrs P.Rel x) : x ∈ nbrs P.Rel y := by
  obtain ⟨t, ht⟩ := mem_nbrs.mp h
  obtain ⟨u, hu⟩ := (P.loc y).succ (spliceRel_rot ht)
  exact mem_nbrs.mpr ⟨u, hu⟩

theorem joined_symm {x y : Fin m} (h : P.Joined x y) : P.Joined y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head (P.nbrs_symm h) ih

theorem joined_step {z v : ℤ × ℤ} (hv : v ∈ dirs) (h0 : 0 < height τ z) (h1 : height τ z < S) :
    P.Joined (lab z) (lab (z + v)) :=
  .single (by rw [P.nbrs_mid h0 h1]; exact Finset.mem_image_of_mem _ (mem_dirSet.mpr hv))

/-- A vertex of the end piece is joined to the strip. -/
theorem joined_cap {v : Fin n} (hv : v ∈ K) : ∃ z, 0 < height τ z ∧ height τ z < S ∧ P.Joined (cap v) (lab z) := by
  have hlt := P.s.lt
  have hle := P.s.le
  -- a vertex that is not in the end piece
  obtain ⟨u, hu⟩ : ∃ u, u ∉ K := by
    obtain ⟨z, hz, -⟩ := Z.end0
    obtain ⟨d, hd, hd0⟩ := exists_up Z.tau_ne
    refine ⟨Z.φ (z + d), fun h => ?_⟩
    have h1 : 0 < height τ (z + d) := by rw [height_add]; omega
    have ha : Act τ T z d := ⟨.inl (by have := Z.T_pos; omega), .inr (.inl h1)⟩
    have := P.s.ends.low_of_mem (corners_of_act hd ha).2.1 h
    omega
  obtain ⟨W⟩ := N.connected.preconnected v u
  induction W with
  | nil => exact absurd hv hu
  | @cons a b _ hab _ ih =>
    have hab' : (a, b) ∈ dirEdges N.faces := by
      obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp hab
      · exact h
      · exact N.dirEdges_symm _ h
    obtain ⟨y, hy⟩ := (mem_dir_iff Z.eps).mp hab'
    obtain ⟨B, hB, hB'⟩ := P.exists_name hv (mem_nbrs.mpr ⟨y, hy⟩)
    by_cases hb : b ∈ K
    · obtain ⟨z, h0, h1, h2⟩ := ih hb hu
      rcases hB with ⟨-, rfl⟩ | ⟨k, -⟩
      · exact ⟨z, h0, h1, .head hB' h2⟩
      · exact absurd hb k
    · rcases hB with ⟨k, -⟩ | ⟨-, p, d, hd, h0, hc, -, rfl, rfl⟩
      · exact absurd k hb
      · have h3 := (height_tri τ p hd).1
        have hL : Side.Low τ T (p + d) := by
          by_cases h1 : height τ (p + d) ≤ 0
          · exact .inr ⟨h1, hc⟩
          · exact .inl ⟨by omega, by omega⟩
        rcases P.s.repr hL with ⟨k, -⟩ | ⟨q, k1, k2, -, k4⟩
        · exact absurd k hb
        · exact ⟨q, k1, by omega, .single (k4 ▸ hB')⟩

end Pair

/-! ## The strip is connected -/

section Strip

variable {a b : ℕ} {Z : NetTube N ((a : ℤ), (b : ℤ)) T ε} {Z' : NetTube N' ((a : ℤ), (b : ℤ)) T' ε'}
  (P : Pair Z Z' K K₁ K' K₁' S w lab cap cap') (ha : 0 < a)
include P ha

theorem Pair.joined_window {z z' : ℤ × ℤ} (h0 : 0 < height ((a : ℤ), (b : ℤ)) z) (h1 : height ((a : ℤ), (b : ℤ)) z ≤ a + b)
    (h0' : 0 < height ((a : ℤ), (b : ℤ)) z') (h1' : height ((a : ℤ), (b : ℤ)) z' ≤ a + b) (k : ℕ)
    (hk : z'.1 + z'.2 = z.1 + z.2 + k) : P.Joined (lab z) (lab z') := by
  have hlt := P.s.lt
  have hc : hexNorm ((a : ℤ), (b : ℤ)) = a + b := by simp only [hexNorm]; omega
  induction k generalizing z with
  | zero =>
    have e : z = z' := by
      simp only [height] at h0 h1 h0' h1'
      have e1 : z.2 = z.1 + z.2 - z.1 := by ring
      have e2 : z'.2 = z.1 + z.2 - z'.1 := by push_cast at hk; linarith
      have hp : (0 : ℤ) < a + b := by omega
      have k1 : ((a : ℤ) + b) * (z.1 - z'.1) < ((a : ℤ) + b) * 1 := by
        rw [e2] at h0'; nlinarith
      have k2 : ((a : ℤ) + b) * (-1) < ((a : ℤ) + b) * (z.1 - z'.1) := by
        rw [e2] at h1'; nlinarith
      have k3 := lt_of_mul_lt_mul_left k1 hp.le
      have k4 := lt_of_mul_lt_mul_left k2 hp.le
      exact Prod.ext (by omega) (by omega)
    rw [e]
  | succ k ih =>
    have hS : height ((a : ℤ), (b : ℤ)) z < S := by omega
    by_cases h : (a : ℤ) < height ((a : ℤ), (b : ℤ)) z
    · have e : height ((a : ℤ), (b : ℤ)) (z + (0, 1)) = height ((a : ℤ), (b : ℤ)) z - a := by
        simp only [height, Prod.fst_add, Prod.snd_add]; ring
      exact (P.joined_step (by simp) h0 hS).trans (ih (z := z + (0, 1)) (by omega) (by omega)
        (by simp only [Prod.fst_add, Prod.snd_add]; push_cast at hk; linarith))
    · have e : height ((a : ℤ), (b : ℤ)) (z + (1, 0)) = height ((a : ℤ), (b : ℤ)) z + b := by
        simp only [height, Prod.fst_add, Prod.snd_add]; ring
      exact (P.joined_step (by simp) h0 hS).trans (ih (z := z + (1, 0)) (by omega) (by omega)
        (by simp only [Prod.fst_add, Prod.snd_add]; push_cast at hk; linarith))

/-- Every point of the open strip is joined to the window just above the lower end. -/
theorem Pair.joined_down (j : ℕ) : ∀ {z : ℤ × ℤ}, 0 < height ((a : ℤ), (b : ℤ)) z → height ((a : ℤ), (b : ℤ)) z < S →
    height ((a : ℤ), (b : ℤ)) z ≤ j → ∃ z', 0 < height ((a : ℤ), (b : ℤ)) z' ∧ height ((a : ℤ), (b : ℤ)) z' ≤ a + b ∧
      P.Joined (lab z) (lab z') := by
  induction j with
  | zero => intro z h0 _ h; push_cast at h; omega
  | succ j ih =>
    intro z h0 h1 h
    by_cases hz : height ((a : ℤ), (b : ℤ)) z ≤ a + b
    · exact ⟨z, h0, hz, .refl⟩
    · have e : height ((a : ℤ), (b : ℤ)) (z + (-1, 1)) = height ((a : ℤ), (b : ℤ)) z - (a + b) := by
        simp only [height, Prod.fst_add, Prod.snd_add]; ring
      obtain ⟨z', k1, k2, k3⟩ := ih (z := z + (-1, 1)) (by omega) (by omega) (by push_cast at h; omega)
      exact ⟨z', k1, k2, (P.joined_step (by simp) h0 h1).trans k3⟩

theorem Pair.joined_strip {z z' : ℤ × ℤ} (h0 : 0 < height ((a : ℤ), (b : ℤ)) z) (h1 : height ((a : ℤ), (b : ℤ)) z < S)
    (h0' : 0 < height ((a : ℤ), (b : ℤ)) z') (h1' : height ((a : ℤ), (b : ℤ)) z' < S) : P.Joined (lab z) (lab z') := by
  obtain ⟨y, k1, k2, k3⟩ := P.joined_down ha S h0 h1 h1.le
  obtain ⟨y', k1', k2', k3'⟩ := P.joined_down ha S h0' h1' h1'.le
  refine k3.trans (Relation.ReflTransGen.trans ?_ (P.joined_symm k3'))
  rcases le_total (y.1 + y.2) (y'.1 + y'.2) with h | h
  · exact P.joined_window ha k1 k2 k1' k2' (y'.1 + y'.2 - (y.1 + y.2)).toNat (by omega)
  · exact P.joined_symm (P.joined_window ha k1' k2' k1 k2 (y.1 + y.2 - (y'.1 + y'.2)).toNat (by omega))

theorem Pair.joined (x y : Fin m) : P.Joined x y := by
  have key : ∀ x, ∃ z, 0 < height ((a : ℤ), (b : ℤ)) z ∧ height ((a : ℤ), (b : ℤ)) z < S ∧ P.Joined x (lab z) := by
    intro x
    rcases P.surj x with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨z, h0, h1, rfl⟩
    · exact P.joined_cap hv
    · obtain ⟨z, h0, h1, h2⟩ := P.symm.joined_cap hv
      rw [Joined, Rel, P.rel_symm] at h2
      exact ⟨w - z, by rw [height_turn, P.hw]; omega, by rw [height_turn, P.hw]; omega, h2⟩
    · exact ⟨z, h0, h1, .refl⟩
  obtain ⟨z, h0, h1, h2⟩ := key x
  obtain ⟨z', h0', h1', h2'⟩ := key y
  exact h2.trans ((P.joined_strip ha h0 h1 h0' h1').trans (P.joined_symm h2'))

/-- **The triples of names are the corner triples of a net.** -/
theorem Pair.corners : Corners P.Rel where
  rot h := spliceRel_rot h
  next {v _ _ _} h h' := (P.loc v).next h h'
  prev {v _ _} h := (P.loc v).prev h
  three v := (P.loc v).three
  link v := (P.loc v).link
  conn := P.joined ha
  deficit := by
    have hd : Disjoint (K.image cap) (K'.image cap') := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨v', hv', e⟩ := Finset.mem_image.mp h2
      exact P.apart v hv v' hv' e.symm
    rw [← Finset.sum_subset (Finset.subset_univ (K.image cap ∪ K'.image cap')) fun x _ hx => ?_,
      Finset.sum_union hd, Finset.sum_image P.s.inj, Finset.sum_image P.s'.inj]
    · have e1 : ∑ v ∈ K, (6 - ((nbrs P.Rel (cap v)).card : ℤ)) = 6 := by
        refine (Finset.sum_congr rfl fun v hv => ?_).trans P.s.tight.deficit
        rw [P.card_cap hv]; rfl
      have e2 : ∑ v ∈ K', (6 - ((nbrs P.Rel (cap' v)).card : ℤ)) = 6 := by
        refine (Finset.sum_congr rfl fun v hv => ?_).trans P.s'.tight.deficit
        have := P.symm.card_cap hv
        rw [Rel, P.rel_symm] at this
        rw [this]; rfl
      rw [e1, e2]; norm_num
    · rcases P.surj x with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨z, h0, h1, rfl⟩
      · exact absurd (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)) hx
      · exact absurd (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)) hx
      · rw [P.card_mid h0 h1]; norm_num

/-- **The spliced net.** -/
theorem Pair.exists_net : ∃ M : Net m, (∀ x y t, M.srel 1 x y t ↔ P.Rel x y t) ∧
    (∀ v ∈ K, (linkOf M.faces (cap v)).length = (linkOf N.faces v).length) ∧
    (∀ v ∈ K', (linkOf M.faces (cap' v)).length = (linkOf N'.faces v).length) ∧
    ∀ z, 0 < height ((a : ℤ), (b : ℤ)) z → height ((a : ℤ), (b : ℤ)) z < S → (linkOf M.faces (lab z)).length = 6 := by
  obtain ⟨M, h1, h2⟩ := (P.corners ha).exists_net
  refine ⟨M, h1, fun v hv => by rw [h2, P.card_cap hv], fun v hv => ?_, fun z h0 h1 => by rw [h2, P.card_mid h0 h1]⟩
  have := P.symm.card_cap hv
  rw [Rel, P.rel_symm] at this
  rw [h2, this]

end Strip

end Chambers
