import Chambers.Seq.PC.Grid

/-!
# Peak compression, part 3: single grid steps
-/

namespace Chambers.PC

variable {n : ℕ} {N : Net n} {c : ℕ}

/-- The reverse `(z, y, x)` of the triangle `(x, y, z)` (same corners, opposite orientation). -/
def revT (x : Tri n) : Tri n := (x.2.2, x.2.1, x.1)

theorem next_val' (i : Fin c) : (next i).val = (i.val + 1) % c := rfl

theorem next_val_lt {i : Fin c} (h : i.val + 1 < c) : (next i).val = i.val + 1 := by
  rw [next_val', Nat.mod_eq_of_lt h]

theorem next_val_last {i : Fin c} (h : i.val + 1 = c) : (next i).val = 0 := by
  rw [next_val', h, Nat.mod_self]

theorem gstep_of {R R' : Fin c → Fin n} {d : Fin c → Bool} (hR : N.IsRow R) (hR' : N.IsRow R')
    (hV : ∀ i, N.Near (R i) (R' i))
    (hsq : ∀ i, ∀ x ∈ squareTriangles (R i) (R (next i)) (R' (next i)) (R' i) (d i), N.Spans x.1 x.2.1 x.2.2) :
    GStep N R R' d := by
  refine ⟨hR, hR', hV, fun x hx => ?_⟩
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hx
  exact hsq i x hi

/-- All triangles of the list have two equal corners and span (true of `[]`). -/
def AllDS (N : Net n) (xs : List (Tri n)) : Prop :=
  ∀ x ∈ xs, (x.1 = x.2.1 ∨ x.2.1 = x.2.2 ∨ x.2.2 = x.1) ∧ N.Spans x.1 x.2.1 x.2.2

theorem AllDS.equiv {xs : List (Tri n)} (h : AllDS N xs) : Equiv N xs [] :=
  equiv_nil_of_degen fun x hx => (h x hx).1

/-! ## Squares with only degenerate triangles -/

/-- Cut `A–C`, with `C = A`: both triangles are degenerate. -/
theorem ds_false_CA {A B C D : Fin n} (h : C = A) (hAB : N.Near A B) (hAD : N.Near A D) :
    AllDS N (squareTriangles A B C D false) := by
  subst h
  intro x hx
  simp only [squareTriangles, Bool.false_eq_true, if_false, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr (Or.inl ⟨rfl, hAB⟩))⟩
  · exact ⟨Or.inl rfl, Or.inl ⟨rfl, hAD⟩⟩

/-- Cut `A–C`, with `B = C` and `D' = A`: both triangles are degenerate. -/
theorem ds_false_eq {A B C D : Fin n} (h1 : B = C) (h2 : D = A) (hAB : N.Near A B) :
    AllDS N (squareTriangles A B C D false) := by
  subst h1 h2
  intro x hx
  simp only [squareTriangles, Bool.false_eq_true, if_false, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl ⟨rfl, near_symm hAB⟩)⟩
  · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr (Or.inl ⟨rfl, hAB⟩))⟩

/-- Cut `B–D'`, with `D' = B`: both triangles are degenerate. -/
theorem ds_true_DB {A B C D : Fin n} (h : D = B) (hAB : N.Near A B) (hBC : N.Near B C) :
    AllDS N (squareTriangles A B C D true) := by
  subst h
  intro x hx
  simp only [squareTriangles, if_true, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl ⟨rfl, near_symm hAB⟩)⟩
  · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr (Or.inl ⟨rfl, hBC⟩))⟩

/-- Cut `B–D'`, with `A = B` and `C = D'`: both triangles are degenerate. -/
theorem ds_true_eq {A B C D : Fin n} (h1 : A = B) (h2 : C = D) (hAD : N.Near A D) :
    AllDS N (squareTriangles A B C D true) := by
  subst h1 h2
  intro x hx
  simp only [squareTriangles, if_true, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨Or.inl rfl, Or.inl ⟨rfl, hAD⟩⟩
  · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl ⟨rfl, near_symm hAD⟩)⟩

/-- A square whose corners take two values `u`, `v` with `u` and `v` equal or adjacent has only degenerate spanning
triangles. -/
theorem ds_two {u v A B C D : Fin n} (huv : N.Near u v) (hA : A = u ∨ A = v) (hB : B = u ∨ B = v)
    (hC : C = u ∨ C = v) (hD : D = u ∨ D = v) (d : Bool) : AllDS N (squareTriangles A B C D d) := by
  have hn : ∀ {x y : Fin n}, (x = u ∨ x = v) → (y = u ∨ y = v) → N.Near x y := by
    rintro x y (rfl | rfl) (rfl | rfl)
    exacts [near_refl _, huv, near_symm huv, near_refl _]
  have hdeg : ∀ {x y z : Fin n}, (x = u ∨ x = v) → (y = u ∨ y = v) → (z = u ∨ z = v) →
      (x = y ∨ y = z ∨ z = x) := by
    rintro x y z (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> simp
  have key : ∀ {x y z : Fin n}, (x = u ∨ x = v) → (y = u ∨ y = v) → (z = u ∨ z = v) →
      ((x, y, z).1 = (x, y, z).2.1 ∨ (x, y, z).2.1 = (x, y, z).2.2 ∨ (x, y, z).2.2 = (x, y, z).1) ∧
        N.Spans (x, y, z).1 (x, y, z).2.1 (x, y, z).2.2 := fun hx hy hz =>
    ⟨hdeg hx hy hz, spans_of_degen (hdeg hx hy hz) (hn hx hy) (hn hy hz) (hn hz hx)⟩
  intro x hx
  cases d <;> simp only [squareTriangles, Bool.false_eq_true, if_false, if_true, List.mem_cons, List.not_mem_nil,
    or_false] at hx <;> rcases hx with rfl | rfl
  · exact key hA hB hC
  · exact key hA hC hD
  · exact key hA hB hD
  · exact key hB hC hD

/-! ## Reversing a step -/

theorem sgn_map_revT {f : Tri n} (hf : f ∈ N.faces) (xs : List (Tri n)) :
    sgn f (xs.map revT) = - sgn f xs ∧ cov f (xs.map revT) = cov f xs := by
  induction xs with
  | nil => simp [sgn, cov]
  | cons x xs ih =>
    obtain ⟨a, b, d⟩ := x
    have h1 := (sgn_rev (x := a) (y := b) (z := d) hf)
    have e : ((a, b, d) :: xs).map revT = [(d, b, a)] ++ xs.map revT := rfl
    have e' : ((a, b, d) :: xs) = [(a, b, d)] ++ xs := rfl
    rw [e, e', sgn_append, sgn_append, cov_append, cov_append, h1.1, h1.2, ih.1, ih.2]
    exact ⟨by ring, rfl⟩

theorem Equiv.map_revT {xs ys : List (Tri n)} (h : Equiv N xs ys) : Equiv N (xs.map revT) (ys.map revT) :=
  fun f hf => by
    rw [(sgn_map_revT hf xs).1, (sgn_map_revT hf ys).1, (sgn_map_revT hf xs).2, (sgn_map_revT hf ys).2]
    exact ⟨by rw [(h f hf).1], (h f hf).2⟩

theorem Equiv.reverse (xs : List (Tri n)) : Equiv N xs.reverse xs := fun f _ =>
  ⟨by simp [sgn, List.sum_reverse], by simp [cov, List.filter_reverse]⟩

theorem squareTriangles_rev (A B C D : Fin n) (d : Bool) :
    squareTriangles D C B A (!d) = ((squareTriangles A B C D d).reverse).map revT := by
  cases d <;> rfl

/-- A grid step read backwards is a grid step; its triangles are the reversed triangles. -/
theorem GStep.rev {R R' : Fin c → Fin n} {d : Fin c → Bool} (h : GStep N R R' d) :
    GStep N R' R (fun i => !d i) ∧ Equiv N (stepTris R' R fun i => !d i) ((stepTris R R' d).map revT) := by
  have hsq : ∀ i, squareTriangles (R' i) (R' (next i)) (R (next i)) (R i) (!d i) =
      ((squareTriangles (R i) (R (next i)) (R' (next i)) (R' i) (d i)).reverse).map revT :=
    fun i => squareTriangles_rev _ _ _ _ _
  refine ⟨⟨h.2.1, h.1, fun i => near_symm (h.2.2.1 i), fun x hx => ?_⟩, ?_⟩
  · obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hx
    rw [hsq i] at hi
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hi
    have := h.2.2.2 y (List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_reverse.mp hy⟩)
    obtain ⟨p, q, r⟩ := y
    exact spans_rev this
  · refine (equiv_stepTris (fun i => (squareTriangles (R i) (R (next i)) (R' (next i)) (R' i) (d i)).map revT)
      fun i => ?_).trans ?_
    · show Equiv N _ (List.map revT _)
      rw [hsq i, List.map_reverse]
      exact Equiv.reverse _
    · unfold stepTris
      rw [List.map_flatMap]
      exact Equiv.refl _

/-! ## Insertion of one entry -/

/-- The insertion step, on rows: `R'` is `R` with slot `1` replaced by a new entry and slots `1, …, c - 2` moved one
slot up; the last two slots of `R` agree. -/
theorem ins_rows {R R' : Fin c → Fin n} (hc : 3 ≤ c) (hR : N.IsRow R) (hR' : N.IsRow R')
    (h0 : ∀ i : Fin c, i.val = 0 → R' i = R i)
    (hsh : ∀ i j : Fin c, 1 ≤ i.val → j.val = i.val + 1 → R' j = R i)
    (hpad : ∀ i j : Fin c, i.val + 2 = c → j.val + 1 = c → R i = R j)
    (hs : ∀ i j : Fin c, i.val = 0 → j.val = 1 → N.Spans (R i) (R j) (R' j)) :
    GStep N R R' (fun _ => false) ∧
      ∀ i₀ i₁ : Fin c, i₀.val = 0 → i₁.val = 1 → Equiv N (stepTris R R' fun _ => false) [(R i₀, R i₁, R' i₁)] := by
  have hsl : ∀ i : Fin c, 1 ≤ i.val → i.val + 1 < c → R' (next i) = R i := fun i h1 h2 =>
    hsh i (next i) h1 (next_val_lt h2)
  -- every square but the first is degenerate
  have hdeg : ∀ i : Fin c, i.val ≠ 0 →
      AllDS N (squareTriangles (R i) (R (next i)) (R' (next i)) (R' i) false) := by
    intro i hi0
    by_cases hlt : i.val + 1 < c
    · refine ds_false_CA (hsl i (by omega) hlt) (hR i) ?_
      by_cases hi1 : i.val = 1
      · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin c, i₀.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
        have hn : next i₀ = i := Fin.ext (by rw [next_val_lt (by omega)]; omega)
        have := spans_near (hs i₀ i hi₀ hi1)
        exact this.2.1
      · obtain ⟨p, hp⟩ : ∃ p : Fin c, p.val = i.val - 1 := ⟨⟨i.val - 1, by omega⟩, rfl⟩
        rw [hsh p i (by omega) (by omega)]
        have hn : next p = i := Fin.ext (by rw [next_val_lt (by omega)]; omega)
        have := hR p
        rw [hn] at this
        exact near_symm this
    · have hlast : i.val + 1 = c := by omega
      have hn0 : (next i).val = 0 := next_val_last hlast
      obtain ⟨p, hp⟩ : ∃ p : Fin c, p.val = i.val - 1 := ⟨⟨i.val - 1, by omega⟩, rfl⟩
      refine ds_false_eq (h0 _ hn0).symm ?_ (hR i)
      rw [hsh p i (by omega) (by omega)]
      exact hpad p i (by omega) hlast
  have hV : ∀ i, N.Near (R i) (R' i) := by
    intro i
    by_cases hi0 : i.val = 0
    · rw [h0 i hi0]; exact near_refl _
    by_cases hi1 : i.val = 1
    · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin c, i₀.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
      exact (spans_near (hs i₀ i hi₀ hi1)).2.1
    · obtain ⟨p, hp⟩ : ∃ p : Fin c, p.val = i.val - 1 := ⟨⟨i.val - 1, by omega⟩, rfl⟩
      rw [hsh p i (by omega) (by omega)]
      have hn : next p = i := Fin.ext (by rw [next_val_lt (by omega)]; omega)
      have := hR p
      rw [hn] at this
      exact near_symm this
  -- the first square
  have hfirst : ∀ i₀ i₁ : Fin c, i₀.val = 0 → i₁.val = 1 →
      squareTriangles (R i₀) (R (next i₀)) (R' (next i₀)) (R' i₀) false =
        [(R i₀, R i₁, R' i₁), (R i₀, R' i₁, R i₀)] := by
    intro i₀ i₁ h0' h1'
    have hn : next i₀ = i₁ := Fin.ext (by rw [next_val_lt (by omega)]; omega)
    rw [hn, h0 i₀ h0']
    rfl
  refine ⟨gstep_of hR hR' hV fun i => ?_, fun i₀ i₁ h0' h1' => ?_⟩
  · by_cases hi0 : i.val = 0
    · obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin c, i₁.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
      rw [hfirst i i₁ hi0 hi₁]
      have hsp := hs i i₁ hi0 hi₁
      have hn := spans_near hsp
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl)
      · exact hsp
      · exact spans_of_degen (Or.inr (Or.inr rfl)) (near_symm hn.2.2) hn.2.2 (near_refl _)
    · exact fun x hx => (hdeg i hi0 x hx).2
  · refine (equiv_stepTris (fun i => if i = i₀ then [(R i₀, R i₁, R' i₁)] else []) fun i => ?_).trans ?_
    · by_cases hi : i = i₀
      · subst hi
        dsimp only
        rw [if_pos rfl, hfirst i i₁ h0' h1']
        have := (Equiv.refl (N := N) [(R i, R i₁, R' i₁)]).append
          (equiv_nil_of_degen (N := N) (xs := [(R i, R' i₁, R i)]) (by simp))
        simpa using this
      · dsimp only
        rw [if_neg hi]
        exact (hdeg i fun h => hi (Fin.ext (h.trans h0'.symm))).equiv
    · rw [flatMap_single]
      exact Equiv.refl _

/-! ## Rotation by one slot, with the padding refilled -/

/-- The rotation step, on rows: `R'` is `R` moved one slot down on the slots below `m`, and holds `R 0` from slot `m`
on; `R` is constant from slot `m` on. All its triangles are degenerate. -/
theorem rot_rows {R R' : Fin c → Fin n} (hc : 2 ≤ c) {m : ℕ} (hm : m < c) (hR : N.IsRow R)
    (h1 : ∀ i j : Fin c, i.val < m → j.val = i.val + 1 → R' i = R j)
    (h2 : ∀ i j : Fin c, m ≤ i.val → j.val = 0 → R' i = R j)
    (hpad : ∀ i j : Fin c, m ≤ i.val → m ≤ j.val → R i = R j) :
    GStep N R R' (fun _ => true) ∧ Equiv N (stepTris R R' fun _ => true) [] := by
  obtain ⟨z, hz⟩ : ∃ z : Fin c, z.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin c, e.val = c - 1 := ⟨⟨c - 1, by omega⟩, rfl⟩
  have hnz : next e = z := Fin.ext (by rw [next_val_last (by omega)]; omega)
  have hwrap : ∀ i : Fin c, m ≤ i.val → N.Near (R i) (R z) := by
    intro i hi
    rw [hpad i e hi (by omega), ← hnz]
    exact hR e
  have hV : ∀ i, N.Near (R i) (R' i) := by
    intro i
    by_cases hi : i.val < m
    · rw [h1 i (next i) hi (next_val_lt (by omega))]
      exact hR i
    · rw [h2 i z (by omega) hz]
      exact hwrap i (by omega)
  have hR' : N.IsRow R' := by
    intro i
    by_cases hlt : i.val + 1 < c
    · have hn := next_val_lt hlt
      by_cases hi : i.val + 1 < m
      · rw [h1 i (next i) (by omega) hn]
        obtain ⟨k, hk⟩ : ∃ k : Fin c, k.val = i.val + 2 := ⟨⟨i.val + 2, by omega⟩, rfl⟩
        rw [h1 (next i) k (by omega) (by omega)]
        have := hR (next i)
        rwa [show next (next i) = k from Fin.ext (by rw [next_val_lt (by omega)]; omega)] at this
      · by_cases hi' : i.val + 1 = m
        · rw [h1 i (next i) (by omega) hn, h2 (next i) z (by omega) hz]
          exact hwrap _ (by omega)
        · rw [h2 i z (by omega) hz, h2 (next i) z (by omega) hz]
          exact near_refl _
    · have hn := next_val_last (i := i) (by omega)
      rw [h2 i z (by omega) hz]
      by_cases h0 : 0 < m
      · obtain ⟨o, ho⟩ : ∃ o : Fin c, o.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
        rw [h1 (next i) o (by omega) (by omega)]
        have := hR z
        rwa [show next z = o from Fin.ext (by rw [next_val_lt (by omega)]; omega)] at this
      · rw [h2 (next i) z (by omega) hz]
        exact near_refl _
  have hsq : ∀ i, AllDS N (squareTriangles (R i) (R (next i)) (R' (next i)) (R' i) true) := by
    intro i
    by_cases hi : i.val < m
    · exact ds_true_DB (h1 i (next i) hi (next_val_lt (by omega))) (hR i) (hV _)
    · by_cases hlt : i.val + 1 < c
      · refine ds_true_eq (hpad i (next i) (by omega) (by rw [next_val_lt hlt]; omega)) ?_ (hV i)
        rw [h2 i z (by omega) hz, h2 (next i) z (by rw [next_val_lt hlt]; omega) hz]
      · exact ds_true_DB (h2 i (next i) (by omega) (next_val_last (by omega))) (hR i) (hV _)
  refine ⟨gstep_of hR hR' hV fun i x hx => (hsq i x hx).2, ?_⟩
  refine (equiv_stepTris (fun _ => []) fun i => (hsq i).equiv).trans ?_
  rw [show (List.finRange c).flatMap (fun _ : Fin c => ([] : List (Tri n))) = [] by simp]
  exact Equiv.refl _

/-- The shift of a row by one slot: slot `i` takes the entry of slot `next i`. -/
def shift (R : Fin c → Fin n) : Fin c → Fin n := fun i => R (next i)

theorem shift_step {R : Fin c → Fin n} (hc : 2 ≤ c) (hR : N.IsRow R) :
    GStep N R (shift R) (fun _ => true) ∧ Equiv N (stepTris R (shift R) fun _ => true) [] := by
  refine rot_rows hc (m := c - 1) (by omega) hR (fun i j hi hj => ?_) (fun i j hi hj => ?_) (fun i j hi hj => ?_)
  · exact congrArg R (Fin.ext (by rw [next_val_lt (by omega)]; omega))
  · exact congrArg R (Fin.ext (by rw [next_val_last (by omega)]; omega))
  · exact congrArg R (Fin.ext (by omega))

/-! ## Two-valued steps: a point grows a spike -/

theorem two_rows {R R' : Fin c → Fin n} {u v : Fin n} (huv : N.Near u v) (hR : ∀ i, R i = u ∨ R i = v)
    (hR' : ∀ i, R' i = u ∨ R' i = v) (d : Fin c → Bool) :
    GStep N R R' d ∧ Equiv N (stepTris R R' d) [] := by
  have hn : ∀ {x y : Fin n}, (x = u ∨ x = v) → (y = u ∨ y = v) → N.Near x y := by
    rintro x y (rfl | rfl) (rfl | rfl)
    exacts [near_refl _, huv, near_symm huv, near_refl _]
  have hsq : ∀ i, AllDS N (squareTriangles (R i) (R (next i)) (R' (next i)) (R' i) (d i)) :=
    fun i => ds_two huv (hR i) (hR _) (hR' _) (hR' i) (d i)
  refine ⟨gstep_of (fun i => hn (hR i) (hR _)) (fun i => hn (hR' i) (hR' _)) (fun i => hn (hR i) (hR' i))
    fun i x hx => (hsq i x hx).2, ?_⟩
  refine (equiv_stepTris (fun _ => []) fun i => (hsq i).equiv).trans ?_
  rw [show (List.finRange c).flatMap (fun _ : Fin c => ([] : List (Tri n))) = [] by simp]
  exact Equiv.refl _

end Chambers.PC
