import Chambers.SixNet.Upper.First223
import Chambers.SixNet.Upper.Step188
import Chambers.SixNet.Upper.Tree196

/-! Round 229, Opus seat (item 384(d)): the strip of a pause-free row (its row, its length, its winding, which
vertices keep their place) and the release lemma it is used with. No new definition of the stack is repeated. -/

namespace Chambers.R229o
open Classical
variable {n c : ℕ} {N : Net n}

/-! ## Faces of the link -/

theorem ne_of_mem_dirEdges {f : Tri n} (hd : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) {u w : Fin n}
    (h : (u, w) ∈ f.dirEdges) : u ≠ w := by
  obtain ⟨p, q, r⟩ := f
  simp only [Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

/-- `succAt x y` is the third vertex of the face of `x → y`; its boundary in those terms. -/
theorem faceOf_link {x y : Fin n} (h : (x, y) ∈ dirEdges N.faces) :
    N.faceOf x y ∈ N.faces ∧ (x, y) ∈ (N.faceOf x y).dirEdges ∧ (y, N.succAt x y) ∈ (N.faceOf x y).dirEdges ∧
      (N.succAt x y, x) ∈ (N.faceOf x y).dirEdges := by
  obtain ⟨f, hf, h1, h2, h3⟩ := N.exists_face_of_mem_linkOf (N.mem_linkOf_succAt (N.mem_linkSupport_iff.mpr h))
  rw [N.faceOf_eq_of_mem hf h1]
  exact ⟨hf, h1, h2, h3⟩

theorem bdry_faceOf {x y : Fin n} (h : (x, y) ∈ dirEdges N.faces) (e : Fin n × Fin n) :
    (N.faceOf x y).bdry e = edgeVec x y e + edgeVec y (N.succAt x y) e + edgeVec (N.succAt x y) x e := by
  obtain ⟨hf, h1, h2, h3⟩ := faceOf_link (N := N) h
  generalize N.faceOf x y = f at hf h1 h2 h3
  generalize N.succAt x y = z at h2 h3 ⊢
  obtain ⟨p, q, r⟩ := f
  have hd := N.distinct _ hf
  simp only [Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1 h2 h3 hd
  simp only [Tri.bdry, Tri.dirEdges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ <;> simp_all <;> ring

theorem mem_verts_faceOf {x y : Fin n} (h : (x, y) ∈ dirEdges N.faces) {v : Fin n}
    (hv : v ∈ (N.faceOf x y).verts) : v = x ∨ v = y ∨ v = N.succAt x y := by
  obtain ⟨hf, h1, h2, h3⟩ := faceOf_link (N := N) h
  generalize N.faceOf x y = f at hf h1 h2 h3 hv
  generalize N.succAt x y = z at h2 h3 ⊢
  obtain ⟨p, q, r⟩ := f
  have hd := N.distinct _ hf
  simp only [Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1 h2 h3 hd
  simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ <;> simp_all <;> tauto

theorem succAt_ne {x y : Fin n} (h : (x, y) ∈ dirEdges N.faces) : N.succAt x y ≠ y := by
  obtain ⟨hf, -, h2, -⟩ := faceOf_link (N := N) h
  exact (ne_of_mem_dirEdges (N.distinct _ hf) h2).symm

theorem succAt_edge {x y : Fin n} (h : (x, y) ∈ dirEdges N.faces) : (y, N.succAt x y) ∈ dirEdges N.faces := by
  obtain ⟨hf, -, h2, -⟩ := faceOf_link (N := N) h
  exact N.mem_dirEdges_of_mem_face hf h2

theorem succAt_inj {x y y' : Fin n} (hy : (x, y) ∈ dirEdges N.faces) (hy' : (x, y') ∈ dirEdges N.faces)
    (h : N.succAt x y = N.succAt x y') : y = y' := by
  apply N.nbrPos_inj hy hy'
  have h1 := N.nbrPos_succAt hy
  have h2 := N.nbrPos_succAt hy'
  rw [h] at h1
  have l1 := N.nbrPos_lt hy
  have l2 := N.nbrPos_lt hy'
  generalize (linkOf N.faces x).length = d at h1 h2 l1 l2
  rw [h1] at h2
  rcases Nat.lt_or_ge (N.nbrPos x y + 1) d with a | a <;> rcases Nat.lt_or_ge (N.nbrPos x y' + 1) d with b | b
  · rw [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at h2; omega
  · rw [Nat.mod_eq_of_lt a, show N.nbrPos x y' + 1 = d by omega, Nat.mod_self] at h2; omega
  · rw [Nat.mod_eq_of_lt b, show N.nbrPos x y + 1 = d by omega, Nat.mod_self] at h2; omega
  · omega

/-! ## The release lemma -/

/-- PROVED: a row `w'` whose winding `Q'` differs from a winding `Q` of a balanced row `w` only on faces with every
vertex on `w` or on `w'` is balanced, when every vertex of `w` has deficit `0`: vertices off both rows keep their
level, and the vertices `w` releases carry no deficit. -/
theorem balanced_of_release (h6 : N.SixNet) {d : ℕ} {w : Fin c → Fin n} {w' : Fin d → Fin n}
    {Q Q' : Tri n → ℤ} (hb : N.Balanced w) (hQ : N.IsWinding w Q)
    (hr' : N.IsRow w') (hQ' : N.IsWinding w' Q') (hflat : ∀ i, N.deficit (w i) = 0)
    (hagree : ∀ f ∈ N.faces, Q' f ≠ Q f → ∀ v ∈ f.verts, (∃ i, w i = v) ∨ ∃ j, w' j = v) :
    N.Balanced w' := by
  have hbal := ((R180.balanced_iff_given_winding hQ).mp hb).2
  refine ⟨hr', Q', hQ', fun ℓ => ?_⟩
  calc ∑ v ∈ N.levelSet w' Q' ℓ, N.deficit v
      = ∑ v ∈ (N.levelSet w' Q' ℓ).filter (fun v => ∀ i, w i ≠ v), N.deficit v := by
        refine (Finset.sum_filter_of_ne ?_).symm
        intro v _ hne i hi
        exact hne (hi ▸ hflat i)
    _ ≤ ∑ v ∈ N.levelSet w Q ℓ, N.deficit v := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro v hv
          simp only [Finset.mem_filter, Net.levelSet, Finset.mem_univ, true_and] at hv ⊢
          obtain ⟨⟨hoff', hlev⟩, hoff⟩ := hv
          refine ⟨hoff, fun f hf hvf => ?_⟩
          by_contra hne
          have hQf : Q' f ≠ Q f := fun h => hne (h ▸ hlev f hf hvf)
          rcases hagree f hf hQf v hvf with ⟨i, hi⟩ | ⟨j, hj⟩
          · exact hoff i hi
          · exact hoff' j hj
        · intro v _ _
          exact N.deficit_nonneg h6 v
    _ ≤ 6 := hbal ℓ

/-! ## Fans -/

/-- The `m`-th vertex of the right fan at slot `next i` of `w`: `m` steps of `succAt (w (next i))` from `w i`. -/
def fanVert (N : Net n) (w : Fin c → Fin n) (i : Fin c) (m : ℕ) : Fin n := (N.succAt (w (next i)))^[m] (w i)

/-- Sector sizes `k` fit the pause-free row `w`: moves are edges, `2 ≤ k i ≤ 6`, and the right fan at `next i`
from `w i` ends after `k i` steps at `w (next (next i))`. -/
structure Fans (N : Net n) (w : Fin c → Fin n) (k : Fin c → ℕ) : Prop where
  edge : ∀ i, (w i, w (next i)) ∈ dirEdges N.faces
  two : ∀ i, 2 ≤ k i
  six : ∀ i, k i ≤ 6
  last : ∀ i, fanVert N w i (k i) = w (next (next i))

theorem fan_succ (w : Fin c → Fin n) (i : Fin c) (m : ℕ) :
    fanVert N w i (m + 1) = N.succAt (w (next i)) (fanVert N w i m) :=
  Function.iterate_succ_apply' _ _ _

theorem fan_edge {w : Fin c → Fin n} (hw : ∀ i, (w i, w (next i)) ∈ dirEdges N.faces) (i : Fin c) (m : ℕ) :
    (w (next i), fanVert N w i m) ∈ dirEdges N.faces := by
  induction m with
  | zero => exact N.dirEdges_symm _ (hw i)
  | succ m ih => rw [fan_succ]; exact N.succAt_mem ih

theorem fan_step {w : Fin c → Fin n} (hw : ∀ i, (w i, w (next i)) ∈ dirEdges N.faces) (i : Fin c) (m : ℕ) :
    (fanVert N w i m, fanVert N w i (m + 1)) ∈ dirEdges N.faces := by
  rw [fan_succ]; exact succAt_edge (fan_edge hw i m)

theorem fan_ne {w : Fin c → Fin n} (hw : ∀ i, (w i, w (next i)) ∈ dirEdges N.faces) (i : Fin c) (m : ℕ) :
    fanVert N w i (m + 1) ≠ fanVert N w i m := by
  rw [fan_succ]; exact succAt_ne (fan_edge hw i m)

theorem out_unique {f : Tri n} (hd : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) {z y y' : Fin n}
    (h : (z, y) ∈ f.dirEdges) (h' : (z, y') ∈ f.dirEdges) : y = y' := by
  obtain ⟨p, q, r⟩ := f
  simp only [Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h h' hd
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
    simp_all

/-- PROVED: the last internal vertex of the fan at `next i` is the first of the fan at `next (next i)`: both are the
third vertex of the face on the right of `w (next i) → w (next (next i))`. -/
theorem junction {w : Fin c → Fin n} {k : Fin c → ℕ} (hF : Fans N w k) (i : Fin c) :
    fanVert N w i (k i - 1) = fanVert N w (next i) 1 := by
  set x := w (next i)
  set b := w (next (next i))
  set z := fanVert N w (next i) 1
  have hz : z = N.succAt b x := rfl
  have hbx : (b, x) ∈ dirEdges N.faces := N.dirEdges_symm _ (hF.edge (next i))
  obtain ⟨hg, hg1, hg2, hg3⟩ := faceOf_link (N := N) hbx
  rw [← hz] at hg2 hg3
  have hxz : (x, z) ∈ dirEdges N.faces := N.mem_dirEdges_of_mem_face hg hg2
  have hfz : N.faceOf x z = N.faceOf b x := N.faceOf_eq_of_mem hg hg2
  obtain ⟨-, -, hz2, -⟩ := faceOf_link (N := N) hxz
  rw [hfz] at hz2
  have hsz : N.succAt x z = b := out_unique (N.distinct _ hg) hz2 hg3
  apply succAt_inj (fan_edge hF.edge i _) hxz
  rw [hsz, ← fan_succ, show k i - 1 + 1 = k i by have := hF.two i; omega, hF.last i]

/-! ## The strip -/

/-- The right strip of `w` with sector sizes `k`: block `i` (five slots) holds `fanVert w i 1, …,
fanVert w i (k i - 1)`, the last one repeated (pauses). -/
def strip (N : Net n) (w : Fin c → Fin n) (k : Fin c → ℕ) (t : Fin (c * 5)) : Fin n :=
  fanVert N w (finProdFinEquiv.symm t).1 (min ((finProdFinEquiv.symm t).2.val + 1) (k (finProdFinEquiv.symm t).1 - 1))

/-- The faces the strip sweeps: the fan faces after the first at every slot (the first is the right face of the
old edge into the slot, which the strip does not cross). Nonnegative. -/
noncomputable def sweep (N : Net n) (w : Fin c → Fin n) (k : Fin c → ℕ) (f : Tri n) : ℤ :=
  ∑ i, ∑ m ∈ Finset.range (k i - 1), if f = N.faceOf (w (next i)) (fanVert N w i (m + 1)) then 1 else 0

theorem strip_pair (w : Fin c → Fin n) (k : Fin c → ℕ) (i : Fin c) (j : Fin 5) :
    strip N w k (finProdFinEquiv (i, j)) = fanVert N w i (min (j.val + 1) (k i - 1)) := by
  simp [strip]

theorem next_pair (i : Fin c) (j : Fin 5) :
    next (finProdFinEquiv (i, j)) =
      if h : j.val < 4 then finProdFinEquiv (i, ⟨j.val + 1, by omega⟩) else finProdFinEquiv (next i, 0) := by
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  split_ifs with h
  · change (j.val + 5 * i.val + 1) % (c * 5) = j.val + 1 + 5 * i.val
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · change (j.val + 5 * i.val + 1) % (c * 5) = 0 + 5 * (next i).val
    rw [SixNetLower.next_val']
    split_ifs with h2
    · rw [show j.val + 5 * i.val + 1 = c * 5 by omega, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem sum_pairs {M : Type*} [AddCommMonoid M] (g : Fin (c * 5) → M) :
    ∑ t, g t = ∑ i : Fin c, ∑ j : Fin 5, g (finProdFinEquiv (i, j)) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp finProdFinEquiv g).symm

/-- The five steps of block `i`. -/
theorem block_steps {M : Type*} [AddCommMonoid M] {w : Fin c → Fin n} {k : Fin c → ℕ} (hF : Fans N w k)
    (i : Fin c) (G : Fin n → Fin n → M) :
    ∑ j : Fin 5, G (strip N w k (finProdFinEquiv (i, j))) (strip N w k (next (finProdFinEquiv (i, j)))) =
      G (fanVert N w i (min 1 (k i - 1))) (fanVert N w i (min 2 (k i - 1))) +
      G (fanVert N w i (min 2 (k i - 1))) (fanVert N w i (min 3 (k i - 1))) +
      G (fanVert N w i (min 3 (k i - 1))) (fanVert N w i (min 4 (k i - 1))) +
      G (fanVert N w i (min 4 (k i - 1))) (fanVert N w i (k i - 1)) +
      G (fanVert N w i (k i - 1)) (fanVert N w i (k i - 1)) := by
  rw [Fin.sum_univ_five]
  have e0 : next (finProdFinEquiv (i, (0 : Fin 5))) = finProdFinEquiv (i, 1) := by rw [next_pair]; rfl
  have e1 : next (finProdFinEquiv (i, (1 : Fin 5))) = finProdFinEquiv (i, 2) := by rw [next_pair]; rfl
  have e2 : next (finProdFinEquiv (i, (2 : Fin 5))) = finProdFinEquiv (i, 3) := by rw [next_pair]; rfl
  have e3 : next (finProdFinEquiv (i, (3 : Fin 5))) = finProdFinEquiv (i, 4) := by rw [next_pair]; rfl
  have e4 : next (finProdFinEquiv (i, (4 : Fin 5))) = finProdFinEquiv (next i, 0) := by rw [next_pair]; rfl
  rw [e0, e1, e2, e3, e4]
  simp only [strip_pair]
  have h1 : min (((0 : Fin 5) : ℕ) + 1) (k (next i) - 1) = 1 := by have := hF.two (next i); simp; omega
  have h5 : min (((4 : Fin 5) : ℕ) + 1) (k i - 1) = k i - 1 := by have := hF.six i; simp; omega
  rw [h1, h5, ← junction hF i]
  norm_num

/-- PROVED: the strip is a row. -/
theorem strip_isRow {w : Fin c → Fin n} {k : Fin c → ℕ} (hF : Fans N w k) : N.IsRow (strip N w k) := by
  intro t
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective t
  have h2 := hF.two i
  have h6 := hF.six i
  rw [next_pair]
  split_ifs with hj
  · rw [strip_pair, strip_pair]
    simp only
    by_cases hk : j.val + 2 ≤ k i - 1
    · rw [min_eq_left (by omega), min_eq_left (by omega)]
      exact Or.inr (fan_step hF.edge i _)
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
      exact Or.inl rfl
  · rw [strip_pair, strip_pair, min_eq_right (by omega), min_eq_left (by have := hF.two (next i); simp; omega),
      junction hF i]
    exact Or.inl rfl

/-- PROVED: the length of the strip is the sum of `k - 2` over the slots. -/
theorem strip_rowLen {w : Fin c → Fin n} {k : Fin c → ℕ} (hF : Fans N w k) :
    Net.rowLen (strip N w k) = ∑ i, (k i - 2) := by
  unfold Net.rowLen
  rw [Finset.card_filter, sum_pairs]
  apply Finset.sum_congr rfl
  intro i _
  rw [block_steps hF i (fun a b => if a ≠ b then 1 else 0)]
  have hne := fan_ne hF.edge i
  have a0 : fanVert N w i 1 ≠ fanVert N w i 0 := hne 0
  have a1 : fanVert N w i 2 ≠ fanVert N w i 1 := hne 1
  have a2 : fanVert N w i 3 ≠ fanVert N w i 2 := hne 2
  have a3 : fanVert N w i 4 ≠ fanVert N w i 3 := hne 3
  have a4 : fanVert N w i 5 ≠ fanVert N w i 4 := hne 4
  have h2 := hF.two i
  have h6 := hF.six i
  interval_cases (k i) <;> simp [Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4]

/-- The boundary of the swept fan faces of one slot. -/
theorem fan_sum {w : Fin c → Fin n} {k : Fin c → ℕ} (hF : Fans N w k) (i : Fin c) (e : Fin n × Fin n) :
    ∑ m ∈ Finset.range (k i - 1), (N.faceOf (w (next i)) (fanVert N w i (m + 1))).bdry e =
      edgeVec (w (next i)) (fanVert N w i 1) e +
      (edgeVec (fanVert N w i (min 1 (k i - 1))) (fanVert N w i (min 2 (k i - 1))) e +
      edgeVec (fanVert N w i (min 2 (k i - 1))) (fanVert N w i (min 3 (k i - 1))) e +
      edgeVec (fanVert N w i (min 3 (k i - 1))) (fanVert N w i (min 4 (k i - 1))) e +
      edgeVec (fanVert N w i (min 4 (k i - 1))) (fanVert N w i (k i - 1)) e) +
      edgeVec (fanVert N w i (k i - 1)) (fanVert N w i (k i)) e - edgeVec (w (next i)) (fanVert N w i (k i)) e := by
  have hb : ∀ m, (N.faceOf (w (next i)) (fanVert N w i (m + 1))).bdry e =
      edgeVec (w (next i)) (fanVert N w i (m + 1)) e + edgeVec (fanVert N w i (m + 1)) (fanVert N w i (m + 2)) e -
        edgeVec (w (next i)) (fanVert N w i (m + 2)) e := by
    intro m
    rw [bdry_faceOf (fan_edge hF.edge i _), ← fan_succ, SixNetLower.edgeVec_swap (fanVert N w i (m + 1 + 1))]
    ring
  rw [Finset.sum_congr rfl (fun m _ => hb m)]
  have h2 := hF.two i
  have h6 := hF.six i
  interval_cases (k i) <;> simp [Finset.sum_range_succ, SixNetLower.edgeVec_self] <;> ring

/-- PROVED: the swept faces carry the difference of the chains: the strip has winding `Q + sweep`. -/
theorem strip_winding {w : Fin c → Fin n} {k : Fin c → ℕ} (hF : Fans N w k) {Q : Tri n → ℤ}
    (hQ : N.IsWinding w Q) : N.IsWinding (strip N w k) (fun f => Q f + sweep N w k f) := by
  intro e
  have hP : ∑ f ∈ N.faces.toFinset, sweep N w k f * f.bdry e =
      ∑ i, ∑ m ∈ Finset.range (k i - 1), (N.faceOf (w (next i)) (fanVert N w i (m + 1))).bdry e := by
    unfold sweep
    simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_ite_eq']
    simp [(N.faceOf_spec (fan_edge hF.edge i (m + 1))).1]
  have hS : Net.walkChain (strip N w k) e = ∑ i,
      (edgeVec (fanVert N w i (min 1 (k i - 1))) (fanVert N w i (min 2 (k i - 1))) e +
      edgeVec (fanVert N w i (min 2 (k i - 1))) (fanVert N w i (min 3 (k i - 1))) e +
      edgeVec (fanVert N w i (min 3 (k i - 1))) (fanVert N w i (min 4 (k i - 1))) e +
      edgeVec (fanVert N w i (min 4 (k i - 1))) (fanVert N w i (k i - 1)) e) := by
    unfold Net.walkChain
    rw [sum_pairs]
    apply Finset.sum_congr rfl
    intro i _
    rw [block_steps hF i (fun a b => edgeVec a b e), SixNetLower.edgeVec_self, add_zero]
  have hJ : ∑ i, edgeVec (fanVert N w i (k i - 1)) (fanVert N w i (k i)) e =
      -∑ i, edgeVec (w (next i)) (fanVert N w i 1) e := by
    have : ∀ i, edgeVec (fanVert N w i (k i - 1)) (fanVert N w i (k i)) e =
        edgeVec (fanVert N w (next i) 1) (w (next (next i))) e := fun i => by rw [junction hF i, hF.last i]
    rw [Finset.sum_congr rfl (fun i _ => this i),
      SixNetLower.sum_next (fun i => edgeVec (fanVert N w i 1) (w (next i)) e), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => SixNetLower.edgeVec_swap _ _ e)
  have hW : ∑ i, edgeVec (w (next i)) (fanVert N w i (k i)) e = Net.walkChain w e := by
    simp only [hF.last]
    exact SixNetLower.sum_next (fun i => edgeVec (w i) (w (next i)) e)
  simp only [add_mul, Finset.sum_add_distrib, hQ e, hP, hS]
  simp only [fan_sum hF, Finset.sum_add_distrib, Finset.sum_sub_distrib, hJ, hW]
  ring

theorem sweep_nonneg (w : Fin c → Fin n) (k : Fin c → ℕ) (f : Tri n) : 0 ≤ sweep N w k f := by
  unfold sweep
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun m _ => by split_ifs <;> norm_num

/-- PROVED: the internal vertices of every fan are on the strip. -/
theorem strip_mem {w : Fin c → Fin n} {k : Fin c → ℕ} (hF : Fans N w k) (i : Fin c) {m : ℕ} (h1 : 1 ≤ m)
    (h2 : m ≤ k i - 1) : ∃ t, strip N w k t = fanVert N w i m := by
  have h6 := hF.six i
  refine ⟨finProdFinEquiv (i, ⟨m - 1, by omega⟩), ?_⟩
  rw [strip_pair]
  congr 1
  simp only
  omega

/-- PROVED (which vertices keep their place): a face the strip sweeps has every vertex on the old row or on the
strip; so every vertex off both rows keeps its level. -/
theorem sweep_support {w : Fin c → Fin n} {k : Fin c → ℕ} (hF : Fans N w k) {f : Tri n}
    (hf : sweep N w k f ≠ 0) : ∀ v ∈ f.verts, (∃ i, w i = v) ∨ ∃ t, strip N w k t = v := by
  intro v hv
  unfold sweep at hf
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  obtain ⟨m, hm, hmi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  rw [Finset.mem_range] at hm
  have hfm : f = N.faceOf (w (next i)) (fanVert N w i (m + 1)) := by by_contra h; simp [h] at hmi
  rw [hfm] at hv
  rcases mem_verts_faceOf (fan_edge hF.edge i (m + 1)) hv with rfl | rfl | rfl
  · exact Or.inl ⟨next i, rfl⟩
  · exact Or.inr (strip_mem hF i (by omega) (by omega))
  · rw [← fan_succ]
    by_cases hk : m + 2 ≤ k i - 1
    · exact Or.inr (strip_mem hF i (by omega) hk)
    · rw [show m + 1 + 1 = k i by omega, hF.last i]
      exact Or.inl ⟨next (next i), rfl⟩

/-- PROVED: the strip of a balanced row with no cone on it is balanced. -/
theorem strip_balanced (h6 : N.SixNet) {w : Fin c → Fin n} {k : Fin c → ℕ} (hb : N.Balanced w)
    (hF : Fans N w k) (hflat : ∀ i, N.deficit (w i) = 0) : N.Balanced (strip N w k) := by
  obtain ⟨-, Q, hQ, -⟩ := id hb
  refine balanced_of_release h6 hb hQ (strip_isRow hF) (strip_winding hF hQ) hflat ?_
  intro f _ hne
  exact sweep_support hF (fun h => hne (by simp [h]))

end Chambers.R229o
