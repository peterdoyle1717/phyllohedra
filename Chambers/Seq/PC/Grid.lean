import Chambers.Seq.PC.Basic

/-!
# Peak compression, part 2: grid steps, grid paths, and the sweepout they build
-/

namespace Chambers.PC

variable {n : ℕ} {N : Net n} {c : ℕ}

/-- The triangles of the strip from the row `R` (bottom) to the row `R'` (top) with diagonals `d`, slot by slot, in
the order and orientation of `EdgeSweep.square`. Empty when `c = 0`. -/
def stepTris (R R' : Fin c → Fin n) (d : Fin c → Bool) : List (Tri n) :=
  (List.finRange c).flatMap fun i => squareTriangles (R i) (R (next i)) (R' (next i)) (R' i) (d i)

variable (N) in
/-- One grid step from `R` to `R'` with diagonals `d`: both are rows, each slot stays or moves to a neighbour, and
every triangle of the strip spans. -/
def GStep (R R' : Fin c → Fin n) (d : Fin c → Bool) : Prop :=
  N.IsRow R ∧ N.IsRow R' ∧ (∀ i, N.Near (R i) (R' i)) ∧ ∀ x ∈ stepTris R R' d, N.Spans x.1 x.2.1 x.2.2

variable (N) in
/-- `GPath N R R' xs`: grid steps from the row `R` to the row `R'`, recording the triangles `xs` of their strips in
order. `refl` is one row and no step (it records nothing); `cons` puts one step in front. -/
inductive GPath : (Fin c → Fin n) → (Fin c → Fin n) → List (Tri n) → Prop
  | refl (R : Fin c → Fin n) (h : N.IsRow R) : GPath R R []
  | cons (R R' R'' : Fin c → Fin n) (d : Fin c → Bool) (xs : List (Tri n)) (h : GStep N R R' d)
      (p : GPath R' R'' xs) : GPath R R'' (stepTris R R' d ++ xs)

theorem GPath.trans {R R' R'' : Fin c → Fin n} {xs ys : List (Tri n)} (h : GPath N R R' xs)
    (h' : GPath N R' R'' ys) : GPath N R R'' (xs ++ ys) := by
  induction h with
  | refl _ _ => exact h'
  | cons R₁ R₂ R₃ d as hs _ ih =>
    rw [List.append_assoc]
    exact .cons _ _ _ _ _ hs (ih h')

theorem GPath.single {R R' : Fin c → Fin n} {d : Fin c → Bool} (h : GStep N R R' d) :
    GPath N R R' (stepTris R R' d) := by
  have := GPath.cons R R' R' d [] h (.refl R' h.2.1)
  rwa [List.append_nil] at this

theorem GPath.isRow_right {R R' : Fin c → Fin n} {xs : List (Tri n)} (h : GPath N R R' xs) : N.IsRow R' := by
  induction h with
  | refl _ h => exact h
  | cons _ _ _ _ _ _ _ ih => exact ih

/-! ## Signed and cover counts, and agreement -/

/-- The signed number of triangles of `xs` on `f`, as `EdgeSweep.signedCount` counts (`0` for `[]`). -/
def sgn (f : Tri n) (xs : List (Tri n)) : ℤ := (xs.map (faceMatch · f)).sum

/-- The number of triangles of `xs` on `f`, either orientation, as `EdgeSweep.coverCount` counts (`0` for `[]`). -/
def cov (f : Tri n) (xs : List (Tri n)) : ℕ := (xs.filter fun x => faceMatch x f ≠ 0).length

variable (N) in
/-- On every face of the net, `xs` and `ys` have the same signed count and the same cover count. -/
def Equiv (xs ys : List (Tri n)) : Prop := ∀ f ∈ N.faces, sgn f xs = sgn f ys ∧ cov f xs = cov f ys

variable (N) in
/-- On every face of the net, `xs` has the signed count of `ys` and at most its cover count. -/
def Agree (xs ys : List (Tri n)) : Prop := ∀ f ∈ N.faces, sgn f xs = sgn f ys ∧ cov f xs ≤ cov f ys

theorem cov_eq_sum (f : Tri n) (xs : List (Tri n)) :
    cov f xs = (xs.map fun x => if faceMatch x f ≠ 0 then 1 else 0).sum := by
  rw [cov, sum_map_ite_eq_length_filter]

theorem sgn_append (f : Tri n) (xs ys : List (Tri n)) : sgn f (xs ++ ys) = sgn f xs + sgn f ys := by
  simp [sgn]

theorem cov_append (f : Tri n) (xs ys : List (Tri n)) : cov f (xs ++ ys) = cov f xs + cov f ys := by
  simp [cov]

theorem sgn_flatMap {α : Type} (f : Tri n) (l : List α) (g : α → List (Tri n)) :
    sgn f (l.flatMap g) = (l.map fun a => sgn f (g a)).sum := by
  induction l with
  | nil => simp [sgn]
  | cons a l ih => rw [List.flatMap_cons, sgn_append, ih, List.map_cons, List.sum_cons]

theorem cov_flatMap {α : Type} (f : Tri n) (l : List α) (g : α → List (Tri n)) :
    cov f (l.flatMap g) = (l.map fun a => cov f (g a)).sum := by
  induction l with
  | nil => simp [cov]
  | cons a l ih => rw [List.flatMap_cons, cov_append, ih, List.map_cons, List.sum_cons]

theorem Equiv.refl (xs : List (Tri n)) : Equiv N xs xs := fun _ _ => ⟨rfl, rfl⟩

theorem Equiv.symm {xs ys : List (Tri n)} (h : Equiv N xs ys) : Equiv N ys xs :=
  fun f hf => ⟨(h f hf).1.symm, (h f hf).2.symm⟩

theorem Equiv.trans {xs ys zs : List (Tri n)} (h : Equiv N xs ys) (h' : Equiv N ys zs) : Equiv N xs zs :=
  fun f hf => ⟨(h f hf).1.trans (h' f hf).1, (h f hf).2.trans (h' f hf).2⟩

theorem Equiv.append {xs ys xs' ys' : List (Tri n)} (h : Equiv N xs ys) (h' : Equiv N xs' ys') :
    Equiv N (xs ++ xs') (ys ++ ys') := fun f hf =>
  ⟨by rw [sgn_append, sgn_append, (h f hf).1, (h' f hf).1], by rw [cov_append, cov_append, (h f hf).2, (h' f hf).2]⟩

theorem Equiv.agree {xs ys : List (Tri n)} (h : Equiv N xs ys) : Agree N xs ys :=
  fun f hf => ⟨(h f hf).1, (h f hf).2.le⟩

theorem Agree.refl (xs : List (Tri n)) : Agree N xs xs := fun _ _ => ⟨rfl, le_rfl⟩

theorem Agree.trans {xs ys zs : List (Tri n)} (h : Agree N xs ys) (h' : Agree N ys zs) : Agree N xs zs :=
  fun f hf => ⟨(h f hf).1.trans (h' f hf).1, (h f hf).2.trans (h' f hf).2⟩

theorem Agree.append {xs ys xs' ys' : List (Tri n)} (h : Agree N xs ys) (h' : Agree N xs' ys') :
    Agree N (xs ++ xs') (ys ++ ys') := fun f hf =>
  ⟨by rw [sgn_append, sgn_append, (h f hf).1, (h' f hf).1], by
    rw [cov_append, cov_append]; exact Nat.add_le_add (h f hf).2 (h' f hf).2⟩

theorem Equiv.comm (xs ys : List (Tri n)) : Equiv N (xs ++ ys) (ys ++ xs) := fun f _ =>
  ⟨by rw [sgn_append, sgn_append, add_comm], by rw [cov_append, cov_append, add_comm]⟩

/-- Triangles with two equal corners count nothing. -/
theorem equiv_nil_of_degen {xs : List (Tri n)} (h : ∀ x ∈ xs, x.1 = x.2.1 ∨ x.2.1 = x.2.2 ∨ x.2.2 = x.1) :
    Equiv N xs [] := fun f hf => by
  have h0 : ∀ x ∈ xs, faceMatch x f = 0 := fun x hx => by
    obtain ⟨a, b, d⟩ := x
    exact faceMatch_degen hf (h _ hx)
  refine ⟨?_, ?_⟩
  · simp only [sgn, List.map_nil, List.sum_nil]
    exact List.sum_eq_zero fun z hz => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      exact h0 x hx
  · simp only [cov, List.filter_nil, List.length_nil, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x hx
    simpa using h0 x hx

/-- A cyclic rotation of a triangle counts the same. -/
theorem equiv_rot (x y z : Fin n) : Equiv N [(y, z, x)] [(x, y, z)] := fun f _ =>
  ⟨by simp only [sgn, List.map_cons, List.map_nil, faceMatch_rot],
    by simp only [cov, List.filter_cons, List.filter_nil, faceMatch_rot]; split <;> rfl⟩

/-- The reverse of a triangle counts the same with the opposite sign. -/
theorem sgn_rev {x y z : Fin n} {f : Tri n} (hf : f ∈ N.faces) :
    sgn f [(z, y, x)] = - sgn f [(x, y, z)] ∧ cov f [(z, y, x)] = cov f [(x, y, z)] := by
  have h := faceMatch_rev (x := x) (y := y) (z := z) hf
  refine ⟨by simp only [sgn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h, add_zero], ?_⟩
  simp only [cov, List.filter_cons, List.filter_nil, h, ne_eq, neg_eq_zero]
  split <;> rfl

/-- Slot by slot equivalence of the squares gives equivalence of the strip. -/
theorem equiv_stepTris {R R' : Fin c → Fin n} {d : Fin c → Bool} (e : Fin c → List (Tri n))
    (h : ∀ i, Equiv N (squareTriangles (R i) (R (next i)) (R' (next i)) (R' i) (d i)) (e i)) :
    Equiv N (stepTris R R' d) ((List.finRange c).flatMap e) := fun f hf => by
  unfold stepTris
  rw [sgn_flatMap, sgn_flatMap, cov_flatMap, cov_flatMap]
  exact ⟨congrArg List.sum (List.map_congr_left fun i _ => (h i f hf).1),
    congrArg List.sum (List.map_congr_left fun i _ => (h i f hf).2)⟩

/-- A flatMap over the slots of one list at one slot, nothing elsewhere, is that list. -/
theorem flatMap_single (i₀ : Fin c) (L : List (Tri n)) :
    ((List.finRange c).flatMap fun i => if i = i₀ then L else []) = L := by
  have key : ∀ l : List (Fin c), l.Nodup →
      (l.flatMap fun i => if i = i₀ then L else []) = if i₀ ∈ l then L else [] := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, ih (List.nodup_cons.mp hl).2]
      by_cases ha : a = i₀
      · subst ha
        simp [(List.nodup_cons.mp hl).1]
      · simp [ha, Ne.symm ha]
  rw [key _ (List.nodup_finRange c), if_pos (List.mem_finRange _)]

theorem equiv_flatMap_append {α : Type} (l : List α) (g g' : α → List (Tri n)) :
    Equiv N (l.flatMap fun a => g a ++ g' a) (l.flatMap g ++ l.flatMap g') := fun f _ =>
  ⟨by rw [sgn_flatMap, sgn_append, sgn_flatMap, sgn_flatMap]; simp only [sgn_append, List.sum_map_add],
    by rw [cov_flatMap, cov_append, cov_flatMap, cov_flatMap]; simp only [cov_append, List.sum_map_add]⟩

/-! ## The sweepout of a grid path -/

theorem GPath.exists_sweep {R R' : Fin c → Fin n} {xs : List (Tri n)} (h : GPath N R R' xs) :
    ∃ S : EdgeSweep N c, S.row 0 = R ∧ S.row (Fin.last S.T) = R' ∧ (∀ t, N.IsRow (S.row t)) ∧
      (∀ (t : Fin S.T) i, N.Near (S.row t.castSucc i) (S.row t.succ i)) ∧
      (∀ x ∈ S.triangles, N.Spans x.1 x.2.1 x.2.2) ∧ S.triangles = xs := by
  induction h with
  | refl R hR =>
    refine ⟨⟨0, fun _ => R, fun t => t.elim0⟩, rfl, rfl, fun _ => hR, fun t => t.elim0, ?_, ?_⟩
    · intro x hx; simp [EdgeSweep.triangles] at hx
    · simp [EdgeSweep.triangles]
  | cons R R' R'' d xs hs _ ih =>
    obtain ⟨S, h0, hl, hrow, hnear, hsp, htri⟩ := ih
    let S₁ : EdgeSweep N c := ⟨S.T + 1, Fin.cons R S.row, Fin.cons d S.diag⟩
    subst h0
    have htri₁ : S₁.triangles = stepTris R (S.row 0) d ++ xs := by
      rw [← htri]
      show List.flatMap _ (List.finRange (S.T + 1)) = _
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      rfl
    refine ⟨S₁, rfl, ?_, ?_, ?_, ?_, htri₁⟩
    · show (Fin.cons R S.row : Fin (S.T + 1 + 1) → Fin c → Fin n) (Fin.last S.T).succ = R''
      rw [Fin.cons_succ]; exact hl
    · intro t
      refine Fin.cases ?_ (fun s => ?_) t
      · exact hs.1
      · simpa [S₁] using hrow s
    · intro t i
      refine Fin.cases ?_ (fun s => ?_) t
      · show N.Near ((Fin.cons R S.row : Fin (S.T + 1 + 1) → Fin c → Fin n) 0 i)
          ((Fin.cons R S.row : Fin (S.T + 1 + 1) → Fin c → Fin n) (0 : Fin (S.T + 1)).succ i)
        rw [Fin.cons_zero, Fin.cons_succ]
        exact hs.2.2.1 i
      · show N.Near ((Fin.cons R S.row : Fin (S.T + 1 + 1) → Fin c → Fin n) s.succ.castSucc i)
          ((Fin.cons R S.row : Fin (S.T + 1 + 1) → Fin c → Fin n) s.succ.succ i)
        rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
        exact hnear s i
    · rw [htri₁, ← htri]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hs.2.2.2 x hx
      · exact hsp x hx

end Chambers.PC
