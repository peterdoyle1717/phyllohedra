import Chambers.Hex.Lower.Passage238

namespace Chambers.R238
open R237
variable {n : ℕ} {N : Net n}

/-- The even crossing of a two-crossing block. -/
def evenIx {d : ℕ} (i : Fin d) : Fin (2*d) := ⟨2*i.val, by omega⟩
def oddIx {d : ℕ} (i : Fin d) : Fin (2*d) := ⟨2*i.val+1, by omega⟩

@[simp] theorem next_even {d : ℕ} (i : Fin d) : next (evenIx i) = oddIx i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt (by dsimp [evenIx]; omega)

@[simp] theorem next_odd {d : ℕ} (i : Fin d) : next (oddIx i) = evenIx (next i) := by
  apply Fin.ext
  change (2*i.val+1+1) % (2*d) = 2*((i.val+1)%d)
  by_cases h : i.val+1 = d
  · simp [show 2*i.val+1+1=2*d by omega,h]
  · rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

/-- One `n,o` pair. The triangles of the merged square lie in the two
original faces, with no extra triangle or slot. -/
theorem merge_no (A B C D : Fin n) {f : Tri n} (hf : f ∈ N.faces) (d₁ d₂ : Bool) :
    squareCount A A C D d₁ f + squareCount A B C C d₂ f =
      squareCount A B C D false f := by
  have h₁ := faceMatch_deg hf (x := A) (y := A) (z := C) (Or.inl rfl)
  have h₂ := faceMatch_deg hf (x := A) (y := A) (z := D) (Or.inl rfl)
  have h₃ := faceMatch_deg hf (x := A) (y := C) (z := C) (Or.inr (Or.inl rfl))
  have h₄ := faceMatch_deg hf (x := B) (y := C) (z := C) (Or.inr (Or.inl rfl))
  cases d₁ <;> cases d₂ <;> simp [squareCount,squareTriangles,h₁,h₂,h₃,h₄] <;> ring

theorem merge_on (A B C D : Fin n) {f : Tri n} (hf : f ∈ N.faces) (d₁ d₂ : Bool) :
    squareCount A B D D d₁ f + squareCount B B C D d₂ f =
      squareCount A B C D true f := by
  have h₁ := faceMatch_deg hf (x := A) (y := D) (z := D) (Or.inr (Or.inl rfl))
  have h₂ := faceMatch_deg hf (x := B) (y := D) (z := D) (Or.inr (Or.inl rfl))
  have h₃ := faceMatch_deg hf (x := B) (y := B) (z := C) (Or.inl rfl)
  have h₄ := faceMatch_deg hf (x := B) (y := B) (z := D) (Or.inl rfl)
  cases d₁ <;> cases d₂ <;> simp [squareCount,squareTriangles,h₁,h₂,h₃,h₄]

theorem ofFn_pairs {α : Type*} {d : ℕ} (f : Fin (2*d) → α) :
    List.ofFn f = (List.ofFn fun i : Fin d => [f (evenIx i),f (oddIx i)]).flatten := by
  rw [List.ofFn_mul']
  congr 1

theorem sum_pairs {M : Type*} [AddCommMonoid M] {d : ℕ} (f : Fin (2*d) → M) :
    (∑ i, f i) = ∑ i : Fin d, (f (evenIx i) + f (oddIx i)) := by
  have hh := congrArg List.sum (ofFn_pairs f)
  simpa only [List.sum_ofFn,List.sum_flatten,List.map_ofFn,List.sum_cons,List.sum_nil,add_zero,Function.comp_apply] using hh

theorem keepAux_double (l : List (Fin n)) (u : Fin n) :
    keepAux (l.flatMap fun a => [a,a]) u = keepAux l u := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => simp [List.flatMap,keepAux]
    | cons b l =>
      have ih' : keepAux (b :: List.flatMap (fun a => [a,a]) l) u = keepAux (b::l) u := by
        simpa only [List.flatMap_cons,List.cons_append,List.nil_append,keepAux_cons_cons,↓reduceIte] using ih
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,keepAux_cons_cons,↓reduceIte]
      split_ifs <;> rw [ih']

theorem red_double (l : List (Fin n)) :
    red (l.flatMap fun a => [a,a]) = red l := by
  cases l with
  | nil => rfl
  | cons a l =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,red_cons]
    have hh := keepAux_double (a::l) a
    simpa only [List.flatMap_cons,List.cons_append,List.nil_append] using
      congrArg (fun t => if t = [] then [a] else t) hh

theorem ofFn_next {α : Type*} {d : ℕ} (r : Fin d → α) :
    List.ofFn (fun i => r (next i)) = (List.ofFn r).rotate 1 := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_ofFn,List.getElem_rotate,List.length_ofFn]
    congr 1

/-- Equality on the even and odd indices determines a row. -/
theorem row_ext_pairs {α : Type*} {d : ℕ} {f g : Fin (2*d) → α}
    (he : ∀ i, f (evenIx i) = g (evenIx i))
    (ho : ∀ i, f (oddIx i) = g (oddIx i)) : f = g := by
  funext j
  have hj : j.val / 2 < d := by omega
  by_cases hp : j.val % 2 = 0
  · have h : j = evenIx ⟨j.val / 2,hj⟩ := by apply Fin.ext; dsimp [evenIx]; omega
    rw [h]; exact he _
  · have h : j = oddIx ⟨j.val / 2,hj⟩ := by apply Fin.ext; dsimp [oddIx]; omega
    rw [h]; exact ho _

def doubleRow {α : Type*} {d : ℕ} (r : Fin d → α) (j : Fin (2*d)) : α :=
  r ⟨j.val/2, by have := j.isLt; omega⟩

@[simp] theorem doubleRow_even {α : Type*} {d : ℕ} (r : Fin d → α) (i : Fin d) :
    doubleRow r (evenIx i) = r i := by
  unfold doubleRow evenIx
  congr 1
  apply Fin.ext
  simp

@[simp] theorem doubleRow_odd {α : Type*} {d : ℕ} (r : Fin d → α) (i : Fin d) :
    doubleRow r (oddIx i) = r i := by
  unfold doubleRow oddIx
  congr 1
  apply Fin.ext
  change (2*i.val+1)/2 = i.val
  omega

theorem ofFn_doubleRow {α : Type*} {d : ℕ} (r : Fin d → α) :
    List.ofFn (doubleRow r) = (List.ofFn r).flatMap (fun a => [a,a]) := by
  rw [ofFn_pairs]
  simp only [doubleRow_even,doubleRow_odd,List.flatMap,List.map_ofFn]
  rfl


namespace Screw
variable {d : ℕ} (R : R237.CrossingWord N (2*d)) (x y : Fin (2*d) → Bool)
  (hx : ∀ i : Fin d, R.row x (evenIx i) = R.row x (oddIx i))
  (hy : ∀ i : Fin d, R.row y (oddIx i) = R.row y (evenIx (next i)))

def sweep : EdgeSweep N d := twoRows N
  (fun i => R.row x (evenIx i)) (fun i => R.row y (evenIx i)) (fun _ => false)

def strip : R237.Strip N d where
  sweep := sweep R x y
  rows := by
    intro t
    change N.IsRow (if t.val=0 then (fun i => R.row x (evenIx i)) else (fun i => R.row y (evenIx i)))
    split
    · intro i
      have h := R.row_valid x (oddIx i)
      simpa only [next_odd, ← hx i] using h
    · intro i
      have h := R.row_valid y (evenIx i)
      simpa only [next_even, hy i] using h
  vertical := by
    intro t i
    change Fin 1 at t
    have ht : t=0 := Subsingleton.elim _ _
    subst t
    exact R.vertical_near x y (evenIx i)
  spans := by
    intro z hz
    simp only [EdgeSweep.triangles,List.mem_flatMap,List.mem_finRange,true_and] at hz
    obtain ⟨t,i,hz⟩ := hz
    change z ∈ (twoRows N _ _ _).square t i at hz
    rw [twoRows_square] at hz
    simp only [squareTriangles,Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · have h := (R.directStrip x y (fun _ => false)).spans
      apply h
      change _ ∈ (R.direct x y (fun _ => false)).triangles
      simp only [EdgeSweep.triangles,List.mem_flatMap,List.mem_finRange,true_and]
      refine ⟨(⟨0, by change 0 < 1; decide⟩ : Fin (R.direct x y (fun _ => false)).T),oddIx i,?_⟩
      rw [R.direct_square]
      simp only [next_odd,← hx i,hy i,squareTriangles,Bool.false_eq_true,↓reduceIte]
      simp
    · have h := (R.directStrip x y (fun _ => false)).spans
      apply h
      change _ ∈ (R.direct x y (fun _ => false)).triangles
      simp only [EdgeSweep.triangles,List.mem_flatMap,List.mem_finRange,true_and]
      refine ⟨(⟨0, by change 0 < 1; decide⟩ : Fin (R.direct x y (fun _ => false)).T),evenIx i,?_⟩
      rw [R.direct_square]
      simp only [next_even,← hx i,hy i,squareTriangles,Bool.false_eq_true,↓reduceIte]
      simp

include hx in
theorem carried_old : R.Carried x (fun i => R.row x (evenIx i)) := by
  have hh : R.row x = doubleRow (fun i => R.row x (evenIx i)) := by
    apply row_ext_pairs
    · intro i; simp
    · intro i; simpa using (hx i).symm
  refine ⟨0,?_⟩
  rw [List.rotate_zero]
  conv_rhs => rw [hh,ofFn_doubleRow,red_double]

include hy in
theorem carried_new : R.Carried y (fun i => R.row y (evenIx i)) := by
  have hh : R.row y = fun j => doubleRow (fun i => R.row y (evenIx i)) (next j) := by
    apply row_ext_pairs
    · intro i; simp
    · intro i; simpa using hy i
  have hl : List.ofFn (R.row y) =
      ((List.ofFn (fun i => R.row y (evenIx i))).flatMap (fun a => [a,a])).rotate 1 := by
    conv_lhs => rw [hh,ofFn_next,ofFn_doubleRow]
  obtain ⟨k,hk⟩ := red_rotate_one ((List.ofFn (fun i => R.row y (evenIx i))).flatMap (fun a => [a,a]))
  rw [red_double,← hl] at hk
  obtain ⟨k',hk'⟩ := (List.IsRotated.symm (⟨k,hk.symm⟩ : List.IsRotated
    (red (List.ofFn (fun i => R.row y (evenIx i)))) (red (List.ofFn (R.row y)))))
  exact ⟨k',hk'.symm⟩


theorem count (diag : Fin (2*d) → Bool) {f : Tri n} (hf : f ∈ N.faces) :
    (strip R x y hx hy).sweep.signedCount f = (R.direct x y diag).signedCount f := by
  change (sweep R x y).signedCount f = _
  rw [R.direct_count,sum_pairs]
  change (twoRows N _ _ _).signedCount f = _
  rw [twoRows_count]
  apply Finset.sum_congr rfl
  intro i _
  rw [next_even,next_odd,← hx i,hy i]
  exact (merge_no _ _ _ _ hf (diag (evenIx i)) (diag (oddIx i))).symm

theorem passage_count {f : Tri n} (hf : f ∈ N.faces) (u : Fin n) :
    (strip R x y hx hy).sweep.signedCount f =
      CrossingWord.passageSum R y f u - CrossingWord.passageSum R x f u := by
  rw [count R x y hx hy (fun _ => false) hf,CrossingWord.direct_passage R x y _ hf u]


include hx hy in
/-- Sharp A for a completely paired step, including the alternating-ring screw. -/
theorem sharp_step : ∃ P : Strip N d,
    R.Carried x (P.sweep.row 0) ∧
    R.Carried y (P.sweep.row (Fin.last P.sweep.T)) ∧
    (∀ t, R.Carried x (P.sweep.row t) ∨ R.Carried y (P.sweep.row t)) ∧
    ∀ f ∈ N.faces, ∀ u, P.sweep.signedCount f =
      CrossingWord.passageSum R y f u - CrossingWord.passageSum R x f u := by
  refine ⟨strip R x y hx hy,carried_old R x hx,carried_new R y hy,?_,?_⟩
  · intro t
    change R.Carried x (if t.val=0 then _ else _) ∨ R.Carried y (if t.val=0 then _ else _)
    by_cases ht : t.val=0
    · simp only [ht,if_true]; exact Or.inl (carried_old R x hx)
    · simp only [ht,if_false]; exact Or.inr (carried_new R y hy)
  · intro f hf u
    exact passage_count R x y hx hy hf u

end Screw
/-- Every choice has at least d moving edges when the d disjoint turn pairs
are opposite. -/
theorem alternating_lower_bound {d : ℕ} (R : R237.Ring N (2*d))
    (ht : ∀ i : Fin d, R.turn (evenIx i) ≠ R.turn (oddIx i))
    (z : Fin (2*d) → Bool) : d ≤ R.len z := by
  unfold R237.Ring.len
  rw [sum_pairs]
  calc
    d = ∑ _i : Fin d, (1 : ℕ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have hh := R.free_independent z (evenIx i) (by simpa using ht i)
      by_cases he : R.Free z (evenIx i) <;> by_cases ho : R.Free z (oddIx i)
      all_goals simp_all

/-- In an alternating ring, the complementary free sets both have the
claimed least length d; their screw uses exactly d slots. -/
theorem alternating_lengths {d : ℕ} (R : R237.Ring N (2*d))
    (x y : Fin (2*d) → Bool)
    (ht : ∀ i : Fin d, R.turn (evenIx i) ≠ R.turn (oddIx i))
    (hx : ∀ i : Fin d, R.Free x (evenIx i))
    (hy : ∀ i : Fin d, R.Free y (oddIx i)) : R.len x = d ∧ R.len y = d := by
  have hnx : ∀ i : Fin d, ¬ R.Free x (oddIx i) := by
    intro i ho
    exact R.free_independent x (evenIx i) (by simpa using ht i) ⟨hx i,by simpa using ho⟩
  have hny : ∀ i : Fin d, ¬ R.Free y (evenIx i) := by
    intro i he
    exact R.free_independent y (evenIx i) (by simpa using ht i) ⟨he,by simpa using hy i⟩
  constructor
  · unfold R237.Ring.len
    rw [sum_pairs]
    simp [hx,hnx]
  · unfold R237.Ring.len
    rw [sum_pairs]
    simp [hy,hny]

end Chambers.R238
