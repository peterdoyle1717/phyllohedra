import Chambers.Hex.Lower.Lat236

/-!
# Cyclic lists: consecutive pairs, sums over them, and the triangle-inequality bounds (round 237, Opus seat)

`cyc l` is the list of cyclically consecutive pairs of `l` (`(l₀, l₁), …, (l_{m-1}, l₀)`), and
`cycSum d l` the sum of `d` over them. For `d` with `d x x = 0` and the triangle inequality, `cycSum d` does not
increase under taking a sublist, under replacing each element by any number of copies of one point, or under
rotation (it is constant there).
-/

namespace Chambers.Lat

section Cyc

variable {α β : Type*}

/-- The cyclically consecutive pairs. -/
def cyc : List α → List (α × α)
  | [] => []
  | a :: r => (a :: r).zip (r ++ [a])

/-- The sum of `d` over the cyclically consecutive pairs. -/
def cycSum (d : α → α → ℤ) (l : List α) : ℤ := ((cyc l).map fun p => d p.1 p.2).sum

/-- The sum of `d` along `s, r₀, …, r_{m-1}, t`. -/
def ps (d : α → α → ℤ) : α → List α → α → ℤ
  | s, [], t => d s t
  | s, b :: r, t => d s b + ps d b r t

@[simp] theorem cyc_nil : cyc ([] : List α) = [] := rfl

theorem cyc_cons (a : α) (r : List α) : cyc (a :: r) = (a :: r).zip (r ++ [a]) := rfl

theorem length_cyc (l : List α) : (cyc l).length = l.length := by
  cases l with
  | nil => rfl
  | cons a r => simp [cyc_cons]

theorem map_fst_cyc (l : List α) : (cyc l).map Prod.fst = l := by
  cases l with
  | nil => rfl
  | cons a r => rw [cyc_cons, List.map_fst_zip (by simp)]

theorem map_snd_cyc (l : List α) : (cyc l).map Prod.snd = l.rotate 1 := by
  cases l with
  | nil => rfl
  | cons a r => rw [cyc_cons, List.map_snd_zip (by simp)]; simp

theorem cyc_map (f : α → β) (l : List α) : cyc (l.map f) = (cyc l).map (Prod.map f f) := by
  cases l with
  | nil => rfl
  | cons a r =>
    simp only [List.map_cons, cyc_cons]
    rw [show f a :: List.map f r = (a :: r).map f from rfl,
      show List.map f r ++ [f a] = (r ++ [a]).map f by simp, List.zip_map]

theorem cyc_rotate_one (l : List α) : cyc (l.rotate 1) = (cyc l).rotate 1 := by
  match l with
  | [] => rfl
  | [a] => simp [cyc_cons]
  | a :: b :: r =>
    have h1 : (a :: b :: r).rotate 1 = b :: (r ++ [a]) := by simp
    rw [h1, cyc_cons, cyc_cons]
    have h2 : (b :: (r ++ [a])) = (b :: r) ++ [a] := rfl
    have h3 : (r ++ [a]) ++ [b] = (r ++ [a]) ++ [b] := rfl
    rw [h2, List.zip_append (by simp)]
    simp

theorem cyc_rotate (l : List α) (k : ℕ) : (cyc (l.rotate k)).Perm (cyc l) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← List.rotate_rotate, cyc_rotate_one]
    exact (List.rotate_perm _ 1).trans ih

theorem mem_cyc_rotate {l : List α} {k : ℕ} {p : α × α} : p ∈ cyc (l.rotate k) ↔ p ∈ cyc l :=
  (cyc_rotate l k).mem_iff

theorem cycSum_rotate (d : α → α → ℤ) (l : List α) (k : ℕ) : cycSum d (l.rotate k) = cycSum d l :=
  ((cyc_rotate l k).map _).sum_eq

theorem cycSum_map (d : β → β → ℤ) (f : α → β) (l : List α) :
    cycSum d (l.map f) = ((cyc l).map fun p => d (f p.1) (f p.2)).sum := by
  unfold cycSum; rw [cyc_map, List.map_map]; rfl

theorem ps_eq_zip (d : α → α → ℤ) (s : α) (r : List α) (t : α) :
    ps d s r t = (((s :: r).zip (r ++ [t])).map fun p => d p.1 p.2).sum := by
  induction r generalizing s with
  | nil => simp [ps]
  | cons b r ih => simp [ps, ih]

theorem cycSum_cons (d : α → α → ℤ) (a : α) (r : List α) : cycSum d (a :: r) = ps d a r a := by
  rw [ps_eq_zip]; rfl

variable {d : α → α → ℤ} (htri : ∀ x y z, d x z ≤ d x y + d y z) (h0 : ∀ x, d x x = 0)
include htri

theorem ps_ge (s : α) (r : List α) (t : α) : d s t ≤ ps d s r t := by
  induction r generalizing s with
  | nil => exact le_rfl
  | cons b r ih => simp only [ps]; linarith [htri s b t, ih b]

theorem ps_shift (s q : α) (r : List α) (t : α) : ps d s r t ≤ d s q + ps d q r t := by
  cases r with
  | nil => exact htri s q t
  | cons b r =>
    simp only [ps]
    have := htri s q b
    linarith

theorem ps_end (s : α) (r : List α) (t u : α) : ps d s r t ≤ ps d s r u + d u t := by
  induction r generalizing s with
  | nil => exact htri s u t
  | cons b r ih => simp only [ps]; linarith [ih b]

theorem ps_sublist {l' l : List α} (h : l'.Sublist l) (s t : α) : ps d s l' t ≤ ps d s l t := by
  induction h generalizing s with
  | slnil => exact le_rfl
  | cons a _ ih => exact (ih s).trans (ps_shift htri s a _ t)
  | cons₂ a _ ih => simp only [ps]; linarith [ih a]

include h0

theorem cycSum_le_ps (l : List α) (s : α) : cycSum d l ≤ ps d s l s := by
  cases l with
  | nil => simp [cycSum, ps, h0]
  | cons a r =>
    rw [cycSum_cons]
    simp only [ps]
    linarith [ps_end htri a r a s]

/-- Taking a sublist does not increase `cycSum`. -/
theorem cycSum_sublist {l' l : List α} (h : l'.Sublist l) : cycSum d l' ≤ cycSum d l := by
  cases l with
  | nil => rw [List.sublist_nil.1 h]
  | cons a r =>
    refine (cycSum_le_ps htri h0 l' a).trans ?_
    refine (ps_sublist htri h a a).trans ?_
    rw [cycSum_cons]; simp [ps, h0]

omit htri in
theorem ps_stutter (q : α) (m : ℕ) (R : List α) (t : α) : ps d q (List.replicate m q ++ R) t = ps d q R t := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [List.replicate_succ, List.cons_append, ps, h0, zero_add, ih]

theorem ps_flatMap {γ : Type*} (P : γ → α) (Q : β → α) (g : β → List γ) (hg : ∀ b, ∀ c ∈ g b, P c = Q b)
    (l : List β) (s t : α) : ps d s ((l.flatMap g).map P) t ≤ ps d s (l.map Q) t := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons b r ih =>
    rw [List.flatMap_cons, List.map_append, List.map_cons]
    have hrep : (g b).map P = List.replicate (g b).length (Q b) := by
      rw [List.eq_replicate_iff]; simp only [List.length_map, List.mem_map, true_and]
      rintro _ ⟨c, hc, rfl⟩; exact hg b c hc
    rw [hrep]
    rcases Nat.eq_zero_or_pos (g b).length with h | h
    · rw [h, List.replicate_zero, List.nil_append]
      exact (ih s).trans (ps_shift htri s (Q b) _ t)
    · obtain ⟨m, hm⟩ : ∃ m, (g b).length = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
      rw [hm, List.replicate_succ, List.cons_append]
      simp only [ps]
      rw [ps_stutter h0]
      linarith [ih (Q b)]

/-- Replacing each element `b` by a list of things at the point `Q b` does not increase `cycSum`. -/
theorem cycSum_flatMap {γ : Type*} (P : γ → α) (Q : β → α) (g : β → List γ)
    (hg : ∀ b, ∀ c ∈ g b, P c = Q b) (l : List β) : cycSum d ((l.flatMap g).map P) ≤ cycSum d (l.map Q) := by
  cases l with
  | nil => simp [cycSum]
  | cons b r =>
    refine (cycSum_le_ps htri h0 _ (Q b)).trans ((ps_flatMap htri h0 P Q g hg _ _ _).trans ?_)
    rw [List.map_cons, cycSum_cons]; simp [ps, h0]

end Cyc

/-! ## A consecutive pair can be rotated to the front -/

section Front

variable {α : Type*}

theorem mem_zip_tail_iff {l : List α} {p : α × α} : p ∈ l.zip l.tail → ∃ A B, l = A ++ p.1 :: p.2 :: B := by
  induction l with
  | nil => simp
  | cons a r ih =>
    cases r with
    | nil => simp
    | cons b r =>
      intro h
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨[], r, rfl⟩
      · obtain ⟨A, B, hAB⟩ := ih (by simpa using h)
        exact ⟨a :: A, B, by rw [hAB]; rfl⟩

theorem zip_snoc_eq {I r : List α} {z a : α} (h : I.length = r.length) :
    (I ++ [z]).zip (r ++ [a]) = I.zip r ++ [(z, a)] := by
  rw [List.zip_append h]; rfl

/-- A cyclically consecutive pair is the front of a rotation, or the list is one element. -/
theorem exists_rotate_of_mem_cyc {l : List α} {p : α × α} (h : p ∈ cyc l) :
    (∃ k r, l.rotate k = p.1 :: p.2 :: r) ∨ (l = [p.1] ∧ p.2 = p.1) := by
  cases l with
  | nil => simp at h
  | cons a r =>
    rw [cyc_cons] at h
    obtain ⟨I, z, hIz⟩ : ∃ I z, a :: r = I ++ [z] := by
      rcases List.eq_nil_or_concat (a :: r) with h0 | ⟨I, z, h0⟩
      · simp at h0
      · exact ⟨I, z, by rw [h0]; simp⟩
    have hlen : I.length = r.length := by
      have := congrArg List.length hIz; simp at this; omega
    have hz : (a :: r).zip (r ++ [a]) = (a :: r).zip r ++ [(z, a)] := by
      have h2 : (a :: r).zip r = I.zip r := by
        rw [hIz]
        have := List.zip_append (l₁ := I) (r₁ := [z]) (l₂ := r) (r₂ := []) hlen
        simpa using this
      rw [h2]
      conv_lhs => rw [hIz]
      exact zip_snoc_eq hlen
    rw [hz, List.mem_append] at h
    rcases h with h | h
    · left
      obtain ⟨A, B, hAB⟩ := mem_zip_tail_iff (l := a :: r) (by simpa using h)
      refine ⟨A.length, B ++ A, ?_⟩
      rw [hAB, List.rotate_append_length_eq]; rfl
    · simp only [List.mem_singleton] at h
      subst h
      cases I with
      | nil =>
        right
        simp only [List.nil_append, List.cons.injEq] at hIz
        exact ⟨by simp [hIz.1, hIz.2], hIz.1⟩
      | cons x I' =>
        left
        refine ⟨(x :: I').length, I', ?_⟩
        rw [hIz, List.rotate_append_length_eq]
        simp only [List.cons_append, List.cons.injEq] at hIz
        rw [hIz.1]; rfl

end Front

end Chambers.Lat
