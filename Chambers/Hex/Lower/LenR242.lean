import Chambers.Hex.Lower.LemmaAR242
import Chambers.Hex.Lower.Ring237
import Mathlib.Algebra.BigOperators.Fin

/-!
# 397(b) part 4, the LENGTH FORMULA (round 242, Opus seat)

Edge `i` of the second kind has ends `L = w i` and `R = w (next i)`; between edge `i` and edge `next i` the ring
turns `n (next i) ≥ 1` passages about `w (next i)`, and the `n (next i) - 1` edges of the first kind there carry the
end `w (next i)`. The loop is the concatenation of the blocks `end_i, w (next i), …`. If consecutive second-kind
edges are distinct (`w i ≠ w (next i)`) and, when `n (next i) = 1`, distinct edges of one face
(`w i ≠ w (next (next i))`), the loop has `K − tok` moves.
-/

namespace Chambers.R242O

open Lat

section Blocks

variable {α β : Type*}

/-- The cyclic sum over a concatenation of nonempty blocks is the cyclic sum, over consecutive blocks, of the walk
through a block to the head of the next. -/
theorem ps_flatMap_blocks (d : α → α → ℤ) (hd : β → α) (tl : β → List α) :
    ∀ (L : List β) (b t : β), ps d (hd b) (tl b ++ L.flatMap fun c => hd c :: tl c) (hd t) =
      ps (fun x y => ps d (hd x) (tl x) (hd y)) b L t
  | [], b, t => by simp [ps]
  | c :: L, b, t => by
    rw [List.flatMap_cons, List.cons_append, ps_append, ps_flatMap_blocks d hd tl L c t]; rfl

theorem cycSum_flatMap_blocks (d : α → α → ℤ) (hd : β → α) (tl : β → List α) (L : List β) :
    cycSum d (L.flatMap fun c => hd c :: tl c) = cycSum (fun x y => ps d (hd x) (tl x) (hd y)) L := by
  cases L with
  | nil => simp [cycSum]
  | cons b L =>
    rw [List.flatMap_cons, List.cons_append, cycSum_cons, cycSum_cons, ps_flatMap_blocks]

end Blocks

variable {K : ℕ}

theorem rotate_finRange_one : (List.finRange K).rotate 1 = (List.finRange K).map next := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_rotate]
  simp [next]

theorem zip_map_self {γ δ : Type*} (f : γ → δ) : ∀ l : List γ, l.zip (l.map f) = l.map fun i => (i, f i)
  | [] => rfl
  | a :: l => by simp [zip_map_self f l]

theorem cycSum_finRange (f : Fin K → Fin K → ℤ) : cycSum f (List.finRange K) = ∑ i, f i (next i) := by
  have hz : cyc (List.finRange K) = (List.finRange K).map fun i => (i, next i) := by
    cases h : List.finRange K with
    | nil => rfl
    | cons a r =>
      rw [cyc_cons, show r ++ [a] = (a :: r).rotate 1 by simp, ← h, rotate_finRange_one]
      exact zip_map_self _ _
  rw [cycSum, hz, List.map_map, Fin.sum_univ_def]; rfl

theorem sum_comp_next {M : Type*} [AddCommMonoid M] (g : Fin K → M) : ∑ i, g (next i) = ∑ i, g i := by
  have hb : Function.Bijective (next (c := K)) := Finite.injective_iff_bijective.1 next_injective
  exact Equiv.sum_comp (Equiv.ofBijective _ hb) g

variable {V : Type*} [DecidableEq V]

/-- The end of edge `i` of the second kind: `R = w (next i)` if `σ i`, else `L = w i`. -/
def endV (w : Fin K → V) (σ : Fin K → Bool) (i : Fin K) : V := if σ i then w (next i) else w i

/-- The ends of the first-kind edges after edge `i`. -/
def blockTail (w : Fin K → V) (n : Fin K → ℕ) (i : Fin K) : List V :=
  List.replicate (n (next i) - 1) (w (next i))

/-- The loop of ends. -/
def loopOf (w : Fin K → V) (n : Fin K → ℕ) (σ : Fin K → Bool) : List V :=
  (List.finRange K).flatMap fun i => endV w σ i :: blockTail w n i

theorem block_count (w : Fin K → V) (n : Fin K → ℕ) (σ : Fin K → Bool)
    (hsec : ∀ i, w i ≠ w (next i)) (htri : ∀ i, n (next i) = 1 → w i ≠ w (next (next i)))
    (hn : ∀ i, 1 ≤ n i) (i : Fin K) :
    ps ind (endV w σ i) (blockTail w n i) (endV w σ (next i)) =
      (if σ i then 0 else 1) + (if σ (next i) then 1 else 0) - (tokAt n σ i : ℤ) := by
  have h1 := hsec i
  have h2 := hsec (next i)
  have hni := hn (next i)
  unfold blockTail tokAt tk endV
  rcases Nat.lt_or_ge 1 (n (next i)) with hm | hm
  · obtain ⟨m, hm'⟩ : ∃ m, n (next i) - 1 = m + 1 := ⟨n (next i) - 2, by omega⟩
    rw [hm', List.replicate_succ, ps, show List.replicate m (w (next i)) = List.replicate m (w (next i)) ++ []
      by simp, ps_stutter (fun x => by simp [ind])]
    have hne : n (next i) ≠ 1 := by omega
    cases σ i <;> cases σ (next i) <;> simp [ps, ind, h1, h2, hne]
  · have h1' : n (next i) = 1 := by omega
    have h3 := htri i h1'
    rw [h1', show 1 - 1 = 0 from rfl, List.replicate_zero]
    cases σ i <;> cases σ (next i) <;> simp [ps, ind, h1, h2, h3]

/-- **The length formula.** The loop of ends has `K − tok` moves. -/
theorem loopLen_loopOf (w : Fin K → V) (n : Fin K → ℕ) (σ : Fin K → Bool)
    (hsec : ∀ i, w i ≠ w (next i)) (htri : ∀ i, n (next i) = 1 → w i ≠ w (next (next i)))
    (hn : ∀ i, 1 ≤ n i) : (loopLen (loopOf w n σ) : ℤ) = K - tok n σ := by
  rw [loopLen_eq, loopOf, cycSum_flatMap_blocks, cycSum_finRange]
  simp_rw [block_count w n σ hsec htri hn]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_comp_next (fun i => if σ i then (1 : ℤ) else 0), ← Finset.sum_add_distrib]
  have : ∀ i : Fin K, ((if σ i then (0 : ℤ) else 1) + if σ i then 1 else 0) = 1 := by
    intro i; cases σ i <;> simp
  simp_rw [this]
  simp [tok]

end Chambers.R242O
