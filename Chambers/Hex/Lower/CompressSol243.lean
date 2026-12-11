import Chambers.Hex.Lower.RedSol243
import Mathlib.Data.List.Destutter
set_option maxHeartbeats 4000000
namespace Chambers.R243Sol
open Lat R237 R238 R239 R240Sol R241Sol R242Sol
variable {n : ℕ}

theorem keepAux_unpause (A C : List (Fin n)) (a z : Fin n) :
    keepAux (A ++ a::a::C) z = keepAux (A ++ a::C) z := by
  induction A with
  | nil => simp [keepAux_cons_cons]
  | cons b A ih =>
    cases A with
    | nil => simp [List.cons_append,keepAux_cons_cons]
    | cons d A =>
      simp only [List.cons_append,keepAux_cons_cons]
      simp only [List.cons_append] at ih
      split
      · exact ih
      · exact congrArg (b :: ·) ih

theorem red_unpause (A C : List (Fin n)) (a : Fin n) :
    red (A ++ a::a::C) = red (A ++ a::C) := by
  cases A with
  | nil => simp only [List.nil_append,red_cons,keepAux_cons_cons,↓reduceIte]
  | cons z A =>
    simp only [List.cons_append,red_cons]
    rw [show keepAux (z::(A ++ a::a::C)) z = keepAux (z::(A ++ a::C)) z from
      keepAux_unpause (z::A) C a z]

theorem compress_red (A C : List (Fin n)) (a : Fin n) (L : List (Fin n)) :
    red (A ++ (List.destutter' (· ≠ ·) a L) ++ C) = red (A ++ a::(L++C)) := by
  induction L generalizing A a with
  | nil => simp
  | cons b L ih =>
    rw [List.destutter'_cons]
    by_cases h : a=b
    · subst b
      simp only [ne_eq,not_true_eq_false,↓reduceIte]
      rw [ih,← red_unpause A (L++C) a]
      rfl
    · simp only [ne_eq,h,not_false_eq_true,↓reduceIte]
      have hh := ih (A++[a]) b
      simpa [List.append_assoc] using hh

theorem compress_loopLen (A C : List (Fin n)) (a : Fin n) (L : List (Fin n)) :
    loopLen (A ++ (List.destutter' (· ≠ ·) a L) ++ C) = loopLen (A ++ a::(L++C)) := by
  induction L generalizing A a with
  | nil => simp
  | cons b L ih =>
    rw [List.destutter'_cons]
    by_cases h : a=b
    · subst b
      simp only [ne_eq,not_true_eq_false,↓reduceIte]
      rw [ih,← R242O.loopLen_unpause A (L++C) a]
      rfl
    · simp only [ne_eq,h,not_false_eq_true,↓reduceIte]
      have hh := ih (A++[a]) b
      simpa [List.append_assoc] using hh

theorem compress_head (a : Fin n) (L : List (Fin n)) :
    ∃ C, List.destutter' (· ≠ ·) a L = a::C := by
  induction L generalizing a with
  | nil => exact ⟨[],rfl⟩
  | cons b L ih =>
    rw [List.destutter'_cons]
    by_cases h : a=b
    · subst b; simpa using ih a
    · simp only [ne_eq,h,not_false_eq_true,↓reduceIte]; exact ⟨_,rfl⟩

theorem compress_last (a : Fin n) (L : List (Fin n)) :
    (List.destutter' (· ≠ ·) a L).getLast (List.destutter'_ne_nil _ _) =
      (a::L).getLast (by simp) := by
  induction L generalizing a with
  | nil => rfl
  | cons b L ih =>
    by_cases h : a=b
    · subst b
      simpa only [List.destutter'_cons_neg (R := fun x y : Fin n => x ≠ y) L (not_not_intro (rfl : a=a)),List.getLast_cons_cons] using ih a
    · simpa only [List.destutter'_cons_pos (R := fun x y : Fin n => x ≠ y) L h,
        List.getLast_cons (List.destutter'_ne_nil _ _),List.getLast_cons_cons] using ih b

/-- A compressed linear environment has one move per internal edge. -/
theorem ps_chain_length (a q z : Fin n) (L : List (Fin n))
    (h : (q::L).IsChain (· ≠ ·)) :
    ps ind a (q::L) z = ind a q + L.length + ind ((q::L).getLast (by simp)) z := by
  induction L generalizing a q with
  | nil => simp [ps]
  | cons p L ih =>
    have hp : q ≠ p := (List.isChain_cons_cons.mp h).1
    have hL : (p::L).IsChain (· ≠ ·) := (List.isChain_cons_cons.mp h).2
    rw [ps,ih q p hL,List.getLast_cons_cons]
    simp only [ps,ind,hp,↓reduceIte,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

end Chambers.R243Sol
