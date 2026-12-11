import Chambers.SixNet.Upper.Splice231o

/-! Round 231, Opus seat: the same-sign splice of 386(b)(5), PROVED from `spliceTurn`: when `t`'s left sector at
`x` (from `q'` to `p'`) lies inside `s`'s right sector (from `p` to `q`), in the order `p, q', p', q`, the turning
rises by `deg x = 6 - δ(x)`. -/

namespace Chambers.R231o
open Classical Chambers.R229o Chambers.R230o
variable {n : ℕ} {N : Net n}

theorem sec_self (x a : Fin n) : sec N x a a = 0 := by
  unfold sec; rw [Nat.add_sub_cancel_left, Nat.mod_self]

theorem rsec_prev {c : ℕ} (w : Fin c → Fin n) (i : Fin c) :
    rsec N w (R223.prev i) = rcorner N (w i) (w (R223.prev i)) (w (next i)) := by
  rw [rsec_eq_corner, R223.next_prev]; rfl

/-- A slot's right corner and its left sector make the whole degree. -/
theorem rcorner_add_sec {x p q : Fin n} (hp : (x, p) ∈ dirEdges N.faces) (hq : (x, q) ∈ dirEdges N.faces) :
    rcorner N x p q + sec N x q p = (linkOf N.faces x).length := by
  unfold rcorner
  split_ifs with h
  · rw [h, sec_self]; rfl
  · exact sec_add hp hq h

theorem nbr_next {c : ℕ} {w : Fin c → Fin n} (hw : N.IsRow w) (hm : ∀ k, w k ≠ w (next k)) (i : Fin c) :
    (w i, w (next i)) ∈ dirEdges N.faces := (hw i).resolve_left (hm i)

theorem nbr_prev {c : ℕ} {w : Fin c → Fin n} (hw : N.IsRow w) (hm : ∀ k, w k ≠ w (next k)) (i : Fin c) :
    (w i, w (R223.prev i)) ∈ dirEdges N.faces := by
  have h := nbr_next hw hm (R223.prev i)
  rw [R223.next_prev] at h
  exact N.dirEdges_symm _ h

/-- PROVED: the same-sign splice turns `T(s) + T(t) + deg x`. -/
theorem splice_same {a b : ℕ} (s : Fin a → Fin n) (t : Fin b → Fin n) (i : Fin a) (j : Fin b)
    (hs : N.IsRow s) (ht : N.IsRow t) (ps : ∀ k, s k ≠ s (next k)) (pt : ∀ k, t k ≠ t (next k)) (h : s i = t j)
    (h1 : s (R223.prev i) ≠ t (next j)) (h2 : t (R223.prev j) ≠ s (next i))
    (hord : sec N (s i) (s (R223.prev i)) (t (next j)) + sec N (s i) (t (next j)) (t (R223.prev j)) +
        sec N (s i) (t (R223.prev j)) (s (next i)) = rcorner N (s i) (s (R223.prev i)) (s (next i))) :
    turning N (splice s t i j) =
      turning N s + turning N t + ((linkOf N.faces (s i)).length : ℤ) := by
  have hT := (spliceTurn (N := N) s t i j hs ht ps pt h).2.2.2
  rw [rsec_prev, rsec_prev, ← h] at hT
  have hA := rcorner_add_sec (N := N) (x := s i) (h ▸ nbr_prev ht pt j) (h ▸ nbr_next ht pt j)
  have e1 : rcorner N (s i) (s (R223.prev i)) (t (next j)) = sec N (s i) (s (R223.prev i)) (t (next j)) := by
    unfold rcorner; rw [if_neg h1]
  have e2 : rcorner N (s i) (t (R223.prev j)) (s (next i)) = sec N (s i) (t (R223.prev j)) (s (next i)) := by
    unfold rcorner; rw [if_neg h2]
  rw [e1, e2] at hT
  have hA' : (rcorner N (s i) (t (R223.prev j)) (t (next j)) : ℤ) +
      (sec N (s i) (t (next j)) (t (R223.prev j)) : ℤ) = ((linkOf N.faces (s i)).length : ℤ) := by
    exact_mod_cast hA
  have hord' : (sec N (s i) (s (R223.prev i)) (t (next j)) : ℤ) + (sec N (s i) (t (next j)) (t (R223.prev j)) : ℤ) +
      (sec N (s i) (t (R223.prev j)) (s (next i)) : ℤ) = (rcorner N (s i) (s (R223.prev i)) (s (next i)) : ℤ) := by
    exact_mod_cast hord
  linarith

end Chambers.R231o
