import Chambers.Hex.Lower.Run240

/-!
# Rotating past a block (round 240, Opus seat)

`rot_block`: rotations carry `(F, A ++ C, Q)` to `(lastF F A, C ++ A, Q)` through good states, for any notion of good
state closed under one rotation; `goodLen` (`Ok` and `lenP < L`) is one.
-/

namespace Chambers.Lat

variable {n : ℕ}

theorem rot_block {N : Net n} {k ρ : ℕ} {Good : LState n → Prop}
    (hG : ∀ F e P Q, Good (F, e :: P, Q) → Good (e.1.2, P ++ [e], Q)) (Q : Tri n → ℤ) :
    ∀ (A C : List (LEnt n)) (F : Tri n), Good (F, A ++ C, Q) →
      Relation.ReflTransGen (GStep N k ρ Good) (F, A ++ C, Q) (lastF F (A.map Prod.fst), C ++ A, Q)
  | [], C, F, _ => by simp [lastF]; exact Relation.ReflTransGen.refl
  | e :: A, C, F, h => by
    have hg : Good (e.1.2, (A ++ C) ++ [e], Q) := hG F e _ Q h
    have h1 : GStep N k ρ Good (F, e :: (A ++ C), Q) (e.1.2, (A ++ C) ++ [e], Q) :=
      ⟨none, LStep.rot F e (A ++ C) Q, hg⟩
    have h2 := rot_block (N := N) (k := k) (ρ := ρ) hG Q A (C ++ [e]) e.1.2 (by simpa using hg)
    have e1 : (e :: A) ++ C = e :: (A ++ C) := rfl
    have e2 : A ++ (C ++ [e]) = (A ++ C) ++ [e] := by simp
    have e3 : C ++ [e] ++ A = C ++ e :: A := by simp
    rw [e1]
    rw [e2, e3] at h2
    exact Relation.ReflTransGen.head h1 (by simpa [lastF] using h2)

/-- `Ok` with `lenP` below `L`. -/
def GoodLen (N : Net n) (k : ℕ) (L : ℤ) (a : LState n) : Prop := a.Ok N k ∧ lenP (a.2.1.map Prod.fst) < L

theorem goodLen_rot {N : Net n} {k : ℕ} {L : ℤ} (F : Tri n) (e : LEnt n) (P : List (LEnt n)) (Q : Tri n → ℤ)
    (h : GoodLen N k L (F, e :: P, Q)) : GoodLen N k L (e.1.2, P ++ [e], Q) := by
  refine ⟨ok_rot h.1, ?_⟩
  have := lenP_rot e.1 (P.map Prod.fst)
  simp only [List.map_append, List.map_cons, List.map_nil] at this ⊢
  rw [this]; exact h.2

end Chambers.Lat
