import Chambers.Hex.Lower.BaseGeometrySol242
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R242Sol
open Lat R237 R238 R239 R240Sol R241Sol Chambers.Filled
variable {n : ℕ} {N : Net n}
local notation "I" => unitInterval

def triSum {α : Type*} [AddCommMonoid α] (A B C D : α) (diag second : Bool) : α :=
  if diag then (if second then B+C+D else A+B+D)
  else (if second then A+C+D else A+B+C)

theorem sqGrid_centre (ν t i : ℕ) (A B C D : Fin n → ℝ) (d second : Bool) :
    sqGrid ν A B C D d ((t:ℝ)+(squareCentre d second).1) ((i:ℝ)+(squareCentre d second).2) =
    (1/3:ℝ) • triSum (sqGrid ν A B C D d t i) (sqGrid ν A B C D d t (i+1))
      (sqGrid ν A B C D d (t+1) (i+1)) (sqGrid ν A B C D d (t+1) i) d second := by
  have hti : (t:ℝ)+1 ≤ i ∨ (t:ℝ)=i ∨ (i:ℝ)+1 ≤ t := by
    rcases lt_trichotomy t i with h | h | h
    · exact Or.inl (by exact_mod_cast (show t+1 ≤ i by omega))
    · exact Or.inr (Or.inl (by exact_mod_cast h))
    · exact Or.inr (Or.inr (by exact_mod_cast (show i+1 ≤ t by omega)))
  have hsum' : (t:ℝ)+i+2 ≤ ν ∨ (t:ℝ)+i+1=ν ∨ (ν:ℝ) ≤ (t:ℝ)+i := by
    rcases lt_trichotomy (t+i+1) ν with h | h | h
    · exact Or.inl (by exact_mod_cast (show t+i+2 ≤ ν by omega))
    · exact Or.inr (Or.inl (by exact_mod_cast h))
    · exact Or.inr (Or.inr (by exact_mod_cast (show ν ≤ t+i by omega)))
  cases d
  · rcases hti with hti | hti | hti
    all_goals cases second
    all_goals simp only [squareCentre,triSum,sqGrid,Bool.true_eq_false,Bool.false_eq_true,↓reduceIte,Prod.fst,Prod.snd,Subtype.coe_mk]
    all_goals split_ifs <;> try (exfalso; linarith)
    all_goals ext v
    all_goals simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    all_goals first
      | (linarith; done)
      | (ring; done)
      | have he : (t:ℝ) = i := by linarith
        rw [he]; ring; done
      | have he : (t:ℝ) = i-1 := by linarith
        rw [he]; ring; done
      | have he : (t:ℝ) = i+1 := by linarith
        rw [he]; ring; done
  · rcases hsum' with hs | hs | hs
    all_goals cases second <;> simp only [squareCentre,triSum,sqGrid,Bool.true_eq_false,Bool.false_eq_true,↓reduceIte,Prod.fst,Prod.snd,Subtype.coe_mk]
    all_goals split_ifs <;> try contradiction <;> try (exfalso; linarith)
    all_goals ext v
    all_goals simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    all_goals first
      | (linarith; done)
      | (ring; done)
      | have he : (t:ℝ) = i := by linarith
        rw [he]; ring; done
      | have he : (t:ℝ)+1 = i := by linarith
        have he' : (t:ℝ) = i-1 := by linarith
        rw [he']; ring; done
      | have he : (i:ℝ)+1 = t := by linarith
        have he' : (t:ℝ) = i+1 := by linarith
        rw [he']; ring; done
      | have he : (ν:ℝ) = (t:ℝ)+i := by linarith
        rw [he]; ring; done
      | have he : (ν:ℝ) = (t:ℝ)+i+1 := by linarith
        rw [he]; ring; done
end Chambers.R242Sol
