import Chambers.Hex.Lower.AffineFastSol242
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R242Sol
open Lat R237 R238 R239 R240Sol R241Sol Chambers.Filled
variable {n : ℕ} {N : Net n}
local notation "I" => unitInterval

theorem triSum_pos (A B C D : Fin n → ℝ) (a b c d : Fin n) (diag second : Bool)
    (ha : 0 < A a) (hb : 0 < B b) (hc : 0 < C c) (hd : 0 < D d)
    (hA : ∀ v, 0 ≤ A v) (hB : ∀ v, 0 ≤ B v) (hC : ∀ v, 0 ≤ C v) (hD : ∀ v, 0 ≤ D v)
    (v : Fin n) (hv : Corner (squareTri a b c d diag second) v) :
    0 < triSum A B C D diag second v := by
  have hAv := hA v
  have hBv := hB v
  have hCv := hC v
  have hDv := hD v
  cases diag <;> cases second <;> simp only [squareTri,↓reduceIte,Corner] at hv
  all_goals rcases hv with rfl | rfl | rfl
  all_goals simp only [triSum,Bool.false_eq_true,↓reduceIte,Pi.add_apply]
  all_goals linarith

theorem mesh_centre_pos {ν : ℕ} (hν : 0 < ν) (A B C D : Fin n) (d second : Bool)
    (t i : Fin ν) (v : Fin n)
    (hv : Corner (squareTri
      (mesh ν A B C D d t i) (mesh ν A B C D d t (i+1))
      (mesh ν A B C D d (t+1) (i+1)) (mesh ν A B C D d (t+1) i) d second) v) :
    0 < Filled.sq d (Pi.single A 1) (Pi.single B 1) (Pi.single C 1) (Pi.single D 1)
      (cellPoint hν t (squareCentre d second).1) (cellPoint hν i (squareCentre d second).2) v := by
  let F := sqGrid (ν:ℝ) (Pi.single A 1) (Pi.single B 1) (Pi.single C 1) (Pi.single D 1) d
  have hn : (0:ℝ) < ν := by exact_mod_cast hν
  have pos (t i : Fin (ν+1)) : 0 < F t i (mesh ν A B C D d t i) := sqGrid_mesh_pos hν A B C D d t i
  have nonneg (t i : Fin (ν+1)) (v : Fin n) : 0 ≤ F t i v := by
    apply sqGrid_nonneg (Nat.cast_nonneg _) _ (Nat.cast_nonneg _) _
    all_goals exact_mod_cast Nat.le_of_lt_succ (Fin.isLt _)
  have hp := triSum_pos (F t i) (F t (i+1)) (F (t+1) (i+1)) (F (t+1) i)
    (mesh ν A B C D d t i) (mesh ν A B C D d t (i+1))
    (mesh ν A B C D d (t+1) (i+1)) (mesh ν A B C D d (t+1) i) d second
    (by simpa only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one] using pos t.castSucc i.castSucc) (by simpa only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one] using pos t.castSucc i.succ) (by simpa only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one] using pos t.succ i.succ) (by simpa only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one] using pos t.succ i.castSucc)
    (by simpa only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one] using nonneg t.castSucc i.castSucc) (by simpa only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one] using nonneg t.castSucc i.succ) (by simpa only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one] using nonneg t.succ i.succ) (by simpa only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one] using nonneg t.succ i.castSucc) v hv
  have he := congrFun (sqGrid_centre ν t.val i.val (Pi.single A 1) (Pi.single B 1) (Pi.single C 1) (Pi.single D 1) d second) v
  rw [sqGrid_scale hn] at he
  change (ν:ℝ) * Filled.sq d _ _ _ _ _ _ v = (1/3:ℝ) * _ at he
  change 0 < Filled.sq d _ _ _ _ (((t:ℝ)+(squareCentre d second).1)/ν)
    (((i:ℝ)+(squareCentre d second).2)/ν) v
  dsimp only [F] at hp
  nlinarith
end Chambers.R242Sol
