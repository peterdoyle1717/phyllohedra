import Chambers.Hex.Lower.MeshSol242
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R242Sol
open Lat R237 R238 R239 R240Sol R241Sol Chambers.Filled
variable {n : ℕ} {N : Net n}
local notation "I" => unitInterval

def sqGrid (ν : ℝ) (A B C D : Fin n → ℝ) (d : Bool) (t i : ℝ) : Fin n → ℝ :=
  if d = false then
    if t ≤ i then (ν-i) • A + (i-t) • B + t • C
    else (ν-t) • A + i • C + (t-i) • D
  else if t+i ≤ ν then (ν-i-t) • A + i • B + t • D
    else (ν-t) • B + (i+t-ν) • C + (ν-i) • D

theorem sqGrid_scale {ν : ℝ} (hν : 0 < ν) (A B C D : Fin n → ℝ) (d : Bool) (t i : ℝ) :
    sqGrid ν A B C D d t i = ν • sq d A B C D (t/ν) (i/ν) := by
  have hn := hν.ne'
  have hle : t/ν ≤ i/ν ↔ t ≤ i := div_le_div_iff_of_pos_right hν
  have hsum : i/ν+t/ν ≤ 1 ↔ t+i ≤ ν := by rw [← add_div,div_le_one hν]; constructor <;> intro h <;> linarith
  cases d <;> simp only [sqGrid,Filled.sq,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,hle,hsum]
  all_goals split_ifs <;> ext v <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  all_goals field_simp
  all_goals ring

theorem sqGrid_nonneg {ν t i : ℝ} (ht : 0 ≤ t) (htν : t ≤ ν) (hi : 0 ≤ i) (hiν : i ≤ ν)
    (A B C D : Fin n) (d : Bool) (v : Fin n) :
    0 ≤ sqGrid ν (Pi.single A 1) (Pi.single B 1) (Pi.single C 1) (Pi.single D 1) d t i v := by
  unfold sqGrid
  split_ifs <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  all_goals split_ifs <;> norm_num only [mul_one,mul_zero,add_zero,zero_add] <;> first | contradiction | linarith

theorem sqGrid_mesh_pos {ν : ℕ} (hν : 0 < ν) (A B C D : Fin n) (d : Bool)
    (t i : Fin (ν+1)) :
    0 < sqGrid ν (Pi.single A 1) (Pi.single B 1) (Pi.single C 1) (Pi.single D 1) d t i
      (mesh ν A B C D d t i) := by
  have ht : (t:ℝ) ≤ ν := by exact_mod_cast Nat.le_of_lt_succ t.isLt
  have hi : (i:ℝ) ≤ ν := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg _
  have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
  have hn : (0:ℝ) < ν := by exact_mod_cast hν
  have single_nonneg (a v : Fin n) : (0:ℝ) ≤ (Pi.single a 1 : Fin n → ℝ) v := by simp only [Pi.single_apply]; split_ifs <;> norm_num
  unfold mesh
  split_ifs with htN hiN hiN hd
  · have ht' : (t:ℝ)=ν := by exact_mod_cast htN
    have hi' : (i:ℝ)=ν := by exact_mod_cast hiN
    cases d <;> simp [sqGrid,ht',hi',hn,hν.ne']
  · have ht' : (t:ℝ)=ν := by exact_mod_cast htN
    have hi' : (i:ℝ)<ν := by exact_mod_cast (show i.val<ν by omega)
    cases d <;> simp only [sqGrid,ht',Bool.false_eq_true,Bool.true_eq_false,↓reduceIte]
    all_goals split_ifs <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_eq_same]
    all_goals simp only [Pi.single_apply]
    all_goals split_ifs <;> norm_num only [mul_one,mul_zero,add_zero,zero_add] <;> first | contradiction | linarith
  · have hi' : (i:ℝ)=ν := by exact_mod_cast hiN
    have ht' : (t:ℝ)<ν := by exact_mod_cast (show t.val<ν by omega)
    cases d <;> simp only [sqGrid,hi',Bool.false_eq_true,Bool.true_eq_false,↓reduceIte]
    all_goals split_ifs <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_eq_same]
    all_goals simp only [Pi.single_apply]
    all_goals split_ifs <;> norm_num only [mul_one,mul_zero,add_zero,zero_add] <;> first | contradiction | linarith
  · obtain ⟨rfl,hge⟩ := hd
    have ht' : (t:ℝ)<ν := by exact_mod_cast (show t.val<ν by omega)
    have hge' : (ν:ℝ) ≤ (t:ℝ)+i := by exact_mod_cast hge
    have hi' : (0:ℝ) < (i:ℝ) := by exact_mod_cast (show 0 < i.val by omega)
    simp only [sqGrid,Bool.true_eq_false,↓reduceIte]
    split_ifs <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_eq_same]
    all_goals simp only [Pi.single_apply]
    all_goals split_ifs <;> norm_num only [mul_one,mul_zero,add_zero,zero_add] <;> first | contradiction | linarith
  · have ht' : (t:ℝ)<ν := by exact_mod_cast (show t.val<ν by omega)
    have hi' : (i:ℝ)<ν := by exact_mod_cast (show i.val<ν by omega)
    cases d
    · simp only [sqGrid,eq_self,↓reduceIte]
      split_ifs <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_eq_same]
      all_goals simp only [Pi.single_apply]
      all_goals split_ifs <;> norm_num only [mul_one,mul_zero,add_zero,zero_add] <;> first | contradiction | linarith
    · have hsum : t.val+i.val<ν := by simpa using hd
      have hs : (t:ℝ)+(i:ℝ)<ν := by exact_mod_cast hsum
      simp only [sqGrid,Bool.true_eq_false,↓reduceIte,le_of_lt hs]
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_eq_same]
      have h1 : 0 < (ν:ℝ)-(i:ℝ)-(t:ℝ) := by linarith
      simp only [Pi.single_apply]
      split_ifs <;> norm_num only [mul_one,mul_zero,add_zero,zero_add] <;> first | contradiction | linarith

end Chambers.R242Sol
