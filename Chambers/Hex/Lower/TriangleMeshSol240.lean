import Chambers.Hex.Lower.SupportSol240

set_option maxHeartbeats 4000000
namespace Chambers.R240Sol
open Lat R237 R238 R239
variable {n : ℕ} {N : Net n}

/-- The lower-left triangular half of a ν-by-ν square, with the other half collapsed onto its diagonal. -/
def trianglePoint (ν : ℕ) (a b c : Fin n) (t i : ℕ) : Fin n → ℕ :=
  Pi.single a (ν - i - min t (ν - i)) + Pi.single b i + Pi.single c (min t (ν - i))

theorem three_support {a b c v : Fin n} {α β γ : ℕ}
    (h : 0 < ((Pi.single a α : Fin n → ℕ) + (Pi.single b β : Fin n → ℕ) + (Pi.single c γ : Fin n → ℕ)) v) :
    v = a ∨ v = b ∨ v = c := by
  by_contra hn
  push Not at hn
  simp [hn.1,hn.2.1,hn.2.2] at h

theorem two_support {a b v : Fin n} {α β : ℕ}
    (h : 0 < ((Pi.single a α : Fin n → ℕ) + (Pi.single b β : Fin n → ℕ)) v) : v = a ∨ v = b := by
  by_contra hn
  push Not at hn
  simp [hn.1,hn.2] at h

theorem one_support {a v : Fin n} {α : ℕ}
    (h : 0 < (Pi.single a α : Fin n → ℕ) v) : v = a := by
  by_contra hn
  simp [hn] at h

theorem trianglePoint_sum {ν t i : ℕ} (hi : i ≤ ν) (a b c : Fin n) :
    ∑ v, trianglePoint ν a b c t i v = ν := by
  simp only [trianglePoint,Pi.add_apply,Finset.sum_add_distrib]
  simp only [Pi.single_apply,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hm : min t (ν-i) ≤ ν-i := min_le_right _ _
  omega

theorem trianglePoint_has_support {ν t i : ℕ} (hν : 0 < ν) (hi : i ≤ ν) (a b c : Fin n) :
    ∃ v, 0 < trianglePoint ν a b c t i v := by
  by_contra hn
  push Not at hn
  have hsum : ∑ v, trianglePoint ν a b c t i v = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    exact Nat.eq_zero_of_le_zero (hn v)
  rw [trianglePoint_sum hi a b c] at hsum
  omega

/-- Derive all boundary and corner data from the explicit supported triangular mesh. -/
theorem triangle_supported_count {ν : ℕ} (r : Fin (ν+1) → Fin (ν+1) → Fin n)
    (diag : Fin ν → Fin ν → Bool) {f g : Tri n} (hf : f ∈ N.faces) (hg : g ∈ N.faces)
    {a b c : Fin n} (ha : Corner f a) (hb : Corner f b) (hc : Corner f c)
    (hs : ∀ t i, 0 < trianglePoint ν a b c t.val i.val (r t i)) :
    gridCount r diag g = faceMatch (a,b,c) g := by
  apply triangle_grid_count r diag hf hg ha hb hc
  · intro t i
    rcases three_support (hs t i) with h | h | h <;> rw [h]
    exacts [ha,hb,hc]
  · intro i
    have h := hs 0 i
    simp only [trianglePoint,Fin.val_zero,Nat.min_eq_left (Nat.zero_le _),Nat.sub_zero,Pi.single_zero,add_zero] at h
    exact two_support h
  · intro i
    have h := hs (Fin.last ν) i
    have hm : min ν (ν-i.val) = ν-i.val := min_eq_right (Nat.sub_le _ _)
    simp only [trianglePoint,Fin.val_last,hm,Nat.sub_self,Pi.single_zero,zero_add] at h
    exact (two_support h).symm
  · intro t
    have h := hs t 0
    simp only [trianglePoint,Fin.val_zero,Nat.sub_zero,Pi.single_zero,add_zero] at h
    exact two_support h
  · intro t
    have h := hs t (Fin.last ν)
    simp only [trianglePoint,Fin.val_last,Nat.sub_self,Nat.min_zero,Pi.single_zero,zero_add,add_zero] at h
    exact one_support h
  · have h := hs 0 0
    simp only [trianglePoint,Fin.val_zero,Nat.sub_zero,Nat.zero_min,Pi.single_zero,add_zero] at h
    exact one_support h
  · have h := hs 0 (Fin.last ν)
    simp only [trianglePoint,Fin.val_zero,Fin.val_last,Nat.sub_self,Nat.min_zero,Pi.single_zero,zero_add,add_zero] at h
    exact one_support h
  · have h := hs (Fin.last ν) 0
    simp only [trianglePoint,Fin.val_last,Fin.val_zero,Nat.sub_zero,min_self,Nat.sub_self,Pi.single_zero,zero_add] at h
    exact one_support h

/-- A concrete supported labelling exists, and its local count is the original triangle's. -/
theorem exists_triangle_mesh {ν : ℕ} (hν : 0 < ν) {f : Tri n} (hf : f ∈ N.faces)
    {a b c : Fin n} (ha : Corner f a) (hb : Corner f b) (hc : Corner f c) :
    ∃ r : Fin (ν+1) → Fin (ν+1) → Fin n,
      (∀ t i, 0 < trianglePoint ν a b c t.val i.val (r t i)) ∧
      ∀ diag : Fin ν → Fin ν → Bool, ∀ g ∈ N.faces, gridCount r diag g = faceMatch (a,b,c) g := by
  classical
  have h : ∀ t i : Fin (ν+1), ∃ v, 0 < trianglePoint ν a b c t.val i.val v := by
    intro t i
    exact trianglePoint_has_support hν (by omega) a b c
  choose r hr using h
  exact ⟨r,hr,fun diag g hg => triangle_supported_count r diag hf hg ha hb hc hr⟩

end Chambers.R240Sol
