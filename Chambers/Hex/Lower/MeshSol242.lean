import Chambers.Hex.Lower.SupportBridgeSol241
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R242Sol
open Lat R237 R238 R239 R240Sol R241Sol
variable {n : ℕ} {N : Net n}

def mesh (ν : ℕ) (A B C D : Fin n) (d : Bool) (t i : ℕ) : Fin n :=
  if t = ν then (if i = ν then C else D)
  else if i = ν then B
  else if d = true ∧ ν ≤ t+i then B else A

theorem mesh_bottom {ν : ℕ} (hν : 0 < ν) (A B C D : Fin n) (d : Bool) (i : Fin (ν+1)) :
    mesh ν A B C D d 0 i = if i.val = ν then B else A := by
  simp only [mesh, Nat.ne_of_lt hν, if_false]
  split_ifs <;> omega

theorem mesh_top {ν : ℕ} (A B C D : Fin n) (d : Bool) (i : Fin (ν+1)) :
    mesh ν A B C D d ν i = if i.val = ν then C else D := by simp [mesh]

theorem mesh_left {ν : ℕ} (hν : 0 < ν) (A B C D : Fin n) (d : Bool) (t : Fin (ν+1)) :
    mesh ν A B C D d t 0 = if t.val = ν then D else A := by
  simp only [mesh, Nat.ne_of_lt hν, if_false, Nat.add_zero]
  split_ifs <;> omega

theorem mesh_right {ν : ℕ} (A B C D : Fin n) (d : Bool) (t : Fin (ν+1)) :
    mesh ν A B C D d t ν = if t.val = ν then C else B := by simp [mesh]

theorem fm_zero {g : Tri n} (hg : g ∈ N.faces) (a b : Fin n) :
    faceMatch (a,a,b) g = 0 ∧ faceMatch (a,b,b) g = 0 ∧ faceMatch (a,b,a) g = 0 := by
  exact ⟨faceMatch_eq_zero_of_degenerate (N.distinct g hg) (Or.inl rfl),
    faceMatch_eq_zero_of_degenerate (N.distinct g hg) (Or.inr (Or.inl rfl)),
    faceMatch_eq_zero_of_degenerate (N.distinct g hg) (Or.inr (Or.inr rfl))⟩

theorem mesh_cell {ν : ℕ} (hν : 0 < ν) (A B C D : Fin n) (d : Bool)
    (t i : Fin ν) {g : Tri n} (hg : g ∈ N.faces) :
    squareCount (mesh ν A B C D d t i) (mesh ν A B C D d t (i+1))
      (mesh ν A B C D d (t+1) (i+1)) (mesh ν A B C D d (t+1) i) d g =
    if d then
      (if t.val+1=ν ∧ i.val=0 then faceMatch (A,B,D) g else 0) +
      (if t.val+1=ν ∧ i.val+1=ν then faceMatch (B,C,D) g else 0)
    else if t.val+1=ν ∧ i.val+1=ν then squareCount A B C D false g else 0 := by
  have ht := t.isLt
  have hi := i.isLt
  have hz (a b : Fin n) := fm_zero (N := N) hg a b
  cases d <;>
    simp only [mesh, Bool.false_eq_true, false_and, Bool.true_eq, true_and,
      Nat.ne_of_lt ht, Nat.ne_of_lt hi, if_false,
      squareCount, squareTriangles, Bool.false_eq_true, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  all_goals split_ifs <;> first | omega | simp_all only [hz, and_self, if_true, if_false, add_zero, zero_add]

 theorem mesh_count {ν : ℕ} (hν : 0 < ν) (A B C D : Fin n) (d : Bool)
    {g : Tri n} (hg : g ∈ N.faces) :
    gridCount (fun t i : Fin (ν+1) => mesh ν A B C D d t i) (fun _ _ => d) g =
      squareCount A B C D d g := by
  unfold gridCount
  simp only [Fin.val_castSucc,Fin.val_succ]
  simp_rw [mesh_cell hν A B C D d _ _ hg]
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hl : ∃! i : Fin ν, i.val+1=ν := ⟨⟨ν-1,by omega⟩,by simp; omega,by intro j hj; apply Fin.ext; simp only [Fin.val_mk]; omega⟩
    obtain ⟨l,hl,hu⟩ := hl
    have he : ∀ i : Fin ν, i.val+1=ν ↔ i=l := fun i => ⟨hu i, fun h => h ▸ hl⟩
    simp_rw [he, ite_and]
    simp
  · simp only [Bool.true_eq, ↓reduceIte, Finset.sum_add_distrib]
    let l : Fin ν := ⟨ν-1,by omega⟩
    have he : ∀ i : Fin ν, i.val+1=ν ↔ i=l := by
      intro i
      simp only [Fin.ext_iff,l]
      omega
    have h0 : ∀ i : Fin ν, i.val=0 ↔ i=⟨0,hν⟩ := by intro i; simp [Fin.ext_iff]
    simp_rw [he,h0,ite_and]
    simp [squareCount,squareTriangles]
end Chambers.R242Sol
