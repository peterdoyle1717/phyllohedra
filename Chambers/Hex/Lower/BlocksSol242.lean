import Chambers.Hex.Lower.SupportBridgeSol241
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R242Sol
open Lat R237 R238 R239 R240Sol R241Sol
variable {n : ℕ} {N : Net n}

def blockNode {D ν : ℕ} (a : Fin D) (p : Fin (ν+1)) : Fin (D*ν+1) :=
  ⟨a.val*ν+p.val, by have := a.isLt; have := p.isLt; nlinarith⟩
def coarseNode {D : ℕ} (ν : ℕ) (a : Fin (D+1)) : Fin (D*ν+1) :=
  ⟨a.val*ν, by have := a.isLt; nlinarith⟩
def block {T M ν : ℕ} (r : Fin (T*ν+1) → Fin (M*ν+1) → Fin n)
    (a : Fin T) (b : Fin M) : Fin (ν+1) → Fin (ν+1) → Fin n :=
  fun t i => r (blockNode a t) (blockNode b i)
def splitCell {D ν : ℕ} (hν : 0 < ν) (i : Fin (D*ν)) : Fin D :=
  ⟨i.val/ν,(Nat.div_lt_iff_lt_mul hν).mpr i.isLt⟩
def blockDiag {T M ν : ℕ} (hν : 0 < ν) (diag : Fin T → Fin M → Bool) :
    Fin (T*ν) → Fin (M*ν) → Bool := fun t i => diag (splitCell hν t) (splitCell hν i)

@[simp] theorem blockNode_zero {D ν : ℕ} (a : Fin D) :
    blockNode (ν := ν) a 0 = coarseNode ν a.castSucc := by ext; simp [blockNode,coarseNode]
@[simp] theorem blockNode_last {D ν : ℕ} (a : Fin D) :
    blockNode a (Fin.last ν) = coarseNode ν a.succ := by ext; simp [blockNode,coarseNode,Nat.add_mul]
@[simp] theorem coarseNode_zero {D : ℕ} (ν : ℕ) : coarseNode (D := D) ν 0 = 0 := by ext; simp [coarseNode]
@[simp] theorem coarseNode_last {D : ℕ} (ν : ℕ) :
    coarseNode ν (Fin.last D) = Fin.last (D*ν) := by ext; simp [coarseNode]
@[simp] theorem blockNode_castSucc {D ν : ℕ} (a : Fin D) (p : Fin ν) :
    blockNode a p.castSucc = (finProdFinEquiv (a,p)).castSucc := by
  ext; simp [blockNode,finProdFinEquiv,Nat.mul_comm]; omega
@[simp] theorem blockNode_succ {D ν : ℕ} (a : Fin D) (p : Fin ν) :
    blockNode a p.succ = (finProdFinEquiv (a,p)).succ := by
  ext; simp [blockNode,finProdFinEquiv,Nat.mul_comm]; omega
@[simp] theorem splitCell_pair {D ν : ℕ} (hν : 0 < ν) (a : Fin D) (p : Fin ν) :
    splitCell hν (finProdFinEquiv (a,p)) = a := by
  ext
  change (p.val+ν*a.val)/ν=a.val
  rw [Nat.add_mul_div_left _ _ hν,Nat.div_eq_of_lt p.isLt,zero_add]

theorem gridCount_blocks {T M ν : ℕ} (hν : 0 < ν)
    (r : Fin (T*ν+1) → Fin (M*ν+1) → Fin n) (diag : Fin T → Fin M → Bool) (g : Tri n) :
    gridCount r (blockDiag hν diag) g =
      ∑ a : Fin T, ∑ b : Fin M, gridCount (block r a b) (fun _ _ => diag a b) g := by
  unfold gridCount
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin T × Fin ν ≃ Fin (T*ν)),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [← Equiv.sum_comp (finProdFinEquiv : Fin M × Fin ν ≃ Fin (M*ν)),Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp [block,blockDiag]
end Chambers.R242Sol
