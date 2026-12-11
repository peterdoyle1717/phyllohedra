import Chambers.Hex.Lower.BlocksSol242
import Chambers.Hex.Lower.MeshSol242
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R242Sol
open Lat R237 R238 R239 R240Sol R241Sol
variable {n : ℕ} {N : Net n}

def stepLabels {ν : ℕ} (a b : Fin n) (i : Fin (ν+1)) : Fin n := if i.val=ν then b else a

def hPrism {T M ν : ℕ} (r : Fin (T*ν+1) → Fin (M*ν+1) → Fin n)
    (s : Fin (T+1) → Fin (M+1) → Fin n) (a : Fin (T+1)) (b : Fin M) (g : Tri n) : ℤ :=
  prismSide (fun i => r (coarseNode ν a) (blockNode b i)) (stepLabels (s a b.castSucc) (s a b.succ)) g

def vPrism {T M ν : ℕ} (r : Fin (T*ν+1) → Fin (M*ν+1) → Fin n)
    (s : Fin (T+1) → Fin (M+1) → Fin n) (a : Fin T) (b : Fin (M+1)) (g : Tri n) : ℤ :=
  prismSide (fun t => r (blockNode a t) (coarseNode ν b)) (stepLabels (s a.castSucc b) (s a.succ b)) g

theorem grid_refinement_eq {T M ν : ℕ} (hν : 0 < ν)
    (r : Fin (T*ν+1) → Fin (M*ν+1) → Fin n)
    (s : Fin (T+1) → Fin (M+1) → Fin n) (diag : Fin T → Fin M → Bool)
    (h : ∀ (a : Fin T) (b : Fin M) (t i : Fin ν), PairSquare (N := N)
      (block r a b t.castSucc i.castSucc) (block r a b t.castSucc i.succ)
      (block r a b t.succ i.succ) (block r a b t.succ i.castSucc)
      (mesh ν (s a.castSucc b.castSucc) (s a.castSucc b.succ) (s a.succ b.succ) (s a.succ b.castSucc) (diag a b) t i)
      (mesh ν (s a.castSucc b.castSucc) (s a.castSucc b.succ) (s a.succ b.succ) (s a.succ b.castSucc) (diag a b) t (i+1))
      (mesh ν (s a.castSucc b.castSucc) (s a.castSucc b.succ) (s a.succ b.succ) (s a.succ b.castSucc) (diag a b) (t+1) (i+1))
      (mesh ν (s a.castSucc b.castSucc) (s a.castSucc b.succ) (s a.succ b.succ) (s a.succ b.castSucc) (diag a b) (t+1) i)
      (diag a b))
    (hrp : ∀ a, r a (Fin.last _) = r a 0) (hsp : ∀ a, s a (Fin.last _) = s a 0)
    (hr0 : ∀ i, r 0 i = r 0 0) (hs0 : ∀ i, s 0 i = s 0 0)
    (hrT : ∀ i, r (Fin.last _) i = r (Fin.last _) 0)
    (hsT : ∀ i, s (Fin.last _) i = s (Fin.last _) 0)
    {g : Tri n} (hg : g ∈ N.faces) :
    gridCount r (blockDiag hν diag) g = gridCount s diag g := by
  have hb (a : Fin T) (b : Fin M) :
      gridCount (block r a b) (fun _ _ => diag a b) g -
        squareCount (s a.castSucc b.castSucc) (s a.castSucc b.succ)
          (s a.succ b.succ) (s a.succ b.castSucc) (diag a b) g =
      hPrism r s a.castSucc b g - hPrism r s a.succ b g +
      vPrism r s a b.succ g - vPrism r s a b.castSucc g := by
    let q : Fin (ν+1) → Fin (ν+1) → Fin n := fun t i =>
      mesh ν (s a.castSucc b.castSucc) (s a.castSucc b.succ)
        (s a.succ b.succ) (s a.succ b.castSucc) (diag a b) t i
    have hh : ∀ (t i : Fin ν), PairSquare (N := N)
      (block r a b t.castSucc i.castSucc) (block r a b t.castSucc i.succ)
      (block r a b t.succ i.succ) (block r a b t.succ i.castSucc)
      (q t.castSucc i.castSucc) (q t.castSucc i.succ) (q t.succ i.succ) (q t.succ i.castSucc) (diag a b) := by
      intro t i; exact h a b t i
    have hp := grid_prism_boundary (block r a b) q (fun _ _ => diag a b) hh hg
    have hq : gridCount q (fun _ _ => diag a b) g =
        squareCount (s a.castSucc b.castSucc) (s a.castSucc b.succ)
          (s a.succ b.succ) (s a.succ b.castSucc) (diag a b) g := mesh_count hν _ _ _ _ _ hg
    rw [hq] at hp
    simpa only [q,block,Fin.val_zero,Fin.val_last,mesh_bottom hν,mesh_top,
      mesh_left hν,mesh_right,prismSide,blockNode_zero,blockNode_last,hPrism,vPrism,stepLabels] using hp
  have he := congrArg (fun z : Fin T → Fin M → ℤ => ∑ a, ∑ b, z a b) (funext fun a => funext fun b => hb a b)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at he
  rw [gridCount_blocks hν] 
  have hz (a A : Fin n) : prism a a A A g = 0 := by
    simp [prism,squareCount,squareTriangles,(fm_zero hg a A).1,(fm_zero hg a A).2.1]
  have hH0 : ∀ b, hPrism r s 0 b g = 0 := by
    intro b
    simp only [hPrism,coarseNode_zero,prismSide,hr0,hs0,stepLabels,ite_self,hz,Finset.sum_const_zero]
  have hHT : ∀ b, hPrism r s (Fin.last T) b g = 0 := by
    intro b
    simp only [hPrism,coarseNode_last,prismSide,hrT,hsT,stepLabels,ite_self,hz,Finset.sum_const_zero]
  have hV : ∀ a, vPrism r s a (Fin.last M) g = vPrism r s a 0 g := by
    intro a
    simp only [vPrism,coarseNode_last,coarseNode_zero,hrp,hsp]
  have hH := fin_telescope (fun a => ∑ b : Fin M, hPrism r s a b g)
  simp only [Finset.sum_sub_distrib,hH0,hHT,Finset.sum_const_zero,sub_self] at hH
  have hV' (a : Fin T) := fin_telescope (fun b => vPrism r s a b g)
  have hV'' := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun a _ => hV' a)
  simp only [Finset.sum_sub_distrib,hV,sub_self,Finset.sum_const_zero] at hV''
  dsimp only [gridCount] at he ⊢
  omega
end Chambers.R242Sol
