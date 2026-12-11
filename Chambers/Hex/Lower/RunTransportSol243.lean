import Chambers.Hex.Lower.PaddingSol243
import Chambers.Hex.Lower.LemmaAR242
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R243Sol
variable {q : ℕ}
def chip (i : Fin q) : Fin q → ℕ := fun j => if j=i then 1 else 0
inductive ChipStep : (Fin q → ℕ) → (Fin q → ℕ) → Prop
  | move (b : Fin q → ℕ) (i : Fin q) : ChipStep (b + chip i) (b + chip (next i))

theorem ChipStep.add {x y : Fin q → ℕ} (h : ChipStep x y) (a : Fin q → ℕ) :
    ChipStep (x+a) (y+a) := by
  cases h with
  | move b i =>
    simpa only [add_assoc,add_comm,add_left_comm] using ChipStep.move (b+a) i

theorem chips_add {x y : Fin q → ℕ} (h : Relation.ReflTransGen ChipStep x y)
    (a : Fin q → ℕ) : Relation.ReflTransGen ChipStep (x+a) (y+a) := by
  induction h with
  | refl => exact .refl
  | tail h hs ih => exact ih.tail (hs.add a)

theorem chip_transport (b : Fin q → ℕ) (i j : Fin q) :
    Relation.ReflTransGen ChipStep (b+chip i) (b+chip j) := by
  obtain ⟨t,ht⟩ := R242O.exists_iterate_next i j
  rw [← ht]
  clear ht j
  induction t with
  | zero => exact .refl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ih.tail (.move b _)

theorem chips_connected : ∀ (k : ℕ) (x y : Fin q → ℕ),
    (∑ i, x i) = k → (∑ i, y i) = k → Relation.ReflTransGen ChipStep x y := by
  intro k
  induction k with
  | zero =>
    intro x y hx hy
    have hx0 : x = 0 := by
      funext i
      have hh := (Finset.sum_eq_zero_iff.mp hx) i (Finset.mem_univ i)
      exact hh
    have hy0 : y = 0 := by
      funext i
      exact (Finset.sum_eq_zero_iff.mp hy) i (Finset.mem_univ i)
    rw [hx0,hy0]
  | succ k ih =>
    intro x y hx hy
    have hex : ∃ i, 0 < x i := by
      by_contra hh
      push Not at hh
      have hz : (∑ i, x i) = 0 := Finset.sum_eq_zero (fun i _ => by have := hh i; omega)
      omega
    have hey : ∃ j, 0 < y j := by
      by_contra hh
      push Not at hh
      have hz : (∑ i, y i) = 0 := Finset.sum_eq_zero (fun i _ => by have := hh i; omega)
      omega
    obtain ⟨i,hi⟩ := hex
    obtain ⟨j,hj⟩ := hey
    let b : Fin q → ℕ := fun l => x l - chip i l
    let b' : Fin q → ℕ := fun l => y l - chip j l
    have hxb : b+chip i = x := by
      funext l
      change x l - chip i l + chip i l = x l
      by_cases hl : l=i
      · subst l; simp only [chip,↓reduceIte]; omega
      · simp [chip,hl]
    have hyb : b'+chip j = y := by
      funext l
      change y l - chip j l + chip j l = y l
      by_cases hl : l=j
      · subst l; simp only [chip,↓reduceIte]; omega
      · simp [chip,hl]
    have hb : (∑ l, b l) = k := by
      have hh := congrArg (fun z : Fin q → ℕ => ∑ l, z l) hxb
      simp only [Pi.add_apply,Finset.sum_add_distrib,chip,Finset.sum_ite_eq',
        Finset.mem_univ,↓reduceIte] at hh
      omega
    have hb' : (∑ l, b' l) = k := by
      have hh := congrArg (fun z : Fin q → ℕ => ∑ l, z l) hyb
      simp only [Pi.add_apply,Finset.sum_add_distrib,chip,Finset.sum_ite_eq',
        Finset.mem_univ,↓reduceIte] at hh
      omega
    rw [← hxb,← hyb]
    exact (chips_add (ih b b' hb hb') (chip i)).trans (chip_transport b' i j)

/-- Positive run lengths of the same total are connected by adjacent spare-slot transfers. -/
theorem positive_runs_connected (r s : Fin q → ℕ)
    (hr : ∀ i, 1 ≤ r i) (hs : ∀ i, 1 ≤ s i) (ht : (∑ i, r i) = ∑ i, s i) :
    Relation.ReflTransGen ChipStep (fun i => r i-1) (fun i => s i-1) := by
  have he (a : Fin q → ℕ) (ha : ∀ i, 1 ≤ a i) :
      (∑ i, (a i-1)) + q = ∑ i, a i := by
    calc
      _ = ∑ i : Fin q, ((a i-1)+1) := by simp [Finset.sum_add_distrib]
      _ = _ := Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (ha i)
  have h1 := he r hr
  have h2 := he s hs
  exact chips_connected _ _ _ rfl (by omega)
end Chambers.R243Sol
