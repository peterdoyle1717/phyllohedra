import Chambers.Examples.Sweeps
import Chambers.SixNet.Upper.Leaf194
import Chambers.SixNet.Upper.Simple194
import Chambers.SixNet.Upper.Simple194o

namespace Chambers.R196
open EdgeSweep
variable {n c : ℕ} {N : Net n}

/-- Equal chains and equal visited sets give exactly the same winding buckets. -/
theorem balanced_of_chain_image {d : ℕ} (R : Fin c → Fin n) (S : Fin d → Fin n)
    (hr : N.IsRow S) (hc : Net.walkChain S = Net.walkChain R)
    (hi : Finset.univ.image S = Finset.univ.image R) (hb : N.Balanced R) :
    N.Balanced S := by
  classical
  obtain ⟨_, Q, hQ, hbal⟩ := hb
  refine ⟨hr, Q, ?_, fun l => ?_⟩
  · intro e
    rw [hQ e, ← hc]
  · have he : N.levelSet S Q l = N.levelSet R Q l := by
      ext v
      have hv : (∀ j, S j ≠ v) ↔ (∀ j, R j ≠ v) := by
        have h := Finset.ext_iff.mp hi v
        simpa using not_congr h
      simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and, hv]
    rw [he]
    exact hbal l

/-- Delete slot zero when the first two slots agree. Chain, moving length,
visited image and balance are retained, with one fewer slot. -/
theorem delete_first_pause {m : ℕ} (hm : 0 < m) (R : Fin (m+1) → Fin n)
    (hp : R 0 = R ⟨1, by omega⟩) (hb : N.Balanced R) :
    let S : Fin m → Fin n := fun i => R i.succ
    Net.walkChain S = Net.walkChain R ∧ Net.rowLen S = Net.rowLen R ∧
    Finset.univ.image S = Finset.univ.image R ∧ N.Balanced S := by
  classical
  dsimp only
  let S : Fin m → Fin n := fun i => R i.succ
  have hn : ∀ i : Fin m, R (next i).succ = R (next i.succ) := by
    intro i
    by_cases hl : i.val+1 < m
    · congr 1
      apply Fin.ext
      change (i.val+1)%m+1=(i.val+1+1)%(m+1)
      rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt (by omega)]
    · have he : i.val+1=m := by omega
      have h1 : (next i).succ = ⟨1, by omega⟩ := by
        apply Fin.ext
        change (i.val+1)%m+1=1
        rw [he, Nat.mod_self]
      have h2 : next i.succ = 0 := by
        apply Fin.ext
        change (i.val+1+1)%(m+1)=0
        rw [he, Nat.mod_self]
      rw [h1,h2]
      exact hp.symm
  have hch : Net.walkChain S = Net.walkChain R := by
    funext e
    simp only [Net.walkChain, Fin.sum_univ_succ]
    have h0 : next (0 : Fin (m+1)) = ⟨1, by omega⟩ := by
      apply Fin.ext
      change 1 % (m+1)=1
      exact Nat.mod_eq_of_lt (by omega)
    rw [h0, ← hp, R179.edgeVec_self, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    change edgeVec (R i.succ) (R (next i).succ) e = _
    rw [hn]
  have him : Finset.univ.image S = Finset.univ.image R := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i.succ, hi⟩
    · rintro ⟨i, hi⟩
      refine Fin.cases ?_ (fun j hj => ⟨j,hj⟩) i hi
      intro h0
      exact ⟨⟨0,hm⟩, hp.symm.trans h0⟩
  have hlen : Net.rowLen S = Net.rowLen R := by
    have hcount : ∀ {d : ℕ} (T : Fin d → Fin n), Net.rowLen T =
        ∑ i, if T i ≠ T (next i) then 1 else 0 := by
      intro d T
      simp only [Finset.sum_boole]; rfl
    rw [hcount S, hcount R, Fin.sum_univ_succ]
    have h0 : R 0 = R (next 0) := by
      rw [show next (0 : Fin (m+1)) = ⟨1,by omega⟩ from Fin.ext (show 1 % (m+1)=1 from Nat.mod_eq_of_lt (by omega))]
      exact hp
    rw [if_neg (not_not.mpr h0), zero_add]
    apply Finset.sum_congr rfl
    intro i _
    change (if R i.succ ≠ R (next i).succ then 1 else 0) = _
    rw [hn]
  have hr : N.IsRow S := by
    intro i
    change N.Near (R i.succ) (R (next i).succ)
    rw [hn]
    exact hb.1 i.succ
  exact ⟨hch, hlen, him, balanced_of_chain_image R S hr hch him hb⟩

/-- Cyclically rotating a row preserves chain, moving length and image. -/
theorem rotate_row (R : Fin c → Fin n) (j : Fin c) :
    let S : Fin c → Fin n := fun i => R (slotAdd j i.val)
    Net.walkChain S = Net.walkChain R ∧ Net.rowLen S = Net.rowLen R ∧
    Finset.univ.image S = Finset.univ.image R ∧ (N.IsRow R → N.IsRow S) := by
  classical
  dsimp only
  let e : Fin c → Fin c := fun i => slotAdd j i.val
  have he : Function.Bijective e := by
    have hinj : Function.Injective e := fun i k hik => Fin.ext (EdgeSweep.scL_slotAdd_inj i.isLt k.isLt hik)
    exact ⟨hinj, Finite.surjective_of_injective hinj⟩
  have hn : ∀ i, e (next i) = next (e i) := by
    intro i
    apply Fin.ext
    change (j.val+(i.val+1)%c)%c=((j.val+i.val)%c+1)%c
    simp only [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  have hch : Net.walkChain (R ∘ e) = Net.walkChain R := by
    funext a
    simp only [Net.walkChain, Function.comp_apply, hn]
    exact he.sum_comp (fun i => edgeVec (R i) (R (next i)) a)
  have hl : Net.rowLen (R ∘ e) = Net.rowLen R := by
    have hsum : ∀ T : Fin c → Fin n, Net.rowLen T =
        ∑ i, if T i ≠ T (next i) then 1 else 0 := fun T => by simp only [Finset.sum_boole]; rfl
    rw [hsum,hsum]
    simp only [Function.comp_apply,hn]
    exact he.sum_comp (fun i => if R i ≠ R (next i) then 1 else 0)
  have hi : Finset.univ.image (R ∘ e) = Finset.univ.image R := by
    ext v
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
    exact ⟨fun ⟨i,h⟩ => ⟨e i,h⟩, fun ⟨k,h⟩ => by obtain ⟨i,rfl⟩ := he.2 k; exact ⟨i,h⟩⟩
  exact ⟨hch,hl,hi,fun hr i => by
    change N.Near (R (e i)) (R (e (next i)))
    rw [hn]
    exact hr (e i)⟩

/-- Every balanced row has a pause-free representative with exactly the same
chain, visited set and moving length, at no greater slot count. -/
theorem moving_representative (R : Fin c → Fin n) (hb : N.Balanced R) :
    ∃ d, ∃ S : Fin d → Fin n, d ≤ c ∧ N.Balanced S ∧
      Net.walkChain S = Net.walkChain R ∧ Net.rowLen S = Net.rowLen R ∧
      Finset.univ.image S = Finset.univ.image R ∧ ∀ i, S i ≠ S (next i) := by
  classical
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases hm : ∀ i, R i ≠ R (next i)
    · exact ⟨c,R,le_rfl,hb,rfl,rfl,rfl,hm⟩
    push Not at hm
    obtain ⟨j,hj⟩ := hm
    have hc2 : 2 ≤ c := (R180.balanced_two_le_rowLen hb).trans (SixNetLower.rowLen_le R)
    obtain ⟨m,rfl⟩ : ∃ m, c=m+1 := ⟨c-1,by omega⟩
    let T : Fin (m+1) → Fin n := fun i => R (slotAdd j i.val)
    obtain ⟨hch,hl,him,hr⟩ := rotate_row (N := N) R j
    have hT : N.Balanced T := balanced_of_chain_image R T (hr hb.1) hch him hb
    have hp : T 0 = T ⟨1,by omega⟩ := by
      change R (slotAdd j 0)=R (slotAdd j 1)
      simpa only [slotAdd_zero] using hj
    obtain ⟨hch',hl',him',hb'⟩ := delete_first_pause (by omega : 0<m) T hp hT
    obtain ⟨d,S,hd,hS,hC,hL,hI,hM⟩ := ih m (by omega) (fun i => T i.succ) hb'
    exact ⟨d,S,by omega,hS,hC.trans (hch'.trans hch),hL.trans (hl'.trans hl),
      hI.trans (him'.trans him),hM⟩

end Chambers.R196
