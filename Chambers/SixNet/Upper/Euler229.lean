import Chambers.SixNet.Upper.Orbit221o

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

namespace Chambers.R229s
open Classical
open Equiv Equiv.Perm
variable {α V : Type*} [Fintype α] [DecidableEq α]

/-- Exchanging successors of two different cycles joins them. -/
theorem swap_joins (f : Equiv.Perm α) (a b : α) (hab : ¬ f.SameCycle a b) :
    let g := f * Equiv.swap a b
    g.SameCycle a b ∧ ∀ x y, f.SameCycle x y → g.SameCycle x y := by
  classical
  let g := f * Equiv.swap a b
  have hne : a ≠ b := fun h => hab (h.sameCycle f)
  have hga : g a = f b := by simp [g]
  have hgb : g b = f a := by simp [g]
  have hstep (x : α) (ha : x ≠ a) (hb : x ≠ b) : g x = f x := by
    simp [g, Equiv.swap_apply_of_ne_of_ne ha hb]
  have hfirst : g.SameCycle a (f b) := by
    rw [← hga]
    exact (Equiv.Perm.SameCycle.rfl).apply_right
  have hiter : ∀ m, g.SameCycle a ((f : α → α)^[m+1] b) := by
    intro m
    induction m with
    | zero => simpa using hfirst
    | succ m ih =>
      let x := (f : α → α)^[m+1] b
      have hxa : x ≠ a := by
        intro h
        apply hab
        have hx : f.SameCycle b x := by
          exact ⟨((m+1 : ℕ) : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
        rw [h] at hx
        exact hx.symm
      by_cases hxb : x = b
      · rw [Function.iterate_succ_apply' (f := (f : α → α))]
        change g.SameCycle a (f x)
        rw [hxb]
        exact hfirst
      · have hgx : g.SameCycle a (g x) := ih.apply_right
        rw [hstep x hxa hxb] at hgx
        simpa only [x, Function.iterate_succ_apply'] using hgx
  have hp : 0 < Function.minimalPeriod (f : α → α) b :=
    Function.minimalPeriod_pos_of_mem_periodicPts (f.injective.mem_periodicPts b)
  have hjoin : g.SameCycle a b := by
    have hh := hiter (Function.minimalPeriod (f : α → α) b - 1)
    rw [Nat.sub_add_cancel hp, Function.iterate_minimalPeriod] at hh
    exact hh
  have hedge (x : α) : g.SameCycle x (f x) := by
    by_cases hxa : x = a
    · subst x
      rw [← hgb]
      exact hjoin.apply_right
    by_cases hxb : x = b
    · subst x
      rw [← hga]
      exact hjoin.symm.apply_right
    rw [← hstep x hxa hxb]
    exact (Equiv.Perm.SameCycle.rfl).apply_right
  refine ⟨hjoin, ?_⟩
  intro x y hxy
  obtain ⟨m, hm⟩ := hxy.exists_nat_pow_eq
  rw [← hm, Equiv.Perm.coe_pow]
  clear hm
  induction m with
  | zero => exact Equiv.Perm.SameCycle.rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hedge _)

/-- Matching incoming darts to outgoing darts gives a successor permutation. -/
theorem matching_successor (src dst : α → V) [DecidableEq V]
    (hbal : ∀ v, (Finset.univ.filter fun i => src i = v).card =
      (Finset.univ.filter fun i => dst i = v).card) :
    ∃ f : Equiv.Perm α, ∀ i, src (f i) = dst i := by
  classical
  have he (v : V) : Nonempty ({i // dst i = v} ≃ {i // src i = v}) := by
    apply Fintype.card_eq.mp
    simpa only [Fintype.card_subtype, Finset.card_filter] using (hbal v).symm
  let e (v : V) := Classical.choice (he v)
  let f : Equiv.Perm α :=
    (Equiv.sigmaFiberEquiv dst).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv src))
  exact ⟨f, fun i => (e (dst i) ⟨i, rfl⟩).property⟩

/-- Connected balanced directed dart occurrences have one compatible cycle. -/
theorem connected_successor (src dst : α → V) [DecidableEq V] (seed : α)
    (hbal : ∀ v, (Finset.univ.filter fun i => src i = v).card =
      (Finset.univ.filter fun i => dst i = v).card)
    (hconn : ∀ i j, Relation.EqvGen (fun a b => dst a = src b) i j) :
    ∃ f : Equiv.Perm α, (∀ i, src (f i) = dst i) ∧ ∀ i, f.SameCycle seed i := by
  classical
  obtain ⟨f₀, hf₀⟩ := matching_successor src dst hbal
  let S : Finset (Equiv.Perm α) := Finset.univ.filter fun f => ∀ i, src (f i) = dst i
  have hS : S.Nonempty := ⟨f₀, by simpa [S] using hf₀⟩
  let mass (f : Equiv.Perm α) := (Finset.univ.filter fun i => f.SameCycle seed i).card
  obtain ⟨f, hfS, hmax⟩ := S.exists_max_image mass hS
  have hf : ∀ i, src (f i) = dst i := (Finset.mem_filter.mp hfS).2
  have sameDst : ∀ a b, dst a = dst b → (f.SameCycle seed a ↔ f.SameCycle seed b) := by
    intro a b hd
    suffices imp : ∀ a b, dst a = dst b → f.SameCycle seed a → f.SameCycle seed b from
      ⟨imp a b hd, imp b a hd.symm⟩
    intro a b hd ha
    by_contra hb
    have hab : ¬ f.SameCycle a b := fun h => hb (ha.trans h)
    let g := f * Equiv.swap a b
    obtain ⟨hjoin, hkeep⟩ := swap_joins f a b hab
    have hg : ∀ i, src (g i) = dst i := by
      intro i
      by_cases hia : i = a
      · subst i; simpa [g, hf, hd]
      by_cases hib : i = b
      · subst i; simpa [g, hf, hd]
      · simpa [g, Equiv.swap_apply_of_ne_of_ne hia hib] using hf i
    have hgS : g ∈ S := by simpa [S] using hg
    have hsub : (Finset.univ.filter fun i => f.SameCycle seed i) ⊂
        (Finset.univ.filter fun i => g.SameCycle seed i) := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨?_, ?_⟩
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkeep _ _ (Finset.mem_filter.mp hi).2⟩
      · intro heq
        have hbg : g.SameCycle seed b := (hkeep _ _ ha).trans hjoin
        have hmem : b ∈ Finset.univ.filter fun i => g.SameCycle seed i := by simp [hbg]
        rw [← heq] at hmem
        exact hb (Finset.mem_filter.mp hmem).2
    have hlt := Finset.card_lt_card hsub
    have hle := hmax g hgS
    change (Finset.univ.filter fun i => g.SameCycle seed i).card ≤
      (Finset.univ.filter fun i => f.SameCycle seed i).card at hle
    omega
  have rel : ∀ i j, dst i = src j → (f.SameCycle seed i ↔ f.SameCycle seed j) := by
    intro i j hij
    have he : dst i = dst (f.symm j) := by rw [← hf (f.symm j), f.apply_symm_apply]; exact hij
    exact (sameDst i (f.symm j) he).trans Equiv.Perm.sameCycle_symm_apply_right
  refine ⟨f, hf, fun i => ?_⟩
  have h := hconn seed i
  have hh : f.SameCycle seed seed ↔ f.SameCycle seed i := by
    exact Relation.EqvGen.rec (motive := fun a b _ => f.SameCycle seed a ↔ f.SameCycle seed b)
      (fun a b h => rel a b h) (fun _ => Iff.rfl)
      (fun _ _ _ ih => ih.symm) (fun _ _ _ _ _ ih₁ ih₂ => ih₁.trans ih₂) h
  exact hh.mp Equiv.Perm.SameCycle.rfl

/-- One compatible successor cycle enumerates all dart occurrences as a cyclic row. -/
theorem row_of_successor {n : ℕ} (N : Net n) (src dst : α → Fin n) (seed : α)
    (he : ∀ i, (src i, dst i) ∈ dirEdges N.faces)
    (f : Equiv.Perm α) (hf : ∀ i, src (f i) = dst i)
    (hcycle : ∀ i, f.SameCycle seed i) :
    ∃ (c : ℕ) (r : Fin c → Fin n) (e : Fin c ≃ α),
      0 < c ∧ N.IsRow r ∧ (∀ i, r i ≠ r (next i)) ∧
      (∀ i, r i = src (e i) ∧ r (next i) = dst (e i)) ∧
      Net.rowLen r = Fintype.card α ∧
      Net.walkChain r = fun p => ∑ i, edgeVec (src i) (dst i) p := by
  let c := Function.minimalPeriod (f : α → α) seed
  have hc : 0 < c := Function.minimalPeriod_pos_of_mem_periodicPts (f.injective.mem_periodicPts seed)
  let T : Fin c → α := fun i => (f : α → α)^[i.val] seed
  have hnext : ∀ i, T (next i) = f (T i) := by
    intro i
    change (f : α → α)^[(i.val+1)%c] seed = f ((f : α → α)^[i.val] seed)
    by_cases hi : i.val+1 < c
    · rw [Nat.mod_eq_of_lt hi, Function.iterate_succ_apply']
    · have hi' : i.val+1 = c := by omega
      rw [hi', Nat.mod_self, ← Function.iterate_succ_apply' (f := (f : α → α)), show i.val.succ = c by omega]
      exact (Function.iterate_minimalPeriod (f := (f : α → α)) (x := seed)).symm
  have hinj : Function.Injective T := fun i j h =>
    Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt h)
  have hsur : Function.Surjective T := by
    intro a
    obtain ⟨m, hm⟩ := (hcycle a).exists_nat_pow_eq
    refine ⟨⟨m % c, Nat.mod_lt _ hc⟩, ?_⟩
    change (f : α → α)^[m%c] seed = a
    rw [Function.iterate_mod_minimalPeriod_eq]
    exact (congrFun (Equiv.Perm.coe_pow f m) seed).symm.trans hm
  let e := Equiv.ofBijective T ⟨hinj, hsur⟩
  let r : Fin c → Fin n := fun i => src (T i)
  have hp : ∀ i, r i = src (e i) ∧ r (next i) = dst (e i) := by
    intro i
    exact ⟨rfl, by change src (T (next i)) = dst (T i); rw [hnext, hf]⟩
  have hmov : ∀ i, r i ≠ r (next i) := by
    intro i
    rw [(hp i).1, (hp i).2]
    intro h
    exact N.not_mem_dirEdges_self _ (h ▸ he (e i))
  refine ⟨c, r, e, hc, fun i => Or.inr ?_, hmov, hp, ?_, ?_⟩
  · rw [(hp i).1, (hp i).2]; exact he _
  · have hcard := Fintype.card_congr e
    simpa [Net.rowLen, hmov] using hcard
  · funext p
    change (∑ i, edgeVec (r i) (r (next i)) p) = _
    have heq : ∀ i, edgeVec (r i) (r (next i)) p = edgeVec (src (e i)) (dst (e i)) p :=
      fun i => by rw [(hp i).1, (hp i).2]
    simp_rw [heq]
    exact e.sum_comp (fun i => edgeVec (src i) (dst i) p)

/-- Euler row for finite balanced connected directed dart occurrences. -/
theorem euler_row {n : ℕ} (N : Net n) (src dst : α → Fin n) (seed : α)
    (he : ∀ i, (src i, dst i) ∈ dirEdges N.faces)
    (hbal : ∀ v, (Finset.univ.filter fun i => src i = v).card =
      (Finset.univ.filter fun i => dst i = v).card)
    (hconn : ∀ i j, Relation.EqvGen (fun a b => dst a = src b) i j) :
    ∃ (c : ℕ) (r : Fin c → Fin n) (e : Fin c ≃ α),
      0 < c ∧ N.IsRow r ∧ (∀ i, r i ≠ r (next i)) ∧
      (∀ i, r i = src (e i) ∧ r (next i) = dst (e i)) ∧
      Net.rowLen r = Fintype.card α ∧
      Net.walkChain r = fun p => ∑ i, edgeVec (src i) (dst i) p := by
  obtain ⟨f, hf, hcycle⟩ := connected_successor src dst seed hbal hconn
  exact row_of_successor N src dst seed he f hf hcycle
end Chambers.R229s
