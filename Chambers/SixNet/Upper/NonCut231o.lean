import Chambers.SixNet.Upper.Targets230o

/-! Round 231, Opus seat: `TwoNonCut` (Targets230o, 12b), PROVED. A finite set, connected under a symmetric
relation, with at least two elements, has two elements each of whose removal leaves it connected: one from Mathlib's
leaf of a spanning tree, the second by induction on the size. -/

namespace Chambers.R231o
open Classical

section Generic
variable {α : Type*} (R : α → α → Prop)

/-- Connectivity of a finite set under `R`, in the shape of `R229s.ConnectedItems`. -/
def ConnR (I : Finset α) : Prop :=
  I.Nonempty ∧ ∀ i ∈ I, ∀ j ∈ I, Relation.ReflTransGen (fun a b => a ∈ I ∧ b ∈ I ∧ R a b) i j

/-- The graph of `R` on the elements of `I`. -/
def graphOn (hR : Symmetric R) (I : Finset α) : SimpleGraph I where
  Adj a b := a ≠ b ∧ R a.1 b.1
  symm := fun _ _ h => ⟨h.1.symm, hR h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {R}

theorem reach_of_rtg (hR : Symmetric R) {I : Finset α} {i j : α}
    (h : Relation.ReflTransGen (fun a b => a ∈ I ∧ b ∈ I ∧ R a b) i j) (hi : i ∈ I) :
    ∀ hj : j ∈ I, (graphOn R hR I).Reachable ⟨i, hi⟩ ⟨j, hj⟩ := by
  induction h with
  | refl => intro _; exact SimpleGraph.Reachable.refl _
  | tail _ hbc ih =>
    intro hc
    refine (ih hbc.1).trans ?_
    by_cases e : (⟨_, hbc.1⟩ : I) = ⟨_, hc⟩
    · rw [e]
    · exact SimpleGraph.Adj.reachable ⟨e, hbc.2.2⟩

theorem exists_cross {β : Type*} {Q : β → β → Prop} {P : β → Prop} {x y : β}
    (h : Relation.ReflTransGen Q x y) (hx : P x) (hy : ¬ P y) : ∃ a b, Q a b ∧ P a ∧ ¬ P b := by
  induction h with
  | refl => exact absurd hx hy
  | @tail b c _ hbc ih =>
    by_cases hb : P b
    · exact ⟨b, c, hbc, hb, hy⟩
    · exact ih hb

/-- One non-cut element (Mathlib: a leaf of a spanning tree). -/
theorem exists_noncut (hR : Symmetric R) {I : Finset α} (hI : ConnR R I) (h2 : 2 ≤ I.card) :
    ∃ v ∈ I, ConnR R (I.erase v) := by
  let G := graphOn R hR I
  haveI : Nonempty I := ⟨⟨_, hI.1.choose_spec⟩⟩
  haveI : Nontrivial I := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_coe]; omega
  have hG : G.Connected := by
    refine SimpleGraph.Connected.mk fun x y => ?_
    exact reach_of_rtg hR (hI.2 x.1 x.2 y.1 y.2) x.2 y.2
  obtain ⟨v, hv⟩ := hG.exists_connected_induce_compl_singleton_of_finite_nontrivial
  refine ⟨v.1, v.2, ?_, ?_⟩
  · rw [← Finset.card_pos, Finset.card_erase_of_mem v.2]; omega
  · intro i hi j hj
    have hi' := Finset.mem_of_mem_erase hi
    have hj' := Finset.mem_of_mem_erase hj
    have hiv : (⟨i, hi'⟩ : I) ∈ ({v}ᶜ : Set I) := by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro e; exact Finset.ne_of_mem_erase hi (congrArg Subtype.val e)
    have hjv : (⟨j, hj'⟩ : I) ∈ ({v}ᶜ : Set I) := by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro e; exact Finset.ne_of_mem_erase hj (congrArg Subtype.val e)
    have hr := hv.preconnected ⟨_, hiv⟩ ⟨_, hjv⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    refine Relation.ReflTransGen.lift (fun x : ({v}ᶜ : Set I) => x.1.1) ?_ hr
    intro x y hxy
    have hx : x.1.1 ≠ v.1 := fun e => x.2 (Subtype.ext e)
    have hy : y.1.1 ≠ v.1 := fun e => y.2 (Subtype.ext e)
    exact ⟨Finset.mem_erase.mpr ⟨hx, x.1.2⟩, Finset.mem_erase.mpr ⟨hy, y.1.2⟩, hxy.2⟩

theorem connR_symm (hR : Symmetric R) {I : Finset α} {i j : α}
    (h : Relation.ReflTransGen (fun a b => a ∈ I ∧ b ∈ I ∧ R a b) i j) :
    Relation.ReflTransGen (fun a b => a ∈ I ∧ b ∈ I ∧ R a b) j i :=
  Relation.ReflTransGen.symmetric (fun _ _ h => ⟨h.2.1, h.1, hR h.2.2⟩) h

theorem connR_pair {v w : α} (hvw : v ≠ w) : ConnR R (({v, w} : Finset α).erase v) ∧ ConnR R (({v, w} : Finset α).erase w) := by
  have e1 : ({v, w} : Finset α).erase v = {w} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨h1, h2 | h2⟩; exact absurd h2 h1; exact h2
    · rintro rfl; exact ⟨hvw.symm, Or.inr rfl⟩
  have e2 : ({v, w} : Finset α).erase w = {v} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨h1, h2 | h2⟩; exact h2; exact absurd h2 h1
    · rintro rfl; exact ⟨hvw, Or.inl rfl⟩
  rw [e1, e2]
  refine ⟨⟨⟨w, by simp⟩, fun i hi j hj => ?_⟩, ⟨⟨v, by simp⟩, fun i hi j hj => ?_⟩⟩ <;>
  · rw [Finset.mem_singleton] at hi hj; subst hi; subst hj; exact .refl

/-- PROVED: two non-cut elements. -/
theorem two_noncut (hR : Symmetric R) :
    ∀ k (I : Finset α), I.card = k → ConnR R I → 2 ≤ k →
      ∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ ConnR R (I.erase a) ∧ ConnR R (I.erase b) := by
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro I hk hI h2
    obtain ⟨v, hv, hcv⟩ := exists_noncut hR hI (by omega)
    have hk' : (I.erase v).card = k := by rw [Finset.card_erase_of_mem hv]; omega
    -- a neighbour `u` of `v` off `v`
    obtain ⟨w, hw⟩ := hcv.1
    obtain ⟨p, u, hpu, hp, hu⟩ := exists_cross (P := fun x => x ≠ v)
      (hI.2 w (Finset.mem_of_mem_erase hw) v hv) (Finset.ne_of_mem_erase hw) (fun h => h rfl)
    simp only [not_not] at hu
    rw [hu] at hpu
    have hpI' : p ∈ I.erase v := Finset.mem_erase.mpr ⟨hp, hpu.1⟩
    have hRvp : R v p := hR hpu.2.2
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · -- `I = {v, p}`
      have hI2 : I = {v, p} := by
        have hsub : ({v, p} : Finset α) ⊆ I := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exact hv; exact hpu.1
        have hc : ({v, p} : Finset α).card = 2 := Finset.card_pair (Ne.symm hp)
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have := connR_pair (R := R) (Ne.symm hp)
      rw [← hI2] at this
      exact ⟨v, hv, p, hpu.1, Ne.symm hp, this⟩
    · obtain ⟨a, ha, b, hb, hab, hca, hcb⟩ := ih (I.erase v) hk' hcv hk2
      -- one of `a`, `b` is not `p`; it stays non-cut in `I`
      have key : ∀ a ∈ I.erase v, a ≠ p → ConnR R ((I.erase v).erase a) → ConnR R (I.erase a) := by
        intro a ha hap hca
        have hav : a ≠ v := Finset.ne_of_mem_erase ha
        have hpa : p ∈ I.erase a := Finset.mem_erase.mpr ⟨Ne.symm hap, hpu.1⟩
        have hpa' : p ∈ (I.erase v).erase a := Finset.mem_erase.mpr ⟨Ne.symm hap, hpI'⟩
        have hsub : (I.erase v).erase a ⊆ I.erase a := fun x hx =>
          Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx,
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)⟩
        have toP : ∀ x ∈ I.erase a, Relation.ReflTransGen (fun a' b' => a' ∈ I.erase a ∧ b' ∈ I.erase a ∧ R a' b')
            x p := by
          intro x hx
          by_cases hxv : x = v
          · subst hxv; exact .single ⟨hx, hpa, hRvp⟩
          · have hx' : x ∈ (I.erase v).erase a :=
              Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx,
                Finset.mem_erase.mpr ⟨hxv, Finset.mem_of_mem_erase hx⟩⟩
            exact Relation.ReflTransGen.mono (fun _ _ h => ⟨hsub h.1, hsub h.2.1, h.2.2⟩)
              (hca.2 x hx' p hpa')
        exact ⟨⟨p, hpa⟩, fun x hx y hy => (toP x hx).trans (connR_symm hR (toP y hy))⟩
      have hvI : ∀ x ∈ I.erase v, x ∈ I := fun x hx => Finset.mem_of_mem_erase hx
      by_cases hap : a = p
      · have hbp : b ≠ p := fun e => hab (hap.trans e.symm)
        exact ⟨v, hv, b, hvI b hb, Ne.symm (Finset.ne_of_mem_erase hb), hcv, key b hb hbp hcb⟩
      · exact ⟨v, hv, a, hvI a ha, Ne.symm (Finset.ne_of_mem_erase ha), hcv, key a ha hap hca⟩

end Generic

/-- PROVED: 12b. -/
theorem twoNonCut (n : ℕ) : R230o.TwoNonCut n := by
  intro c r I hI h2
  have hR : Symmetric fun a b : R229s.Item n => (R229s.itemBoundary r a ∩ R229s.itemBoundary r b).Nonempty :=
    fun a b h => by simpa only [Finset.inter_comm] using h
  obtain ⟨a, ha, b, hb, hab, h1, h3⟩ := two_noncut hR I.card I rfl hI h2
  exact ⟨a, ha, b, hb, hab, by convert h1, by convert h3⟩

end Chambers.R231o
