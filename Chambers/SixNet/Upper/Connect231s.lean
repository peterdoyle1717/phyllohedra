import Chambers.SixNet.Upper.PairDarts231s

namespace Chambers.R231s
open Classical R205 R206 R229s R230s
variable {n c : ℕ}

/-- A balanced dart set with the support of a cyclic row is incidence connected.
No prescribed corner order is claimed or needed for this Euler assembly. -/
theorem darts_connected_of_row (r : Fin c → Fin n) (D : Finset (Fin n × Fin n))
    (hcover : ∀ a b, (a,b) ∈ D ∨ (b,a) ∈ D ↔ Net.SuppEdge r a b)
    (hbal : ∀ v, (Finset.univ.filter fun e : {p // p ∈ D} => e.val.1 = v).card =
      (Finset.univ.filter fun e : {p // p ∈ D} => e.val.2 = v).card)
    (seed target : {p // p ∈ D}) :
    Relation.EqvGen (fun a b : {p // p ∈ D} => a.val.2 = b.val.1) seed target := by
  let A := {p // p ∈ D}
  let E := fun a b : A => Relation.EqvGen (fun a b : A => a.val.2 = b.val.1) a b
  obtain ⟨p,hp⟩ := matching_successor (fun e : A => e.val.1) (fun e => e.val.2) hbal
  have touch : ∀ i j : A, ∀ v, (i.val.1 = v ∨ i.val.2 = v) →
      (j.val.1 = v ∨ j.val.2 = v) → E i j := by
    intro i j v hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · have hpre : (p.symm i).val.2 = i.val.1 := by
        simpa only [p.apply_symm_apply] using (hp (p.symm i)).symm
      exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hpre))
        (Relation.EqvGen.rel _ _ (hpre.trans (hi.trans hj.symm)))
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (hj.trans hi.symm))
    · exact Relation.EqvGen.rel _ _ (hi.trans hj.symm)
    · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (hp i).symm)
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ((hj.trans hi.symm).trans (hp i).symm)))
  have hsub : ∀ e : A, Net.SuppEdge r e.val.1 e.val.2 :=
    fun e => (hcover _ _).mp (Or.inl e.property)
  obtain ⟨j0,hj0⟩ : ∃ j, r j = seed.val.1 := by
    obtain ⟨j,-,h | h⟩ := hsub seed
    · exact ⟨j,h.1⟩
    · exact ⟨next j,h.2⟩
  have go : ∀ m, ∀ e : A,
      (e.val.1 = r (next^[m] j0) ∨ e.val.2 = r (next^[m] j0)) → E seed e := by
    intro m
    induction m with
    | zero => intro e he; exact touch seed e _ (Or.inl hj0.symm) he
    | succ m ih =>
      intro e he
      rw [Function.iterate_succ_apply'] at he
      by_cases hvw : r (next^[m] j0) = r (next (next^[m] j0))
      · exact ih e (by simpa only [hvw] using he)
      have hs : Net.SuppEdge r (r (next^[m] j0)) (r (next (next^[m] j0))) :=
        ⟨next^[m] j0,hvw,Or.inl ⟨rfl,rfl⟩⟩
      rcases (hcover _ _).mpr hs with h | h
      · let a : A := ⟨_,h⟩
        exact Relation.EqvGen.trans _ _ _ (ih a (Or.inl rfl))
          (touch a e _ (Or.inr rfl) he)
      · let a : A := ⟨_,h⟩
        exact Relation.EqvGen.trans _ _ _ (ih a (Or.inr rfl))
          (touch a e _ (Or.inl rfl) he)
  obtain ⟨j,hj⟩ : ∃ j, r j = target.val.1 := by
    obtain ⟨j,-,h | h⟩ := hsub target
    · exact ⟨j,h.1⟩
    · exact ⟨next j,h.2⟩
  obtain ⟨m,hm⟩ := R194.next_reaches j0 j
  exact go m target (Or.inl (by rw [hm,hj]))

end Chambers.R231s
