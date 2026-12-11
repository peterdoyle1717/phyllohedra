import Chambers.SixNet.Upper.Fan231s
import Chambers.SixNet.Upper.Pair231s
import Chambers.SixNet.Upper.Tour231o

namespace Chambers.R232s
open Classical R205 R206 R229s R230s R231s
variable {n c d : ℕ} {N : Net n}

theorem cycle_one_exception {α : Type*} (s : Fin c → α)
    (E : α → α → Prop) (hE : Equivalence E) (j : Fin c)
    (h : ∀ i, i ≠ j → E (s i) (s (next i))) : E (s j) (s (next j)) := by
  classical
  let q : Fin c → ℤ := fun i => if E (s j) (s i) then 1 else 0
  have hz : ∑ i, (q i - q (next i)) = 0 := by
    rw [Finset.sum_sub_distrib,SixNetLower.sum_next,sub_self]
  have hzero : ∀ i, i ≠ j → q i - q (next i) = 0 := by
    intro i hi
    have he : E (s j) (s i) ↔ E (s j) (s (next i)) :=
      ⟨fun hv => hE.trans hv (h i hi), fun hv => hE.trans hv (hE.symm (h i hi))⟩
    simp only [q, he, sub_self]
  rw [Finset.sum_eq_single j (fun i _ hi => hzero i hi) (by simp)] at hz
  by_contra hn
  simp [q, hE.refl, hn] at hz

theorem set_balanced_of_current (D : Finset (Fin n × Fin n)) (F : Finset (Tri n))
    (hcur : ∀ a b, (if (a,b) ∈ D then (1 : ℤ) else 0) -
      (if (b,a) ∈ D then 1 else 0) =
      ∑ f ∈ N.faces.toFinset, (if f ∈ F then (1 : ℤ) else 0) * f.bdry (a,b)) (v : Fin n) :
    (Finset.univ.filter fun e : {p // p ∈ D} => e.val.1 = v).card =
      (Finset.univ.filter fun e : {p // p ∈ D} => e.val.2 = v).card := by
  have hz : (∑ b : Fin n, ((if (v,b) ∈ D then (1 : ℤ) else 0) -
      (if (b,v) ∈ D then 1 else 0))) = 0 := by
    simp_rw [hcur]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,bdry_sum_at,mul_zero]
    simp
  rw [Finset.sum_sub_distrib,Finset.sum_boole,Finset.sum_boole] at hz
  rw [source_card,target_card]
  omega

theorem darts_connected_of_reach (D : Finset (Fin n × Fin n))
    (hbal : ∀ v, (Finset.univ.filter fun e : {p // p ∈ D} => e.val.1 = v).card =
      (Finset.univ.filter fun e : {p // p ∈ D} => e.val.2 = v).card)
    (hconn : ∀ e ∈ D, ∀ e' ∈ D,
      Relation.ReflTransGen (fun a b => (a,b) ∈ D ∨ (b,a) ∈ D) e.1 e'.1)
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
  have walk : ∀ v, Relation.ReflTransGen (fun a b => (a,b) ∈ D ∨ (b,a) ∈ D)
      seed.val.1 v → ∀ e : A, (e.val.1 = v ∨ e.val.2 = v) → E seed e := by
    intro v hv
    induction hv with
    | refl => intro e he; exact touch seed e _ (Or.inl rfl) he
    | @tail b v _ hb ih =>
      intro e he
      rcases hb with hb | hb
      · let a : A := ⟨_,hb⟩
        exact Relation.EqvGen.trans _ _ _ (ih a (Or.inl rfl))
          (touch a e _ (Or.inr rfl) he)
      · let a : A := ⟨_,hb⟩
        exact Relation.EqvGen.trans _ _ _ (ih a (Or.inr rfl))
          (touch a e _ (Or.inl rfl) he)
  exact walk _ (hconn _ seed.property _ target.property) target (Or.inl rfl)

theorem realize_dart_set (D : Finset (Fin n × Fin n)) (F : Finset (Tri n))
    (hF : ∀ f ∈ F, f ∈ N.faces) (seed : {p // p ∈ D})
    (he : ∀ e ∈ D, e ∈ dirEdges N.faces)
    (hcur : ∀ a b, (if (a,b) ∈ D then (1 : ℤ) else 0) -
      (if (b,a) ∈ D then 1 else 0) =
      ∑ f ∈ N.faces.toFinset, (if f ∈ F then (1 : ℤ) else 0) * f.bdry (a,b))
    (hconn : ∀ e ∈ D, ∀ e' ∈ D,
      Relation.ReflTransGen (fun a b => (a,b) ∈ D ∨ (b,a) ∈ D) e.1 e'.1) :
    ∃ (d : ℕ) (s : Fin d → Fin n), R229o.PairRow N s F ∧
      (∀ a b, Net.SuppEdge s a b ↔ (a,b) ∈ D ∨ (b,a) ∈ D) ∧ Net.rowLen s = D.card := by
  have hbal := set_balanced_of_current D F hcur
  obtain ⟨d,s,e,_,hs,hm,hp,hlen,hchain⟩ := euler_row N
    (fun e : {p // p ∈ D} => e.val.1) (fun e => e.val.2) seed
    (fun e => he _ e.property) hbal (darts_connected_of_reach D hbal hconn)
  have hpair : ∀ i, (s i,s (next i))=(e i).val := fun i => Prod.ext (hp i).1 (hp i).2
  have hex : ∀ a b, (∃ i, s i = a ∧ s (next i) = b) ↔ (a,b) ∈ D := by
    intro a b
    constructor
    · rintro ⟨i,hi,hj⟩
      have heq : (e i).val = (a,b) := (hpair i).symm.trans (Prod.ext hi hj)
      exact heq ▸ (e i).property
    · intro h
      exact ⟨e.symm ⟨_,h⟩, Prod.mk.inj ((hpair _).trans
        (congrArg Subtype.val (e.apply_symm_apply _)))⟩
  refine ⟨d,s,⟨hs,hm,hF,?_,?_⟩,?_,by simpa using hlen⟩
  · intro ab
    obtain ⟨a,b⟩ := ab
    rw [hchain]
    exact (hcur a b).symm.trans (dart_set_current D a b).symm
  · intro i j hi hj
    exact e.injective (Subtype.ext ((hpair i).symm.trans ((Prod.ext hi hj).trans (hpair j))))
  · intro a b
    constructor
    · rintro ⟨i,_,h | h⟩
      · exact Or.inl ((hex a b).mp ⟨i,h⟩)
      · exact Or.inr ((hex b a).mp ⟨i,h⟩)
    · intro h
      rcases h with h | h
      · obtain ⟨i,hi⟩ := (hex a b).mpr h
        exact ⟨i,hm i,Or.inl hi⟩
      · obtain ⟨i,hi⟩ := (hex b a).mpr h
        exact ⟨i,hm i,Or.inr hi⟩

end Chambers.R232s
