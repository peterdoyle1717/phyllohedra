import Chambers.SixNet.Upper.Contour205
import Chambers.SixNet.Upper.Proof205

namespace Chambers.R206
open PC R205 Classical
variable {n c : ℕ} {N : Net n}

/-- A frontier edge of the chosen faces must be in the row support, by its nonzero winding jump. -/
theorem frontier_supported (R : Fin c → Fin n) (F : Finset (Tri n))
    (hw : N.IsWinding R (fun f => if f ∈ F then 1 else 0))
    {a b : Fin n} (he : (a,b) ∈ dirEdges N.faces)
    (hl : N.faceOf a b ∈ F) (hr : N.faceOf b a ∉ F) : Net.SuppEdge R a b := by
  by_contra hs
  have h := R180.winding_differences hw he
  rw [if_pos hl,if_neg hr,R184.chain_zero_of_not_support R a b hs] at h
  norm_num at h

/-- The finite find? in contourSucc returns precisely any supplied first positive support hit. -/
theorem contourSucc_eq_of_first (R : Fin c → Fin n) (a b : Fin n) (k : ℕ)
    (hk : 0 < k) (hL : k ≤ (linkOf N.faces b).length)
    (hs : Net.SuppEdge R b ((N.succAt b)^[k] a))
    (hskip : ∀ j, 0 < j → j < k → ¬Net.SuppEdge R b ((N.succAt b)^[j] a)) :
    contourSucc N R a b = (N.succAt b)^[k] a := by
  have hf : (List.range' 1 (linkOf N.faces b).length).find?
      (fun j => decide (Net.SuppEdge R b ((N.succAt b)^[j] a))) = some k := by
    apply List.find?_range'_eq_some.mpr
    refine ⟨by simpa using hs,by simp only [List.mem_range'_1]; omega,?_⟩
    intro j hj hjk
    simpa using hskip j (by omega) hjk
  simp only [contourSucc,hf,Option.map_some,Option.getD_some]

/-- For a boundary dart, the first forward support hit is also the first hit on the
support together with every oriented edge of a chosen face. This identifies the
support-only formula with the complex-edge formula, without a global orbit assumption. -/
theorem forward_rules_agree (R : Fin c → Fin n) (F : Finset (Tri n))
    (hrow : N.IsRow R) (hC : R203.ContourData N R F)
    (a b : Fin n) (hd : ContourDart N R F a b) :
    ∃ k : ℕ, 0 < k ∧ k ≤ (linkOf N.faces b).length ∧
      contourSucc N R a b = (N.succAt b)^[k] a ∧
      ContourDart N R F b ((N.succAt b)^[k] a) ∧
      ∀ j, 0 < j → j < k →
        ¬(Net.SuppEdge R b ((N.succAt b)^[j] a) ∨
          ∃ f ∈ F, (b,(N.succAt b)^[j] a) ∈ f.dirEdges) := by
  let E : Finset (Fin n × Fin n) := Finset.univ.filter fun e =>
    Net.SuppEdge R e.1 e.2 ∨ ∃ f ∈ F, e ∈ f.dirEdges
  have hE : ∀ x y, (x,y) ∈ E ↔
      Net.SuppEdge R x y ∨ ∃ f ∈ F, (x,y) ∈ f.dirEdges := by simp [E]
  have hFE : ∀ f ∈ F, ∀ e ∈ f.dirEdges, e ∈ E := by
    intro f hf e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨f,hf,he⟩⟩
  have he := N.dirEdges_symm _ (suppEdge_dir hrow hd.1)
  have hbE : (b,a) ∈ E := (hE b a).mpr (Or.inl ((R185.supp_symm R a b).mp hd.1))
  obtain ⟨k,hk,hL,hkE,hout,hskip⟩ := R205.boundary_forward_successor F E hFE a b he hbE hd.2
  have hkS : Net.SuppEdge R b ((N.succAt b)^[k] a) := by
    rcases (hE _ _).mp hkE with h | ⟨f,hf,hef⟩
    · exact h
    · have hface : N.faceOf b ((N.succAt b)^[k] a) = f :=
        N.faceOf_eq_of_mem (hC.1 f hf) hef
      exact frontier_supported R F hC.2.2.1 (R182.iterate_neighbour he k) (hface ▸ hf) hout
  have hskipS : ∀ j, 0 < j → j < k → ¬Net.SuppEdge R b ((N.succAt b)^[j] a) := by
    intro j hj hjk hs
    exact hskip j hj hjk ((hE _ _).mpr (Or.inl hs))
  exact ⟨k,hk,hL,contourSucc_eq_of_first R a b k hk hL hkS hskipS,
    ⟨hkS,hout⟩,fun j hj hjk h => hskip j hj hjk ((hE _ _).mpr h)⟩

/-- An injective enumeration of precisely the boundary darts has DartCounts.
No successor order is inferred from this enumeration alone. -/
theorem dartCounts_of_enumeration {d : ℕ} (R : Fin c → Fin n) (F : Finset (Tri n))
    (S : Fin d → Fin n) (hm : ∀ i,S i≠S (next i))
    (hi : Function.Injective (fun i => (S i,S (next i))))
    (hc : ∀ a b, ContourDart N R F a b ↔ ∃ i,(S i,S (next i))=(a,b)) :
    DartCounts N R F S := by
  refine ⟨hm,fun a b => ?_⟩
  by_cases h : ContourDart N R F a b
  · obtain ⟨i,hie⟩ := (hc a b).mp h
    have hs : (Finset.univ.filter fun j => S j=a ∧ S (next j)=b)={i} := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨fun hj => hi ((Prod.ext hj.1 hj.2).trans hie.symm),
        fun hj => by subst j; exact Prod.mk.inj hie⟩
    rw [hs,Finset.card_singleton,if_pos h]
  · rw [if_neg h]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    exact h ((hc a b).mpr ⟨i,Prod.ext (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2⟩)

/-- A periodic cyclic scan has injective first return on any selected set.
The two positive return times may differ; no earlier selected point is skipped. -/
theorem first_return_injective {α : Type*} (f : α → α) (P : α → Prop)
    (D : ℕ) (a b : α) (ha : P a) (hb : P b)
    (hpa : f^[D] a=a) (hpb : f^[D] b=b)
    (k l : ℕ) (hk : 0<k) (hl : 0<l) (hkD : k≤D) (hlD : l≤D)
    (hka : ∀ j,0<j → j<k → ¬P (f^[j] a))
    (hlb : ∀ j,0<j → j<l → ¬P (f^[j] b))
    (heq : f^[k] a=f^[l] b) : a=b := by
  have step : ∀ (a b : α) (k l : ℕ), P b → f^[D] a=a → f^[D] b=b →
      0<k → k≤D → k≤l →
      (∀ j,0<j → j<l → ¬P (f^[j] b)) →
      f^[k] a=f^[l] b → P a → a=b := by
    intro a b k l _ hpa hpb hk hkD hkl hskip heq ha
    have h : a=f^[l-k] b := by
      calc a = f^[D] a := hpa.symm
           _ = f^[D-k] (f^[k] a) := by rw [← Function.iterate_add_apply]; congr 1; omega
           _ = f^[D-k] (f^[l] b) := congrArg (f^[D-k]) heq
           _ = f^[l-k] b := by
             rw [← Function.iterate_add_apply,show D-k+l=(l-k)+D by omega,
               Function.iterate_add_apply,hpb]
    by_cases he : k=l
    · simpa [he] using h
    · exact False.elim (hskip (l-k) (by omega) (by omega) (h ▸ ha))
  rcases le_total k l with h | h
  · exact step a b k l hb hpa hpb hk hkD h hlb heq ha
  · exact (step b a l k ha hpb hpa hl hlD h hka heq.symm hb).symm

end Chambers.R206
