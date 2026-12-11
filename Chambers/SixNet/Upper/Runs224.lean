import Chambers.SixNet.Upper.Inside224

namespace Chambers.R224
open PC Classical
variable {n c d : ℕ} {N : Net n}

/-- Runs of inside faces beginning after an outside face have unique starts and indices,
including a coincidence at their first outside endpoint. -/
theorem inside_run_compare (F : Finset (Tri n)) (v x y : Fin n)
    (hex : (v,x) ∈ dirEdges N.faces) (hey : (v,y) ∈ dirEdges N.faces)
    (houtx : N.faceOf x v ∉ F) (houty : N.faceOf y v ∉ F)
    (k l a b : ℕ) (hk : k < (linkOf N.faces v).length) (hl : l < (linkOf N.faces v).length)
    (hxF : ∀ t < k, N.faceOf v ((N.succAt v)^[t] x) ∈ F)
    (hyF : ∀ t < l, N.faceOf v ((N.succAt v)^[t] y) ∈ F)
    (ha : a ≤ k) (hb : b ≤ l)
    (hz : (N.succAt v)^[a] x = (N.succAt v)^[b] y) : x=y ∧ a=b := by
  let D := (linkOf N.faces v).length
  have step (x y : Fin n) (hex : (v,x) ∈ dirEdges N.faces) (hey : (v,y) ∈ dirEdges N.faces)
      (hout : N.faceOf x v ∉ F) (a b l : ℕ) (haD : a ≤ D) (hab : a < b) (hbl : b ≤ l)
      (hyF : ∀ t < l, N.faceOf v ((N.succAt v)^[t] y) ∈ F)
      (hz : (N.succAt v)^[a] x = (N.succAt v)^[b] y) : False := by
    have hstart : x = (N.succAt v)^[b-a] y := by
      calc
        x = (N.succAt v)^[D] x := (R206.link_period hex).symm
        _ = (N.succAt v)^[D-a] ((N.succAt v)^[a] x) := by
          rw [← Function.iterate_add_apply,Nat.sub_add_cancel haD]
        _ = (N.succAt v)^[D-a] ((N.succAt v)^[b] y) := by rw [hz]
        _ = (N.succAt v)^[b-a] y := by
          rw [← Function.iterate_add_apply,show D-a+b=(b-a)+D by omega,
            Function.iterate_add_apply,R206.link_period hey]
    have hp := hyF (b-a-1) (by omega)
    have hrot := N.faceOf_succAt (R182.iterate_neighbour hey (b-a-1))
    have heq : N.succAt v ((N.succAt v)^[b-a-1] y) = x := by
      rw [← Function.iterate_succ_apply' (N.succAt v) (b-a-1) y,
        show (b-a-1).succ=b-a by omega]
      exact hstart.symm
    rw [heq] at hrot
    exact hout (hrot.symm ▸ hp)
  have hab : a=b := by
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim (step x y hex hey houtx a b l (by omega) h hb hyF hz)
    · exact h
    · exact False.elim (step y x hey hex houty b a k (by omega) h ha hxF hz.symm)
  refine ⟨R206.iterate_inj hex hey (k := a) (le_trans ha (Nat.le_of_lt hk)) (by simpa only [← hab] using hz),hab⟩

/-- The chosen incoming endpoint map is a permutation, and the inside corner occurrences are disjoint. -/
theorem first_inside_permutation (r : Fin c → Fin n) (F : Finset (Tri n)) (s : Fin d → Fin n)
    (hr : N.IsRow r) (hC : R203.ContourData N r F) (hA : R205.ActualContour N r F s) :
    ∃ (k : Fin d → ℕ) (σ : Equiv.Perm (Fin d)),
      (∀ i, k i < (linkOf N.faces (s i)).length) ∧
      (∀ i t, t < k i → N.faceOf (s i) ((N.succAt (s i))^[t] (s (next i))) ∈ F) ∧
      (∀ i, N.faceOf (s i) ((N.succAt (s i))^[k i] (s (next i))) ∉ F) ∧
      (∀ i, s (σ i) = s i) ∧
      (∀ i, (N.succAt (s i))^[k i] (s (next i)) = s (R223.prev (σ i))) ∧
      ∀ i j a b, a < k i → b < k j → s i = s j →
        (N.succAt (s i))^[a] (s (next i)) = (N.succAt (s j))^[b] (s (next j)) → i=j ∧ a=b := by
  obtain ⟨k,τ,hk,hmem,hout,hlabel,hend⟩ := first_inside_runs r F s hr hC hA
  have he (i : Fin d) := R205.suppEdge_dir hr (R205.dart_of_count hA.1 i).1
  have hright (i : Fin d) := (R205.dart_of_count hA.1 i).2
  have hcompare (i j : Fin d) (a b : ℕ) (ha : a ≤ k i) (hb : b ≤ k j) (hv : s i = s j)
      (hz : (N.succAt (s i))^[a] (s (next i)) = (N.succAt (s j))^[b] (s (next j))) :
      i=j ∧ a=b := by
    have hj : (s i,s (next j)) ∈ dirEdges N.faces := by rw [hv]; exact he j
    have hjout : N.faceOf (s (next j)) (s i) ∉ F := by rw [hv]; exact hright j
    have hkj : k j < (linkOf N.faces (s i)).length := by rw [hv]; exact hk j
    have hjF : ∀ t < k j, N.faceOf (s i) ((N.succAt (s i))^[t] (s (next j))) ∈ F := by
      rw [hv]
      exact hmem j
    have hhz : (N.succAt (s i))^[a] (s (next i)) = (N.succAt (s i))^[b] (s (next j)) := by
      simpa only [hv] using hz
    obtain ⟨hxy,hab⟩ := inside_run_compare F (s i) _ _ (he i) hj (hright i) hjout
      (k i) (k j) a b (hk i) hkj (hmem i) hjF ha hb hhz
    exact ⟨R222.actual_pair_injective r F s hA (Prod.ext hv hxy),hab⟩
  have hτinj : Function.Injective τ := by
    intro i j hij
    have hv : s i = s j := (hlabel i).symm.trans ((congrArg s hij).trans (hlabel j))
    have hz := (hend i).trans ((congrArg (fun l => s (R223.prev l)) hij).trans (hend j).symm)
    exact (hcompare i j (k i) (k j) le_rfl le_rfl hv hz).1
  let σ := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτinj)
  exact ⟨k,σ,hk,hmem,hout,hlabel,hend,fun i j a b ha hb hv hz =>
    hcompare i j a b (Nat.le_of_lt ha) (Nat.le_of_lt hb) hv hz⟩

end Chambers.R224
