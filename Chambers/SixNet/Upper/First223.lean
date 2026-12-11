import Chambers.SixNet.Upper.Glue207
import Chambers.SixNet.Upper.Length208
import Chambers.SixNet.Upper.List206
import Mathlib.Data.List.ChainOfFn
import Mathlib.Topology.LocallyFinite
import Chambers.SixNet.Upper.Orbit220
import Chambers.SixNet.Upper.Orbit221o
import Chambers.SixNet.Upper.Outside222
import Chambers.SixNet.Upper.Proof206
import Chambers.SixNet.Upper.Winding209

namespace Chambers.R223
open PC Classical
variable {n c d : ℕ} {N : Net n}

/-- Previous material slot; labels are never used to identify slots. -/
def prev {d : ℕ} (i : Fin d) : Fin d := Fin.rev (next (Fin.rev i))

theorem next_prev (i : Fin d) : next (prev i) = i := by
  simpa [prev] using R205.next_rev_next (Fin.rev i)

theorem prev_next (i : Fin d) : prev (next i) = i := by
  unfold prev
  rw [R205.next_rev_next, Fin.rev_rev]

/-- Interior labels are counted once, and need only one incident side face. -/
noncomputable def sideInterior (s : Fin d → Fin n) (G : Finset (Tri n)) : Finset (Fin n) :=
  Finset.univ.filter fun v => (∀ i, s i ≠ v) ∧ ∃ f ∈ G, v ∈ f.verts

noncomputable def sideMass (N : Net n) (s : Fin d → Fin n) (G : Finset (Tri n)) : ℤ :=
  ∑ v ∈ sideInterior s G, N.deficit v

/-- All cycles, including singleton cycles. -/
noncomputable def cycleParts (σ : Equiv.Perm (Fin d)) : Finset (Finset (Fin d)) :=
  Finset.univ.image fun i => Finset.univ.filter fun j => ∃ m : ℕ, (σ : Fin d → Fin d)^[m] i = j

/-- A sector is indexed by its outgoing spoke; its endpoint is the incoming
spoke at σ i. Corner occurrences, including indices zero, are retained. -/
structure SectorState (N : Net n) {d : ℕ} (s : Fin d → Fin n) (G : Finset (Tri n)) where
  nonempty : 0 < d
  row : N.IsRow s
  moving : ∀ i, s i ≠ s (next i)
  faces : G ⊆ N.faces.toFinset
  sigma : Equiv.Perm (Fin d)
  sameLabel : ∀ i, s (sigma i) = s i
  k : Fin d → ℕ
  bound : ∀ i, k i ≤ (linkOf N.faces (s i)).length
  endpoint : ∀ i, (N.succAt (s i))^[k i] (s (next i)) = s (prev (sigma i))
  winding : N.IsWinding s (fun f => if f ∈ G then 1 else 0)
  cornerMem : ∀ (i : Fin d) j, j < k i →
    N.faceOf (s i) ((N.succAt (s i))^[j] (s (next i))) ∈ G
  cornerAtlas : ∀ v z, (v,z) ∈ dirEdges N.faces → (∃ i, s i = v) → N.faceOf v z ∈ G →
    ∃! p : Σ i : Fin d, Fin (k i), s p.1 = v ∧ (N.succAt v)^[p.2.val] (s (next p.1)) = z
  positiveOut : ∀ i, 0 < k i → N.faceOf (s i) (s (next i)) ∈ G
  positiveEnd : ∀ i, 0 < k i ↔ 0 < k (sigma.symm (next i))
  wireClosed : ∀ i, k i = 0 → k (prev (sigma i)) = 0
  wireInvolution : ∀ i, k i = 0 → prev (sigma (prev (sigma i))) = i
  budget : sideMass N s G ≤ 6
  gaussBonnet : sideMass N s G + 6 * ((cycleParts sigma).card : ℤ) -
    3 * (d : ℤ) - ∑ i, (k i : ℤ) = 6

/-- For a two-valued winding, one incident side face forces a full side star. -/
theorem sideInterior_eq_bucket (s : Fin d → Fin n) (G : Finset (Tri n))
    (hG : G ⊆ N.faces.toFinset)
    (hW : N.IsWinding s (fun f => if f ∈ G then 1 else 0)) :
    sideInterior s G = N.levelSet s (fun f => if f ∈ G then 1 else 0) 1 := by
  ext v
  simp only [sideInterior, Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hoff, f, hf, hvf⟩
    obtain ⟨l, hl, -⟩ := R180.winding_vertex_level hW v hoff
    have hall := (Finset.mem_filter.mp hl).2.2
    have hlf := hall f (List.mem_toFinset.mp (hG hf)) hvf
    have hl1 : l = 1 := by simpa [hf] using hlf.symm
    exact ⟨hoff, fun g hg hvg => by simpa [hl1] using hall g hg hvg⟩
  · rintro ⟨hoff, hall⟩
    obtain ⟨f, hf, hvf⟩ := N.exists_face_of_vertex v
    have hfg : f ∈ G := by
      have hh := hall f hf hvf
      split_ifs at hh with h
      · exact h
      · norm_num at hh
    exact ⟨hoff, f, hfg, hvf⟩

/-- The initial inside budget uses exactly the transferred winding-one bucket. -/
theorem first_inside_mass (r : Fin c → Fin n) (F : Finset (Tri n)) (s : Fin d → Fin n)
    (hb : N.Balanced r) (hC : R203.ContourData N r F) (hA : R205.ActualContour N r F s) :
    sideMass N s F ≤ 6 := by
  obtain ⟨_, _, _, _, hCs, _, hbal⟩ :=
    R205.dartCounts_facts hb.1 (R205.exists_move_of_balanced hb) hC hA.1
  unfold sideMass
  rw [sideInterior_eq_bucket s F (fun f hf => List.mem_toFinset.mpr (hC.1 f hf)) hCs.2.2.1]
  exact ((R180.balanced_iff_given_winding hCs.2.2.1).mp (hbal hb)).2 1

/-- Reversing the row reverses its ordered edge chain, also with pauses. -/
theorem walkChain_rev (s : Fin d → Fin n) :
    Net.walkChain (s ∘ Fin.rev) = -Net.walkChain s := by
  funext e
  change (∑ i, edgeVec (s (Fin.rev i)) (s (Fin.rev (next i))) e) = -(∑ i, edgeVec (s i) (s (next i)) e)
  calc
    _ = ∑ i, -edgeVec (s (Fin.rev (next i))) (s (next (Fin.rev (next i)))) e := by
      apply Finset.sum_congr rfl
      intro i _
      rw [R205.next_rev_next, R179.edgeVec_swap]
    _ = ∑ i, -edgeVec (s i) (s (next i)) e :=
      Equiv.sum_comp (Equiv.ofBijective _ R205.bij_rev_next)
        (fun i => -edgeVec (s i) (s (next i)) e)
    _ = _ := by rw [Finset.sum_neg_distrib]

/-- The complement is a positive winding on the reversed material row. -/
theorem winding_complement_rev (s : Fin d → Fin n) (F : Finset (Tri n))
    (hs : N.IsRow s) (hW : N.IsWinding s (fun f => if f ∈ F then 1 else 0)) :
    N.IsWinding (s ∘ Fin.rev) (fun f => if f ∈ N.faces.toFinset \ F then 1 else 0) := by
  apply R180.winding_of_differences (R205.isRow_rev hs)
  intro a b he
  have hw := R180.winding_differences hW he
  have h1 : N.faceOf a b ∈ N.faces.toFinset := List.mem_toFinset.mpr (N.faceOf_spec he).1
  have h2 : N.faceOf b a ∈ N.faces.toFinset := List.mem_toFinset.mpr (N.faceOf_spec (N.dirEdges_symm _ he)).1
  rw [walkChain_rev]
  change _ = -Net.walkChain s (a,b)
  by_cases ha : N.faceOf a b ∈ F <;> by_cases hb : N.faceOf b a ∈ F <;>
    simp [h1,h2,ha,hb] at hw ⊢ <;> omega

/-- The outside budget in the exact sideInterior convention of the state. -/
theorem first_outside_mass (r : Fin c → Fin n) (F : Finset (Tri n)) (s : Fin d → Fin n)
    (hb : N.Balanced r) (hC : R203.ContourData N r F) (hA : R205.ActualContour N r F s) :
    sideMass N (s ∘ Fin.rev) (N.faces.toFinset \ F) ≤ 6 := by
  have he : sideInterior (s ∘ Fin.rev) (N.faces.toFinset \ F) =
      Finset.univ.filter (fun v => (∀ i,s i ≠ v) ∧ ∀ f ∈ N.faces,v ∈ f.verts → f ∉ F) := by
    ext v
    simp only [sideInterior, Finset.mem_filter, Finset.mem_univ, true_and]
    have hoff : (∀ i, (s ∘ Fin.rev) i ≠ v) ↔ ∀ i, s i ≠ v := by
      constructor
      · intro h i; simpa using h (Fin.rev i)
      · intro h i; exact h (Fin.rev i)
    rw [hoff]
    apply and_congr_right
    intro hv
    obtain ⟨_, _, _, _, hCs, _, _⟩ :=
      R205.dartCounts_facts hb.1 (R205.exists_move_of_balanced hb) hC hA.1
    obtain ⟨l, hl, -⟩ := R180.winding_vertex_level hCs.2.2.1 v hv
    have hall := (Finset.mem_filter.mp hl).2.2
    constructor
    · rintro ⟨f, hf, hvf⟩
      obtain ⟨hfN, hfF⟩ := Finset.mem_sdiff.mp hf
      have hlf := hall f (List.mem_toFinset.mp hfN) hvf
      have hl0 : l = 0 := by simpa [hfF] using hlf.symm
      intro g hg hvg hgF
      have hh := hall g hg hvg
      simp [hgF,hl0] at hh
    · intro h
      obtain ⟨f,hf,hvf⟩ := N.exists_face_of_vertex v
      exact ⟨f,Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hf,h f hf hvf⟩,hvf⟩
  unfold sideMass
  rw [he]
  exact R222.outside_interior_mass r F s hb hC hA

/-- The frozen exterior atlas, reindexed onto the reversed row itself.
The sector at t i runs from t(next i) to t(prev i), so σ is identity. -/
theorem first_outside_atlas (r : Fin c → Fin n) (F : Finset (Tri n)) (s : Fin d → Fin n)
    (hr : N.IsRow r) (hC : R203.ContourData N r F) (hA : R205.ActualContour N r F s) :
    let t := s ∘ Fin.rev
    ∃ k : Fin d → ℕ,
      (∀ i, 0 < k i ∧ k i ≤ (linkOf N.faces (t i)).length) ∧
      (∀ i, (N.succAt (t i))^[k i] (t (next i)) = t (prev i)) ∧
      (∀ v z, (v,z) ∈ dirEdges N.faces → (∃ i,t i=v) → N.faceOf v z ∉ F →
        ∃! p : Σ i : Fin d, Fin (k i), t p.1=v ∧ (N.succAt v)^[p.2.val] (t (next p.1))=z) ∧
      (∀ (p : Σ i : Fin d, Fin (k i)),
        N.faceOf (t p.1) ((N.succAt (t p.1))^[p.2.val] (t (next p.1))) ∉ F) := by
  dsimp only
  obtain ⟨K,hK,hend,hcover,hmem⟩ := R222.outside_copy_atlas r F s hr hC hA
  let e : Fin d ≃ Fin d := Equiv.ofBijective (fun i => Fin.rev (next i)) R205.bij_rev_next
  have he (i : Fin d) : next (e i) = Fin.rev i := R205.next_rev_next i
  let E := Equiv.sigmaCongrLeft (β := fun i => Fin (K i)) e
  refine ⟨fun i => K (e i), ?_, ?_, ?_, ?_⟩
  · intro i; simpa only [he] using hK (e i)
  · intro i
    have hh := hend (e i)
    rw [he] at hh
    simpa only [Function.comp_apply, prev, Fin.rev_rev] using hh.symm
  · intro v z hv ⟨i,hi⟩ hout
    have h := hcover v z hv ⟨e i, by simpa only [he] using hi⟩ hout
    apply (E.existsUnique_congr (fun p => ?_)).mpr h
    change (s (Fin.rev p.1)=v ∧ (N.succAt v)^[p.2.val] (s (Fin.rev (next p.1)))=z) ↔
      (s (next (e p.1))=v ∧ (N.succAt v)^[p.2.val] (s (e p.1))=z)
    rw [he]; rfl
  · intro p
    have hh := hmem (E p)
    change N.faceOf (s (next (e p.1)))
      ((N.succAt (s (next (e p.1))))^[p.2.val] (s (e p.1))) ∉ F at hh
    simpa only [he,Function.comp_apply] using hh

/-- Successor cancellation on actual link spokes. -/
theorem succ_spoke_injective {v x y : Fin n} (hx : (v,x) ∈ dirEdges N.faces)
    (hy : (v,y) ∈ dirEdges N.faces) (h : N.succAt v x = N.succAt v y) : x=y := by
  apply R222.face_spoke_injective v x y hx hy
  calc
    N.faceOf v x = N.faceOf (N.succAt v x) v := (N.faceOf_succAt hx).symm
    _ = N.faceOf (N.succAt v y) v := by rw [h]
    _ = N.faceOf v y := N.faceOf_succAt hy

end Chambers.R223
