import Chambers.SixNet.Upper.Support232s

namespace Chambers.R232s
open Classical R205 R206 R229s R230s R231s
variable {n c : ℕ} {N : Net n}

theorem fan_iterate_inj (x y : Fin n) (he : (x,y) ∈ dirEdges N.faces) :
    Set.InjOn (fun j => (N.succAt x)^[j] y) (Set.Iio (linkOf N.faces x).length) := by
  have ho := orbit_spec (N.linkSupport_nodup x) (N.mem_linkSupport_iff.mpr he)
    (fun z hz => N.succAt_mem_linkSupport hz)
    (fun z hz u hu => N.exists_iterate_of_reflTransGen ((N.link x).2 z hz u hu))
  simpa only [linkSupport,List.length_map] using ho.2.1

theorem pushFan_subset_faces (x y : Fin n) (k : ℕ) (he : (x,y) ∈ dirEdges N.faces) :
    pushFan N x y k ⊆ N.faces.toFinset := by
  intro f hf
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
  exact List.mem_toFinset.mpr (N.faceOf_spec (R182.iterate_neighbour he j)).1

theorem pushFan_boundary (x y : Fin n) (k : ℕ) (he : (x,y) ∈ dirEdges N.faces)
    (hk : k < (linkOf N.faces x).length) (e : Fin n × Fin n) :
    (∑ f ∈ N.faces.toFinset, (if f ∈ pushFan N x y k then (1 : ℤ) else 0) * f.bdry e) =
      edgeVec x y e + (∑ j ∈ Finset.range k,
        edgeVec ((N.succAt x)^[j] y) ((N.succAt x)^[j+1] y) e) -
      edgeVec x ((N.succAt x)^[k] y) e := by
  have hsum : (∑ f ∈ N.faces.toFinset,
      (if f ∈ pushFan N x y k then (1 : ℤ) else 0) * f.bdry e) =
      ∑ f ∈ pushFan N x y k, f.bdry e := by
    rw [← Finset.sum_subset (pushFan_subset_faces x y k he)]
    · apply Finset.sum_congr rfl
      intro f hf
      simp [hf]
    · intro f _ hf
      simp [hf]
  rw [hsum,pushFan,Finset.sum_image]
  · have hb : ∀ j, (N.faceOf x ((N.succAt x)^[j] y)).bdry e =
        edgeVec x ((N.succAt x)^[j] y) e +
        edgeVec ((N.succAt x)^[j] y) ((N.succAt x)^[j+1] y) e -
        edgeVec x ((N.succAt x)^[j+1] y) e := by
      intro j
      rw [R229o.bdry_faceOf (R182.iterate_neighbour he j)]
      simp only [← Function.iterate_succ_apply' (f := N.succAt x),Nat.succ_eq_add_one]
      rw [SixNetLower.edgeVec_swap ((N.succAt x)^[j+1] y) x]
      ring
    simp_rw [hb]
    have ht : ∀ k, (∑ j ∈ Finset.range k,
        (edgeVec x ((N.succAt x)^[j] y) e +
        edgeVec ((N.succAt x)^[j] y) ((N.succAt x)^[j+1] y) e -
        edgeVec x ((N.succAt x)^[j+1] y) e)) =
        edgeVec x y e + (∑ j ∈ Finset.range k,
        edgeVec ((N.succAt x)^[j] y) ((N.succAt x)^[j+1] y) e) -
        edgeVec x ((N.succAt x)^[k] y) e := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ,ih,Finset.sum_range_succ]; ring
    exact ht k
  · intro i hi j hj hij
    change N.faceOf x ((N.succAt x)^[i] y) = N.faceOf x ((N.succAt x)^[j] y) at hij
    have h1 := N.faceOf_spec (R182.iterate_neighbour he i)
    have h2 := N.faceOf_spec (R182.iterate_neighbour he j)
    have h2' : (x,(N.succAt x)^[j] y) ∈ (N.faceOf x ((N.succAt x)^[i] y)).dirEdges := by
      rw [hij]
      exact h2.2
    have heq : (N.succAt x)^[i] y = (N.succAt x)^[j] y :=
      R229o.out_unique (N.distinct _ h1.1) h1.2 h2'
    apply fan_iterate_inj x y he _ _ heq
    · exact lt_trans (Finset.mem_range.mp hi) hk
    · exact lt_trans (Finset.mem_range.mp hj) hk

theorem pushEdges_symm (r : Fin c → Fin n) (F : Finset (Tri n)) (x y : Fin n) (k : ℕ) :
    ∀ a b, (a,b) ∈ pushEdges N r F x y k ↔ (b,a) ∈ pushEdges N r F x y k := by
  intro a b
  simp only [pushEdges,Finset.mem_filter,Finset.mem_univ,true_and,Prod.mk.injEq]
  have h := R185.supp_symm r a b
  constructor <;> intro hh
  · rcases hh with h' | ⟨i,hi,h' | h'⟩
    · left; tauto
    · right; exact ⟨i,hi,Or.inr ⟨h'.2,h'.1⟩⟩
    · right; exact ⟨i,hi,Or.inl ⟨h'.2,h'.1⟩⟩
  · rcases hh with h' | ⟨i,hi,h' | h'⟩
    · left; tauto
    · right; exact ⟨i,hi,Or.inr ⟨h'.2,h'.1⟩⟩
    · right; exact ⟨i,hi,Or.inl ⟨h'.2,h'.1⟩⟩

theorem pushEdges_dir (r : Fin c → Fin n) (hr : N.IsRow r) (F : Finset (Tri n))
    (x y : Fin n) (k : ℕ) (hxy : Net.SuppEdge r x y) :
    ∀ e ∈ pushEdges N r F x y k, e ∈ dirEdges N.faces := by
  intro e he
  rcases (Finset.mem_filter.mp he).2 with h | ⟨i,_,rfl | rfl⟩
  · exact suppEdge_dir hr h.1
  · simpa only [Function.iterate_succ_apply'] using
      R229o.succAt_edge (R182.iterate_neighbour (suppEdge_dir hr hxy) i)
  · have hh : ((N.succAt x)^[i] y,(N.succAt x)^[i+1] y) ∈ dirEdges N.faces := by
      simpa only [Function.iterate_succ_apply'] using
        R229o.succAt_edge (R182.iterate_neighbour (suppEdge_dir hr hxy) i)
    exact N.dirEdges_symm _ hh

end Chambers.R232s
