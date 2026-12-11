import Chambers.SixNet.Upper.PushLedger231s

namespace Chambers.R231s
open Classical R205 R206 R229s R230s
variable {n c d : ℕ} {N : Net n}

/-- The consecutive faces swept off x, in the supplied link order. -/
noncomputable def pushFan (N : Net n) (x y : Fin n) (k : ℕ) : Finset (Tri n) :=
  (Finset.range k).image fun i => N.faceOf x ((N.succAt x)^[i] y)

/-- The paper push's symmetric support: remove a radial edge exactly when
its outside face is X, and include the opposite fan path, keeping existing edges. -/
noncomputable def pushEdges (N : Net n) (r : Fin c → Fin n) (F : Finset (Tri n))
    (x y : Fin n) (k : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e =>
    (Net.SuppEdge r e.1 e.2 ∧
      ¬ (((e=(x,y) ∨ e=(y,x)) ∧ N.faceOf y x ∉ F) ∨
        ((e=(x,(N.succAt x)^[k] y) ∨ e=((N.succAt x)^[k] y,x)) ∧
          N.faceOf x ((N.succAt x)^[k] y) ∉ F))) ∨
    ∃ i < k, e=(((N.succAt x)^[i] y),((N.succAt x)^[i+1] y)) ∨
      e=(((N.succAt x)^[i+1] y),((N.succAt x)^[i] y))

/-- The remaining finite graph construction for the push. Connectivity
of the displayed new support is an input, exactly as in 386(b)(4). -/
def FanPushRealization (N : Net n) : Prop :=
  ∀ {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)), R229o.PairRow N r F →
  ∀ x y : Fin n, Net.SuppEdge r x y → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    k < (linkOf N.faces x).length → Net.SuppEdge r x ((N.succAt x)^[k] y) →
    (∀ j, 0 < j → j < k → ¬ Net.SuppEdge r x ((N.succAt x)^[j] y)) →
    pushFan N x y k ⊆ F →
    (∃ z, Net.SuppEdge r x z ∧ z ≠ y ∧ z ≠ (N.succAt x)^[k] y) →
    (∀ e ∈ pushEdges N r F x y k, ∀ e' ∈ pushEdges N r F x y k,
      Relation.ReflTransGen (fun a b => (a,b) ∈ pushEdges N r F x y k) e.1 e'.1) →
    ∃ (d : ℕ) (s : Fin d → Fin n), R229o.PairRow N s (F \ pushFan N x y k) ∧
      (∀ a b, Net.SuppEdge s a b ↔ (a,b) ∈ pushEdges N r F x y k) ∧
      Net.rowLen s ≤ Net.rowLen r

/-- Both endpoints of a support edge are visited. -/
theorem support_endpoints (s : Fin d → Fin n) {a b : Fin n} (h : Net.SuppEdge s a b) :
    (∃ i, s i = a) ∧ (∃ i, s i = b) := by
  obtain ⟨i,-,h | h⟩ := h
  · exact ⟨⟨i,h.1⟩,⟨next i,h.2⟩⟩
  · exact ⟨⟨next i,h.2⟩,⟨i,h.1⟩⟩

/-- The unremoved third spoke keeps the fan centre. -/
theorem push_keeps_centre (r : Fin c → Fin n) (s : Fin d → Fin n) (F : Finset (Tri n))
    (x y : Fin n) (k : ℕ)
    (hkeep : ∃ z, Net.SuppEdge r x z ∧ z ≠ y ∧ z ≠ (N.succAt x)^[k] y)
    (hsup : ∀ a b, Net.SuppEdge s a b ↔ (a,b) ∈ pushEdges N r F x y k) :
    ∃ i, s i = x := by
  obtain ⟨z,hz,hzy,hzt⟩ := hkeep
  have hne : x ≠ z := by
    obtain ⟨i,hi,h | h⟩ := hz
    · exact fun he => hi (h.1.trans (he.trans h.2.symm))
    · exact fun he => hi (h.1.trans (he.symm.trans h.2.symm))
  apply (support_endpoints s ((hsup x z).mpr ?_)).1
  simp only [pushEdges,Finset.mem_filter,Finset.mem_univ,true_and]
  left
  refine ⟨hz,?_⟩
  simp only [Prod.mk.injEq] at *
  tauto

/-- Every vertex of every swept face is on the centre or opposite path, hence
on any row with the displayed support. -/
theorem push_visits_removed (r : Fin c → Fin n) (hr : N.IsRow r)
    (s : Fin d → Fin n) (F : Finset (Tri n)) (x y : Fin n) (k : ℕ)
    (hxy : Net.SuppEdge r x y)
    (hkeep : ∃ z, Net.SuppEdge r x z ∧ z ≠ y ∧ z ≠ (N.succAt x)^[k] y)
    (hsup : ∀ a b, Net.SuppEdge s a b ↔ (a,b) ∈ pushEdges N r F x y k) :
    ∀ f ∈ pushFan N x y k, ∀ v ∈ f.verts, ∃ i, s i = v := by
  intro f hf v hv
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hf
  have hjk := Finset.mem_range.mp hj
  have he := R182.iterate_neighbour (suppEdge_dir hr hxy) j
  have hss : Net.SuppEdge s ((N.succAt x)^[j] y) ((N.succAt x)^[j+1] y) := by
    apply (hsup _ _).mpr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨j,hjk,Or.inl rfl⟩⟩
  rcases R229o.mem_verts_faceOf he hv with h | h | h
  · subst v; exact push_keeps_centre r s F x y k hkeep hsup
  · exact ⟨(support_endpoints s hss).1.choose,(support_endpoints s hss).1.choose_spec.trans h.symm⟩
  · have hh : v = (N.succAt x)^[j+1] y := by
      simpa only [Function.iterate_succ_apply'] using h
    exact ⟨(support_endpoints s hss).2.choose,(support_endpoints s hss).2.choose_spec.trans hh.symm⟩

/-- Every old vertex stays: a removed radial endpoint lies on a swept face. -/
theorem push_keeps_old (r : Fin c → Fin n) (hr : N.IsRow r)
    (hm : ∀ i, r i ≠ r (next i)) (s : Fin d → Fin n) (F : Finset (Tri n))
    (x y : Fin n) (k : ℕ) (hk : 1 ≤ k) (hxy : Net.SuppEdge r x y)
    (hkeep : ∃ z, Net.SuppEdge r x z ∧ z ≠ y ∧ z ≠ (N.succAt x)^[k] y)
    (hsup : ∀ a b, Net.SuppEdge s a b ↔ (a,b) ∈ pushEdges N r F x y k) :
    ∀ v, (∃ i, r i = v) → ∃ i, s i = v := by
  have hvFan := push_visits_removed r hr s F x y k hxy hkeep hsup
  have hx := push_keeps_centre r s F x y k hkeep hsup
  have hy : ∃ i, s i = y := by
    apply hvFan (N.faceOf x y)
    · exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),rfl⟩
    · exact (Tri.mem_verts_of_mem_dirEdges (N.faceOf_spec (suppEdge_dir hr hxy)).2).2
  have ht : ∃ i, s i = (N.succAt x)^[k] y := by
    have he := R182.iterate_neighbour (suppEdge_dir hr hxy) (k-1)
    have hj : k-1+1=k := by omega
    apply hvFan (N.faceOf x ((N.succAt x)^[k-1] y))
    · exact Finset.mem_image.mpr ⟨k-1,Finset.mem_range.mpr (by omega),rfl⟩
    · have hface := R229o.faceOf_link he
      have hh := (Tri.mem_verts_of_mem_dirEdges hface.2.2.1).2
      simpa only [← Function.iterate_succ_apply',Nat.succ_eq_add_one,hj] using hh
  intro v hv
  obtain ⟨i,rfl⟩ := hv
  have he : Net.SuppEdge r (r i) (r (next i)) := ⟨i,hm i,Or.inl ⟨rfl,rfl⟩⟩
  by_cases hs : (r i,r (next i)) ∈ pushEdges N r F x y k
  · exact (support_endpoints s ((hsup _ _).mpr hs)).1
  have hbad : (((r i,r (next i))=(x,y) ∨ (r i,r (next i))=(y,x)) ∧ N.faceOf y x ∉ F) ∨
      (((r i,r (next i))=(x,(N.succAt x)^[k] y) ∨ (r i,r (next i))=((N.succAt x)^[k] y,x)) ∧
        N.faceOf x ((N.succAt x)^[k] y) ∉ F) := by
    by_contra hn
    exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ⟨he,hn⟩⟩)
  rcases hbad with ⟨h | h,-⟩ | ⟨h | h,-⟩
  · rw [show r i = x from congrArg Prod.fst h]; exact hx
  · rw [show r i = y from congrArg Prod.fst h]; exact hy
  · rw [show r i = x from congrArg Prod.fst h]; exact hx
  · rw [show r i = (N.succAt x)^[k] y from congrArg Prod.fst h]; exact ht

/-- Removing a nonempty selected fan strictly decreases the number of F faces. -/
theorem push_faces_lt (F : Finset (Tri n)) (x y : Fin n) (k : ℕ) (hk : 1 ≤ k)
    (hF : pushFan N x y k ⊆ F) : (F \ pushFan N x y k).card < F.card := by
  have hmem : N.faceOf x y ∈ pushFan N x y k :=
    Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),rfl⟩
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.sdiff_subset,?_⟩
  intro he
  have hh := hF hmem
  rw [← he] at hh
  exact (Finset.mem_sdiff.mp hh).2 hmem

/-- An old support edge incident with a face left in F is retained. -/
theorem push_retains_F (r : Fin c → Fin n) (hr : N.IsRow r) (F : Finset (Tri n))
    (x y : Fin n) (k : ℕ) (hk : 1 ≤ k) (hxy : Net.SuppEdge r x y)
    (a b : Fin n) (hab : Net.SuppEdge r a b)
    (hnew : N.faceOf a b ∈ F \ pushFan N x y k) :
    (a,b) ∈ pushEdges N r F x y k := by
  have hstart : N.faceOf x y ∈ pushFan N x y k :=
    Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),rfl⟩
  have hend : N.faceOf ((N.succAt x)^[k] y) x ∈ pushFan N x y k := by
    have he := R182.iterate_neighbour (suppEdge_dir hr hxy) (k-1)
    have hh := N.faceOf_succAt he
    have hi : (k-1).succ=k := by omega
    rw [← Function.iterate_succ_apply' (f := N.succAt x),hi] at hh
    rw [hh]
    exact Finset.mem_image.mpr ⟨k-1,Finset.mem_range.mpr (by omega),rfl⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,Or.inl ⟨hab,?_⟩⟩
  intro hbad
  rcases hbad with ⟨h | h,hout⟩ | ⟨h | h,hout⟩
  · have heq := congrArg (fun e : Fin n × Fin n => N.faceOf e.1 e.2) h
    change N.faceOf a b = N.faceOf x y at heq
    exact (Finset.mem_sdiff.mp hnew).2 (heq.symm ▸ hstart)
  · have heq := congrArg (fun e : Fin n × Fin n => N.faceOf e.1 e.2) h
    change N.faceOf a b = N.faceOf y x at heq
    exact hout (heq ▸ (Finset.mem_sdiff.mp hnew).1)
  · have heq := congrArg (fun e : Fin n × Fin n => N.faceOf e.1 e.2) h
    change N.faceOf a b = N.faceOf x ((N.succAt x)^[k] y) at heq
    exact hout (heq ▸ (Finset.mem_sdiff.mp hnew).1)
  · have heq := congrArg (fun e : Fin n × Fin n => N.faceOf e.1 e.2) h
    change N.faceOf a b = N.faceOf ((N.succAt x)^[k] y) x at heq
    exact (Finset.mem_sdiff.mp hnew).2 (heq.symm ▸ hend)

/-- Once the finite graph construction is supplied, the complete good-pair
push and strict face descent follow from the proved local and deficit ledgers. -/
theorem goodPair_fanPush (hR : FanPushRealization N) (h6 : N.SixNet)
    (r : Fin c → Fin n) (F : Finset (Tri n)) (hg : R229o.GoodPair N r F)
    (x y : Fin n) (hxy : Net.SuppEdge r x y) (k : ℕ) (hk : 1 ≤ k) (hk2 : k ≤ 2)
    (hkD : k < (linkOf N.faces x).length) (hxt : Net.SuppEdge r x ((N.succAt x)^[k] y))
    (hinner : ∀ j, 0 < j → j < k → ¬ Net.SuppEdge r x ((N.succAt x)^[j] y))
    (hfan : pushFan N x y k ⊆ F)
    (hkeep : ∃ z, Net.SuppEdge r x z ∧ z ≠ y ∧ z ≠ (N.succAt x)^[k] y)
    (hconn : ∀ e ∈ pushEdges N r F x y k, ∀ e' ∈ pushEdges N r F x y k,
      Relation.ReflTransGen (fun a b => (a,b) ∈ pushEdges N r F x y k) e.1 e'.1) :
    ∃ (d : ℕ) (s : Fin d → Fin n), R229o.GoodPair N s (F \ pushFan N x y k) ∧
      Net.rowLen s ≤ Net.rowLen r ∧
      (∀ v, (∃ i, r i = v) → ∃ i, s i = v) ∧
      R230o.openMass N s (F \ pushFan N x y k) ≤ R230o.openMass N r F ∧
      (F \ pushFan N x y k).card < F.card := by
  obtain ⟨d,s,hs,hsup,hlen⟩ := hR r F hg.1 x y hxy k hk hk2 hkD hxt hinner hfan hkeep hconn
  have hkv := push_keeps_old r hg.1.1 hg.1.2.1 s F x y k hk hxy hkeep hsup
  have hrem : ∀ f ∈ F \ (F \ pushFan N x y k), ∀ v ∈ f.verts, ∃ i, s i = v := by
    intro f hf v hv
    have hfA : f ∈ pushFan N x y k := by
      have hh := Finset.mem_sdiff.mp hf
      by_contra hn
      exact hh.2 (Finset.mem_sdiff.mpr ⟨hh.1,hn⟩)
    exact push_visits_removed r hg.1.1 s F x y k hxy hkeep hsup f hfA v hv
  have hret : ∀ a b, Net.SuppEdge r a b → N.faceOf a b ∈ F \ pushFan N x y k →
      Net.SuppEdge s a b := fun a b hab hf =>
    (hsup a b).mpr (push_retains_F r hg.1.1 F x y k hk hxy a b hab hf)
  obtain ⟨hgood,hopen⟩ := goodPair_after_push h6 r s F _ hg hs Finset.sdiff_subset hlen hkv hrem hret
  exact ⟨d,s,hgood,hlen,hkv,hopen,push_faces_lt F x y k hk hfan⟩

end Chambers.R231s
