import Chambers.SixNet.Upper.SixNet179

namespace Chambers.R180
variable {n c : ℕ} {N : Net n}

/-- A face potential whose differences equal a cyclic row's edge chain is constant
on the star of every vertex missing from that row. This uses the supplied link
cycle; it makes no assertion that an arbitrary row has such a potential. -/
theorem winding_star_constant (N : Net n) (r : Fin c → Fin n) (h : Tri n → ℤ)
    (hd : ∀ a b, (a,b) ∈ dirEdges N.faces →
      h (N.faceOf a b) - h (N.faceOf b a) =
        ∑ i : Fin c, edgeVec (r i) (r (next i)) (a,b))
    (v : Fin n) (hoff : ∀ i, r i ≠ v)
    {f g : Tri n} (hf : f ∈ N.faces) (hg : g ∈ N.faces)
    (hvf : v ∈ f.verts) (hvg : v ∈ g.verts) : h f = h g := by
  have hzero : ∀ z, (∑ i : Fin c, edgeVec (r i) (r (next i)) (v,z)) = 0 := by
    intro z
    apply Finset.sum_eq_zero
    intro i _
    simp only [edgeVec, Prod.mk.injEq]
    rw [if_neg (by intro hh; exact hoff i hh.1.symm),
      if_neg (by intro hh; exact hoff (next i) hh.1.symm)]
    rfl
  have hstep : ∀ y z, (y,z) ∈ linkOf N.faces v →
      h (N.faceOf v y) = h (N.faceOf v z) := by
    intro y z hyz
    obtain ⟨f',hf',h1,_,h3⟩ := N.exists_face_of_mem_linkOf hyz
    have hvz := N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hf' h3)
    have he := hd v z hvz
    rw [hzero, N.faceOf_eq_of_mem hf' h3] at he
    rw [N.faceOf_eq_of_mem hf' h1]
    omega
  obtain ⟨x,hx⟩ := Tri.exists_mem_dirEdges_of_mem_verts hvf
  obtain ⟨y,hy⟩ := Tri.exists_mem_dirEdges_of_mem_verts hvg
  have hp := (N.link v).2 x (mem_linkSupport_of_mem_dirEdges N.distinct hf hx)
    y (mem_linkSupport_of_mem_dirEdges N.distinct hg hy)
  have heq : h (N.faceOf v x) = h (N.faceOf v y) := by
    clear hy
    induction hp with
    | refl => rfl
    | @tail a b _ hab ih => exact ih.trans (hstep a b hab)
  simpa only [N.faceOf_eq_of_mem hf hx, N.faceOf_eq_of_mem hg hy] using heq

/-- Two face potentials with equal edge differences on a net differ by one integer
constant on all supplied faces. Values on triples outside the face list are unused. -/
theorem potentials_differ_by_constant (N : Net n) (h g : Tri n → ℤ)
    (hd : ∀ a b, (a,b) ∈ dirEdges N.faces →
      h (N.faceOf a b) - h (N.faceOf b a) =
        g (N.faceOf a b) - g (N.faceOf b a)) :
    ∃ s : ℤ, ∀ f ∈ N.faces, h f = g f + s := by
  obtain ⟨f0,hf0⟩ := List.exists_mem_of_ne_nil _ N.faces_ne_nil
  refine ⟨h f0 - g f0, ?_⟩
  intro f hf
  have hr := N.dual_connected hf0 hf
  have he : h f0 - g f0 = h f - g f := by
    induction hr with
    | refl => rfl
    | @tail f' g' hr hadj ih =>
      obtain ⟨hf',hg',⟨a,b⟩,he,he'⟩ := hadj
      have hh := hd a b (N.mem_dirEdges_of_mem_face hf' he)
      rw [N.faceOf_eq_of_mem hf' he, N.faceOf_eq_of_mem hg' he'] at hh
      have hi := ih hf'
      omega
  omega
theorem bdry_membership {f : Tri n}
 (hd : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) (s t : Fin n) :
 f.bdry (s,t) = (if (s,t) ∈ f.dirEdges then 1 else 0) -
   (if (t,s) ∈ f.dirEdges then 1 else 0) := by
 obtain ⟨a,b,c⟩ := f
 obtain ⟨hab,hbc,hca⟩ := hd
 by_cases hsa : s=a <;> by_cases hsb : s=b <;> by_cases hsc : s=c <;>
 by_cases hta : t=a <;> by_cases htb : t=b <;> by_cases htc : t=c <;>
 simp_all [Tri.bdry,Tri.dirEdges,edgeVec,Prod.mk.injEq]

theorem bdry_face_indicator {N : Net n} {f : Tri n} (hf : f ∈ N.faces) {s t : Fin n}
 (hst : (s,t) ∈ dirEdges N.faces) :
 f.bdry (s,t) = (if f = N.faceOf s t then 1 else 0) -
   (if f = N.faceOf t s then 1 else 0) := by
 rw [bdry_membership (N.distinct f hf)]
 have h1 : (s,t) ∈ f.dirEdges ↔ f = N.faceOf s t := by
   constructor
   · exact fun h => (N.faceOf_eq_of_mem hf h).symm
   · rintro rfl; exact (N.faceOf_spec hst).2
 have h2 : (t,s) ∈ f.dirEdges ↔ f = N.faceOf t s := by
   constructor
   · exact fun h => (N.faceOf_eq_of_mem hf h).symm
   · rintro rfl; exact (N.faceOf_spec (N.dirEdges_symm _ hst)).2
 simp only [h1,h2]

/-- The coefficient of a face potential's boundary on an actual directed edge is
the left potential minus the right potential, in the supplied face winding. -/
theorem boundary_edge (N : Net n) (Q : Tri n → ℤ) {a b : Fin n}
    (hab : (a,b) ∈ dirEdges N.faces) :
    (∑ f ∈ N.faces.toFinset, Q f * f.bdry (a,b)) =
      Q (N.faceOf a b) - Q (N.faceOf b a) := by
  calc
    _ = ∑ f ∈ N.faces.toFinset, Q f *
        ((if f = N.faceOf a b then 1 else 0) -
          (if f = N.faceOf b a then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [bdry_face_indicator (List.mem_toFinset.mp hf) hab]
    _ = _ := by
      simp [mul_sub, Finset.sum_sub_distrib, mul_ite,
        (N.faceOf_spec hab).1, (N.faceOf_spec (N.dirEdges_symm _ hab)).1]

/-- Every winding chain obeys the local left-minus-right equations. -/
theorem winding_differences {Q : Tri n → ℤ} {r : Fin c → Fin n}
    (hQ : N.IsWinding r Q) {a b : Fin n} (hab : (a,b) ∈ dirEdges N.faces) :
    Q (N.faceOf a b) - Q (N.faceOf b a) = Net.walkChain r (a,b) := by
  rw [← boundary_edge N Q hab]
  exact hQ (a,b)

/-- Two winding chains for the same row differ by one constant on actual faces. -/
theorem winding_unique {Q P : Tri n → ℤ} {r : Fin c → Fin n}
    (hQ : N.IsWinding r Q) (hP : N.IsWinding r P) :
    ∃ s : ℤ, ∀ f ∈ N.faces, Q f = P f + s := by
  apply potentials_differ_by_constant N Q P
  intro a b hab
  exact (winding_differences hQ hab).trans (winding_differences hP hab).symm

/-- The all-faces level condition assigns exactly one integer to every off-row
vertex of a winding chain, including stars meeting several complementary sectors. -/
theorem winding_vertex_level {Q : Tri n → ℤ} {r : Fin c → Fin n}
    (hQ : N.IsWinding r Q) (v : Fin n) (hoff : ∀ i, r i ≠ v) :
    ∃! ℓ : ℤ, v ∈ N.levelSet r Q ℓ := by
  obtain ⟨f,hf,hvf⟩ := N.exists_face_of_vertex v
  refine ⟨Q f, ?_, ?_⟩
  · simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hoff, fun g hg hvg => ?_⟩
    exact winding_star_constant N r Q
      (fun a b hab => winding_differences hQ hab) v hoff hg hf hvg hvf
  · intro ℓ hℓ
    simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    exact (hℓ.2 f hf hvf).symm

/-- A constant shift of face potentials translates all winding buckets. Only
actual face values are compared; values on unused triples are irrelevant. -/
theorem levelSet_shift {Q P : Tri n → ℤ} (r : Fin c → Fin n) (s ℓ : ℤ)
    (h : ∀ f ∈ N.faces, Q f = P f + s) :
    N.levelSet r Q (ℓ+s) = N.levelSet r P ℓ := by
  ext v
  simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hoff,hQ⟩
    refine ⟨hoff, fun f hf hvf => ?_⟩
    have := hQ f hf hvf
    rw [h f hf] at this
    omega
  · rintro ⟨hoff,hP⟩
    exact ⟨hoff, fun f hf hvf => by rw [h f hf, hP f hf hvf]⟩

/-- Once a winding chain is supplied, balance can be tested with that chain.
Thus the existential choice in Balanced does not select a favorable potential. -/
theorem balanced_iff_given_winding {Q : Tri n → ℤ} {r : Fin c → Fin n}
    (hQ : N.IsWinding r Q) :
    N.Balanced r ↔ N.IsRow r ∧
      ∀ ℓ : ℤ, ∑ v ∈ N.levelSet r Q ℓ, N.deficit v ≤ 6 := by
  constructor
  · rintro ⟨hr,P,hP,hbal⟩
    obtain ⟨s,hs⟩ := winding_unique hP hQ
    refine ⟨hr, fun ℓ => ?_⟩
    have hh := hbal (ℓ+s)
    rw [levelSet_shift r s ℓ hs] at hh
    exact hh
  · rintro ⟨hr,hbal⟩
    exact ⟨hr,Q,hQ,hbal⟩

/-- Inserting a constant face function has zero boundary on a closed net. -/
theorem zero_winding (r : Fin c → Fin n) (hz : ∀ e, Net.walkChain r e = 0) :
    N.IsWinding r (fun _ => 0) := by
  intro e
  simp [hz]

/-- The zero-slot row is never balanced: all twelve deficit units are in one
bucket. This also excludes it from the infimum without altering balLen. -/
theorem empty_not_balanced (r : Fin 0 → Fin n) : ¬ N.Balanced r := by
  have hQ : N.IsWinding r (fun _ => 0) := zero_winding r (by simp [Net.walkChain])
  intro hb
  have hh := ((balanced_iff_given_winding hQ).mp hb).2 0
  have he : N.levelSet r (fun _ => 0) 0 = Finset.univ := by
    ext v
    simp [Net.levelSet]
  rw [he,N.sum_deficit] at hh
  omega

/-- A positive-slot constant row is never balanced: omitting its vertex leaves
at least nine units of deficit at level zero. -/
theorem constant_not_balanced (hc : 0 < c) (v : Fin n) :
    ¬ N.Balanced (fun _ : Fin c => v) := by
  have hQ : N.IsWinding (fun _ : Fin c => v) (fun _ => 0) :=
    zero_winding _ (by simp [Net.walkChain,R179.edgeVec_self])
  intro hb
  have hh := ((balanced_iff_given_winding hQ).mp hb).2 0
  have he : N.levelSet (fun _ : Fin c => v) (fun _ => 0) 0 = Finset.univ.erase v := by
    ext w
    simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · intro h
      exact (h.1 ⟨0,hc⟩).symm
    · intro h
      exact ⟨fun _ => h.symm, fun _ _ _ => True.intro⟩
  rw [he,Finset.sum_erase_eq_sub (Finset.mem_univ v),N.sum_deficit] at hh
  have := N.deficit_le_three v
  omega

/-- Conversely, on a valid row the local potential differences imply the full
boundary equations, including ordered pairs that are not edges of the net. -/
theorem winding_of_differences {Q : Tri n → ℤ} {r : Fin c → Fin n}
    (hr : N.IsRow r)
    (hd : ∀ a b, (a,b) ∈ dirEdges N.faces →
      Q (N.faceOf a b) - Q (N.faceOf b a) = Net.walkChain r (a,b)) :
    N.IsWinding r Q := by
  intro e
  obtain ⟨a,b⟩ := e
  by_cases hab : (a,b) ∈ dirEdges N.faces
  · exact (boundary_edge N Q hab).trans (hd a b hab)
  · have hba : (b,a) ∉ dirEdges N.faces :=
      fun h => hab (N.dirEdges_symm _ h)
    have hfzero : ∀ f ∈ N.faces, f.bdry (a,b) = 0 := by
      intro f hf
      rw [bdry_membership (N.distinct f hf)]
      rw [if_neg (fun h => hab (N.mem_dirEdges_of_mem_face hf h)),
        if_neg (fun h => hba (N.mem_dirEdges_of_mem_face hf h))]
      rfl
    have hrzero : Net.walkChain r (a,b) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rcases hr i with he | he
      · rw [he,R179.edgeVec_self]
      · have h1 : (a,b) ≠ (r i,r (next i)) := fun h => hab (h ▸ he)
        have h2 : (a,b) ≠ (r (next i),r i) :=
          fun h => hab (h ▸ (N.dirEdges_symm _ he))
        simp [edgeVec,h1,h2]
    rw [hrzero]
    apply Finset.sum_eq_zero
    intro f hf
    rw [hfzero f (List.mem_toFinset.mp hf),mul_zero]

/-- A cyclic row cannot make exactly one move: the signed number of departures
from any chosen vertex equals its signed number of arrivals. -/
theorem rowLen_ne_one (r : Fin c → Fin n) : Net.rowLen r ≠ 1 := by
  intro hone
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hone
  have hjmem : r j ≠ r (next j) := by
    have : j ∈ Finset.univ.filter (fun i => r i ≠ r (next i)) := by
      rw [hj]; exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp this).2
  let g : Fin c → ℤ := fun i => if r i = r j then 1 else 0
  have ht : (∑ i, (g i - g (next i))) = 0 := by
    rw [Finset.sum_sub_distrib,R179.sum_next,sub_self]
  have hs : (∑ i, (g i - g (next i))) = 1 := by
    rw [Finset.sum_eq_single j]
    · simp [g,Ne.symm hjmem]
    · intro i _ hij
      have he : r i = r (next i) := by
        by_contra hn
        have hm : i ∈ Finset.univ.filter (fun i => r i ≠ r (next i)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
        rw [hj,Finset.mem_singleton] at hm
        exact hij hm
      simp only [g,he,sub_self]
    · simp
  omega

/-- A row of length zero is constant when it has any slot. -/
theorem rowLen_zero_constant (hc : 0 < c) (r : Fin c → Fin n)
    (hz : Net.rowLen r = 0) : r = fun _ => r ⟨0,hc⟩ := by
  have he : ∀ i, r i = r (next i) := by
    have hempty := Finset.card_eq_zero.mp hz
    intro i
    by_contra hn
    have hi : i ∈ Finset.univ.filter (fun i => r i ≠ r (next i)) := by simp [hn]
    rw [hempty] at hi
    exact Finset.notMem_empty _ hi
  have hh : ∀ k (hk : k < c), r ⟨k,hk⟩ = r ⟨0,hc⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hnext : next (⟨k,by omega⟩ : Fin c) = ⟨k+1,hk⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hk
      rw [← hnext,← he]
      exact ih (by omega)
  exact funext (fun i => hh i i.isLt)

/-- A balanced row has at least two actual traversals, including when its slot
count is unrestricted. Zero-slot rows and constant positive-slot rows are excluded. -/
theorem balanced_two_le_rowLen {r : Fin c → Fin n} (hb : N.Balanced r) :
    2 ≤ Net.rowLen r := by
  have hn := rowLen_ne_one r
  have hz : Net.rowLen r ≠ 0 := by
    intro hzero
    rcases Nat.eq_zero_or_pos c with hc | hc
    · subst hc
      exact empty_not_balanced r hb
    · have he := rowLen_zero_constant hc r hzero
      rw [he] at hb
      exact constant_not_balanced hc _ hb
  omega

/-- Every balanced row gives an upper bound on the infimum by its actual length. -/
theorem balLen_le_rowLen {r : Fin c → Fin n} (hb : N.Balanced r) :
    N.balLen ≤ (Net.rowLen r : ℕ∞) :=
  iInf₂_le _ ⟨c,r,hb,rfl⟩

end Chambers.R180
