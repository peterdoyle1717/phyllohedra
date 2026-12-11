import Chambers.SixNet.Upper.Targets230s

namespace Chambers.R230s
open Classical
open R229s
variable {n c : ℕ} {N : Net n}

/-- Region membership propagates a region-constant colour. -/
theorem colour_of_region (r : Fin c → Fin n) (F : Finset (Tri n))
    (hF : ∀ f g, N.RegionAdj r f g → (f ∈ F ↔ g ∈ F))
    {f g : Tri n} (hg : g ∈ R188.regionFaces N r f) : (f ∈ F ↔ g ∈ F) := by
  have h := (Finset.mem_filter.mp hg).2
  clear hg
  induction h with
  | refl => rfl
  | tail hfg hstep ih => exact ih.trans (hF _ _ hstep)

/-- Each directed support edge belongs to exactly its left piece, if selected. -/
theorem piece_incidence (r : Fin c → Fin n) (F : Finset (Tri n)) (hr : N.IsRow r)
    (hF : ∀ f g, N.RegionAdj r f g → (f ∈ F ↔ g ∈ F)) (a b : Fin n) :
    ((F.image fun f => Sum.inl (R188.regionFaces N r f) : Finset (Item n)).filter
      fun i => (a,b) ∈ itemDarts r N i) =
    if Net.SuppEdge r a b ∧ N.faceOf a b ∈ F then
      {Sum.inl (R188.regionFaces N r (N.faceOf a b))} else ∅ := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, hd⟩
    have hs := (Finset.mem_filter.mp hd).2.1
    have hg := (Finset.mem_filter.mp hd).2.2
    have hc := (colour_of_region r F hF hg).mp hf
    rw [if_pos ⟨hs,hc⟩]
    simp only [Finset.mem_singleton, Sum.inl.injEq]
    exact (R194o.regionFaces_eq_of_mem r hg).symm
  · intro hi
    split_ifs at hi with h
    · have hei := Finset.mem_singleton.mp hi
      subst i
      refine ⟨⟨N.faceOf a b, h.2, rfl⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1,
        R188.mem_regionFaces_self N r (N.faceOf_spec (R205.suppEdge_dir hr h.1)).1⟩
    · exact False.elim (Finset.notMem_empty _ hi)

/-- Wire occurrences are charged once in each direction, through one canonical edge. -/
theorem wire_incidence (r : Fin c → Fin n) (F : Finset (Tri n)) (a b : Fin n) :
    (((Finset.univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ Net.SuppEdge r e.1 e.2 ∧
      N.faceOf e.1 e.2 ∉ F ∧ N.faceOf e.2 e.1 ∉ F).image Sum.inr : Finset (Item n)).filter
      fun i => (a,b) ∈ itemDarts r N i) =
    if Net.SuppEdge r a b ∧ N.faceOf a b ∉ F ∧ N.faceOf b a ∉ F then
      {Sum.inr (if a < b then (a,b) else (b,a))} else ∅ := by
  ext i
  constructor
  · intro hi
    obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hab, hs, h1, h2⟩ := (Finset.mem_filter.mp he).2
    change (a,b) ∈ {e, (e.2,e.1)} at hd
    rcases Finset.mem_insert.mp hd with h | h
    · subst e
      rw [if_pos ⟨hs,h1,h2⟩, if_pos hab]
      simp
    · have h := Finset.mem_singleton.mp h
      have ha := congrArg Prod.fst h
      have hb := congrArg Prod.snd h
      change a = e.2 at ha
      change b = e.1 at hb
      have hs' : Net.SuppEdge r a b := by simpa [ha,hb] using (R185.supp_symm r e.1 e.2).mp hs
      have h1' : N.faceOf a b ∉ F := by simpa [ha,hb] using h2
      have h2' : N.faceOf b a ∉ F := by simpa [ha,hb] using h1
      have hn : ¬ a < b := by rw [ha,hb]; exact not_lt_of_ge (le_of_lt hab)
      rw [if_pos ⟨hs',h1',h2'⟩, if_neg hn]
      simp only [Finset.mem_singleton, Sum.inr.injEq]
      exact Prod.ext hb.symm ha.symm
  · intro hi
    by_cases h : Net.SuppEdge r a b ∧ N.faceOf a b ∉ F ∧ N.faceOf b a ∉ F
    · rw [if_pos h] at hi
      obtain rfl := Finset.mem_singleton.mp hi
      obtain ⟨hs,h1,h2⟩ := h
      have hne : a ≠ b := by
        obtain ⟨j, hj, he | he⟩ := hs
        · exact fun h => hj (he.1.trans (h.trans he.2.symm))
        · exact fun h => hj (he.2.trans (h.trans he.1.symm)).symm
      by_cases hab : a < b
      · rw [if_pos hab]
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a,b), ?_, rfl⟩, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab,hs,h1,h2⟩
        · simp [itemDarts]
      · rw [if_neg hab]
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(b,a), ?_, rfl⟩, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change b < a; omega,
            (R185.supp_symm r a b).mp hs,h2,h1⟩
        · simp [itemDarts]
    · rw [if_neg h] at hi
      exact False.elim (Finset.notMem_empty _ hi)

/-- Counting labeled item darts by directed edge. -/
theorem pairCost_by_darts (r : Fin c → Fin n) (F : Finset (Tri n)) (hr : N.IsRow r)
    (hF : ∀ f g, N.RegionAdj r f g → (f ∈ F ↔ g ∈ F)) :
    pairCost N r F = ∑ p : Fin n × Fin n,
      ((if Net.SuppEdge r p.1 p.2 ∧ N.faceOf p.1 p.2 ∈ F then 1 else 0) +
       (if Net.SuppEdge r p.1 p.2 ∧ N.faceOf p.1 p.2 ∉ F ∧ N.faceOf p.2 p.1 ∉ F then 1 else 0)) := by
  have hcount : pairCost N r F = ∑ p : Fin n × Fin n,
      ((items N r F).filter fun i => p ∈ itemDarts r N i).card := by
    have hc (s : Finset (Fin n × Fin n)) : s.card = ∑ p : Fin n × Fin n, if p ∈ s then 1 else 0 := by
      simp
    unfold pairCost
    simp_rw [hc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    simp
  rw [hcount]
  apply Finset.sum_congr rfl
  intro p _
  unfold items
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  · rw [piece_incidence r F hr hF, wire_incidence r F]
    split_ifs <;> simp
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨f,-,hf⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).1
    obtain ⟨e,-,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).1
    cases hf.trans he.symm

/-- The finite item cost satisfies the old traversal bound, for either parity. -/
theorem parityCost : R229s.ParityCost N := by
  intro c r hr Q hQ e he
  let F := parityFaces N Q e
  let t : Fin n × Fin n → ℕ := fun p =>
    (if Net.SuppEdge r p.1 p.2 ∧ N.faceOf p.1 p.2 ∈ F then 1 else 0) +
    (if Net.SuppEdge r p.1 p.2 ∧ N.faceOf p.1 p.2 ∉ F ∧ N.faceOf p.2 p.1 ∉ F then 1 else 0)
  have hcost : pairCost N r F = ∑ p, t p := pairCost_by_darts r F hr
    (fun _ _ h => parity_region_constant r Q hQ e h)
  have hpoint (a b : Fin n) : t (a,b) + t (b,a) ≤
      (Finset.univ.filter fun i => r i = a ∧ r (next i) = b).card +
      (Finset.univ.filter fun i => r i = b ∧ r (next i) = a).card := by
    by_cases hs : Net.SuppEdge r a b
    · have hs' := (R185.supp_symm r a b).mp hs
      have hd := R205.suppEdge_dir hr hs
      have hd' := N.dirEdges_symm _ hd
      have hfl := (N.faceOf_spec hd).1
      have hfr := (N.faceOf_spec hd').1
      have hc := (R196.support_count r a b).mp hs
      have hdiff := R180.winding_differences hQ hd
      rw [R194.chain_counts] at hdiff
      have hm1 := Int.emod_nonneg (Q (N.faceOf a b)) (by norm_num : (2 : ℤ) ≠ 0)
      have hm2 := Int.emod_lt_of_pos (Q (N.faceOf a b)) (by norm_num : (0 : ℤ) < 2)
      have hm3 := Int.emod_nonneg (Q (N.faceOf b a)) (by norm_num : (2 : ℤ) ≠ 0)
      have hm4 := Int.emod_lt_of_pos (Q (N.faceOf b a)) (by norm_num : (0 : ℤ) < 2)
      dsimp [t,F]
      simp only [parityFaces, Finset.mem_filter, List.mem_toFinset, hfl, hfr, true_and, hs, hs']
      split_ifs <;> omega
    · have hs' : ¬ Net.SuppEdge r b a := fun h => hs ((R185.supp_symm r b a).mp h)
      simp [t, hs, hs']
  have hswap : (∑ p : Fin n × Fin n, t (p.2,p.1)) = ∑ p, t p :=
    (Equiv.prodComm (Fin n) (Fin n)).sum_comp t
  have hsum : 2 * pairCost N r F ≤ 2 * Net.rowLen r := by
    rw [hcost, two_mul]
    calc
      (∑ p, t p) + (∑ p, t p) = ∑ p, (t p + t (p.2,p.1)) := by
        exact (congrArg (fun x => (∑ p, t p) + x) hswap.symm).trans (Finset.sum_add_distrib).symm
      _ = ∑ a : Fin n, ∑ b : Fin n, (t (a,b) + t (b,a)) := Fintype.sum_prod_type _
      (∑ a : Fin n, ∑ b : Fin n, (t (a,b) + t (b,a))) ≤
          ∑ a : Fin n, ∑ b : Fin n, if a ≠ b then
            ((Finset.univ.filter fun i => r i = a ∧ r (next i) = b).card +
             (Finset.univ.filter fun i => r i = b ∧ r (next i) = a).card) else 0 := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro b _
        split_ifs with hab
        · exact hpoint a b
        · have hs : ¬ Net.SuppEdge r a b := by
            intro hs
            have hd := R205.suppEdge_dir hr hs
            have hn := R229o.ne_of_mem_dirEdges (N.distinct _ (N.faceOf_spec hd).1) (N.faceOf_spec hd).2
            exact hn (not_ne_iff.mp hab)
          have hs' : ¬ Net.SuppEdge r b a := fun h => hs ((R185.supp_symm r b a).mp h)
          simp [t,hs,hs']
      _ = 2 * Net.rowLen r := R229s.double_count_total r
  change pairCost N r F ≤ Net.rowLen r
  omega

end Chambers.R230s
