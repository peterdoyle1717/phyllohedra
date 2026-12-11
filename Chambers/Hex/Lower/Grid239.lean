import Chambers.Hex.Lower.Joining237

/-! Integer area identities and labelled-grid counts. No length or metric hypotheses. -/
set_option maxHeartbeats 4000000
namespace Chambers.R239
open R237
variable {n : ℕ} {N : Net n}

theorem area_cocycle {f : Tri n} (hf : f ∈ N.faces)
    {a b c d : Fin n} (ha : Corner f a) (hb : Corner f b) (hc : Corner f c) (hd : Corner f d) :
    faceMatch (b,c,d) f - faceMatch (a,c,d) f + faceMatch (a,b,d) f - faceMatch (a,b,c) f = 0 := by
  have hdist := N.distinct f hf
  rcases f with ⟨p,q,r⟩
  obtain ⟨hpq,hqr,hrp⟩ := hdist
  have hqp := Ne.symm hpq
  have hrq := Ne.symm hqr
  have hpr := Ne.symm hrp
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
    simp_all [faceMatch]

theorem area_cocycle_target {f g : Tri n} (hf : f ∈ N.faces) (hg : g ∈ N.faces)
    {a b c d : Fin n} (ha : Corner f a) (hb : Corner f b) (hc : Corner f c) (hd : Corner f d) :
    faceMatch (b,c,d) g - faceMatch (a,c,d) g + faceMatch (a,b,d) g - faceMatch (a,b,c) g = 0 := by
  by_cases h : f = g
  · subst g; exact area_cocycle hf ha hb hc hd
  · rw [match_off_face hf hg h hb hc hd,match_off_face hf hg h ha hc hd,
      match_off_face hf hg h ha hb hd,match_off_face hf hg h ha hb hc]
    norm_num

theorem area_swap {f : Tri n} (hf : f ∈ N.faces) (a b c : Fin n) :
    faceMatch (a,b,c) f = -faceMatch (a,c,b) f := by
  have hd := N.distinct f hf
  rcases f with ⟨p,q,r⟩
  obtain ⟨hpq,hqr,hrp⟩ := hd
  simp only [faceMatch,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  split_ifs <;> grind

def D (base a b : Fin n) (g : Tri n) : ℤ := faceMatch (base,a,b) g

theorem D_swap {g : Tri n} (hg : g ∈ N.faces) (base a b : Fin n) :
    D base a b g = -D base b a g := area_swap hg base a b

theorem area_D {f g : Tri n} (hf : f ∈ N.faces) (hg : g ∈ N.faces)
    {base a b c : Fin n} (hbase : Corner f base)
    (ha : Corner f a) (hb : Corner f b) (hc : Corner f c) :
    faceMatch (a,b,c) g = D base a b g + D base b c g + D base c a g := by
  have h := area_cocycle_target hf hg hbase ha hb hc
  have hs := D_swap hg base a c
  unfold D at hs ⊢
  omega

theorem square_D {f g : Tri n} (hf : f ∈ N.faces) (hg : g ∈ N.faces)
    {base a b c d : Fin n} (hbase : Corner f base)
    (ha : Corner f a) (hb : Corner f b) (hc : Corner f c) (hd : Corner f d) (diag : Bool) :
    squareCount a b c d diag g = D base a b g - D base d c g + D base b c g - D base a d g := by
  have habc := area_D hf hg hbase ha hb hc
  have hacd := area_D hf hg hbase ha hc hd
  have habd := area_D hf hg hbase ha hb hd
  have hbcd := area_D hf hg hbase hb hc hd
  have hca := D_swap hg base c a
  have hda := D_swap hg base d a
  have hdc := D_swap hg base d c
  have hdb := D_swap hg base d b
  cases diag <;> simp only [squareCount,squareTriangles,Bool.false_eq_true,↓reduceIte,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  all_goals omega

theorem fin_telescope {d : ℕ} (F : Fin (d+1) → ℤ) :
    (∑ i : Fin d, (F i.succ - F i.castSucc)) = F (Fin.last d) - F 0 := by
  have h1 := Fin.sum_univ_succ F
  have h2 := Fin.sum_univ_castSucc F
  rw [Finset.sum_sub_distrib]
  omega

/-- Rectangular grids, without identification of the vertical sides. -/
def gridCount {T M : ℕ} (r : Fin (T+1) → Fin (M+1) → Fin n)
    (diag : Fin T → Fin M → Bool) (g : Tri n) : ℤ :=
  ∑ t : Fin T, ∑ i : Fin M,
    squareCount (r t.castSucc i.castSucc) (r t.castSucc i.succ)
      (r t.succ i.succ) (r t.succ i.castSucc) (diag t i) g

def sideSum {M : ℕ} (base : Fin n) (r : Fin (M+1) → Fin n) (g : Tri n) : ℤ :=
  ∑ i : Fin M, D base (r i.castSucc) (r i.succ) g

theorem grid_boundary {T M : ℕ} (r : Fin (T+1) → Fin (M+1) → Fin n)
    (diag : Fin T → Fin M → Bool) {f g : Tri n} (hf : f ∈ N.faces) (hg : g ∈ N.faces)
    {base : Fin n} (hbase : Corner f base) (hr : ∀ t i, Corner f (r t i)) :
    gridCount r diag g = sideSum base (r 0) g - sideSum base (r (Fin.last T)) g +
      sideSum base (fun t => r t (Fin.last M)) g - sideSum base (fun t => r t 0) g := by
  unfold gridCount
  simp_rw [square_D hf hg hbase (hr _ _) (hr _ _) (hr _ _) (hr _ _)]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have hH : (∑ t : Fin T, ((∑ i : Fin M, D base (r t.castSucc i.castSucc) (r t.castSucc i.succ) g) -
      ∑ i : Fin M, D base (r t.succ i.castSucc) (r t.succ i.succ) g)) =
      sideSum base (r 0) g - sideSum base (r (Fin.last T)) g := by
    have h := fin_telescope (fun t => sideSum base (r t) g)
    unfold sideSum at h ⊢
    rw [Finset.sum_sub_distrib] at h ⊢
    omega
  have hV (t : Fin T) :
      (∑ i : Fin M, D base (r t.castSucc i.succ) (r t.succ i.succ) g) -
      (∑ i : Fin M, D base (r t.castSucc i.castSucc) (r t.succ i.castSucc) g) =
      D base (r t.castSucc (Fin.last M)) (r t.succ (Fin.last M)) g -
      D base (r t.castSucc 0) (r t.succ 0) g := by
    have h := fin_telescope (fun i => D base (r t.castSucc i) (r t.succ i) g)
    simpa only [Finset.sum_sub_distrib] using h
  have hV' := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun t _ => hV t)
  simp only [Finset.sum_sub_distrib] at hV'
  simp only [Finset.sum_sub_distrib] at hH
  dsimp only [sideSum] at hH ⊢
  omega

/-- A path using only two labels has the same D integral as its endpoints. -/
theorem side_two {d : ℕ} {g : Tri n} (hg : g ∈ N.faces) (base a b : Fin n)
    (r : Fin (d+1) → Fin n) (hr : ∀ i, r i = a ∨ r i = b) :
    sideSum base r g = D base (r 0) (r (Fin.last d)) g := by
  have hadd (x y z : Fin n) (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
      D base x y g + D base y z g = D base x z g := by
    have hself (u : Fin n) : D base u u g = 0 :=
      faceMatch_eq_zero_of_degenerate (N.distinct g hg) (Or.inr (Or.inl rfl))
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
      simp only [hx,hy,hz,hself,zero_add,add_zero]
    all_goals linarith [D_swap hg base a b,D_swap hg base b a]
  have hstep (i : Fin d) : D base (r i.castSucc) (r i.succ) g =
      D base (r 0) (r i.succ) g - D base (r 0) (r i.castSucc) g := by
    have h := hadd (r 0) (r i.castSucc) (r i.succ) (hr _) (hr _) (hr _)
    omega
  unfold sideSum
  simp_rw [hstep]
  rw [fin_telescope (fun i => D base (r 0) (r i) g)]
  have hz : D base (r 0) (r 0) g = 0 :=
    faceMatch_eq_zero_of_degenerate (N.distinct g hg) (Or.inr (Or.inl rfl))
  rw [hz,sub_zero]

/-- The count on one coarse triangle. A refined triangular mesh can be extended
across its opposite half-square by collapsing to its diagonal boundary. This
statement permits arbitrary subdivision labels on each of the three sides. -/
theorem triangle_grid_count {T M : ℕ} (r : Fin (T+1) → Fin (M+1) → Fin n)
    (diag : Fin T → Fin M → Bool) {f g : Tri n} (hf : f ∈ N.faces) (hg : g ∈ N.faces)
    {a b c : Fin n} (ha : Corner f a) (hb : Corner f b) (hc : Corner f c)
    (hr : ∀ t i, Corner f (r t i))
    (hbottom : ∀ i, r 0 i = a ∨ r 0 i = b)
    (htop : ∀ i, r (Fin.last T) i = c ∨ r (Fin.last T) i = b)
    (hleft : ∀ t, r t 0 = a ∨ r t 0 = c)
    (hright : ∀ t, r t (Fin.last M) = b)
    (h00 : r 0 0 = a) (h0M : r 0 (Fin.last M) = b)
    (hT0 : r (Fin.last T) 0 = c) :
    gridCount r diag g = faceMatch (a,b,c) g := by
  rw [grid_boundary r diag hf hg ha hr,
    side_two hg a a b (r 0) hbottom,
    side_two hg a c b (r (Fin.last T)) htop,
    side_two hg a b b (fun t => r t (Fin.last M)) (fun t => Or.inl (hright t)),
    side_two hg a a c (fun t => r t 0) hleft]
  rw [h00,h0M,hT0,hright]
  have hz (u : Fin n) : D a u u g = 0 :=
    faceMatch_eq_zero_of_degenerate (N.distinct g hg) (Or.inr (Or.inl rfl))
  have h1 := area_D hf hg ha ha hb hc
  have h2 := D_swap hg a c b
  have h3 := D_swap hg a c a
  rw [hz]
  omega

end Chambers.R239
