import Chambers.Hex.Lower.Grid239

set_option maxHeartbeats 4000000
namespace Chambers.R239
open R237
variable {n : ℕ} {N : Net n}

/-- The vertical prism on an ordered edge, with the old-minus-new convention. -/
def prism (a b A B : Fin n) (g : Tri n) : ℤ := squareCount a b B A false g

def PairTri (a b c A B C : Fin n) : Prop :=
  ∃ f ∈ N.faces, Corner f a ∧ Corner f b ∧ Corner f c ∧
    Corner f A ∧ Corner f B ∧ Corner f C

theorem triangle_prism {a b c A B C : Fin n} (h : PairTri (N := N) a b c A B C)
    {g : Tri n} (hg : g ∈ N.faces) :
    faceMatch (a,b,c) g - faceMatch (A,B,C) g =
      prism a b A B g + prism b c B C g + prism c a C A g := by
  obtain ⟨f,hf,ha,hb,hc,hA,hB,hC⟩ := h
  have h1 := area_D hf hg ha ha hb hc
  have h2 := area_D hf hg ha hA hB hC
  have hp1 := square_D hf hg ha ha hb hB hA false
  have hp2 := square_D hf hg ha hb hc hC hB false
  have hp3 := square_D hf hg ha hc ha hA hC false
  unfold prism
  omega

theorem prism_reverse {a b A B c C : Fin n} (h : PairTri (N := N) a b c A B C)
    {g : Tri n} (hg : g ∈ N.faces) :
    prism a b A B g = -prism b a B A g := by
  obtain ⟨f,hf,ha,hb,_,hA,hB,_⟩ := h
  have h1 := square_D hf hg ha ha hb hB hA false
  have h2 := square_D hf hg ha hb ha hA hB false
  have hs := D_swap hg a b a
  have hs' := D_swap hg a B A
  unfold prism
  omega

/-- Common carrier data are supplied separately for the two triangles of a square. -/
def PairSquare (a b c d A B C D' : Fin n) (diag : Bool) : Prop :=
  if diag then PairTri (N := N) a b d A B D' ∧ PairTri (N := N) b c d B C D'
  else PairTri (N := N) a b c A B C ∧ PairTri (N := N) a c d A C D'

theorem square_prism {a b c d A B C D' : Fin n} {diag : Bool}
    (h : PairSquare (N := N) a b c d A B C D' diag) {g : Tri n} (hg : g ∈ N.faces) :
    squareCount a b c d diag g - squareCount A B C D' diag g =
      prism a b A B g - prism d c D' C g + prism b c B C g - prism a d A D' g := by
  cases diag
  · obtain ⟨h1,h2⟩ := h
    have ht1 := triangle_prism h1 hg
    have ht2 := triangle_prism h2 hg
    have hr1 := prism_reverse h2 hg
    have hr2 : prism d a D' A g = -prism a d A D' g := by
      obtain ⟨f,hf,ha,hc,hd,hA,hC,hD⟩ := h2
      exact prism_reverse ⟨f,hf,hd,ha,hc,hD,hA,hC⟩ hg
    have hr3 : prism c d C D' g = -prism d c D' C g := by
      obtain ⟨f,hf,ha,hc,hd,hA,hC,hD⟩ := h2
      exact prism_reverse ⟨f,hf,hc,hd,ha,hC,hD,hA⟩ hg
    simp only [squareCount,squareTriangles,Bool.false_eq_true,↓reduceIte,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  · obtain ⟨h1,h2⟩ := h
    have ht1 := triangle_prism h1 hg
    have ht2 := triangle_prism h2 hg
    have hr1 : prism d b D' B g = -prism b d B D' g := by
      obtain ⟨f,hf,ha,hb,hd,hA,hB,hD⟩ := h1
      exact prism_reverse ⟨f,hf,hd,hb,ha,hD,hB,hA⟩ hg
    have hr2 : prism d a D' A g = -prism a d A D' g := by
      obtain ⟨f,hf,ha,hb,hd,hA,hB,hD⟩ := h1
      exact prism_reverse ⟨f,hf,hd,ha,hb,hD,hA,hB⟩ hg
    have hr3 : prism c d C D' g = -prism d c D' C g := by
      obtain ⟨f,hf,hb,hc,hd,hB,hC,hD⟩ := h2
      exact prism_reverse ⟨f,hf,hc,hd,hb,hC,hD,hB⟩ hg
    simp only [squareCount,squareTriangles,↓reduceIte,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega

def prismSide {M : ℕ} (r s : Fin (M+1) → Fin n) (g : Tri n) : ℤ :=
  ∑ i : Fin M, prism (r i.castSucc) (r i.succ) (s i.castSucc) (s i.succ) g

/-- All interior prisms cancel. Only the four boundary paths remain. -/
theorem grid_prism_boundary {T M : ℕ}
    (r s : Fin (T+1) → Fin (M+1) → Fin n) (diag : Fin T → Fin M → Bool)
    (h : ∀ t i, PairSquare (N := N)
      (r t.castSucc i.castSucc) (r t.castSucc i.succ) (r t.succ i.succ) (r t.succ i.castSucc)
      (s t.castSucc i.castSucc) (s t.castSucc i.succ) (s t.succ i.succ) (s t.succ i.castSucc) (diag t i))
    {g : Tri n} (hg : g ∈ N.faces) :
    gridCount r diag g - gridCount s diag g =
      prismSide (r 0) (s 0) g - prismSide (r (Fin.last T)) (s (Fin.last T)) g +
      prismSide (fun t => r t (Fin.last M)) (fun t => s t (Fin.last M)) g -
      prismSide (fun t => r t 0) (fun t => s t 0) g := by
  unfold gridCount
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib,square_prism (h _ _) hg]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have hH := fin_telescope (fun t => prismSide (r t) (s t) g)
  simp only [Finset.sum_sub_distrib,prismSide] at hH
  have hV (t : Fin T) := fin_telescope (fun i =>
    prism (r t.castSucc i) (r t.succ i) (s t.castSucc i) (s t.succ i) g)
  have hV' := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun t _ => hV t)
  simp only [Finset.sum_sub_distrib] at hV'
  dsimp only [prismSide]
  omega

/-- Two labellings of a triangulated cylinder have the same count if they are
cofacial triangle by triangle, periodic on the sides, and constant at both poles. -/
theorem grid_count_eq {T M : ℕ}
    (r s : Fin (T+1) → Fin (M+1) → Fin n) (diag : Fin T → Fin M → Bool)
    (h : ∀ t i, PairSquare (N := N)
      (r t.castSucc i.castSucc) (r t.castSucc i.succ) (r t.succ i.succ) (r t.succ i.castSucc)
      (s t.castSucc i.castSucc) (s t.castSucc i.succ) (s t.succ i.succ) (s t.succ i.castSucc) (diag t i))
    (hrp : ∀ t, r t (Fin.last M) = r t 0) (hsp : ∀ t, s t (Fin.last M) = s t 0)
    (hr0 : ∀ i, r 0 i = r 0 0) (hs0 : ∀ i, s 0 i = s 0 0)
    (hrT : ∀ i, r (Fin.last T) i = r (Fin.last T) 0)
    (hsT : ∀ i, s (Fin.last T) i = s (Fin.last T) 0)
    {g : Tri n} (hg : g ∈ N.faces) : gridCount r diag g = gridCount s diag g := by
  have hb := grid_prism_boundary r s diag h hg
  have hz (a A : Fin n) : prism a a A A g = 0 := by
    simp [prism,squareCount,squareTriangles,
      faceMatch_eq_zero_of_degenerate (N.distinct g hg) (Or.inl (rfl : a = a)),
      faceMatch_eq_zero_of_degenerate (N.distinct g hg) (Or.inr (Or.inl (rfl : A = A)))]
  have h0 : prismSide (r 0) (s 0) g = 0 := by
    unfold prismSide
    simp_rw [hr0,hs0,hz]
    simp
  have hT : prismSide (r (Fin.last T)) (s (Fin.last T)) g = 0 := by
    unfold prismSide
    simp_rw [hrT,hsT,hz]
    simp
  simp only [hrp,hsp,h0,hT,sub_self] at hb
  omega

end Chambers.R239
