import Chambers.Hex.Lower.TheoremPSol240
import Chambers.Hex.Lower.GridSweep239
import Chambers.Hex.Filled

set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R240Sol
open Lat R237 R238 R239 Chambers.Filled
variable {n : ℕ} {N : Net n}
local notation "I" => unitInterval

/-- Local coordinates on a closed grid cell. -/
def cellPoint {D : ℕ} (hD : 0 < D) (i : Fin D) (u : I) : I :=
  ⟨((i : ℝ) + u) / D, by
    constructor
    · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) u.2.1) (Nat.cast_nonneg _)
    · apply (div_le_one (Nat.cast_pos.mpr hD)).mpr
      have hi : (i : ℝ) + 1 ≤ D := by exact_mod_cast i.isLt
      linarith [u.2.2]⟩

theorem cellPoint_scale {D : ℕ} (hD : 0 < D) (i : Fin D) (u : I) :
    (D : ℝ) * cellPoint hD i u = (i : ℝ) + u := by
  dsimp [cellPoint]
  field_simp

theorem fillPath_cell {c : ℕ} (W : EdgeSweep N c) (hc : 0 < c) (hT : 0 < W.T)
    (t : Fin W.T) (i : Fin c) (u x : I) :
    fillPath W hc hT (cellPoint hT t u) (cellPoint hc i x) =
      sq (W.diag t i) (Pi.single (W.row t.castSucc i) 1)
        (Pi.single (W.row t.castSucc (next i)) 1)
        (Pi.single (W.row t.succ (next i)) 1) (Pi.single (W.row t.succ i) 1) u x := by
  have hscale := cellPoint_scale hT t u
  have hscale' := cellPoint_scale hc i x
  have h1 : (t : ℝ) ≤ W.T * (cellPoint hT t u : ℝ) := by rw [hscale]; linarith [u.2.1]
  have h2 : (W.T : ℝ) * (cellPoint hT t u : ℝ) ≤ (t : ℝ) + 1 := by rw [hscale]; linarith [u.2.2]
  rw [fill_eq_step W hc hT t _ _ h1 h2]
  have hu : Set.projIcc (0:ℝ) 1 zero_le_one ((W.T:ℝ)*cellPoint hT t u-t) = u := by
    rw [hscale,add_sub_cancel_left,Set.projIcc_of_mem _ u.2]
  rw [hu]
  rw [strip_eq_step hc _ _ _ u (i := i.val)
    (by rw [hscale']; exact le_add_of_nonneg_right x.2.1)
    (by rw [hscale']; linarith [x.2.2])]
  simp only [slotMod_val,← next_slotMod,hscale',add_sub_cancel_left]

/-- The two triangle centres, in (time,slot) coordinates. -/
def squareCentre (d second : Bool) : I × I :=
  if d then
    if second then (⟨2/3,by norm_num⟩,⟨2/3,by norm_num⟩)
    else (⟨1/3,by norm_num⟩,⟨1/3,by norm_num⟩)
  else
    if second then (⟨2/3,by norm_num⟩,⟨1/3,by norm_num⟩)
    else (⟨1/3,by norm_num⟩,⟨2/3,by norm_num⟩)

def squareTri (a b c d : Fin n) (diag second : Bool) : Tri n :=
  if diag then (if second then (b,c,d) else (a,b,d)) else (if second then (a,c,d) else (a,b,c))

def barycentre (f : Tri n) : Fin n → ℝ :=
  (1/3 : ℝ) • (Pi.single f.1 1 : Fin n → ℝ) + (1/3 : ℝ) • (Pi.single f.2.1 1 : Fin n → ℝ) + (1/3 : ℝ) • (Pi.single f.2.2 1 : Fin n → ℝ)

theorem squareCentre_value (a b c d : Fin n) (diag second : Bool) :
    sq diag (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) (Pi.single d 1)
      (squareCentre diag second).1 (squareCentre diag second).2 =
      barycentre (squareTri a b c d diag second) := by
  cases diag <;> cases second <;> norm_num [Filled.sq,squareCentre,squareTri,barycentre]

theorem barycentre_pos (f : Tri n) {v : Fin n} (hv : Corner f v) : 0 < barycentre f v := by
  rcases f with ⟨a,b,c⟩
  rcases hv with rfl | rfl | rfl <;>
    simp only [barycentre,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  all_goals split_ifs <;> norm_num

theorem pairTri_of_support (p : N.Pt) {a b c A B C : Fin n}
    (ha : 0 < (p : Fin n → ℝ) a) (hb : 0 < (p : Fin n → ℝ) b) (hc : 0 < (p : Fin n → ℝ) c)
    (hA : 0 < (p : Fin n → ℝ) A) (hB : 0 < (p : Fin n → ℝ) B) (hC : 0 < (p : Fin n → ℝ) C) :
    PairTri (N := N) a b c A B C := by
  obtain ⟨_,_,f,hf,hs⟩ := p.property
  refine ⟨f,hf,?_,?_,?_,?_,?_,?_⟩
  all_goals simpa only [Corner,Tri.verts,Finset.mem_insert,Finset.mem_singleton] using hs _ (by linarith)

/-- The full-cell support condition of Q2, written with local coordinates on each closed cell. -/
def CellSupport {T M : ℕ} (hT : 0 < T) (hM : 0 < M) (G : I × I → N.Pt)
    (r : Fin (T+1) → Fin (M+1) → Fin n) : Prop :=
  ∀ t i u x,
    let p := G (cellPoint hT t u,cellPoint hM i x)
    0 < (p : Fin n → ℝ) (r t.castSucc i.castSucc) ∧
    0 < (p : Fin n → ℝ) (r t.castSucc i.succ) ∧
    0 < (p : Fin n → ℝ) (r t.succ i.succ) ∧
    0 < (p : Fin n → ℝ) (r t.succ i.castSucc)

theorem squareCount_diagonal {f g : Tri n} (hf : f ∈ N.faces) (hg : g ∈ N.faces)
    {a b c d : Fin n} (ha : Corner f a) (hb : Corner f b) (hc : Corner f c) (hd : Corner f d)
    (diag diag' : Bool) : squareCount a b c d diag g = squareCount a b c d diag' g := by
  rw [square_D hf hg ha ha hb hc hd diag,square_D hf hg ha ha hb hc hd diag']

/-- The requested arbitrary-diagonal freedom follows directly from the cell hypothesis. -/
theorem CellSupport.diagonal_independent {T M : ℕ} {hT : 0 < T} {hM : 0 < M}
    {G : I × I → N.Pt} {r : Fin (T+1) → Fin (M+1) → Fin n} (h : CellSupport hT hM G r)
    (diag diag' : Fin T → Fin M → Bool) {f : Tri n} (hf : f ∈ N.faces) :
    gridCount r diag f = gridCount r diag' f := by
  unfold gridCount
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨ha,hb,hc,hd⟩ := h t i 0 0
  obtain ⟨_,_,F,hF,hs⟩ := (G (cellPoint hT t 0,cellPoint hM i 0)).property
  apply squareCount_diagonal hF hf
  all_goals simpa only [Corner,Tri.verts,Finset.mem_insert,Finset.mem_singleton] using hs _ (by linarith)

theorem pairSquare_of_centres {a b c d A B C D : Fin n} {diag : Bool}
    (h : ∀ second : Bool, ∃ p : N.Pt,
      (0 < (p : Fin n → ℝ) a ∧ 0 < (p : Fin n → ℝ) b ∧
        0 < (p : Fin n → ℝ) c ∧ 0 < (p : Fin n → ℝ) d) ∧
      ∀ v, Corner (squareTri A B C D diag second) v → 0 < (p : Fin n → ℝ) v) :
    PairSquare (N := N) a b c d A B C D diag := by
  obtain ⟨p,⟨ha,hb,hc,hd⟩,h1⟩ := h false
  obtain ⟨q,⟨ha',hb',hc',hd'⟩,h2⟩ := h true
  cases diag
  · change PairTri (N := N) a b c A B C ∧ PairTri (N := N) a c d A C D
    constructor
    · exact pairTri_of_support p ha hb hc (h1 A (Or.inl rfl))
        (h1 B (Or.inr (Or.inl rfl))) (h1 C (Or.inr (Or.inr rfl)))
    · exact pairTri_of_support q ha' hc' hd' (h2 A (Or.inl rfl))
        (h2 C (Or.inr (Or.inl rfl))) (h2 D (Or.inr (Or.inr rfl)))
  · change PairTri (N := N) a b d A B D ∧ PairTri (N := N) b c d B C D
    constructor
    · exact pairTri_of_support p ha hb hd (h1 A (Or.inl rfl))
        (h1 B (Or.inr (Or.inl rfl))) (h1 D (Or.inr (Or.inr rfl)))
    · exact pairTri_of_support q hb' hc' hd' (h2 B (Or.inl rfl))
        (h2 C (Or.inr (Or.inl rfl))) (h2 D (Or.inr (Or.inr rfl)))

/-- Derive the prism carrier from actual filling supports; no PairSquare field is supplied. -/
theorem CellSupport.to_pairSquare {c : ℕ} (W : EdgeSweep N c) (hc : 0 < c) (hT : 0 < W.T)
    {G : I × I → N.Pt}
    (hcover : ∀ t s v, 0 < fillPath W hc hT t s v → 0 < (G (t,s) : Fin n → ℝ) v)
    {r : Fin (W.T+1) → Fin (c+1) → Fin n} (hcell : CellSupport hT hc G r)
    (t : Fin W.T) (i : Fin c) :
    PairSquare (N := N)
      (r t.castSucc i.castSucc) (r t.castSucc i.succ) (r t.succ i.succ) (r t.succ i.castSucc)
      (W.row t.castSucc i) (W.row t.castSucc (next i)) (W.row t.succ (next i)) (W.row t.succ i) (W.diag t i) := by
  apply pairSquare_of_centres
  intro second
  let p := squareCentre (W.diag t i) second
  refine ⟨G (cellPoint hT t p.1,cellPoint hc i p.2),hcell t i p.1 p.2,?_⟩
  intro v hv
  apply hcover
  rw [fillPath_cell,squareCentre_value]
  exact barycentre_pos _ hv

/-- Q2 with μ = ν = 1, including arbitrary diagonals. -/
theorem Q2_coarse {c : ℕ} (W : EdgeSweep N c) (hc : 0 < c) (hT : 0 < W.T)
    (hW : W.IsSweep) {G : I × I → N.Pt}
    (hcover : ∀ t s v, 0 < fillPath W hc hT t s v → 0 < (G (t,s) : Fin n → ℝ) v)
    (r : Fin (W.T+1) → Fin (c+1) → Fin n) (hcell : CellSupport hT hc G r)
    (hrp : ∀ t, r t (Fin.last c) = r t 0)
    (hr0 : ∀ i, r 0 i = r 0 0) (hrT : ∀ i, r (Fin.last W.T) i = r (Fin.last W.T) 0)
    (diag : Fin W.T → Fin c → Bool) {f : Tri n} (hf : f ∈ N.faces) :
    gridCount r diag f = W.signedCount f := by
  rw [hcell.diagonal_independent diag W.diag hf]
  apply compare_to_sweep W hc r _ hrp hr0 hrT
    (fun i => hW.1.2.1 i (slotMod hc 0)) (fun i => hW.1.2.2.1 i (slotMod hc 0)) hf
  intro t i
  have h := hcell.to_pairSquare W hc hT hcover t i
  simpa only [unwrap,Fin.val_castSucc,Fin.val_succ,slotMod_val,← next_slotMod] using h

/-- The largest-coordinate lower bound uses only three-point support. -/
theorem exists_large_coordinate (x : N.Pt) : ∃ v, (1/3 : ℝ) ≤ (x : Fin n → ℝ) v := by
  obtain ⟨_,hs,f,hf,hsupp⟩ := x.property
  have hsub : (∑ v ∈ f.verts, (x : Fin n → ℝ) v) = 1 := by
    have h := Finset.sum_subset (Finset.subset_univ f.verts)
      (f := fun v => (x : Fin n → ℝ) v) (fun v _ hv => by
        by_contra hn
        exact hv (hsupp v hn))
    exact h.trans hs
  rcases f with ⟨a,b,c⟩
  obtain ⟨hab,hbc,hca⟩ := N.distinct _ hf
  simp [Tri.verts,hab,hbc,hca.symm] at hsub
  by_cases ha : (1/3 : ℝ) ≤ (x : Fin n → ℝ) a
  · exact ⟨a,ha⟩
  by_cases hb : (1/3 : ℝ) ≤ (x : Fin n → ℝ) b
  · exact ⟨b,hb⟩
  refine ⟨c,?_⟩
  linarith

theorem large_coordinate_persists {x y : Fin n → ℝ} {v : Fin n}
    (hv : (1/3 : ℝ) ≤ x v) (hxy : |x v - y v| < (1/6 : ℝ)) : 0 < y v := by
  have h := (abs_lt.mp hxy).2
  linarith

end Chambers.R240Sol
