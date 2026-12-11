import Chambers.Hex.Lower.TriangleMeshSol240

noncomputable section
namespace Chambers.R240Sol
open Lat R237 R238 R239 Chambers.Filled
variable {n : ℕ} {N : Net n}
local notation "I" => unitInterval

/-- The count of a supported label grid, as a statement; proved for every net (`R242Sol.hypQ2Positive`, with
`R241Sol.hypQ2Positive_iff_Q2Target`). -/
def Q2Target (N : Net n) : Prop :=
  ∀ (c : ℕ) (hc : 0 < c) (W : EdgeSweep N c) (hT : 0 < W.T), W.IsSweep →
  ∀ (μ ν : ℕ) (hμ : 0 < μ) (hν : 0 < ν), μ ∣ ν →
  ∀ (G : C(S2,N.Pt)),
    (∀ t s v, 0 < fillPath W hc hT t s v → 0 < (G (polar (t,s)) : Fin n → ℝ) v) →
  ∀ (r : Fin (ν * W.T + 1) → Fin (μ * c + 1) → Fin n),
    CellSupport (Nat.mul_pos hν hT) (Nat.mul_pos hμ hc) (fun p => G (polar p)) r →
    (∀ t, r t (Fin.last (μ*c)) = r t 0) →
    (∀ i, r 0 i = r 0 0) →
    (∀ i, r (Fin.last (ν*W.T)) i = r (Fin.last (ν*W.T)) 0) →
  ∀ diag : Fin (ν*W.T) → Fin (μ*c) → Bool, ∀ f ∈ N.faces, gridCount r diag f = W.signedCount f

/-- A supported label chosen as a function of the surface point, so equal points get equal labels. -/
theorem point_has_label (x : N.Pt) : ∃ v, 0 < (x : Fin n → ℝ) v := by
  obtain ⟨v,hv⟩ := exists_large_coordinate x
  exact ⟨v,by linarith⟩

def pointLabel (x : N.Pt) : Fin n := Classical.choose (point_has_label x)

theorem pointLabel_pos (x : N.Pt) : 0 < (x : Fin n → ℝ) (pointLabel x) :=
  Classical.choose_spec (point_has_label x)

def sampleLabels {T M : ℕ} (G : I × I → N.Pt) : Fin (T+1) → Fin (M+1) → Fin n :=
  fun t i => pointLabel (G (br (c := T) t.val,br (c := M) i.val))

theorem br_zero {D : ℕ} (hD : 0 < D) : br (c := D) 0 = (0 : I) := by
  apply Subtype.ext
  rw [br_val hD 0 (Nat.zero_le _)]
  simp

theorem br_last {D : ℕ} (hD : 0 < D) : br (c := D) D = (1 : I) := by
  apply Subtype.ext
  rw [br_val hD D le_rfl]
  simp [hD.ne']

theorem sampleLabels_periodic {T M : ℕ} (hM : 0 < M) (G : I × I → N.Pt)
    (hG : ∀ t, G (t,0) = G (t,1)) :
    ∀ t : Fin (T+1), sampleLabels (T := T) (M := M) G t (Fin.last M) = sampleLabels (T := T) (M := M) G t 0 := by
  intro t
  simp only [sampleLabels,Fin.val_last,Fin.val_zero,br_zero hM,br_last hM,hG]

theorem sampleLabels_poles {T M : ℕ} (hT : 0 < T) (G : I × I → N.Pt)
    (h0 : ∀ s, G (0,s) = G (0,0)) (h1 : ∀ s, G (1,s) = G (1,0)) :
    (∀ i : Fin (M+1), sampleLabels (T := T) (M := M) G 0 i = sampleLabels (T := T) (M := M) G 0 0) ∧
    (∀ i : Fin (M+1), sampleLabels (T := T) (M := M) G (Fin.last T) i = sampleLabels (T := T) (M := M) G (Fin.last T) 0) := by
  constructor <;> intro i
  · simp only [sampleLabels,Fin.val_zero,br_zero hT,h0]
  · simp only [sampleLabels,Fin.val_last,Fin.val_zero,br_last hT,h1]

/-- The global supported omega grid used by the proposed refinement argument. -/
def fillingLabels {c : ℕ} (W : EdgeSweep N c) (hc : 0 < c) (hT : 0 < W.T) (hW : W.ValidFamily)
    (T M : ℕ) : Fin (T+1) → Fin (M+1) → Fin n :=
  sampleLabels (fun p => (filledCylinder W hc hT hW) p)

theorem fillingLabels_supported {c : ℕ} (W : EdgeSweep N c) (hc : 0 < c) (hT : 0 < W.T)
    (hW : W.ValidFamily) (T M : ℕ) (t : Fin (T+1)) (i : Fin (M+1)) :
    0 < fillPath W hc hT (br (c := T) t.val) (br (c := M) i.val)
      (fillingLabels W hc hT hW T M t i) :=
  pointLabel_pos ((filledCylinder W hc hT hW) (br (c := T) t.val,br (c := M) i.val))

theorem fillingLabels_boundary {c T M : ℕ} (W : EdgeSweep N c) (hc : 0 < c) (hT : 0 < W.T)
    (hW : W.ValidFamily) (hT' : 0 < T) (hM : 0 < M) :
    (∀ t, fillingLabels W hc hT hW T M t (Fin.last M) = fillingLabels W hc hT hW T M t 0) ∧
    (∀ i, fillingLabels W hc hT hW T M 0 i = fillingLabels W hc hT hW T M 0 0) ∧
    (∀ i, fillingLabels W hc hT hW T M (Fin.last T) i = fillingLabels W hc hT hW T M (Fin.last T) 0) := by
  have hseam : ∀ t, (filledCylinder W hc hT hW) (t,0) = (filledCylinder W hc hT hW) (t,1) := by
    intro t
    apply Subtype.ext
    exact fill_seam W hc hT t
  have h0 : ∀ s, (filledCylinder W hc hT hW) (0,s) = (filledCylinder W hc hT hW) (0,0) := by
    intro s
    apply Subtype.ext
    exact (fill_zero W hc hT hW s).trans (fill_zero W hc hT hW 0).symm
  have h1 : ∀ s, (filledCylinder W hc hT hW) (1,s) = (filledCylinder W hc hT hW) (1,0) := by
    intro s
    apply Subtype.ext
    exact (fill_one W hc hT hW s).trans (fill_one W hc hT hW 0).symm
  exact ⟨sampleLabels_periodic hM _ hseam,sampleLabels_poles hT' _ h0 h1⟩

/-- Each small square inherits the diagonal of its containing coarse square. -/
def uniformDiag {c : ℕ} (W : EdgeSweep N c) (hc : 0 < c) {ν : ℕ} (hν : 0 < ν)
    (t : Fin (ν * W.T)) (i : Fin (ν * c)) : Bool :=
  W.diag ⟨t.val / ν, (Nat.div_lt_iff_lt_mul hν).mpr (by simpa only [Nat.mul_comm] using t.isLt)⟩
    (slotMod hc (i.val / ν))

/-- The outstanding global count identity for this concrete supported grid and these diagonals. -/
def UniformRefinementTarget {c : ℕ} (W : EdgeSweep N c) (hc : 0 < c) (hT : 0 < W.T)
    (hW : W.ValidFamily) : Prop :=
  ∀ (ν : ℕ) (hν : 0 < ν), ∀ f ∈ N.faces,
    gridCount (fillingLabels W hc hT hW (ν*W.T) (ν*c)) (uniformDiag W hc hν) f = W.signedCount f

end Chambers.R240Sol
