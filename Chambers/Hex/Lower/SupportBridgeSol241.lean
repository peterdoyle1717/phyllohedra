import Chambers.Hex.Lower.LMovie240
import Chambers.Hex.Lower.RepeatSol241

set_option maxHeartbeats 4000000
namespace Chambers.R241Sol
open Lat R237 R238 R239 R240Sol
variable {n : ℕ} {N : Net n}
local notation "I" => unitInterval

/-- Opus's full-cell support condition, factored out for reuse. -/
def FullSupport {T M : ℕ} (G : I × I → N.Pt)
    (r : Fin (T+1) → Fin (M+1) → Fin n) : Prop :=
  ∀ (a : Fin T) (i : Fin M) (t s : I),
    (a : ℝ) ≤ T * (t : ℝ) → (T : ℝ) * (t : ℝ) ≤ a+1 →
    (i : ℝ) ≤ M * (s : ℝ) → (M : ℝ) * (s : ℝ) ≤ i+1 →
    ∀ v ∈ [r a.castSucc i.castSucc,r a.castSucc i.succ,r a.succ i.succ,r a.succ i.castSucc],
      0 < (G (t,s) : Fin n → ℝ) v

theorem fullSupport_iff_cellSupport {T M : ℕ} (hT : 0 < T) (hM : 0 < M)
    (G : I × I → N.Pt) (r : Fin (T+1) → Fin (M+1) → Fin n) :
    FullSupport G r ↔ CellSupport hT hM G r := by
  constructor
  · intro h a i u x
    have ht := cellPoint_scale hT a u
    have hs := cellPoint_scale hM i x
    have hp := h a i (cellPoint hT a u) (cellPoint hM i x)
      (by rw [ht]; linarith [u.2.1]) (by rw [ht]; linarith [u.2.2])
      (by rw [hs]; linarith [x.2.1]) (by rw [hs]; linarith [x.2.2])
    exact ⟨hp _ (by simp),hp _ (by simp),hp _ (by simp),hp _ (by simp)⟩
  · intro h a i t s hta htb hsa hsb v hv
    let u : I := ⟨(T:ℝ)*t-a,by constructor <;> linarith⟩
    let x : I := ⟨(M:ℝ)*s-i,by constructor <;> linarith⟩
    have ht : cellPoint hT a u = t := by
      apply Subtype.ext
      dsimp [cellPoint,u]
      field_simp
      ring
    have hs : cellPoint hM i x = s := by
      apply Subtype.ext
      dsimp [cellPoint,x]
      field_simp
      ring
    have hp := h a i u x
    dsimp only at hp
    rw [ht,hs] at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    exacts [hp.1,hp.2.1,hp.2.2.1,hp.2.2.2]

theorem FullSupport.repeatSlots {T M d : ℕ} (hd : 0 < d)
    {G : I × I → N.Pt} {r : Fin (T+1) → Fin (M+1) → Fin n} (h : FullSupport G r) :
    FullSupport G (repeatSlots hd r) := by
  intro a j t s hta htb hsa hsb v hv
  obtain ⟨⟨q,l⟩,rfl⟩ := (finProdFinEquiv : Fin M × Fin d ≃ Fin (M*d)).surjective j
  have hj : ((finProdFinEquiv (q,l) : Fin (M*d)) : ℝ) = (l:ℝ)+(d:ℝ)*q := by
    change (((l.val+d*q.val : ℕ)) : ℝ) = _
    push_cast
    rfl
  have hdl : (0:ℝ) < d := by exact_mod_cast hd
  have hl : (l:ℝ)+1 ≤ d := by exact_mod_cast l.isLt
  have hl0 : (0:ℝ) ≤ l := Nat.cast_nonneg _
  rw [hj] at hsa hsb
  push_cast at hsa hsb
  have hqlo : (q:ℝ) ≤ M*(s:ℝ) := by nlinarith
  have hqhi : (M:ℝ)*(s:ℝ) ≤ q+1 := by nlinarith
  apply h a q t s hta htb hqlo hqhi v
  simp only [R241Sol.repeatSlots,slotIndex_castSucc hd,slotIndex_succ hd] at hv
  split_ifs at hv
  · exact hv
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hv ⊢
    tauto

/-- Slot repetition with arbitrary fine-grid diagonals under the full support hypothesis. -/
theorem gridCount_repeatSlots_any {T M d : ℕ} (hT : 0 < T) (hM : 0 < M) (hd : 0 < d)
    {G : I × I → N.Pt} {r : Fin (T+1) → Fin (M+1) → Fin n} (h : FullSupport G r)
    (diag : Fin T → Fin M → Bool) (fine : Fin T → Fin (M*d) → Bool)
    {g : Tri n} (hg : g ∈ N.faces) :
    gridCount (repeatSlots hd r) fine g = gridCount r diag g := by
  rw [((fullSupport_iff_cellSupport hT (Nat.mul_pos hM hd) G _).mp (h.repeatSlots hd)).diagonal_independent
    fine (repeatDiag hd diag) hg]
  exact gridCount_repeatSlots hd r diag hg

/-- The repaired Q2 interface: the sole additional premise is 0 < ν. -/
def HypQ2Positive (N : Net n) : Prop :=
  ∀ (c : ℕ) (hc : 0 < c) (W : EdgeSweep N c) (hT : 0 < W.T), W.IsSweep →
  ∀ G : C(S2,N.Pt),
    (∀ t s v, 0 < fillPath W hc hT t s v → 0 < (G (polar (t,s)) : Fin n → ℝ) v) →
  ∀ μ ν : ℕ, 0 < μ → 0 < ν → μ ∣ ν →
  ∀ r : Fin (ν*W.T+1) → Fin (μ*c+1) → Fin n,
    (∀ a, r a (Fin.last _) = r a 0) →
    (∀ i, r 0 i = r 0 0) → (∀ i, r (Fin.last _) i = r (Fin.last _) 0) →
    FullSupport (fun p => G (polar p)) r →
    ∀ diag, ∀ f ∈ N.faces, gridCount r diag f = W.signedCount f

theorem hypQ2Positive_iff_Q2Target (N : Net n) : HypQ2Positive N ↔ R240Sol.Q2Target N := by
  constructor
  · intro h c hc W hT hW μ ν hμ hν hdiv G hcover r hcell hrp hr0 hrT diag f hf
    exact h c hc W hT hW G hcover μ ν hμ hν hdiv r hrp hr0 hrT
      ((fullSupport_iff_cellSupport (Nat.mul_pos hν hT) (Nat.mul_pos hμ hc) _ _).mpr hcell) diag f hf
  · intro h c hc W hT hW G hcover μ ν hμ hν hdiv r hrp hr0 hrT hs diag f hf
    exact h c hc W hT hW μ ν hμ hν hdiv G hcover r
      ((fullSupport_iff_cellSupport (Nat.mul_pos hν hT) (Nat.mul_pos hμ hc) _ _).mp hs)
      hrp hr0 hrT diag f hf

/-- Equal refinement, with an explicit column count to avoid dependent casts. -/
def EqualRefinementTarget (N : Net n) : Prop :=
  ∀ (c : ℕ) (hc : 0 < c) (W : EdgeSweep N c) (hT : 0 < W.T), W.IsSweep →
  ∀ G : C(S2,N.Pt),
    (∀ t s v, 0 < fillPath W hc hT t s v → 0 < (G (polar (t,s)) : Fin n → ℝ) v) →
  ∀ ν : ℕ, 0 < ν → ∀ M : ℕ, M=ν*c →
  ∀ r : Fin (ν*W.T+1) → Fin (M+1) → Fin n,
    (∀ a, r a (Fin.last _) = r a 0) →
    (∀ i, r 0 i = r 0 0) → (∀ i, r (Fin.last _) i = r (Fin.last _) 0) →
    FullSupport (fun p => G (polar p)) r →
    ∀ diag, ∀ f ∈ N.faces, gridCount r diag f = W.signedCount f

/-- The μ-divides-ν case reduces to equal refinement by supported slot repetition. -/
theorem hypQ2Positive_of_equalRefinement (heq : EqualRefinementTarget N) : HypQ2Positive N := by
  intro c hc W hT hW G hcover μ ν hμ hν hdiv r hrp hr0 hrT hs diag f hf
  obtain ⟨d,rfl⟩ := hdiv
  have hd : 0 < d := by
    by_contra h
    have hz : d=0 := by omega
    simp [hz] at hν
  have hb := heq c hc W hT hW G hcover (μ*d) hν ((μ*c)*d) (by ring)
    (R241Sol.repeatSlots hd r)
    (by intro a; simpa [R241Sol.repeatSlots] using hrp a)
    (by intro i; simpa [R241Sol.repeatSlots] using hr0 (slotIndex hd i))
    (by intro i; simpa [R241Sol.repeatSlots] using hrT (slotIndex hd i))
    (hs.repeatSlots hd) (repeatDiag hd diag) f hf
  rw [gridCount_repeatSlots hd r diag hf] at hb
  exact hb

end Chambers.R241Sol
