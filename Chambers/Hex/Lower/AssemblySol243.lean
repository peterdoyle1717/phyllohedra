import Chambers.Hex.Lower.StripCountSol243
import Chambers.Hex.Lower.EqualTargetSol242
import Chambers.PartyLine
set_option maxHeartbeats 4000000
noncomputable section
open scoped ENNReal
namespace Chambers.R243Sol
open Lat R237 R238 R239 R240Sol R241Sol R242Sol
variable {n : ℕ} {N : Net n}

def idleStrip {c : ℕ} (r : Fin c → Fin n) (hr : N.IsRow r) : Strip N c where
  sweep := ⟨0,fun _ => r,fun t => Fin.elim0 t⟩
  rows := fun _ => hr
  vertical := fun t => Fin.elim0 t
  spans := by simp [EdgeSweep.triangles]

/-- A row carries the cyclic nonpause word of E. -/
def Carries {c : ℕ} (E : List (Fin n)) (r : Fin c → Fin n) : Prop :=
  ∃ k, red (List.ofFn r) = (red E).rotate k

/-- Zero-count transport between different slot placements of one loop. -/
def SameSlots (N : Net n) (c : ℕ) : Prop :=
  ∀ E (r s : Fin c → Fin n), N.IsRow r → N.IsRow s → Carries E r → Carries E s →
    ∃ P : Strip N c, P.sweep.row 0 = r ∧ P.sweep.row (Fin.last P.sweep.T) = s ∧
      ∀ f ∈ N.faces, P.sweep.signedCount f = 0

/-- Universal elementary SLOTS lifting, with the two-face count. -/
def SlotsJ (N : Net n) (c : ℕ) : Prop :=
  ∀ E E' D, CountedJ N c E E' D → loopLen E ≤ c →
    ∀ r : Fin c → Fin n, N.IsRow r → Carries E r →
    ∃ P : Strip N c, P.sweep.row 0 = r ∧ Carries E' (P.sweep.row (Fin.last P.sweep.T)) ∧
      ∀ f ∈ N.faces, P.sweep.signedCount f = D f

inductive LoopLink (N : Net n) (c : ℕ) :
    List (Fin n) → List (Fin n) → (Tri n → ℤ) → Prop
  | elementary {E E' D} (h : CountedJ N c E E' D) (hL : loopLen E ≤ c) :
      LoopLink N c E E' D
  | screw {d : ℕ} (hd : 0 < d) (hdc : d ≤ c)
      (R : CrossingWord N (2*d)) (x y : Fin (2*d) → Bool)
      (hx : ∀ i : Fin d, R.row x (evenIx i) = R.row x (oddIx i))
      (hy : ∀ i : Fin d, R.row y (oddIx i) = R.row y (evenIx (next i))) :
      LoopLink N c (List.ofFn (R.row x)) (List.ofFn (R.row y))
        (fun f => CrossingWord.passageSum R y f f.1 - CrossingWord.passageSum R x f f.1)

inductive LoopPath (N : Net n) (c : ℕ) :
    List (Fin n) → List (Fin n) → (Tri n → ℤ) → Prop
  | nil (E) : LoopPath N c E E (fun _ => 0)
  | cons {E E' E'' D D'} (h : LoopLink N c E E' D) (h' : LoopPath N c E' E'' D') :
      LoopPath N c E E'' (fun f => D f + D' f)

theorem realize_link {c : ℕ} (hSame : SameSlots N c) (hSlots : SlotsJ N c)
    {E E' D} (h : LoopLink N c E E' D) (r : Fin c → Fin n)
    (hr : N.IsRow r) (hcarry : Carries E r) :
    ∃ P : Strip N c, P.sweep.row 0 = r ∧ Carries E' (P.sweep.row (Fin.last P.sweep.T)) ∧
      ∀ f ∈ N.faces, P.sweep.signedCount f = D f := by
  cases h with
  | elementary h hL => exact hSlots _ _ _ h hL r hr hcarry
  | screw hd hdc R x y hx hy =>
    obtain ⟨Q,hQ0,hQT,_,hQcount⟩ := screw_at_c hd hdc R x y hx hy
    obtain ⟨P,hP0,hPT,hPcount⟩ := hSame _ r (Q.sweep.row 0) hr (Q.rows 0) hcarry hQ0
    refine ⟨pasteStrip P Q hPT,by simpa using hP0,?_,?_⟩
    · simpa using hQT
    · intro f hf
      rw [show (pasteStrip P Q hPT).sweep = pasteSweep P.sweep Q.sweep from rfl,
        pasteSweep_count _ _ hPT,hPcount f hf,zero_add]
      exact hQcount f hf f.1

theorem realize_path {c : ℕ} (hSame : SameSlots N c) (hSlots : SlotsJ N c)
    {E E' D} (h : LoopPath N c E E' D) (r : Fin c → Fin n)
    (hr : N.IsRow r) (hcarry : Carries E r) :
    ∃ P : Strip N c, P.sweep.row 0 = r ∧ Carries E' (P.sweep.row (Fin.last P.sweep.T)) ∧
      ∀ f ∈ N.faces, P.sweep.signedCount f = D f := by
  induction h generalizing r with
  | nil E =>
    exact ⟨idleStrip r hr,rfl,hcarry,fun _ _ => by simp [idleStrip,EdgeSweep.signedCount,EdgeSweep.triangles]⟩
  | cons h h' ih =>
    obtain ⟨P,hP0,hPT,hPc⟩ := realize_link hSame hSlots h r hr hcarry
    obtain ⟨Q,hQ0,hQT,hQc⟩ := ih (P.sweep.row (Fin.last P.sweep.T)) (P.rows _) hPT
    refine ⟨pasteStrip P Q hQ0.symm,?_,?_,?_⟩
    · simpa using hP0
    · simpa using hQT
    · intro f hf
      rw [show (pasteStrip P Q hQ0.symm).sweep = pasteSweep P.sweep Q.sweep from rfl,
        pasteSweep_count _ _ hQ0.symm,hPc f hf,hQc f hf]

theorem red_singleton_entries {L : List (Fin n)} {a : Fin n} (h : red L = [a]) :
    ∀ b ∈ L, b = a := by
  cases L with
  | nil => simp [red] at h
  | cons z L =>
    rw [red_cons] at h
    split_ifs at h with he
    · have hz : z=a := by simpa using h
      intro b hb
      exact (keepAux_eq_nil he b hb).trans hz
    · exact False.elim (keepAux_ne_single h rfl)

theorem carries_singleton {c : ℕ} {a : Fin n} {r : Fin c → Fin n}
    (h : Carries [a] r) : ∀ i, r i = a := by
  obtain ⟨k,hk⟩ := h
  have hh : red (List.ofFn r) = [a] := by simpa [red,keepAux] using hk
  intro i
  exact red_singleton_entries hh (r i) (List.mem_ofFn.mpr ⟨i,rfl⟩)

/-- Conditional endpoint assembly: precisely the loop-chain input required here. -/
theorem sweep_of_loopPath {c : ℕ} (hc : 0 < c)
    (hSame : SameSlots N c) (hSlots : SlotsJ N c)
    (a b : Fin n) (D : Tri n → ℤ) (hpath : LoopPath N c [a] [b] D)
    (sgn : ℤ) (hs : sgn=1 ∨ sgn= -1) (hD : ∀ f ∈ N.faces, D f = sgn) :
    ∃ S : EdgeSweep N c, S.IsSweep := by
  let r : Fin c → Fin n := fun _ => a
  have hr : N.IsRow r := fun _ => Or.inl rfl
  have hcarr : Carries [a] r := by
    have hne : List.ofFn r ≠ [] := by intro he; have := congrArg List.length he; simp at this; omega
    obtain ⟨z,L,hL⟩ := List.exists_cons_of_ne_nil hne
    have hz : z=a := by
      have : z ∈ List.ofFn r := hL.symm ▸ List.mem_cons_self
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp this
      exact hi.symm
    refine ⟨0,?_⟩
    simp only [red,keepAux,↓reduceIte,List.rotate_zero]
    rw [hL,hz]
    apply red_const
    intro z hz
    have : z ∈ List.ofFn r := hL.symm ▸ List.mem_cons_of_mem _ hz
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp this
    exact hi.symm
  obtain ⟨P,hP0,hPT,hPc⟩ := realize_path hSame hSlots hpath r hr hcarr
  refine ⟨P.sweep,⟨P.rows,?_,?_,P.vertical,P.spans⟩,?_⟩
  · intro i j; rw [hP0]
  · intro i j
    exact (carries_singleton hPT i).trans (carries_singleton hPT j).symm
  · rcases hs with hs | hs
    · exact Or.inl fun f hf => (hPc f hf).trans ((hD f hf).trans hs)
    · exact Or.inr fun f hf => (hPc f hf).trans ((hD f hf).trans hs)

/-- Once sweep extraction from short hex sweepouts is supplied, the metric conclusion follows. -/
theorem cDisc_le_hexC_of_extraction
    (hExtract : ∀ (S : HexSweepout N) (c : ℕ), S.maxLen < c+1 →
      ∃ W : EdgeSweep N c, W.IsSweep) :
    ((cDisc N : ℕ∞) : ℝ≥0∞) ≤ hexC N := by
  unfold hexC
  refine le_iInf fun S => ?_
  by_contra hlt
  push Not at hlt
  have key : ∀ m : ℕ, S.maxLen < m → (cDisc N : ℕ∞) < m := by
    intro m hm
    cases m with
    | zero => simp at hm
    | succ c =>
      obtain ⟨W,hW⟩ := hExtract S c (by simpa using hm)
      exact lt_of_le_of_lt (iInf₂_le c ⟨W,hW⟩) (by exact_mod_cast Nat.lt_succ_self c)
  induction h : cDisc N using ENat.recTopCoe with
  | top =>
    rw [h] at hlt
    obtain ⟨m,hm⟩ := ENNReal.exists_nat_gt (lt_top_iff_ne_top.1 (by simpa using hlt))
    have he := key m hm
    rw [h] at he
    exact absurd he (not_lt.2 le_top)
  | coe b =>
    rw [h] at hlt
    have he := key b (by simpa using hlt)
    rw [h] at he
    exact lt_irrefl _ he

theorem edgeLoop_of_extraction
    (hExtract : ∀ (S : HexSweepout N) (c : ℕ), S.maxLen < c+1 →
      ∃ W : EdgeSweep N c, W.IsSweep) : EdgeLoopTheorem N :=
  le_antisymm (Filled.hexC_le_cDisc N) (cDisc_le_hexC_of_extraction hExtract)

end Chambers.R243Sol
