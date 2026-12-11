import Chambers.Hex.Lower.CountSol243
import Mathlib.Algebra.BigOperators.Fin
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R243Sol
open Lat R237 R238 R239 R240Sol R241Sol R242Sol
variable {n : ℕ} {N : Net n}

def padRow {c : ℕ} (hc : 0 < c) (r : Fin c → Fin n) (i : Fin (c+1)) : Fin n :=
  if h : i.val < c then r ⟨i.val,h⟩ else r ⟨0,hc⟩
@[simp] theorem padRow_castSucc {c : ℕ} (hc : 0 < c) (r : Fin c → Fin n) (i : Fin c) :
    padRow hc r i.castSucc = r i := by simp [padRow,i.isLt]
@[simp] theorem padRow_last {c : ℕ} (hc : 0 < c) (r : Fin c → Fin n) :
    padRow hc r (Fin.last c) = r ⟨0,hc⟩ := by simp [padRow]
@[simp] theorem padRow_next_castSucc {c : ℕ} (hc : 0 < c) (r : Fin c → Fin n) (i : Fin c) :
    padRow hc r (next i.castSucc) = r (next i) := by
  have hmod : (i.val+1) % (c+1) = i.val+1 := Nat.mod_eq_of_lt (by omega)
  by_cases h : i.val+1 < c
  · simp only [next,padRow,Fin.val_mk,Fin.val_castSucc,hmod,dif_pos h]
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt h).symm
  · have he : i.val+1=c := by omega
    simp [next,padRow,hmod,he]
@[simp] theorem padRow_next_last {c : ℕ} (hc : 0 < c) (r : Fin c → Fin n) :
    padRow hc r (next (Fin.last c)) = r ⟨0,hc⟩ := by simp [next,padRow,hc]

def padSweep {c : ℕ} (hc : 0 < c) (S : EdgeSweep N c) : EdgeSweep N (c+1) where
  T := S.T
  row t := padRow hc (S.row t)
  diag t i := if h : i.val < c then S.diag t ⟨i.val,h⟩ else false

theorem padSweep_square_castSucc {c : ℕ} (hc : 0 < c) (S : EdgeSweep N c)
    (t : Fin S.T) (i : Fin c) :
    (padSweep hc S).square t i.castSucc = S.square t i := by
  simp [EdgeSweep.square,padSweep,i.isLt]

theorem padSweep_square_last {c : ℕ} (hc : 0 < c) (S : EdgeSweep N c) (t : Fin S.T) :
    (padSweep hc S).square t (Fin.last c) =
      squareTriangles (S.row t.castSucc ⟨0,hc⟩) (S.row t.castSucc ⟨0,hc⟩)
        (S.row t.succ ⟨0,hc⟩) (S.row t.succ ⟨0,hc⟩) false := by
  simp [EdgeSweep.square,padSweep]

def padStrip {c : ℕ} (hc : 0 < c) (P : Strip N c) : Strip N (c+1) where
  sweep := padSweep hc P.sweep
  rows := by
    intro t i
    induction i using Fin.lastCases with
    | last => simp only [padSweep,padRow_last,padRow_next_last]; exact Or.inl rfl
    | cast i => simpa only [padSweep,padRow_castSucc,padRow_next_castSucc] using P.rows t i
  vertical := by
    intro t i
    induction i using Fin.lastCases with
    | last => simpa only [padSweep,padRow_last] using P.vertical t ⟨0,hc⟩
    | cast i => simpa only [padSweep,padRow_castSucc] using P.vertical t i
  spans := by
    intro z hz
    simp only [EdgeSweep.triangles,List.mem_flatMap,List.mem_finRange,true_and] at hz
    obtain ⟨t,i,hz⟩ := hz
    induction i using Fin.lastCases with
    | last =>
      rw [padSweep_square_last] at hz
      simp only [squareTriangles,Bool.false_eq_true,↓reduceIte,List.mem_cons,
        List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl
      · exact Or.inl ⟨rfl,P.vertical t ⟨0,hc⟩⟩
      · exact Or.inr (Or.inl ⟨rfl,Net.near_symm (P.vertical t ⟨0,hc⟩)⟩)
    | cast i =>
      rw [padSweep_square_castSucc] at hz
      exact P.spans z (P.sweep.mem_triangles hz)

theorem padSweep_count {c : ℕ} (hc : 0 < c) (S : EdgeSweep N c)
    {f : Tri n} (hf : f ∈ N.faces) : (padSweep hc S).signedCount f = S.signedCount f := by
  rw [EdgeSweep.signedCount_eq_sum,EdgeSweep.signedCount_eq_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [sum_map_flatMap,sum_map_flatMap,← Fin.sum_univ_def,← Fin.sum_univ_def,Fin.sum_univ_castSucc]
  simp_rw [padSweep_square_castSucc]
  rw [padSweep_square_last]
  change _ + squareCount _ _ _ _ false f = _
  rw [squareCount_repeat_column hf]
  simp

theorem ofFn_padRow {c : ℕ} (hc : 0 < c) (r : Fin c → Fin n) :
    List.ofFn (padRow hc r) = List.ofFn r ++ [r ⟨0,hc⟩] := by
  rw [List.ofFn_succ_last]
  simp

theorem red_append_first (a : Fin n) (L : List (Fin n)) :
    red (a :: (L ++ [a])) = red (a :: L) := by
  rw [red_cons,red_cons]
  have hh := keepAux_append_single (a::L) (by simp) a a
  simp only [List.cons_append,keepAux,↓reduceIte,List.append_nil] at hh
  rw [hh]

theorem padRow_red {c : ℕ} (hc : 0 < c) (r : Fin c → Fin n) :
    red (List.ofFn (padRow hc r)) = red (List.ofFn r) := by
  rw [ofFn_padRow]
  have hne : List.ofFn r ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
  obtain ⟨a,L,he⟩ := List.exists_cons_of_ne_nil hne
  have ha : a = r ⟨0,hc⟩ := by
    have hget := congrArg (fun l : List (Fin n) => l[0]?) he
    simpa [List.getElem?_ofFn, hc] using hget.symm
  rw [he,← ha]
  exact red_append_first a L

/-- Pad a strip to any greater width by repeating its first column. -/
theorem padStrip_to {d c : ℕ} (hd : 0 < d) (hdc : d ≤ c) (P : Strip N d) :
    ∃ Q : Strip N c,
      red (List.ofFn (Q.sweep.row 0)) = red (List.ofFn (P.sweep.row 0)) ∧
      red (List.ofFn (Q.sweep.row (Fin.last Q.sweep.T))) =
        red (List.ofFn (P.sweep.row (Fin.last P.sweep.T))) ∧
      (∀ t, ∃ s, red (List.ofFn (Q.sweep.row t)) = red (List.ofFn (P.sweep.row s))) ∧
      ∀ f ∈ N.faces, Q.sweep.signedCount f = P.sweep.signedCount f := by
  induction c,hdc using Nat.le_induction with
  | base => exact ⟨P,rfl,rfl,fun t => ⟨t,rfl⟩,fun _ _ => rfl⟩
  | succ c hdc ih =>
    obtain ⟨Q,h0,hT,hrows,hcount⟩ := ih
    have hc : 0 < c := lt_of_lt_of_le hd hdc
    refine ⟨padStrip hc Q,?_,?_,?_,?_⟩
    · exact (padRow_red hc _).trans h0
    · exact (padRow_red hc _).trans hT
    · intro t
      obtain ⟨s,hs⟩ := hrows t
      exact ⟨s,(padRow_red hc _).trans hs⟩
    · intro f hf
      exact (padSweep_count hc Q.sweep hf).trans (hcount f hf)

/-- The sharp screw, now at every larger slot width, including its full count. -/
theorem screw_at_c {d c : ℕ} (hd : 0 < d) (hdc : d ≤ c)
    (R : CrossingWord N (2*d)) (x y : Fin (2*d) → Bool)
    (hx : ∀ i : Fin d, R.row x (evenIx i) = R.row x (oddIx i))
    (hy : ∀ i : Fin d, R.row y (oddIx i) = R.row y (evenIx (next i))) :
    ∃ P : Strip N c,
      R.Carried x (P.sweep.row 0) ∧
      R.Carried y (P.sweep.row (Fin.last P.sweep.T)) ∧
      (∀ t, R.Carried x (P.sweep.row t) ∨ R.Carried y (P.sweep.row t)) ∧
      ∀ f ∈ N.faces, ∀ u, P.sweep.signedCount f =
        CrossingWord.passageSum R y f u - CrossingWord.passageSum R x f u := by
  obtain ⟨Q,h0,hT,hrows,hcount⟩ := Screw.sharp_step R x y hx hy
  obtain ⟨P,hP0,hPT,hProws,hPcount⟩ := padStrip_to hd hdc Q
  refine ⟨P,?_,?_,?_,?_⟩
  · obtain ⟨k,hk⟩ := h0
    exact ⟨k,hP0.trans hk⟩
  · obtain ⟨k,hk⟩ := hT
    exact ⟨k,hPT.trans hk⟩
  · intro t
    obtain ⟨s,hs⟩ := hProws t
    rcases hrows s with ⟨k,hk⟩ | ⟨k,hk⟩
    · exact Or.inl ⟨k,hs.trans hk⟩
    · exact Or.inr ⟨k,hs.trans hk⟩
  · intro f hf u
    exact (hPcount f hf).trans (hcount f hf u)

end Chambers.R243Sol
