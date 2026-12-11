import Chambers.Hex.Lower.PaddingSol243
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R243Sol
open Lat R237 R238 R239 R240Sol R241Sol R242Sol
variable {n : ℕ} {N : Net n}

def pasteSweep {c : ℕ} (P Q : EdgeSweep N c) : EdgeSweep N c where
  T := P.T + Q.T
  row t := if h : t.val < P.T then P.row ⟨t.val,by omega⟩
    else Q.row ⟨t.val-P.T,by have := t.isLt; omega⟩
  diag t := if h : t.val < P.T then P.diag ⟨t.val,h⟩
    else Q.diag ⟨t.val-P.T,by have := t.isLt; omega⟩

theorem paste_row_left {c : ℕ} (P Q : EdgeSweep N c)
    (hPQ : P.row (Fin.last P.T) = Q.row 0) (t : Fin (P.T+1)) :
    (pasteSweep P Q).row ⟨t.val,by change t.val < P.T+Q.T+1; have := t.isLt; omega⟩ = P.row t := by
  change (if h : t.val < P.T then _ else _) = _
  split
  · congr 1
  · have ht : t = Fin.last P.T := Fin.ext (by have := t.isLt; simp; omega)
    subst t
    simpa using hPQ.symm

theorem paste_row_right {c : ℕ} (P Q : EdgeSweep N c) (t : Fin (Q.T+1)) :
    (pasteSweep P Q).row ⟨P.T+t.val,by change P.T+t.val < P.T+Q.T+1; have := t.isLt; omega⟩ = Q.row t := by
  simp only [pasteSweep,show ¬ P.T+t.val < P.T by omega,↓reduceDIte,Nat.add_sub_cancel_left]

theorem paste_square_left {c : ℕ} (P Q : EdgeSweep N c)
    (hPQ : P.row (Fin.last P.T) = Q.row 0) (t : Fin P.T) (i : Fin c) :
    (pasteSweep P Q).square (Fin.castAdd Q.T t) i = P.square t i := by
  unfold EdgeSweep.square
  have h1 := paste_row_left P Q hPQ t.castSucc
  have h2 := paste_row_left P Q hPQ t.succ
  simp only [Fin.val_castSucc,Fin.val_succ] at h1 h2
  congr 1
  · exact congrFun h1 i
  · exact congrFun h1 (next i)
  · exact congrFun h2 (next i)
  · exact congrFun h2 i
  · simp [pasteSweep,t.isLt]

theorem paste_square_right {c : ℕ} (P Q : EdgeSweep N c) (t : Fin Q.T) (i : Fin c) :
    (pasteSweep P Q).square (Fin.natAdd P.T t) i = Q.square t i := by
  unfold EdgeSweep.square
  have h1 := paste_row_right P Q t.castSucc
  have h2 := paste_row_right P Q t.succ
  simp only [Fin.val_castSucc,Fin.val_succ] at h1 h2
  congr 1
  · exact congrFun h1 i
  · exact congrFun h1 (next i)
  · exact congrFun h2 (next i)
  · exact congrFun h2 i
  · simp [pasteSweep,show ¬ P.T+t.val < P.T by omega]

def pasteStrip {c : ℕ} (P Q : Strip N c)
    (hPQ : P.sweep.row (Fin.last P.sweep.T) = Q.sweep.row 0) : Strip N c where
  sweep := pasteSweep P.sweep Q.sweep
  rows := by
    intro t
    by_cases h : t.val < P.sweep.T
    · change N.IsRow (if h' : t.val < P.sweep.T then _ else _)
      simp only [h,↓reduceDIte]; exact P.rows _
    · change N.IsRow (if h' : t.val < P.sweep.T then _ else _)
      simp only [h,↓reduceDIte]; exact Q.rows _
  vertical := by
    intro t i
    induction t using Fin.addCases with
    | left t =>
      have h1 := paste_row_left P.sweep Q.sweep hPQ t.castSucc
      have h2 := paste_row_left P.sweep Q.sweep hPQ t.succ
      exact (h1 ▸ h2 ▸ P.vertical t i)
    | right t =>
      have h1 := paste_row_right P.sweep Q.sweep t.castSucc
      have h2 := paste_row_right P.sweep Q.sweep t.succ
      exact (h1 ▸ h2 ▸ Q.vertical t i)
  spans := by
    intro z hz
    simp only [EdgeSweep.triangles,List.mem_flatMap,List.mem_finRange,true_and] at hz
    obtain ⟨t,i,hz⟩ := hz
    induction t using Fin.addCases with
    | left t =>
      rw [paste_square_left _ _ hPQ] at hz
      exact P.spans z (P.sweep.mem_triangles hz)
    | right t =>
      rw [paste_square_right] at hz
      exact Q.spans z (Q.sweep.mem_triangles hz)

theorem pasteSweep_count {c : ℕ} (P Q : EdgeSweep N c)
    (hPQ : P.row (Fin.last P.T) = Q.row 0) (f : Tri n) :
    (pasteSweep P Q).signedCount f = P.signedCount f + Q.signedCount f := by
  rw [EdgeSweep.signedCount_eq_sum]
  change (∑ t : Fin (P.T+Q.T), _) = _
  rw [Fin.sum_univ_add]
  simp_rw [sum_map_flatMap,paste_square_left P Q hPQ,paste_square_right P Q]
  rw [EdgeSweep.signedCount_eq_sum,EdgeSweep.signedCount_eq_sum]
  simp_rw [sum_map_flatMap]

@[simp] theorem pasteStrip_start {c : ℕ} (P Q : Strip N c)
    (hPQ : P.sweep.row (Fin.last P.sweep.T) = Q.sweep.row 0) :
    (pasteStrip P Q hPQ).sweep.row 0 = P.sweep.row 0 :=
  paste_row_left P.sweep Q.sweep hPQ 0

@[simp] theorem pasteStrip_stop {c : ℕ} (P Q : Strip N c)
    (hPQ : P.sweep.row (Fin.last P.sweep.T) = Q.sweep.row 0) :
    (pasteStrip P Q hPQ).sweep.row (Fin.last (pasteStrip P Q hPQ).sweep.T) =
      Q.sweep.row (Fin.last Q.sweep.T) :=
  paste_row_right P.sweep Q.sweep (Fin.last Q.sweep.T)

end Chambers.R243Sol
