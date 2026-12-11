import Chambers.Hex.Lower.LinkRealSol244
import Chambers.Hex.Lower.MoviePotentialSol244
set_option maxHeartbeats 4000000
noncomputable section
open scoped ENNReal
namespace Chambers.R244Sol
open Lat R237 R238 R239 R240Sol R241Sol R242Sol R242O R243O R243Sol
variable {n : ℕ} {N : Net n}

theorem strip_chain {c d : ℕ} (hd : 0<d) (hcd : c≤d)
    (L : ℕ→CarriedLoop N c) (kind : ℕ→Option (Fin n))
    (hpath : ∀ t, Relation.ReflTransGen (MS N c (kind t)) (L t) (L (t+1)))
    (h0 : (L 0).X=[]) :
    ∃ lam : ℕ→Fin n→ℤ, lam 0=0 ∧ (∀ t, IsPot N (L t).X (lam t)) ∧
      (∀ t u, kind t≠some u → lam (t+1) u=lam t u) ∧
      ∀ t, QJoin d (L t) (L (t+1)) (lam t) (lam (t+1)) := by
  let State (t : ℕ) := {lam : Fin n→ℤ // IsPot N (L t).X lam}
  have hinit : IsPot N (L 0).X (0 : Fin n→ℤ) := by rw [h0]; intro e he; simp
  let advance (t : ℕ) (s : State t) : State (t+1) :=
    ⟨(mpath_realize hd hcd (hpath t) s.property).choose,
      (mpath_realize hd hcd (hpath t) s.property).choose_spec.1⟩
  let states : (t : ℕ)→State t := fun t=>Nat.rec ⟨0,hinit⟩ advance t
  refine ⟨fun t=>(states t).val,rfl,fun t=>(states t).property,?_,?_⟩
  · intro t u hu
    exact (mpath_realize hd hcd (hpath t) (states t).property).choose_spec.2.1 u hu
  · intro t
    exact (mpath_realize hd hcd (hpath t) (states t).property).choose_spec.2.2

theorem qjoin_sequence {c d : ℕ} (hd : 0<d) (hcd : c≤d)
    (L : ℕ→CarriedLoop N c) (lam : ℕ→Fin n→ℤ) (T : ℕ)
    (hQ : ∀ t<T, QJoin d (L t) (L (t+1)) (lam t) (lam (t+1))) :
    QJoin d (L 0) (L T) (lam 0) (lam T) := by
  induction T with
  | zero => exact QJoin.refl hd hcd _ _
  | succ T ih => exact (ih (fun t ht=>hQ t (by omega))).trans (hQ T (by omega))

/-- A chain of the literal MLinks, tied to a labelled movie, produces a discrete sweep.
The temporary width d also permits the zero-capacity case to be ruled out below. -/
theorem sweep_of_carried_movie_at {k ρ c d : ℕ} (hd : 0<d) (hcd : c≤d)
    (M : Lat.LMovie N k ρ) (hk : 1≤k) (hρk : ρ<k) (L : ℕ→CarriedLoop N c)
    (hred : ∀ t≤M.T, Red (wordL N k (M.w t)) (L t).X)
    (hpath : ∀ t<M.T, Relation.ReflTransGen (MS N c (M.kind t)) (L t) (L (t+1)))
    (h0 : (L 0).X=[]) (hT : (L M.T).X=[]) :
    ∃ S : EdgeSweep N d, S.IsSweep := by
  let Lc (t : ℕ) := L (min t M.T)
  have hpc (t : ℕ) : Relation.ReflTransGen (MS N c (M.kind t)) (Lc t) (Lc (t+1)) := by
    by_cases ht : t<M.T
    · simpa only [Lc,min_eq_left ht.le,min_eq_left (show t+1≤M.T by omega)] using hpath t ht
    · have h1 : min t M.T=M.T := min_eq_right (by omega)
      have h2 : min (t+1) M.T=M.T := min_eq_right (by omega)
      simp only [Lc,h1,h2]; exact .refl
  obtain ⟨lam,hl0,hpot,hoff,hQ⟩ := strip_chain hd hcd Lc M.kind hpc (by simpa [Lc] using h0)
  have hp (t : ℕ) (ht : t≤M.T) : IsPot N (L t).X (lam t) := by
    simpa only [Lc,min_eq_left ht] using hpot t
  have htrack : M.toPMovie.Track lam := by
    refine ⟨hl0,?_⟩
    intro t ht
    exact ⟨potential_of_red (hred (t+1) ht) (hp (t+1) ht),hoff t⟩
  have hend := theoremP'_hend hk hρk M lam htrack
  have htotal := qjoin_sequence hd hcd Lc lam M.T (fun t _=>hQ t)
  have he0 : Lc 0=L 0 := by simp [Lc]
  have heT : Lc M.T=L M.T := by simp [Lc]
  rw [he0,heT] at htotal
  obtain ⟨P,hP0,hPT,hcount⟩ := htotal
  have hE0 := (L 0).empty_ends h0
  have hET := (L M.T).empty_ends hT
  obtain ⟨a,ha⟩ := (if_pos hE0).mp hP0
  obtain ⟨b,hb⟩ := (if_pos hET).mp hPT
  have hdeg (f : Tri n) (hf : f∈N.faces) : P.sweep.signedCount f= -M.sgn := by
    rw [hcount f hf,q_empty _ h0,q_empty _ hT,hl0,hend]
    simp
  refine ⟨P.sweep,⟨P.rows,?_,?_,P.vertical,P.spans⟩,?_⟩
  · intro i j; exact (ha i).trans (ha j).symm
  · intro i j; exact (hb i).trans (hb j).symm
  · rcases M.sgn_eq with hs|hs
    · right; intro f hf; rw [hdeg f hf,hs]
    · left; intro f hf; rw [hdeg f hf,hs]; norm_num

/-- No capacity hypothesis is needed: a purported zero-capacity chain would give a width-one sweep. -/
theorem sweep_of_carried_movie {k ρ c : ℕ}
    (M : Lat.LMovie N k ρ) (hk : 1≤k) (hρk : ρ<k) (L : ℕ→CarriedLoop N c)
    (hred : ∀ t≤M.T, Red (wordL N k (M.w t)) (L t).X)
    (hpath : ∀ t<M.T, Relation.ReflTransGen (MS N c (M.kind t)) (L t) (L (t+1)))
    (h0 : (L 0).X=[]) (hT : (L M.T).X=[]) :
    ∃ S : EdgeSweep N c, S.IsSweep := by
  by_cases hc : 0<c
  · exact sweep_of_carried_movie_at hc le_rfl M hk hρk L hred hpath h0 hT
  · have hc0 : c=0 := by omega
    obtain ⟨S,hS⟩ := sweep_of_carried_movie_at (d:=1) (by omega) (by omega) M hk hρk L hred hpath h0 hT
    obtain ⟨f,hf⟩ := List.exists_mem_of_ne_nil _ N.faces_ne_nil
    have hz := S.signedCount_eq_zero_of_le_one (by omega) hf
    rcases hS.2 with h|h <;> have hh:=h f hf <;> omega

/-- A sweepout by edge loops from a short sweepout by curves, given `OpusInput` (proved in Chambers/Hex/EdgeLoop.lean). -/
theorem extraction_of_opus (hOpus : OpusInput N) (S : HexSweepout N) (c : ℕ)
    (hm : S.maxLen<c+1) : ∃ W : EdgeSweep N c, W.IsSweep := by
  obtain ⟨k,ρ,hρ,hρk,M,hlen⟩ := R242Sol.stmtQ N S (c+1) (by simpa using hm)
  obtain ⟨L,hred,hpath,h0,hT⟩ := hOpus k ρ M c hρ hρk hlen
  exact sweep_of_carried_movie M (by omega) (by omega) L hred hpath h0 hT

theorem cDisc_le_hexC_of_opus (hOpus : OpusInput N) :
    ((cDisc N : ℕ∞) : ℝ≥0∞)≤hexC N :=
  cDisc_le_hexC_of_extraction (extraction_of_opus hOpus)

theorem edgeLoop_of_opus (hOpus : OpusInput N) : EdgeLoopTheorem N :=
  edgeLoop_of_extraction (extraction_of_opus hOpus)

/-- `OpusInput` for every net gives the edge-loop theorem for every net; `EdgeLoop.opusInput` supplies it. -/
theorem all_nets_of_opus (hOpus : ∀ {m : ℕ} (N : Net m), OpusInput N) :
    ∀ {m : ℕ} (N : Net m), EdgeLoopTheorem N := fun N=>edgeLoop_of_opus (hOpus N)

end Chambers.R244Sol
