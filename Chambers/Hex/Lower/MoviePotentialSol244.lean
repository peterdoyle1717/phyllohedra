import Chambers.Hex.Lower.MTrackSol244
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R244Sol
open Lat R237 R238 R239 R240Sol R241Sol R242O R243O R243Sol
variable {n : ℕ} {N : Net n}

theorem potential_of_red {X Y : List (Cross n)} (hr : Red X Y) {lam : Fin n→ℤ}
    (hp : IsPot N Y lam) : IsPot N X lam := by
  intro d hd
  rw [netX_red hr]
  exact hp d hd

/-- Successive word joins supply their own potentials; no potential field is asked of Opus. -/
theorem potential_chain {c : ℕ} (L : ℕ→CarriedLoop N c) (kind : ℕ→Option (Fin n))
    (hpath : ∀ t, Relation.ReflTransGen (MS N c (kind t)) (L t) (L (t+1)))
    (h0 : (L 0).X=[]) :
    ∃ lam : ℕ→Fin n→ℤ, lam 0=0 ∧ (∀ t, IsPot N (L t).X (lam t)) ∧
      ∀ t u, kind t≠some u → lam (t+1) u=lam t u := by
  let State (t : ℕ) := {lam : Fin n→ℤ // IsPot N (L t).X lam}
  have hinit : IsPot N (L 0).X (0 : Fin n→ℤ) := by
    rw [h0]
    intro d hd
    simp
  let advance (t : ℕ) (s : State t) : State (t+1) :=
    ⟨(mpath_potential (hpath t) s.property).choose,
      (mpath_potential (hpath t) s.property).choose_spec.1⟩
  let states : (t : ℕ)→State t := fun t=>Nat.rec ⟨0,hinit⟩ advance t
  refine ⟨fun t=>(states t).val,rfl,fun t=>(states t).property,?_⟩
  intro t u hu
  exact (mpath_potential (hpath t) (states t).property).choose_spec.2 u hu

/-- For a movie's annotated chain, the potential ends at the movie's sign. -/
theorem movie_potential {k ρ c : ℕ} (M : Lat.LMovie N k ρ) (hk : 1≤k) (hρk : ρ<k)
    (L : ℕ→CarriedLoop N c)
    (hred : ∀ t≤M.T, Red (wordL N k (M.w t)) (L t).X)
    (hpath : ∀ t<M.T, Relation.ReflTransGen (MS N c (M.kind t)) (L t) (L (t+1)))
    (h0 : (L 0).X=[]) :
    ∃ lam : ℕ→Fin n→ℤ, lam 0=0 ∧
      (∀ t≤M.T, IsPot N (L t).X (lam t)) ∧
      (∀ t<M.T, ∀ u, M.kind t≠some u → lam (t+1) u=lam t u) ∧
      ∀ u, lam M.T u=M.sgn := by
  let Lc (t : ℕ) := L (min t M.T)
  have hpc (t : ℕ) : Relation.ReflTransGen (MS N c (M.kind t)) (Lc t) (Lc (t+1)) := by
    by_cases ht : t<M.T
    · simpa only [Lc,min_eq_left ht.le,min_eq_left (show t+1≤M.T by omega)] using hpath t ht
    · have h1 : min t M.T=M.T := min_eq_right (by omega)
      have h2 : min (t+1) M.T=M.T := min_eq_right (by omega)
      simp only [Lc,h1,h2]
      exact .refl
  obtain ⟨lam,hl0,hpot,hoff⟩ := potential_chain Lc M.kind hpc (by simpa [Lc] using h0)
  have hp (t : ℕ) (ht : t≤M.T) : IsPot N (L t).X (lam t) := by
    simpa only [Lc,min_eq_left ht] using hpot t
  have htrack : M.toPMovie.Track lam := by
    refine ⟨hl0,?_⟩
    intro t ht
    refine ⟨?_,hoff t⟩
    exact potential_of_red (hred (t+1) ht) (hp (t+1) ht)
  exact ⟨lam,hl0,hp,fun t _=>hoff t,theoremP'_hend hk hρk M lam htrack⟩

end Chambers.R244Sol
