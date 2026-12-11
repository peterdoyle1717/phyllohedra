import Chambers.Hex.Lower.PotentialSol244
import Chambers.Hex.Lower.SupportCalSol244
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R244Sol
open Lat R237 R238 R239 R240Sol R242O R243O R243Sol
variable {n : ℕ} {N : Net n}

theorem MLink.potential_step {c : ℕ} {κ : Option (Fin n)} {L L' : CarriedLoop N c}
    (h : MLink N c κ L L') {lam : Fin n→ℤ} (hp : IsPot N L.X lam) :
    ∃ lam', IsPot N L'.X lam' ∧ ∀ u, κ≠some u → lam' u=lam u := by
  cases κ with
  | none => exact ⟨lam,h.potential hp,fun _ _=>rfl⟩
  | some z =>
    cases h with
    | vertex L L' z C S S' EC hX hX' hstar hEC hE hE' =>
      obtain ⟨lam',hp',hoff⟩ := star_potential (hX ▸ L.adj) (hX' ▸ L'.adj) z hstar (hX ▸ hp)
      exact ⟨lam',hX' ▸ hp',fun u hu=>hoff u (fun he=>hu (by rw [he]))⟩

/-- Each step of one movie segment can use the movie mark, or no mark. -/
def MS (N : Net n) (c : ℕ) (κ : Option (Fin n)) (L L' : CarriedLoop N c) : Prop :=
  ∃ κ', (κ'=none ∨ κ'=κ) ∧ MLink N c κ' L L'

theorem MS.potential {c : ℕ} {κ : Option (Fin n)} {L L' : CarriedLoop N c}
    (h : MS N c κ L L') {lam : Fin n→ℤ} (hp : IsPot N L.X lam) :
    ∃ lam', IsPot N L'.X lam' ∧ ∀ u, κ≠some u → lam' u=lam u := by
  obtain ⟨κ',hκ,hs⟩ := h
  obtain ⟨lam',hp',hoff⟩ := hs.potential_step hp
  refine ⟨lam',hp',fun u hu=>hoff u ?_⟩
  rcases hκ with rfl|rfl
  · simp
  · exact hu

theorem mpath_potential {c : ℕ} {κ : Option (Fin n)} {L L' : CarriedLoop N c}
    (h : Relation.ReflTransGen (MS N c κ) L L') {lam : Fin n→ℤ} (hp : IsPot N L.X lam) :
    ∃ lam', IsPot N L'.X lam' ∧ ∀ u, κ≠some u → lam' u=lam u := by
  induction h with
  | refl => exact ⟨lam,hp,fun _ _=>rfl⟩
  | tail _ hs ih =>
    obtain ⟨lam1,hp1,ho1⟩ := ih
    obtain ⟨lam2,hp2,ho2⟩ := hs.potential hp1
    exact ⟨lam2,hp2,fun u hu=>(ho2 u hu).trans (ho1 u hu)⟩

/-- Opus's requested input, containing words and joins but no counts or windings. -/
def OpusInput (N : Net n) : Prop :=
  ∀ (k ρ : ℕ) (M : Lat.LMovie N k ρ) (c : ℕ),
    1≤ρ → 2*ρ<k →
    (∀ t≤M.T, lenP ((M.w t).2.1.map Prod.fst)<2*((k-2*ρ:ℕ):ℤ)*(c+1)) →
    ∃ L : ℕ→CarriedLoop N c,
      (∀ t≤M.T, Red (R243O.wordL N k (M.w t)) (L t).X) ∧
      (∀ t<M.T, Relation.ReflTransGen (MS N c (M.kind t)) (L t) (L (t+1))) ∧
      (L 0).X=[] ∧ (L M.T).X=[]

end Chambers.R244Sol
