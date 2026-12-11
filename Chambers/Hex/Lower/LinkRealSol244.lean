import Chambers.Hex.Lower.CancelJoinSol244
import Chambers.Hex.Lower.ScrewJoinSol244
import Chambers.Hex.Lower.FlipJoinSol244
import Chambers.Hex.Lower.MTrackSol244
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R244Sol
open Lat R237 R238 R239 R240Sol R242Sol R242O R243O R243Sol
variable {n : ℕ} {N : Net n}

theorem loop_ext {c : ℕ} (L L' : CarriedLoop N c) (hX : L.X=L'.X) (hE : L.E=L'.E) : L=L' := by
  cases L
  cases L'
  cases hX
  cases hE
  rfl

theorem QJoin.refl {c d : ℕ} (hd : 0<d) (hcd : c≤d) (L : CarriedLoop N c) (lam : Fin n→ℤ) :
    QJoin d L L lam lam := by
  obtain ⟨r,hr,hrep⟩ := represents_exists hd hcd L
  refine ⟨idleStrip r hr,hrep,hrep,?_⟩
  intro f hf
  simp [idleStrip,EdgeSweep.signedCount,EdgeSweep.triangles]

/-- Every literal MLink is realizable at its length bound, with its word-based count. -/
theorem MLink.realize {c d : ℕ} (hd : 0<d) (hcd : c≤d) {κ : Option (Fin n)}
    {L L' : CarriedLoop N c} (h : MLink N c κ L L') {lam : Fin n→ℤ} (hp : IsPot N L.X lam) :
    ∃ lam', IsPot N L'.X lam' ∧ (∀ u, κ≠some u → lam' u=lam u) ∧ QJoin d L L' lam lam' := by
  cases κ with
  | none =>
    refine ⟨lam,h.potential hp,fun _ _=>rfl,?_⟩
    cases h with
    | rot L L' j hX hE =>
      have he : L'=rotateLoop L j := loop_ext _ _ hX hE
      rw [he]
      exact rotate_qjoin hd hcd L j lam hp
    | letters L L' hX hE => exact letters_qjoin hd hcd L L' hX hE lam
    | flip L L' A B a b hX hE hE' => exact flip_qjoin hd hcd L L' A B a b hX hE hE' lam hp
    | cancel L L' A B p q0 EA EB a b hr hX hX' hEA hEB hE hE' =>
      exact cancel_qjoin hd hcd L L' A B p q0 EA EB a b hr hX hX' hEA hEB hE hE' lam hp
    | insert L L' A B p q0 EA EB a b hr hX hX' hEA hEB hE hE' =>
      have hp' : IsPot N L'.X lam := by
        intro e he
        have hh:=hp e he
        rw [hX,hX',netX_cancel_middle A B hr] at *
        exact hh
      exact (cancel_qjoin hd hcd L' L A B p q0 EA EB a b hr hX hX' hEA hEB hE hE' lam hp').symm
    | screw L L' he hec R x y hX hcross hE hE' hx hy =>
      exact screw_qjoin he hec hcd L L' R x y hX hcross hE hE' hx hy lam
    | screwRev L L' he hec R x y hX hcross hE hE' hx hy =>
      exact (screw_qjoin he hec hcd L' L R x y hX.symm (hX ▸ hcross) hE' hE hx hy lam).symm
  | some z =>
    cases h with
    | vertex L L' z C S S' EC hX hX' hstar hEC hE hE' =>
      obtain ⟨lam',hp',hoff⟩ := star_potential (hX ▸ L.adj) (hX' ▸ L'.adj) z hstar (hX ▸ hp)
      have hp'' : IsPot N L'.X lam' := hX' ▸ hp'
      exact ⟨lam',hp'',fun u hu=>hoff u (fun he=>hu (by rw [he])),
        vertex_qjoin hd hcd L L' z C S S' EC hX hX' hstar hEC hE hE' lam lam' hp hp'' hoff⟩

theorem MS.realize {c d : ℕ} (hd : 0<d) (hcd : c≤d) {κ : Option (Fin n)}
    {L L' : CarriedLoop N c} (h : MS N c κ L L') {lam : Fin n→ℤ} (hp : IsPot N L.X lam) :
    ∃ lam', IsPot N L'.X lam' ∧ (∀ u, κ≠some u → lam' u=lam u) ∧ QJoin d L L' lam lam' := by
  obtain ⟨κ',hκ,hs⟩ := h
  obtain ⟨lam',hp',hoff,hQ⟩ := hs.realize hd hcd hp
  refine ⟨lam',hp',fun u hu=>hoff u ?_,hQ⟩
  rcases hκ with rfl|rfl
  · simp
  · exact hu

theorem mpath_realize {c d : ℕ} (hd : 0<d) (hcd : c≤d) {κ : Option (Fin n)}
    {L L' : CarriedLoop N c} (h : Relation.ReflTransGen (MS N c κ) L L')
    {lam : Fin n→ℤ} (hp : IsPot N L.X lam) :
    ∃ lam', IsPot N L'.X lam' ∧ (∀ u, κ≠some u → lam' u=lam u) ∧ QJoin d L L' lam lam' := by
  induction h with
  | refl => exact ⟨lam,hp,fun _ _=>rfl,QJoin.refl hd hcd L lam⟩
  | tail _ hs ih =>
    obtain ⟨lam1,hp1,ho1,hQ1⟩ := ih
    obtain ⟨lam2,hp2,ho2,hQ2⟩ := hs.realize hd hcd hp1
    exact ⟨lam2,hp2,fun u hu=>(ho2 u hu).trans (ho1 u hu),hQ1.trans hQ2⟩

end Chambers.R244Sol
