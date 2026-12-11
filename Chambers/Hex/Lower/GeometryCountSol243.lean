import Chambers.Hex.Lower.SlotsSol243
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R243Sol
open Lat R237 R238 R239 R240Sol R241Sol R242Sol
variable {n : ℕ} {N : Net n}

theorem listChain_carries {c : ℕ} {E : List (Fin n)} {r : Fin c → Fin n}
    (hc : Carries E r) (e : Fin n × Fin n) :
    Track.listChain E e = Net.walkChain r e := by
  obtain ⟨k,hk⟩ := hc
  have he := congrArg (cycSum (fun a b => edgeVec a b e)) hk
  rw [cycSum_rotate,cycSum_red _ (fun a => SixNetLower.edgeVec_self a e),
    cycSum_red _ (fun a => SixNetLower.edgeVec_self a e)] at he
  rw [← Track.listChain_ofFn]
  exact he.symm

theorem negativeWinding_carries {c : ℕ} {E : List (Fin n)} {r : Fin c → Fin n}
    (hc : Carries E r) {W : Tri n → ℤ} (hW : Track.NegativeWinding (N := N) E W) :
    N.IsWinding r (fun f => -W f) := by
  intro e
  simp only [neg_mul,Finset.sum_neg_distrib]
  rw [hW e,listChain_carries hc e]
  ring

/-- The loop of selected crossing ends carries q = lambda + passage sum as a negative winding. -/
theorem crossing_q_carried {m c : ℕ} (R : CrossingWord N m) (lam : Fin n → ℤ)
    (hlam : CW.Potential R lam) (x : Fin m → Bool) (r : Fin c → Fin n)
    (hc : R.Carried x r) : N.IsWinding r (fun f => -CW.q R lam x f) := by
  apply negativeWinding_carries hc
  exact (Track.negativeWinding_iff (R.row x) _).mpr (CW.neg_q_winding R lam hlam x)

/-- The one-face version of the corrected count invariant. -/
theorem strip_q_count {m m' c : ℕ} (R : CrossingWord N m) (R' : CrossingWord N m')
    (lam lam' : Fin n → ℤ) (hlam : CW.Potential R lam) (hlam' : CW.Potential R' lam')
    (x : Fin m → Bool) (y : Fin m' → Bool) (P : Strip N c)
    (h0 : R.Carried x (P.sweep.row 0)) (hT : R'.Carried y (P.sweep.row (Fin.last P.sweep.T)))
    {f : Tri n} (hf : f ∈ N.faces)
    (heq : CW.q R lam x f + P.sweep.signedCount f = CW.q R' lam' y f) :
    ∀ g ∈ N.faces, P.sweep.signedCount g = CW.q R' lam' y g - CW.q R lam x g :=
  strip_identify P (crossing_q_carried R lam hlam x _ h0)
    (crossing_q_carried R' lam' hlam' y _ hT) hf heq

/-- At a crossing-end change the two triangles have exactly the passage increment. -/
theorem crossing_change_count {m : ℕ} (R : CrossingWord N m) (x y : Fin m → Bool)
    (j : Fin m) (b : Fin n) (hy : R.row y = replaceSlot (R.row x) j b)
    {f : Tri n} (hf : f ∈ N.faces) (u : Fin n) :
    faceMatch (R.row x (previous j),R.row x j,b) f +
      faceMatch (R.row x j,R.row x (next j),b) f =
      CrossingWord.passageSum R y f u - CrossingWord.passageSum R x f u := by
  have hh := CrossingWord.direct_passage R x y (fun _ => false) hf u
  change (twoRows N (R.row x) (R.row y) (fun _ => false)).signedCount f = _ at hh
  rw [hy,replaceSlot_count _ _ _ hf] at hh
  exact hh

/-- The screw uses its count on the chosen face, even when it visits every face. -/
theorem screw_q_count {d c : ℕ} (hd : 0<d) (hdc : d≤c)
    (R : CrossingWord N (2*d)) (lam : Fin n → ℤ) (x y : Fin (2*d) → Bool)
    (hx : ∀ i : Fin d, R.row x (evenIx i) = R.row x (oddIx i))
    (hy : ∀ i : Fin d, R.row y (oddIx i) = R.row y (evenIx (next i))) :
    ∃ P : Strip N c, R.Carried x (P.sweep.row 0) ∧
      R.Carried y (P.sweep.row (Fin.last P.sweep.T)) ∧
      ∀ f ∈ N.faces, P.sweep.signedCount f = CW.q R lam y f - CW.q R lam x f := by
  obtain ⟨P,h0,hT,_,hc⟩ := screw_at_c hd hdc R x y hx hy
  refine ⟨P,h0,hT,?_⟩
  intro f hf
  rw [hc f hf f.1,CW.q,CW.q]
  ring

/-- With IsPot's positive winding lambda-S, the strip count is old minus new. -/
theorem screw_positive_sign {d : ℕ} (R : CrossingWord N (2*d)) (lam : Fin n → ℤ)
    (x y : Fin (2*d) → Bool)
    (hx : ∀ i : Fin d, R.row x (evenIx i) = R.row x (oddIx i))
    (hy : ∀ i : Fin d, R.row y (oddIx i) = R.row y (evenIx (next i)))
    {f : Tri n} (hf : f ∈ N.faces) :
    (Screw.strip R x y hx hy).sweep.signedCount f =
      (lam f.1 - CrossingWord.passageSum R x f f.1) -
      (lam f.1 - CrossingWord.passageSum R y f f.1) := by
  rw [Screw.passage_count R x y hx hy hf f.1]
  ring

theorem LoopLink.boundary {c : ℕ} {E E' D} (h : LoopLink N c E E' D)
    (e : Fin n × Fin n) :
    (∑ f ∈ N.faces.toFinset, D f * f.bdry e) = Track.listChain E e - Track.listChain E' e := by
  cases h with
  | elementary h _ => exact h.boundary e
  | screw hd hdc R x y hx hy =>
    let P := Screw.strip R x y hx hy
    have hh := strip_count_boundary P e
    have hc : ∀ f ∈ N.faces, P.sweep.signedCount f =
        CrossingWord.passageSum R y f f.1 - CrossingWord.passageSum R x f f.1 :=
      fun f hf => Screw.passage_count R x y hx hy hf f.1
    have he1 := listChain_carries (Screw.carried_old R x hx) e
    have he2 := listChain_carries (Screw.carried_new R y hy) e
    change (∑ f ∈ N.faces.toFinset, P.sweep.signedCount f * f.bdry e) =
      Net.walkChain (fun i => R.row x (evenIx i)) e -
      Net.walkChain (fun i => R.row y (evenIx i)) e at hh
    rw [← he1,← he2] at hh
    rw [← hh]
    apply Finset.sum_congr rfl
    intro f hf
    rw [hc f (List.mem_toFinset.mp hf)]

theorem LoopLink.transport {c : ℕ} {E E' D W} (h : LoopLink N c E E' D)
    (hW : Track.NegativeWinding (N := N) E W) :
    Track.NegativeWinding (N := N) E' (fun f => W f+D f) := by
  intro e
  simp only [add_mul,Finset.sum_add_distrib]
  rw [hW e,h.boundary e]
  ring

theorem LoopLink.identify {c : ℕ} {E E' D W W'} (h : LoopLink N c E E' D)
    (hW : Track.NegativeWinding (N := N) E W)
    (hW' : Track.NegativeWinding (N := N) E' W')
    {f : Tri n} (hf : f∈N.faces) (heq : W f+D f=W' f) :
    ∀ g∈N.faces, D g=W' g-W g := by
  have h1 := h.transport hW
  have h2 := hW'
  rw [← List.ofFn_get E'] at h1 h2
  have hh := Track.equality_from_one_face
    ((Track.negativeWinding_iff E'.get _).mp h1)
    ((Track.negativeWinding_iff E'.get _).mp h2) hf heq
  intro g hg
  have := hh g hg
  omega
end Chambers.R243Sol
