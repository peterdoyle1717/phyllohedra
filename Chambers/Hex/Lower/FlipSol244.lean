import Chambers.Hex.Lower.ReverseSol244
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R244Sol
open Lat R237 R238 R239 R240Sol R242Sol R242O R243O R243Sol
variable {n : ℕ} {N : Net n}

theorem previous_eq_prevIx {m : ℕ} (i : Fin m) : previous i=prevIx i := by
  apply SixNetLower.next_injective
  rw [next_previous,next_prevIx]

theorem adj_two_le {X : List (Cross n)} (hA : CycAdj N X) (hm : 0<X.length) : 2≤X.length := by
  by_contra hn
  have he : X.length=1 := by omega
  let i : Fin X.length := ⟨0,hm⟩
  have hnext : next i=i := Fin.ext (by simp [R242O.next_val,he,i])
  obtain ⟨F,hF,h1,h2⟩ := hA _ (get_pair_mem_cyc X i)
  rw [hnext] at h2
  exact Tri.not_mem_swap (N.distinct F hF) h2 h1

theorem q_ofFn {c : ℕ} (L : CarriedLoop N c) (r : Fin L.X.length→Fin n)
    (hr : L.E=List.ofFn r) (hends : ∀ i, r i=(L.X.get i).e.1 ∨ r i=(L.X.get i).e.2)
    (lam : Fin n→ℤ) :
    q L lam = CW.q (crossingWordOf L.X L.adj) (fun u=> -lam u) (endChoice L.X r) := by
  funext f
  simp only [q,hr,H_passage L.adj r hends,CW.q]
  ring

theorem inface_update {X : List (Cross n)} (hA : CycAdj N X)
    (r : Fin X.length→Fin n) (hr : ∀ i, r i=(X.get i).e.1 ∨ r i=(X.get i).e.2)
    (i : Fin X.length) (b : Fin n) (hb : b=(X.get i).e.1 ∨ b=(X.get i).e.2) :
    R242O.InFace N (r (prevIx i)) (r i) b ∧ R242O.InFace N (r i) (r (next i)) b := by
  have h1 := hA _ (get_pair_mem_cyc X (prevIx i))
  rw [next_prevIx] at h1
  obtain ⟨F,hF,hp,hj⟩ := h1
  obtain ⟨G,hG,hj',hq⟩ := hA _ (get_pair_mem_cyc X i)
  have hpC := corner_of_mem_dirEdges hp
  have hjC := corner_of_mem_dirEdges hj
  have hjC' := corner_of_mem_dirEdges hj'
  have hqC := corner_of_mem_dirEdges hq
  have endc {e : Fin n×Fin n} {a : Fin n} (he : Corner F e.1 ∧ Corner F e.2)
      (ha : a=e.1 ∨ a=e.2) : Corner F a := ha.elim (fun h=>h ▸ he.1) (fun h=>h ▸ he.2)
  refine ⟨⟨F,hF,?_,?_,?_⟩,⟨G,hG,?_,?_,?_⟩⟩
  · rcases hr (prevIx i) with he|he <;> rw [he]
    exacts [hpC.2,hpC.1]
  · exact endc hjC (hr i)
  · exact endc hjC hb
  · rcases hr i with he|he <;> rw [he]
    exacts [hjC'.2,hjC'.1]
  · rcases hr (next i) with he|he <;> rw [he]
    exacts [hqC.1,hqC.2]
  · rcases hb with he|he <;> rw [he]
    exacts [hjC'.2,hjC'.1]

/-- A crossing-end flip, including the two-letter case, has its canonical q count. -/
theorem flip_at_strip {c d : ℕ} (hcd : c≤d) (L L' : CarriedLoop N c)
    (hX : L'.X=L.X) (r : Fin L.X.length→Fin n) (i : Fin L.X.length) (b : Fin n)
    (hE : L.E=List.ofFn r) (hE' : L'.E=List.ofFn (Function.update r i b))
    (hends : ∀ j, r j=(L.X.get j).e.1 ∨ r j=(L.X.get j).e.2)
    (hb : b=(L.X.get i).e.1 ∨ b=(L.X.get i).e.2)
    (lam : Fin n→ℤ) (hp : IsPot N L.X lam)
    (s : Fin d→Fin n) (hs : N.IsRow s) (hc : Carries L.E s) :
    ∃ P : Strip N d, P.sweep.row 0=s ∧ Carries L'.E (P.sweep.row (Fin.last P.sweep.T)) ∧
      ∀ f∈N.faces, P.sweep.signedCount f=q L' lam f-q L lam f := by
  obtain ⟨h1,h2⟩ := inface_update L.adj r hends i b hb
  obtain ⟨f,hf,hz⟩ := change_untouched (r (prevIx i)) (r i) b (r (next i)) h1 h2
  have hlen : loopLen (List.ofFn (Function.update r i b))≤d := by rw [← hE']; exact L'.bound.trans hcd
  have hm := adj_two_le L.adj (Nat.zero_lt_of_lt i.isLt)
  have hsteps := change_at_zero N d f hm r i b h1 h2 hlen hz
  rw [← hE,← hE'] at hsteps
  obtain ⟨P,h0,hT,hcount⟩ := zero_slots hsteps (L.bound.trans hcd) hf s hs hc
  have hp' : IsPot N L'.X lam := hX ▸ hp
  have heq : q L lam f=q L' lam f := by
    let R := crossingWordOf L.X L.adj
    let x := endChoice L.X r
    let r' := Function.update r i b
    let y := endChoice L.X r'
    have hends' : ∀ j, r' j=(L.X.get j).e.1 ∨ r' j=(L.X.get j).e.2 := by
      intro j
      by_cases hj : j=i
      · subst j; simpa [r'] using hb
      · simpa [r',Function.update_of_ne hj] using hends j
    have hy : R.row y=replaceSlot (R.row x) i b := by
      rw [endChoice_row L.X L.adj r' hends',endChoice_row L.X L.adj r hends]
      funext j
      simp [r',replaceSlot,Function.update_apply]
    have hh := crossing_change_q R (fun u=> -lam u) x y i b hy hf
    rw [endChoice_row L.X L.adj r hends,previous_eq_prevIx] at hh
    have hq0 := congrFun (q_ofFn L r hE hends lam) f
    have hq1 : q L' lam f=CW.q R (fun u=> -lam u) y f := by
      unfold q
      rw [hX,hE',H_passage L.adj r' hends']
      simp only [CW.q,R,y]
      ring
    rw [hz] at hh
    dsimp only [R,x,y] at hh hq1
    omega
  refine ⟨P,h0,hT,?_⟩
  apply strip_identify P
    (h0.symm ▸ negativeWinding_carries hc (q_winding L hp))
    (negativeWinding_carries hT (q_winding L' hp')) hf
  rw [hcount,add_zero,heq]

end Chambers.R244Sol
