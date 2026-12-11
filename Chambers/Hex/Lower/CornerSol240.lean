import Chambers.Hex.Lower.InterfaceSol240

set_option maxHeartbeats 4000000
namespace Chambers.R240Sol
open Lat R237 R238 R239
variable {n : ℕ} {N : Net n}

/-- The endpoint primitive on the oriented boundary of a face, based at u. -/
def beta (u : Fin n) (e : Fin n × Fin n) (r : Fin n) : ℤ :=
  if e.2 = u then -1 else if e.1 = u then 0 else if r = e.2 then -1 else 0

/-- The repaired passage's endpoint term is a difference of primitives. -/
theorem passage_beta {f : Tri n} (hf : f ∈ N.faces)
    {a b c d r s u : Fin n} (he : (a,b) ∈ f.dirEdges) (he' : (d,c) ∈ f.dirEdges)
    (hr : r = a ∨ r = b) (hs : s = c ∨ s = d) (hu : Corner f u) :
    passage a b c d r s u + faceMatch (u,r,s) f = beta u (a,b) r - beta u (d,c) s := by
  have hd := N.distinct f hf
  rcases f with ⟨p,q,t⟩
  obtain ⟨hpq,hqt,htp⟩ := hd
  have hqp := Ne.symm hpq
  have htq := Ne.symm hqt
  have hpt := Ne.symm htp
  simp only [Tri.dirEdges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he he'
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases he' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
    rcases hu with rfl | rfl | rfl <;> simp_all [passage,beta,faceMatch]

theorem beta_corner_diff {f : Tri n} (hf : f ∈ N.faces)
    {u v : Fin n} (huv : (u,v) ∈ f.dirEdges) {e : Fin n × Fin n} (he : e ∈ f.dirEdges)
    {r : Fin n} (hr : r = e.1 ∨ r = e.2) :
    beta u e r - beta v e r = (if e = (u,v) then 1 else 0) - faceMatch (u,v,r) f := by
  have hd := N.distinct f hf
  rcases f with ⟨p,q,t⟩
  rcases e with ⟨a,b⟩
  obtain ⟨hpq,hqt,htp⟩ := hd
  have hqp := Ne.symm hpq
  have htq := Ne.symm hqt
  have hpt := Ne.symm htp
  simp only [Tri.dirEdges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he huv
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases huv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hr with rfl | rfl <;> simp_all [beta,faceMatch,Prod.mk.injEq]

/-- A crossing contributes at its incoming and outgoing face. -/
noncomputable def crossCharge (f : Tri n) (u : Fin n) (c : Cross n) (r : Fin n) : ℤ :=
  (if N.faceOf c.e.2 c.e.1 = f then beta u c.e.swap r else 0) -
  (if N.faceOf c.e.1 c.e.2 = f then beta u c.e r else 0)

noncomputable def chainCharge (f : Tri n) (u : Fin n) (L : List (Cross n)) (r : Fin n) : ℤ :=
  (L.map fun c => crossCharge (N := N) f u c r).sum

theorem crossCharge_step {A B f : Tri n} {c : Cross n}
    (hA : A ∈ N.faces) (he : c.e ∈ A.dirEdges) (hB : B ∈ N.faces) (he' : c.e.swap ∈ B.dirEdges)
    (r u : Fin n) :
    crossCharge (N := N) f u c r =
      (if B = f then beta u c.e.swap r else 0) - (if A = f then beta u c.e r else 0) := by
  simp only [crossCharge,N.faceOf_eq_of_mem hA he,N.faceOf_eq_of_mem hB he']

theorem crossCharge_corner_diff {f : Tri n} (hf : f ∈ N.faces)
    {u v : Fin n} (huv : (u,v) ∈ f.dirEdges) {c : Cross n}
    (hc : c.e ∈ dirEdges N.faces) {r : Fin n} (hr : r = c.e.1 ∨ r = c.e.2) :
    crossCharge (N := N) f u c r - crossCharge (N := N) f v c r =
      (if N.faceOf c.e.1 c.e.2 = f then faceMatch (u,v,r) f else 0) -
      (if N.faceOf c.e.2 c.e.1 = f then faceMatch (u,v,r) f else 0) - xsgn c (u,v) := by
  have hcs := N.dirEdges_symm c.e hc
  have heF := (N.faceOf_spec hc).2
  have heG := (N.faceOf_spec hcs).2
  have hne := N.faceOf_ne_swap hc
  by_cases hF : N.faceOf c.e.1 c.e.2 = f
  · have hG : N.faceOf c.e.2 c.e.1 ≠ f := by rw [← hF]; exact hne.symm
    have hβ := beta_corner_diff hf huv (hF ▸ heF) hr
    have hs : c.e ≠ (v,u) := by
      intro h
      have he : c.e ∈ f.dirEdges := hF ▸ heF
      rw [h] at he
      exact Tri.not_mem_swap (N.distinct f hf) huv he
    simp only [crossCharge,hF,hG,if_true,if_false,zero_sub,xsgn,show (u,v).swap = (v,u) from rfl,hs]
    omega
  by_cases hG : N.faceOf c.e.2 c.e.1 = f
  · have hβ := beta_corner_diff hf huv (hG ▸ heG) (show r = c.e.swap.1 ∨ r = c.e.swap.2 from hr.symm)
    have hs : c.e ≠ (u,v) := by
      intro h
      have he : c.e.swap ∈ f.dirEdges := hG ▸ heG
      rw [h] at he
      exact Tri.not_mem_swap (N.distinct f hf) huv he
    have hs' : c.e.swap = (u,v) ↔ c.e = (v,u) := by exact Prod.swap_eq_iff_eq_swap
    simp only [crossCharge,hF,hG,if_true,if_false,sub_zero,xsgn,show (u,v).swap = (v,u) from rfl,hs]
    simp only [hs'] at hβ
    omega
  · have h1 : c.e ≠ (u,v) := fun h => hF (N.faceOf_eq_of_mem hf (h ▸ huv))
    have h2 : c.e ≠ (v,u) := by
      intro h
      apply hG
      apply N.faceOf_eq_of_mem hf
      simpa [h] using huv
    simp [crossCharge,hF,hG,xsgn,h1,h2]

/-- At one fixed label, the primitive telescopes along a dual chain. -/
theorem chainCharge_corner_diff {A B f : Tri n} (hf : f ∈ N.faces)
    {u v : Fin n} (huv : (u,v) ∈ f.dirEdges) {L : List (Cross n)} (h : Chain N A L B)
    {r : Fin n} (hr : ∀ c ∈ L, r = c.e.1 ∨ r = c.e.2) :
    chainCharge (N := N) f u L r - chainCharge (N := N) f v L r =
      (if A = f then faceMatch (u,v,r) f else 0) -
      (if B = f then faceMatch (u,v,r) f else 0) - netX L (u,v) := by
  induction h with
  | nil => simp [chainCharge,netX]
  | cons A G B c L hA he hG he' h ih =>
    have hc := N.mem_dirEdges_of_mem_face hA he
    have h1 := crossCharge_corner_diff hf huv hc (hr c List.mem_cons_self)
    rw [N.faceOf_eq_of_mem hA he,N.faceOf_eq_of_mem hG he'] at h1
    have h2 := ih (fun c hc => hr c (List.mem_cons_of_mem _ hc))
    simp only [chainCharge,List.map_cons,List.sum_cons,netX] at h1 h2 ⊢
    omega

theorem beta_at_out {f : Tri n} (hf : f ∈ N.faces) {u v : Fin n}
    (huv : (u,v) ∈ f.dirEdges) {e : Fin n × Fin n} (he : e ∈ f.dirEdges)
    {r : Fin n} (hr : r = e.1 ∨ r = e.2) :
    beta u e r = (if r = v then 1 else 0) - 1 + (if e = (u,v) ∧ r = u then 1 else 0) := by
  have hd := N.distinct f hf
  rcases f with ⟨p,q,t⟩
  rcases e with ⟨a,b⟩
  obtain ⟨hpq,hqt,htp⟩ := hd
  have hqp := Ne.symm hpq
  have htq := Ne.symm hqt
  have hpt := Ne.symm htp
  simp only [Tri.dirEdges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he huv
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases huv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hr with rfl | rfl <;> simp_all [beta,Prod.mk.injEq]

theorem beta_at_in {f : Tri n} (hf : f ∈ N.faces) {u v : Fin n}
    (hvu : (v,u) ∈ f.dirEdges) {e : Fin n × Fin n} (he : e ∈ f.dirEdges)
    {r : Fin n} (hr : r = e.1 ∨ r = e.2) :
    -beta u e r = (if r = v then 1 else 0) + (if e = (v,u) ∧ r = u then 1 else 0) := by
  have hd := N.distinct f hf
  rcases f with ⟨p,q,t⟩
  rcases e with ⟨a,b⟩
  obtain ⟨hpq,hqt,htp⟩ := hd
  have hqp := Ne.symm hpq
  have htq := Ne.symm hqt
  have hpt := Ne.symm htp
  simp only [Tri.dirEdges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he hvu
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hvu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hr with rfl | rfl <;> simp_all [beta,Prod.mk.injEq]

def psi (f g H : Tri n) (v r : Fin n) : ℤ :=
  if H = f then (if r = v then 1 else 0) - 1 else if H = g then (if r = v then 1 else 0) else 0

/-- A boundary primitive viewed from the two faces of an edge. -/
theorem beta_flag {u v : Fin n} (huv : (u,v) ∈ dirEdges N.faces)
    {H : Tri n} (hH : H ∈ N.faces) {e : Fin n × Fin n} (he : e ∈ H.dirEdges)
    {r : Fin n} (hr : r = e.1 ∨ r = e.2) :
    (if H = N.faceOf u v then beta u e r else 0) -
      (if H = N.faceOf v u then beta u e r else 0) =
    psi (N.faceOf u v) (N.faceOf v u) H v r +
      (if (e = (u,v) ∨ e = (v,u)) ∧ r = u then 1 else 0) := by
  have hf := N.faceOf_spec huv
  have hg := N.faceOf_spec (N.dirEdges_symm _ huv)
  have hfg := N.faceOf_ne_swap huv
  by_cases hF : H = N.faceOf u v
  · subst H
    have hb := beta_at_out hf.1 hf.2 he hr
    have hno : e ≠ (v,u) := by
      intro h
      rw [h] at he
      exact Tri.not_mem_swap (N.distinct _ hf.1) hf.2 he
    simp only [psi,hfg,if_true,if_false,sub_zero,hno,or_false] at *
    exact hb
  by_cases hG : H = N.faceOf v u
  · subst H
    have hb := beta_at_in hg.1 hg.2 he hr
    have hno : e ≠ (u,v) := by
      intro h
      rw [h] at he
      exact Tri.not_mem_swap (N.distinct _ hg.1) hg.2 he
    simp only [psi,hfg.symm,if_true,if_false,zero_sub,hno,false_or]
    exact hb
  · have h1 : e ≠ (u,v) := fun h => hF (N.faceOf_eq_of_mem hH (h ▸ he)).symm
    have h2 : e ≠ (v,u) := fun h => hG (N.faceOf_eq_of_mem hH (h ▸ he)).symm
    simp [psi,hF,hG,h1,h2]

theorem crossCharge_star {u v : Fin n} (huv : (u,v) ∈ dirEdges N.faces)
    {A B : Tri n} {c : Cross n} (hA : A ∈ N.faces) (he : c.e ∈ A.dirEdges)
    (hB : B ∈ N.faces) (he' : c.e.swap ∈ B.dirEdges)
    {r : Fin n} (hr : r = c.e.1 ∨ r = c.e.2) :
    crossCharge (N := N) (N.faceOf u v) u c r - crossCharge (N := N) (N.faceOf v u) u c r =
      psi (N.faceOf u v) (N.faceOf v u) B v r - psi (N.faceOf u v) (N.faceOf v u) A v r := by
  rw [crossCharge_step hA he hB he',crossCharge_step hA he hB he']
  have h1 := beta_flag huv hA he hr
  have h2 := beta_flag huv hB he' (show r = c.e.swap.1 ∨ r = c.e.swap.2 from hr.symm)
  have hs : c.e.swap = (u,v) ↔ c.e = (v,u) := Prod.swap_eq_iff_eq_swap
  have hs' : c.e.swap = (v,u) ↔ c.e = (u,v) := Prod.swap_eq_iff_eq_swap
  simp only [hs,hs',or_comm] at h2
  omega

theorem chainCharge_star {u v : Fin n} (huv : (u,v) ∈ dirEdges N.faces)
    {A B : Tri n} {L : List (Cross n)} (h : Chain N A L B)
    {r : Fin n} (hr : ∀ c ∈ L, r = c.e.1 ∨ r = c.e.2) :
    chainCharge (N := N) (N.faceOf u v) u L r - chainCharge (N := N) (N.faceOf v u) u L r =
      psi (N.faceOf u v) (N.faceOf v u) B v r - psi (N.faceOf u v) (N.faceOf v u) A v r := by
  induction h with
  | nil => simp [chainCharge]
  | cons A G B c L hA he hG he' h ih =>
    have h1 := crossCharge_star huv hA he hG he' (hr c List.mem_cons_self)
    have h2 := ih (fun c hc => hr c (List.mem_cons_of_mem _ hc))
    simp only [chainCharge,List.map_cons,List.sum_cons] at h1 h2 ⊢
    omega

end Chambers.R240Sol
