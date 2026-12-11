import Chambers.Hex.Lower.CompressSol243
import Chambers.Hex.Lower.SameSlotsSol243
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R243Sol
open Lat R237 R238 R239 R240Sol R241Sol R242Sol
variable {n : ℕ} {N : Net n}

def snocRow (L : List (Fin n)) (a : Fin n) (i : Fin (L.length+1)) : Fin n :=
  if h : i.val < L.length then L.get ⟨i.val,h⟩ else a
@[simp] theorem snocRow_castSucc (L : List (Fin n)) (a : Fin n) (i : Fin L.length) :
    snocRow L a i.castSucc = L.get i := by simp [snocRow,i.isLt]
@[simp] theorem snocRow_last (L : List (Fin n)) (a : Fin n) :
    snocRow L a (Fin.last L.length) = a := by simp [snocRow]
@[simp] theorem ofFn_snocRow (L : List (Fin n)) (a : Fin n) :
    List.ofFn (snocRow L a) = L++[a] := by
  rw [List.ofFn_succ_last]
  simp [List.ofFn_get]

theorem snocRow_prev {L : List (Fin n)} (hL : L ≠ []) (a : Fin n) :
    snocRow L a (previous (Fin.last L.length)) = L.getLast hL := by
  let j : Fin (L.length+1) := ⟨L.length-1,by have := List.length_pos_of_ne_nil hL; omega⟩
  have hj : next j = Fin.last L.length := by
    apply Fin.ext
    have hl := List.length_pos_of_ne_nil hL
    simp only [next,j,Fin.val_mk,Fin.val_last]
    rw [show L.length-1+1=L.length by omega,Nat.mod_eq_of_lt (by omega)]
  have he : previous (Fin.last L.length) = j := by rw [← hj,previous_next]
  rw [he]
  have hl := List.length_pos_of_ne_nil hL
  simp only [snocRow,j,Fin.val_mk,dif_pos (show L.length-1<L.length by omega)]
  rw [List.getLast_eq_getElem]
  rfl

theorem snocRow_next_last (q : Fin n) (L : List (Fin n)) (a : Fin n) :
    snocRow (q::L) a (next (Fin.last (q::L).length)) = q := by
  simp [next,snocRow]

theorem snocRow_replace (L : List (Fin n)) (a b : Fin n) :
    replaceSlot (snocRow L a) (Fin.last L.length) b = snocRow L b := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [replaceSlot]
  | cast i => simp [replaceSlot,Fin.castSucc_ne_last]

theorem snocRow_valid (q : Fin n) (L : List (Fin n)) (a : Fin n)
    (hchain : (q::L).IsChain N.Near)
    (hlast : N.Near ((q::L).getLast (by simp)) a) (hfirst : N.Near a q) :
    N.IsRow (snocRow (q::L) a) := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    change N.Near (snocRow (q::L) a (Fin.last (q::L).length))
      (snocRow (q::L) a (next (Fin.last (q::L).length)))
    rw [snocRow_last,snocRow_next_last]
    exact hfirst
  | cast i =>
    by_cases hi : i.val+1 < (q::L).length
    · have hnext : next i.castSucc = (⟨i.val+1,hi⟩ : Fin (q::L).length).castSucc := by
        apply Fin.ext
        simp only [next,Fin.val_mk,Fin.val_castSucc]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hnext,snocRow_castSucc,snocRow_castSucc]
      exact List.isChain_iff_getElem.mp hchain i.val hi
    · have hi' : i.val+1 = (q::L).length := by have := i.isLt; omega
      have hnext : next i.castSucc = Fin.last (q::L).length := by
        apply Fin.ext
        simp only [next,Fin.val_mk,Fin.val_castSucc,hi',Fin.val_last]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hnext,snocRow_castSucc,snocRow_last]
      have he : (q::L).get i = (q::L).getLast (by simp) := by
        rw [List.getLast_eq_getElem]
        simp only [List.get_eq_getElem]
        congr 1
        omega
      rw [he]
      exact hlast

theorem compress_near (a : Fin n) (L : List (Fin n)) (h : (a::L).IsChain N.Near) :
    (List.destutter' (· ≠ ·) a L).IsChain N.Near := by
  induction L generalizing a with
  | nil => exact .singleton a
  | cons b L ih =>
    have h1 := (List.isChain_cons_cons.mp h).1
    have h2 := (List.isChain_cons_cons.mp h).2
    by_cases he : a=b
    · subst b
      simpa [List.destutter'] using ih a h2
    · obtain ⟨C,hC⟩ := compress_head b L
      simp only [List.destutter',ne_eq,he,not_false_eq_true,↓reduceIte]
      rw [hC]
      apply List.isChain_cons_cons.mpr
      exact ⟨h1,by rw [← hC]; exact ih b h2⟩

/-- The useful slot bound: a middle vertex distinct from both environment ends needs its own slot. -/
theorem environment_bound (q a p : Fin n) (L : List (Fin n))
    (hchain : (q::L).IsChain (· ≠ ·)) (hlast : (q::L).getLast (by simp) = p)
    (haq : a ≠ q) (hpa : p ≠ a) :
    loopLen (a::q::L) = (q::L).length+1 := by
  have hh := ps_chain_length a q a L hchain
  rw [← cycSum_cons,← loopLen_eq,hlast] at hh
  simp only [ind,haq,hpa,↓reduceIte] at hh
  exact_mod_cast (show (loopLen (a::q::L) : ℤ) = ((q::L).length+1 : ℕ) by
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; omega)

theorem prepend_endpoint_orbit (q p a : Fin n) (L : List (Fin n))
    (hlast : (q::L).getLast (by simp) = p) (ha : a=q ∨ a=p) :
    Orbit (a::q::L) (q::L) := by
  rcases ha with ha | ha
  · subst a
    exact ⟨0,by simpa using (red_unpause [] L q).symm⟩
  · subst a
    have hrot := red_rotate_many (p::q::L) 1
    have he : (p::q::L).rotate 1 = (q::L)++[p] := by simp
    rw [he] at hrot
    obtain ⟨A,z,hAz⟩ := List.eq_nil_or_concat (q::L) |>.resolve_left (by simp)
    have hz : z=p := by simpa [hAz] using hlast
    have hr : red ((q::L)++[p]) = red (q::L) := by
      rw [hAz,hz]
      simpa [List.append_assoc] using red_unpause A [] p
    obtain ⟨k,hk⟩ := hrot
    exact ⟨k,hr.symm.trans hk⟩

/-- Lift an explicit small strip from every carrying c-slot row. -/
theorem lift_small_strip {d c : ℕ} (hd : 0 < d) (hdc : d ≤ c) (P : Strip N d)
    (E E' : List (Fin n)) (D : Tri n → ℤ)
    (h0 : Carries E (P.sweep.row 0)) (hT : Carries E' (P.sweep.row (Fin.last P.sweep.T)))
    (hcount : ∀ f ∈ N.faces, P.sweep.signedCount f = D f)
    (r : Fin c → Fin n) (hr : N.IsRow r) (hcarr : Carries E r) :
    ∃ Q : Strip N c, Q.sweep.row 0 = r ∧ Carries E' (Q.sweep.row (Fin.last Q.sweep.T)) ∧
      ∀ f ∈ N.faces, Q.sweep.signedCount f = D f := by
  obtain ⟨Q,hQ0,hQT,_,hQc⟩ := padStrip_to hd hdc P
  have hc0 : Carries E (Q.sweep.row 0) := by obtain ⟨k,hk⟩ := h0; exact ⟨k,hQ0.trans hk⟩
  have hcT : Carries E' (Q.sweep.row (Fin.last Q.sweep.T)) := by
    obtain ⟨k,hk⟩ := hT; exact ⟨k,hQT.trans hk⟩
  obtain ⟨R,hR0,hRT,hRc⟩ := sameSlots E r (Q.sweep.row 0) hr (Q.rows _) hcarr hc0
  refine ⟨pasteStrip R Q hRT,by simpa using hR0,by simpa using hcT,?_⟩
  intro f hf
  exact (pasteSweep_count _ _ hRT f).trans (by rw [hRc f hf,zero_add,hQc f hf,hcount f hf])

end Chambers.R243Sol
