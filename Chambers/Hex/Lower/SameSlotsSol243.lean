import Chambers.Hex.Lower.RedSol243
import Chambers.Hex.Lower.AssemblySol243
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R243Sol
open Lat R237 R238 R239 R240Sol R241Sol R242Sol
variable {n : ℕ} {N : Net n}

def ZeroJoin {c : ℕ} (r s : Fin c → Fin n) : Prop :=
  ∃ P : Strip N c, P.sweep.row 0 = r ∧ P.sweep.row (Fin.last P.sweep.T) = s ∧
    ∀ f ∈ N.faces, P.sweep.signedCount f = 0

theorem ZeroJoin.refl {c : ℕ} (r : Fin c → Fin n) (hr : N.IsRow r) : ZeroJoin (N := N) r r :=
  ⟨idleStrip r hr,rfl,rfl,fun _ _ => by simp [idleStrip,EdgeSweep.signedCount,EdgeSweep.triangles]⟩

theorem ZeroJoin.trans {c : ℕ} {r s u : Fin c → Fin n}
    (h : ZeroJoin (N := N) r s) (h' : ZeroJoin (N := N) s u) : ZeroJoin (N := N) r u := by
  obtain ⟨P,hP0,hPT,hPc⟩ := h
  obtain ⟨Q,hQ0,hQT,hQc⟩ := h'
  have he := hPT.trans hQ0.symm
  refine ⟨pasteStrip P Q he,by simpa using hP0,by simpa using hQT,?_⟩
  intro f hf
  exact (pasteSweep_count _ _ he f).trans (by rw [hPc f hf,hQc f hf]; rfl)

def rotRow {c : ℕ} (k : ℕ) (r : Fin c → Fin n) : Fin c → Fin n :=
  fun i => r (next^[k] i)

theorem rotRow_succ {c : ℕ} (k : ℕ) (r : Fin c → Fin n) :
    rotRow (k+1) r = fun i => rotRow k r (next i) := by
  funext i
  simp [rotRow,Function.iterate_succ_apply]

theorem rotRow_valid {c : ℕ} (k : ℕ) (r : Fin c → Fin n) (hr : N.IsRow r) :
    N.IsRow (rotRow k r) := by
  induction k with
  | zero => exact hr
  | succ k ih => rw [rotRow_succ]; exact fun i => ih (next i)

theorem ofFn_rotRow {c : ℕ} (k : ℕ) (r : Fin c → Fin n) :
    List.ofFn (rotRow k r) = (List.ofFn r).rotate k := by
  induction k with
  | zero => change List.ofFn r = (List.ofFn r).rotate 0; simp
  | succ k ih => rw [rotRow_succ,ofFn_next,ih,List.rotate_rotate]

theorem zero_rotate {c : ℕ} (k : ℕ) (r : Fin c → Fin n) (hr : N.IsRow r) :
    ZeroJoin (N := N) r (rotRow k r) := by
  induction k with
  | zero => exact .refl r hr
  | succ k ih =>
    apply ih.trans
    refine ⟨rotateStrip (rotRow k r) (rotRow_valid k r hr),rfl,?_,?_⟩
    · exact (rotRow_succ k r).symm
    · exact fun f hf => rotateStrip_count _ _ hf

theorem zero_of_rotation {c : ℕ} (r s : Fin c → Fin n) (hr : N.IsRow r) (k : ℕ)
    (he : List.ofFn s = (List.ofFn r).rotate k) : ZeroJoin (N := N) r s := by
  have hs : s = rotRow k r := by
    apply List.ofFn_injective
    rw [ofFn_rotRow,he]
  rw [hs]
  exact zero_rotate k r hr

def Orbit (L K : List (Fin n)) : Prop := ∃ k, red K = (red L).rotate k

theorem Orbit.refl (L : List (Fin n)) : Orbit L L := ⟨0,by simp⟩
theorem Orbit.symm {L K : List (Fin n)} (h : Orbit L K) : Orbit K L := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨j,hj⟩ := R242O.exists_rotate_rotate (red L) k 0
  exact ⟨j,by simpa [← hk] using hj⟩
theorem Orbit.trans {L K M : List (Fin n)} (h : Orbit L K) (h' : Orbit K M) : Orbit L M := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨j,hj⟩ := h'
  exact ⟨k+j,by rw [hj,hk,List.rotate_rotate]⟩

theorem red_rotate_many (L : List (Fin n)) (k : ℕ) : Orbit L (L.rotate k) := by
  induction k with
  | zero => simpa using Orbit.refl L
  | succ k ih =>
    have h1 : Orbit (L.rotate k) ((L.rotate k).rotate 1) := red_rotate_one _
    have hh := ih.trans h1
    simpa only [List.rotate_rotate] using hh

theorem orbit_rotRow {c : ℕ} (r : Fin c → Fin n) (k : ℕ) :
    Orbit (List.ofFn r) (List.ofFn (rotRow k r)) := by
  rw [ofFn_rotRow]
  exact red_rotate_many _ _

theorem padRow_of_closed {c : ℕ} (hc : 0 < c) (r : Fin (c+1) → Fin n)
    (h : r (Fin.last c) = r 0) : padRow hc (fun i : Fin c => r i.castSucc) = r := by
  funext i
  induction i using Fin.lastCases with
  | last => simpa using h.symm
  | cast i => simp

theorem rotate_pause_closed {c : ℕ} (r : Fin (c+1) → Fin n)
    (j : Fin (c+1)) (hj : r j = r (next j)) :
    rotRow (j.val+1) r (Fin.last c) = rotRow (j.val+1) r 0 := by
  have h0 : (next^[j.val+1] (0 : Fin (c+1))) = next j := by
    apply Fin.ext
    simp [R242O.iterate_next_val,R242O.next_val,Nat.add_comm]
  have hlast : (next^[j.val+1] (Fin.last c)) = j := by
    apply Fin.ext
    rw [R242O.iterate_next_val]
    change (c+(j.val+1)) % (c+1) = j.val
    rw [show c+(j.val+1) = j.val+(c+1) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt j.isLt]
  simpa [rotRow,h0,hlast] using hj

theorem shrink_pause {c : ℕ} (hc : 0 < c) (r : Fin (c+1) → Fin n)
    (hr : N.IsRow r) (j : Fin (c+1)) (hj : r j = r (next j)) :
    ∃ s : Fin c → Fin n, N.IsRow s ∧
      padRow hc s = rotRow (j.val+1) r ∧ Orbit (List.ofFn r) (List.ofFn s) := by
  let s : Fin c → Fin n := fun i => rotRow (j.val+1) r i.castSucc
  have he : padRow hc s = rotRow (j.val+1) r :=
    padRow_of_closed hc _ (rotate_pause_closed r j hj)
  refine ⟨s,?_,he,?_⟩
  · intro i
    have hh := rotRow_valid (j.val+1) r hr i.castSucc
    rw [← he] at hh
    simpa using hh
  · have hh := orbit_rotRow r (j.val+1)
    rw [← he] at hh
    obtain ⟨k,hk⟩ := hh
    exact ⟨k,(padRow_red hc s).symm.trans hk⟩

/-- Induction on slot count: all placements of one nonpause word join with zero count. -/
theorem same_slots_orbit : ∀ c : ℕ, ∀ r s : Fin c → Fin n,
    N.IsRow r → N.IsRow s → Orbit (List.ofFn r) (List.ofFn s) → ZeroJoin (N := N) r s := by
  intro c
  induction c with
  | zero =>
    intro r s hr _ _
    have hs : s=r := by funext i; exact Fin.elim0 i
    rw [hs]
    exact .refl r hr
  | succ c ih =>
    intro r s hr hs ho
    by_cases hc : c=0
    · subst c
      obtain ⟨k,hk⟩ := ho
      have he : r=s := by
        funext i
        have hi : i=0 := Fin.ext (by have := i.isLt; omega)
        subst i
        simpa [List.ofFn_succ,red,keepAux] using hk.symm
      rw [he]
      exact .refl s hs
    · have hcp : 0<c := by omega
      by_cases hpr : ∃ i, r i = r (next i)
      · obtain ⟨i,hi⟩ := hpr
        have hps : ∃ j, s j = s (next j) := by
          by_contra hh
          push Not at hh
          have hlen := red_row_short_of_pause (by omega) r i hi
          obtain ⟨k,hk⟩ := ho
          rw [red_row_nopause (by omega) s hh] at hk
          have hl := congrArg List.length hk
          simp only [List.length_ofFn,List.length_rotate] at hl
          omega
        obtain ⟨j,hj⟩ := hps
        obtain ⟨r',hr',her,hor⟩ := shrink_pause hcp r hr i hi
        obtain ⟨s',hs',hes,hos⟩ := shrink_pause hcp s hs j hj
        have ho' := hor.symm.trans (ho.trans hos)
        obtain ⟨P,hP0,hPT,hPc⟩ := ih r' s' hr' hs' ho'
        have hp : ZeroJoin (N := N) (rotRow (i.val+1) r) (rotRow (j.val+1) s) := by
          refine ⟨padStrip hcp P,?_,?_,?_⟩
          · change padRow hcp (P.sweep.row 0) = _; rw [hP0,her]
          · change padRow hcp (P.sweep.row (Fin.last P.sweep.T)) = _; rw [hPT,hes]
          · intro f hf; exact (padSweep_count hcp P.sweep hf).trans (hPc f hf)
        have hback : ZeroJoin (N := N) (rotRow (j.val+1) s) s := by
          obtain ⟨k,hk⟩ := R242O.exists_rotate_rotate (List.ofFn s) (j.val+1) 0
          apply zero_of_rotation _ s (rotRow_valid _ s hs) k
          rw [ofFn_rotRow]
          simpa using hk
        exact (zero_rotate _ r hr).trans (hp.trans hback)
      · have hnr : ∀ i, r i ≠ r (next i) := by simpa using hpr
        have hps : ¬ ∃ j, s j = s (next j) := by
          rintro ⟨j,hj⟩
          have hlen := red_row_short_of_pause (by omega) s j hj
          obtain ⟨k,hk⟩ := ho
          rw [red_row_nopause (by omega) r hnr] at hk
          have hl := congrArg List.length hk
          simp only [List.length_ofFn,List.length_rotate] at hl
          omega
        have hns : ∀ i, s i ≠ s (next i) := by simpa using hps
        obtain ⟨k,hk⟩ := ho
        rw [red_row_nopause (by omega) r hnr,red_row_nopause (by omega) s hns] at hk
        exact zero_of_rotation r s hr k hk

theorem sameSlots {c : ℕ} : SameSlots N c := by
  intro E r s hr hs hcr hcs
  exact same_slots_orbit c r s hr hs ((Orbit.symm hcr).trans hcs)
end Chambers.R243Sol
