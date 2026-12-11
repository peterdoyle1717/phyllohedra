import Chambers.Hex.Lower.RunTransportSol243
import Chambers.Hex.Lower.LenR242
set_option maxHeartbeats 4000000
namespace Chambers.R243Sol
open Lat R237 R238 R239 R240Sol R241Sol R242Sol
variable {n : ℕ}

theorem keepAux_sublist (L : List (Fin n)) (a : Fin n) : List.Sublist (keepAux L a) L := by
  induction L with
  | nil => simp [keepAux]
  | cons z L ih =>
    cases L with
    | nil => simp only [keepAux]; split <;> simp
    | cons y L =>
      rw [keepAux_cons_cons]
      split
      · exact (ih).trans (List.Sublist.cons _ (List.Sublist.refl _))
      · exact List.Sublist.cons₂ _ ih

theorem keepAux_length_ps (a : Fin n) (L : List (Fin n)) (z : Fin n) :
    ((keepAux (a::L) z).length : ℤ) = ps ind a L z := by
  induction L generalizing a with
  | nil => by_cases h : a=z <;> simp [keepAux,ps,ind,h]
  | cons b L ih =>
    rw [keepAux_cons_cons]
    by_cases h : a=b
    · subst a; simp only [↓reduceIte,ps,ind,↓reduceIte,zero_add]; exact ih b
    · simp only [h,↓reduceIte,List.length_cons,Nat.cast_add,Nat.cast_one,ps,ind,↓reduceIte]
      rw [ih]
      ring

theorem keepAux_length_loopLen (a : Fin n) (L : List (Fin n)) :
    (keepAux (a::L) a).length = loopLen (a::L) := by
  have h := keepAux_length_ps a L a
  rw [← cycSum_cons,← loopLen_eq] at h
  exact_mod_cast h

theorem red_length (a : Fin n) (L : List (Fin n)) :
    (red (a::L)).length = max 1 (loopLen (a::L)) := by
  rw [red_cons]
  split_ifs with h
  · have hh := keepAux_length_loopLen a L
    rw [h] at hh
    simp only [List.length_nil] at hh
    simp [← hh]
  · have hh : 0 < (keepAux (a::L) a).length := List.length_pos_of_ne_nil h
    rw [keepAux_length_loopLen] at hh
    simp only [keepAux_length_loopLen]
    omega

theorem red_eq_self_of_loopLen {L : List (Fin n)} (hne : L ≠ [])
    (hlen : loopLen L = L.length) : red L = L := by
  cases L with
  | nil => contradiction
  | cons a L =>
    have hl := keepAux_length_loopLen a L
    rw [hlen] at hl
    have hh : keepAux (a::L) a = a::L := (keepAux_sublist (a::L) a).eq_of_length hl
    simp [red_cons,hh]

theorem loopLen_ofFn {c : ℕ} (r : Fin c → Fin n) : loopLen (List.ofFn r) = Net.rowLen r := by
  have he : (loopLen (List.ofFn r) : ℤ) = ∑ i : Fin c, ind (r i) (r (next i)) := by
    rw [loopLen_eq,List.ofFn_eq_map,cycSum_map]
    exact R242O.cycSum_finRange (fun i j : Fin c => ind (r i) (r j))
  rw [Net.rowLen,Finset.card_eq_sum_ones]
  rw [Finset.sum_filter]
  have hh : (loopLen (List.ofFn r) : ℤ) =
      ((∑ i : Fin c, if r i ≠ r (next i) then (1:ℕ) else 0) : ℕ) := by
    rw [Nat.cast_sum]
    simpa [ind] using he
  exact_mod_cast hh

theorem red_row_length {c : ℕ} (hc : 0 < c) (r : Fin c → Fin n) :
    (red (List.ofFn r)).length = max 1 (Net.rowLen r) := by
  have hne : List.ofFn r ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
  obtain ⟨a,L,hL⟩ := List.exists_cons_of_ne_nil hne
  rw [hL,red_length,← hL,loopLen_ofFn]

theorem red_row_nopause {c : ℕ} (hc : 0 < c) (r : Fin c → Fin n)
    (h : ∀ i, r i ≠ r (next i)) : red (List.ofFn r) = List.ofFn r := by
  apply red_eq_self_of_loopLen
  · intro hh; have := congrArg List.length hh; simp at this; omega
  · rw [loopLen_ofFn,Net.rowLen]
    simp [h]

theorem red_row_short_of_pause {c : ℕ} (hc : 1 < c) (r : Fin c → Fin n)
    (i : Fin c) (hi : r i = r (next i)) : (red (List.ofFn r)).length < c := by
  rw [red_row_length (by omega)]
  have hh : Net.rowLen r < c := by
    unfold Net.rowLen
    have hproper : (Finset.univ.filter fun j => r j ≠ r (next j)) ⊂ Finset.univ := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.filter_subset _ _,?_⟩
      intro he
      have : i ∈ Finset.univ.filter fun j => r j ≠ r (next j) := by rw [he]; simp
      simpa [hi] using this
    simpa using Finset.card_lt_card hproper
  omega
end Chambers.R243Sol
