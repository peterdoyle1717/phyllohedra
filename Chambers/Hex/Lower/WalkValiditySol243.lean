import Chambers.Hex.Lower.CompressSol243
import Chambers.Hex.Lower.SameSlotsSol243
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R243Sol
open Lat R237 R238 R239 R240Sol R241Sol R242Sol
variable {n : ℕ} {N : Net n}

theorem ps_keepAux (d : Fin n → Fin n → ℤ) (hd : ∀ a, d a a=0)
    (L : List (Fin n)) (s z : Fin n) : ps d s (keepAux L z) z = ps d s L z := by
  induction L generalizing s with
  | nil => rfl
  | cons a L ih =>
    cases L with
    | nil => by_cases h : a=z <;> simp [keepAux,ps,h,hd]
    | cons b L =>
      rw [keepAux_cons_cons]
      by_cases h : a=b
      · subst b
        simp only [↓reduceIte,ps,hd,zero_add]
        exact ih s
      · simp only [h,↓reduceIte,ps]
        rw [ih]
        rfl

theorem cycSum_red (d : Fin n → Fin n → ℤ) (hd : ∀ a, d a a=0) (L : List (Fin n)) :
    cycSum d (red L) = cycSum d L := by
  cases L with
  | nil => rfl
  | cons a L =>
    have hh := ps_keepAux d hd (a::L) a a
    rw [ps,hd,zero_add] at hh
    rw [red_cons,cycSum_cons]
    split_ifs with he
    · rw [he] at hh
      simpa [cycSum_cons,ps,hd] using hh
    · obtain ⟨C,hC⟩ := keepAux_head he
      rw [hC,ps,hd,zero_add] at hh
      rw [hC,cycSum_cons]
      exact hh

def nearDefect (N : Net n) (a b : Fin n) : ℤ := if N.Near a b then 0 else 1

theorem nearDefect_nonneg (a b : Fin n) : 0 ≤ nearDefect N a b := by
  unfold nearDefect; split <;> omega

theorem nearDefect_self (a : Fin n) : nearDefect N a a = 0 := by
  simp [nearDefect,Net.Near]

theorem nearDefect_of_row {c : ℕ} (r : Fin c → Fin n) (hr : N.IsRow r) :
    cycSum (nearDefect N) (List.ofFn r) = 0 := by
  rw [List.ofFn_eq_map,cycSum_map]
  change cycSum (fun i j : Fin c => nearDefect N (r i) (r j)) (List.finRange c) = 0
  rw [R242O.cycSum_finRange]
  exact Finset.sum_eq_zero fun i _ => by simp [nearDefect,hr i]

theorem sum_defect_zero (L : List (Fin n × Fin n))
    (h : (L.map fun p => nearDefect N p.1 p.2).sum = 0) :
    ∀ p ∈ L, N.Near p.1 p.2 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hn : 0 ≤ (L.map fun p => nearDefect N p.1 p.2).sum :=
      List.sum_nonneg (by intro z hz; obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz; exact nearDefect_nonneg _ _)
    simp only [List.map_cons,List.sum_cons] at h
    have hp : nearDefect N p.1 p.2 = 0 := by have := nearDefect_nonneg (N := N) p.1 p.2; omega
    have ht : (L.map fun p => nearDefect N p.1 p.2).sum = 0 := by omega
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · simpa [nearDefect] using hp
    · exact ih ht z hz

theorem carried_loop_near {c : ℕ} {E : List (Fin n)} {r : Fin c → Fin n}
    (hr : N.IsRow r) (hc : Carries E r) : ∀ p ∈ cyc E, N.Near p.1 p.2 := by
  obtain ⟨k,hk⟩ := hc
  have he := congrArg (cycSum (nearDefect N)) hk
  rw [cycSum_rotate,cycSum_red _ nearDefect_self,cycSum_red _ nearDefect_self,
    nearDefect_of_row r hr] at he
  exact sum_defect_zero (cyc E) he.symm

theorem mem_cyc_context (A B : List (Fin n)) (a b : Fin n) :
    (a,b) ∈ cyc (A++a::b::B) := by
  apply (cyc_rotate (A++a::b::B) A.length).mem_iff.mp
  rw [List.rotate_append_length_eq]
  simp only [List.cons_append]
  exact R242O.mem_cyc_front a b (B++A)

theorem environment_near_of_carried {c : ℕ} (p a q : Fin n) (C : List (Fin n))
    (r : Fin c → Fin n) (hr : N.IsRow r) (hc : Carries (p::a::q::C) r) :
    (q::(C++[p])).IsChain N.Near := by
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro x y A B he
  have hrot : (p::a::q::C).rotate 2 = (q::(C++[p]))++[a] := by
    rw [show (2 : ℕ)=1+1 from rfl,← List.rotate_rotate]
    simp
  have hmem : (x,y) ∈ cyc ((p::a::q::C).rotate 2) := by
    rw [hrot,he]
    simpa [List.append_assoc] using mem_cyc_context A (B++[a]) x y
  exact carried_loop_near hr hc (x,y) ((cyc_rotate (p::a::q::C) 2).mem_iff.mp hmem)
end Chambers.R243Sol
