import Chambers.Hex.SixNet
import Chambers.Hex.Lower.FinalSol244
import Chambers.Hex.Lower.MovieChainO244

/-!
# The edge-loop theorem

On every net the hex circumference `hexC N`, the infimum over sweepouts by curves of the length of the longest curve, is
the least integer `c` such that some sweepout by edge loops has loops of at most `c` edges: `edgeLoopTheorem`.

`hexC ≤ cDisc` fills in a sweepout by edge loops (`Filled.hexC_le_cDisc`). For `cDisc ≤ hexC`, a sweepout by curves of
length less than `c + 1` gives a movie of short polygons; the polygons round to edge loops of length at most `c`; and
the loops of consecutive polygons are joined by elementary changes (`MovieChainO244`), each of which is a strip of at most
`c` slots (`FinalSol244`).
-/

namespace Chambers

open Lat
open scoped ENNReal

variable {n : ℕ} {N : Net n} {c : ℕ}

namespace EdgeLoop

theorem forall₂_split {α β : Type*} {R : α → β → Prop} {A B : List α} {A' B' : List β}
    (h : List.Forall₂ R (A ++ B) (A' ++ B')) (hl : A'.length = A.length) :
    List.Forall₂ R A A' ∧ List.Forall₂ R B B' := by
  have h1 := List.forall₂_take_append _ _ _ h
  have h2 := List.forall₂_drop_append _ _ _ h
  rw [hl] at h1 h2
  simpa using And.intro h1 h2

/-- A carried loop, in the form the strips are built from. -/
def toS (u : R244O.CLoop N c) : R244Sol.CarriedLoop N c := ⟨u.X, u.E, u.adj, u.carried, u.len⟩

theorem ms_of_mlink (κ : Option (Fin n)) {u v : R244O.CLoop N c}
    (h : R244O.MLink N c (fun z => κ = some z) u v) : R244Sol.MS N c κ (toS u) (toS v) := by
  cases h with
  | rot k hX hE => exact ⟨none, Or.inl rfl, .rot _ _ k hX hE⟩
  | letters hX hE => exact ⟨none, Or.inl rfl, .letters _ _ hX hE⟩
  | flip hX i a hE =>
    refine ⟨none, Or.inl rfl, ?_⟩
    by_cases hi : i < u.E.length
    · refine .flip _ _ (u.E.take i) (u.E.drop (i + 1)) u.E[i] a hX ?_ ?_
      · show u.E = _
        rw [List.getElem_cons_drop, List.take_append_drop]
      · show v.E = _
        rw [hE, List.set_eq_take_append_cons_drop, if_pos hi]
    · refine .rot _ _ 0 (by simpa [toS] using hX) ?_
      show v.E = u.E.rotate 0
      rw [hE, List.set_eq_of_length_le (not_lt.mp hi), List.rotate_zero]
  | cancel A B p q hr EA EB a b hl hX hE hX' hE' =>
    have hc := u.carried
    rw [hX, hE, List.append_assoc, List.append_assoc] at hc
    have h1 := forall₂_split hc hl
    have h2 := forall₂_split h1.2 rfl
    exact ⟨none, Or.inl rfl, .cancel _ _ A B p q EA EB a b hr hX hX' h1.1 h2.2 hE hE'⟩
  | uncancel A B p q hr EA EB a b hl hX hE hX' hE' =>
    have hc := u.carried
    rw [hX, hE] at hc
    have h1 := forall₂_split hc hl
    exact ⟨none, Or.inl rfl, .insert _ _ A B p q EA EB a b hr hX' hX h1.1 h1.2 hE' hE⟩
  | screw hd hdc W x y hx hy hW hX hE hE' =>
    exact ⟨none, Or.inl rfl, .screw _ _ hd hdc W x y hX hW hE hE' hx hy⟩
  | vertex z hz C S S' EC hS hX hX' hE hE' =>
    have hc := u.carried
    rw [hX, hE] at hc
    have hl := hc.length_eq
    simp only [List.length_append, List.length_replicate] at hl
    have h1 := forall₂_split hc (by omega)
    refine ⟨some z, Or.inr hz.symm, .vertex _ _ z C S S' EC hX hX' ?_ h1.1 hE hE'⟩
    intro p hp
    exact (hS p hp).imp Eq.symm Eq.symm

theorem ms_of_mchain (κ : Option (Fin n)) {u v : R244O.CLoop N c}
    (h : R244O.MChain N c (fun z => κ = some z) u v) :
    Relation.ReflTransGen (R244Sol.MS N c κ) (toS u) (toS v) :=
  Relation.ReflTransGen.lift toS (fun _ _ => ms_of_mlink κ) h

theorem opusInput (N : Net n) : R244Sol.OpusInput N := by
  intro k ρ M c h1 h2 h3
  obtain ⟨L, hL, hC, hX0, -, hXT, -⟩ := R244O.movieMChains N k ρ M c h1 h2 h3
  exact ⟨fun t => toS (L t), fun t ht => (hL t ht).1, fun t ht => ms_of_mchain _ (hC t ht), hX0, hXT⟩

end EdgeLoop

/-- **The least length of a sweepout by edge loops is at most the hex circumference.** -/
theorem cDisc_le_hexC (N : Net n) : (cDisc N : ℝ≥0∞) ≤ hexC N :=
  R244Sol.cDisc_le_hexC_of_opus (EdgeLoop.opusInput N)

/-- **The edge-loop theorem**, for every net. -/
theorem edgeLoopTheorem (N : Net n) : EdgeLoopTheorem N :=
  R244Sol.edgeLoop_of_opus (EdgeLoop.opusInput N)

end Chambers
