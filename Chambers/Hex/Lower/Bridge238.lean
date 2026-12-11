import Chambers.Hex.Lower.Passage238

namespace Chambers.R238
open R237
variable {n : ℕ} {N : Net n}

/-- The reverse of `mem_cyc_get`, using the two projections of `cyc`. -/
theorem get_pair_mem_cyc {α : Type*} (l : List α) (i : Fin l.length) :
    (l.get i,l.get (next i)) ∈ Lat.cyc l := by
  have hm : i.val < (Lat.cyc l).length := by simpa only [Lat.length_cyc] using i.isLt
  let p := (Lat.cyc l)[i.val]
  have hp : p ∈ Lat.cyc l := List.getElem_mem hm
  have hfst := congrArg (fun L : List α => L[i.val]?) (Lat.map_fst_cyc l)
  have hsnd := congrArg (fun L : List α => L[i.val]?) (Lat.map_snd_cyc l)
  have h₁ : p.1 = l.get i := by
    simpa only [List.getElem?_map,List.getElem?_eq_getElem hm,List.getElem?_eq_getElem i.isLt,
      Option.map_some,Option.some.injEq,List.get_eq_getElem] using hfst
  have h₂ : p.2 = l.get (next i) := by
    have hi : i.val < (l.rotate 1).length := by simpa using i.isLt
    simpa only [List.getElem?_map,List.getElem?_eq_getElem hm,List.getElem?_eq_getElem hi,
      Option.map_some,Option.some.injEq,List.getElem_rotate,List.get_eq_getElem] using hsnd
  simpa only [← h₁,← h₂,Prod.mk.eta] using hp

/-- Cross.e points from the right end to the left end, hence the swap here. -/
noncomputable def crossingWordOf (l : List (Lat.Cross n)) (ha : Lat.CycAdj N l) :
    R237.CrossingWord N l.length where
  left i := (l.get i).e.2
  right i := (l.get i).e.1
  face i := (ha _ (get_pair_mem_cyc l i)).choose
  face_mem i := (ha _ (get_pair_mem_cyc l i)).choose_spec.1
  enter i := (ha _ (get_pair_mem_cyc l i)).choose_spec.2.1
  leave i := (ha _ (get_pair_mem_cyc l i)).choose_spec.2.2

/-- A threshold rounding in the Cross representation is the same carried row. -/
theorem crossingWordOf_round (l : List (Lat.Cross n)) (ha : Lat.CycAdj N l) (j : ℕ) :
    (crossingWordOf l ha).row (fun i => decide (j < (l.get i).pos)) =
      fun i => (l.get i).round j := by
  funext i
  simp only [R237.CrossingWord.row,crossingWordOf,Lat.Cross.round]
  split_ifs <;> simp_all <;> omega

noncomputable def ringOf (l : List (Lat.Cross n)) (ha : Lat.CycAdj N l)
    (hr : Lat.Reduced l) (hne : l ≠ []) : R237.Ring N l.length where
  toCrossingWord := crossingWordOf l ha
  nonempty := by
    have hh : l.length ≠ 0 := by
      intro hh
      exact hne (List.eq_nil_of_length_eq_zero hh)
    omega
  noReturn := by
    intro i hh
    apply hr _ (get_pair_mem_cyc l i)
    change (l.get (next i)).e = (l.get i).e.swap
    change ((l.get i).e.2,(l.get i).e.1) =
      ((l.get (next i)).e.1,(l.get (next i)).e.2) at hh
    exact hh.symm
end Chambers.R238
