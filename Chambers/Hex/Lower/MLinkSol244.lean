import Chambers.Hex.Lower.MovieInputSol243
import Chambers.Hex.Lower.MovieO243

namespace Chambers.R244Sol
open Lat R237 R238 R239 R242O R243Sol
variable {n : ℕ}

/-- A crossing word and one selected end per crossing, with the loop-length bound. -/
structure CarriedLoop (N : Net n) (c : ℕ) where
  X : List (Cross n)
  E : List (Fin n)
  adj : CycAdj N X
  ends : Carried X E
  bound : loopLen E ≤ c

/-- The mark is `some z` only for the vertex constructor. Both screw directions
are present, as are cancellation and insertion of a return. -/
inductive MLink (N : Net n) (c : ℕ) :
    Option (Fin n) → CarriedLoop N c → CarriedLoop N c → Prop
  | rot (L L' : CarriedLoop N c) (j : ℕ)
      (hX : L'.X = L.X.rotate j) (hE : L'.E = L.E.rotate j) : MLink N c none L L'
  | letters (L L' : CarriedLoop N c)
      (hX : L'.X.map Cross.e = L.X.map Cross.e) (hE : L'.E = L.E) : MLink N c none L L'
  | flip (L L' : CarriedLoop N c) (A B : List (Fin n)) (a b : Fin n)
      (hX : L'.X = L.X) (hE : L.E = A ++ a :: B) (hE' : L'.E = A ++ b :: B) :
      MLink N c none L L'
  | cancel (L L' : CarriedLoop N c) (A B : List (Cross n)) (p q : Cross n)
      (EA EB : List (Fin n)) (a b : Fin n) (hret : IsRet p q)
      (hX : L.X = A ++ [p,q] ++ B) (hX' : L'.X = A ++ B)
      (hEA : Carried A EA) (hEB : Carried B EB)
      (hE : L.E = EA ++ [a,b] ++ EB) (hE' : L'.E = EA ++ EB) : MLink N c none L L'
  | insert (L L' : CarriedLoop N c) (A B : List (Cross n)) (p q : Cross n)
      (EA EB : List (Fin n)) (a b : Fin n) (hret : IsRet p q)
      (hX : L'.X = A ++ [p,q] ++ B) (hX' : L.X = A ++ B)
      (hEA : Carried A EA) (hEB : Carried B EB)
      (hE : L'.E = EA ++ [a,b] ++ EB) (hE' : L.E = EA ++ EB) : MLink N c none L L'
  | screw (L L' : CarriedLoop N c) {d : ℕ} (hd : 0 < d) (hdc : d ≤ c)
      (R : CrossingWord N (2*d)) (x y : Fin (2*d) → Bool)
      (hX : L'.X = L.X)
      (hcross : L.X.map Cross.e = List.ofFn (fun i => (R.right i,R.left i)))
      (hE : L.E = List.ofFn (R.row x)) (hE' : L'.E = List.ofFn (R.row y))
      (hx : ∀ i : Fin d, R.row x (evenIx i) = R.row x (oddIx i))
      (hy : ∀ i : Fin d, R.row y (oddIx i) = R.row y (evenIx (next i))) : MLink N c none L L'
  | screwRev (L L' : CarriedLoop N c) {d : ℕ} (hd : 0 < d) (hdc : d ≤ c)
      (R : CrossingWord N (2*d)) (x y : Fin (2*d) → Bool)
      (hX : L'.X = L.X)
      (hcross : L.X.map Cross.e = List.ofFn (fun i => (R.right i,R.left i)))
      (hE : L.E = List.ofFn (R.row y)) (hE' : L'.E = List.ofFn (R.row x))
      (hx : ∀ i : Fin d, R.row x (evenIx i) = R.row x (oddIx i))
      (hy : ∀ i : Fin d, R.row y (oddIx i) = R.row y (evenIx (next i))) : MLink N c none L L'
  | vertex (L L' : CarriedLoop N c) (z : Fin n) (C S S' : List (Cross n)) (EC : List (Fin n))
      (hX : L.X = C ++ S) (hX' : L'.X = C ++ S')
      (hstar : ∀ p ∈ S ++ S', z = p.e.1 ∨ z = p.e.2) (hEC : Carried C EC)
      (hE : L.E = EC ++ List.replicate S.length z)
      (hE' : L'.E = EC ++ List.replicate S'.length z) : MLink N c (some z) L L'

theorem MLink.symm {N : Net n} {c : ℕ} {κ : Option (Fin n)}
    {L L' : CarriedLoop N c} (h : MLink N c κ L L') : MLink N c κ L' L := by
  cases h with
  | rot L L' j hX hE =>
    refine .rot L' L (L.X.length-j%L.X.length) ?_ ?_
    · rw [hX,R243O.rotate_back]
    · have he := L.ends.length_eq
      rw [hE,he,R243O.rotate_back]
  | letters L L' hX hE => exact .letters L' L hX.symm hE.symm
  | flip L L' A B a b hX hE hE' => exact .flip L' L A B b a hX.symm hE' hE
  | cancel L L' A B p q EA EB a b hr hX hX' hEA hEB hE hE' =>
    exact .insert L' L A B p q EA EB a b hr hX hX' hEA hEB hE hE'
  | insert L L' A B p q EA EB a b hr hX hX' hEA hEB hE hE' =>
    exact .cancel L' L A B p q EA EB a b hr hX hX' hEA hEB hE hE'
  | screw L L' hd hdc R x y hX hcross hE hE' hx hy =>
    exact .screwRev L' L hd hdc R x y hX.symm (hX ▸ hcross) hE' hE hx hy
  | screwRev L L' hd hdc R x y hX hcross hE hE' hx hy =>
    exact .screw L' L hd hdc R x y hX.symm (hX ▸ hcross) hE' hE hx hy
  | vertex L L' z C S S' EC hX hX' hstar hEC hE hE' =>
    exact .vertex L' L z C S' S EC hX' hX
      (fun p hp => hstar p (by simpa only [List.mem_append,or_comm] using hp)) hEC hE' hE

/-- The empty carried loop has no selected ends. -/
theorem CarriedLoop.empty_ends {N : Net n} {c : ℕ} (L : CarriedLoop N c) (h : L.X = []) : L.E = [] := by
  have he := L.ends.length_eq
  rw [h] at he
  exact List.eq_nil_of_length_eq_zero he.symm

theorem netX_edges {X X' : List (Cross n)} (h : X'.map Cross.e = X.map Cross.e) : netX X' = netX X := by
  funext d
  have hh := congrArg (fun L : List (Fin n × Fin n) =>
    (L.map (fun e => (if e=d then (1:ℤ) else 0)-(if e=d.swap then 1 else 0))).sum) h
  simpa only [netX,xsgn,List.map_map,Function.comp_def] using hh

theorem netX_cancel_middle (A B : List (Cross n)) {p q : Cross n} (h : IsRet p q) :
    netX (A ++ [p,q] ++ B) = netX (A ++ B) := by
  funext d
  simp only [netX_append,netX_cons,netX_nil,xsgn_ret h]
  ring

/-- Every nonvertex joining preserves every potential, without selecting a normalization. -/
theorem MLink.potential {N : Net n} {c : ℕ} {L L' : CarriedLoop N c}
    (h : MLink N c none L L') {lam : Fin n → ℤ} (hp : IsPot N L.X lam) : IsPot N L'.X lam := by
  have hn : netX L'.X = netX L.X := by
    cases h with
    | rot L L' j hX _ =>
      rw [hX]
      exact (netX_red (Relation.ReflTransGen.single (RedStep.rot L.X j))).symm
    | letters L L' hX _ => exact netX_edges hX
    | flip L L' _ _ _ _ hX _ _ => rw [hX]
    | cancel L L' A B p q _ _ _ _ hr hX hX' _ _ _ _ =>
      rw [hX,hX']; exact (netX_cancel_middle A B hr).symm
    | insert L L' A B p q _ _ _ _ hr hX hX' _ _ _ _ =>
      rw [hX,hX']; exact netX_cancel_middle A B hr
    | screw L L' _ _ _ _ _ hX _ _ _ _ _ => rw [hX]
    | screwRev L L' _ _ _ _ _ hX _ _ _ _ _ => rw [hX]
  intro d hd
  rw [hn]
  exact hp d hd

end Chambers.R244Sol
