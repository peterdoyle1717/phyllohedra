import Chambers.Hex.Lower.LemmaBR242
import Chambers.Hex.Lower.Screw238

/-!
# MLink, stated (round 244, Opus seat): item 399(a), literally

A CARRIED LOOP `(X, E)`: `X : List (Cross n)` with `CycAdj N X`, `E : List (Fin n)`, `Forall₂ (r is an end of c.e) X E`,
`loopLen E ≤ c`.

`MLink N c V` is a relation between carried loops, one constructor for each elementary joining of 399(a). The one
change: the argument `V : Fin n → Prop`, the vertices at which the vertex constructor may be used (`hz : V z`);
`MLink N c (fun _ => True)` is 399(a)'s relation, and in the theorem the step from movie time `t` to `t + 1` uses
`V z := (M.kind t = some z)`, so a vertex constructor at `z` only where the movie's step is a vertex move at `z`.
-/

namespace Chambers.R244O

open Lat R242O R238

variable {n : ℕ}

/-- A carried loop. -/
structure CLoop (N : Net n) (c : ℕ) where
  X : List (Cross n)
  E : List (Fin n)
  adj : CycAdj N X
  carried : List.Forall₂ (fun x v => v = x.e.1 ∨ v = x.e.2) X E
  len : loopLen E ≤ c

/-- The elementary joinings between carried loops. -/
inductive MLink (N : Net n) (c : ℕ) (V : Fin n → Prop) : CLoop N c → CLoop N c → Prop
  /-- `X, E` rotated together. -/
  | rot (u v : CLoop N c) (k : ℕ) (hX : v.X = u.X.rotate k) (hE : v.E = u.E.rotate k) : MLink N c V u v
  /-- `X'` has the same directed edges as `X` (the points differ), `E' = E`. -/
  | letters (u v : CLoop N c) (hX : v.X.map Cross.e = u.X.map Cross.e) (hE : v.E = u.E) : MLink N c V u v
  /-- `X' = X`, `E' = E.set i a` (which may leave `E` as it is). -/
  | flip (u v : CLoop N c) (hX : v.X = u.X) (i : ℕ) (a : Fin n) (hE : v.E = u.E.set i a) : MLink N c V u v
  /-- `X = A ++ [p, q] ++ B`, `IsRet p q`, `E = EA ++ [a, b] ++ EB`, to `A ++ B`, `EA ++ EB`. -/
  | cancel (u v : CLoop N c) (A B : List (Cross n)) (p q : Cross n) (hr : IsRet p q)
      (EA EB : List (Fin n)) (a b : Fin n) (hl : EA.length = A.length)
      (hX : u.X = A ++ [p, q] ++ B) (hE : u.E = EA ++ [a, b] ++ EB)
      (hX' : v.X = A ++ B) (hE' : v.E = EA ++ EB) : MLink N c V u v
  /-- The reverse of `cancel`. -/
  | uncancel (u v : CLoop N c) (A B : List (Cross n)) (p q : Cross n) (hr : IsRet p q)
      (EA EB : List (Fin n)) (a b : Fin n) (hl : EA.length = A.length)
      (hX : u.X = A ++ B) (hE : u.E = EA ++ EB)
      (hX' : v.X = A ++ [p, q] ++ B) (hE' : v.E = EA ++ [a, b] ++ EB) : MLink N c V u v
  /-- `X' = X`, and `E`, `E'` two choices of ends with the equalities of pairs that `Screw.sharp_step` takes (as for Lemma
  A's alternating pair); the crossing word
  `W` has the directed edges of `X` (`(W.right i, W.left i)` is the edge of the `i`-th crossing). -/
  | screw (u v : CLoop N c) {d : ℕ} (hd : 0 < d) (hdc : d ≤ c) (W : R237.CrossingWord N (2 * d))
      (x y : Fin (2 * d) → Bool)
      (hx : ∀ i : Fin d, W.row x (evenIx i) = W.row x (oddIx i))
      (hy : ∀ i : Fin d, W.row y (oddIx i) = W.row y (evenIx (next i)))
      (hW : u.X.map Cross.e = List.ofFn (fun i => (W.right i, W.left i)))
      (hX : v.X = u.X) (hE : u.E = List.ofFn (W.row x)) (hE' : v.E = List.ofFn (W.row y)) : MLink N c V u v
  /-- The vertex move at `z`: `X = C ++ S`, `X' = C ++ S'`, every edge of `S` and `S'` at `z`, `E = EC ++ z^|S|`,
  `E' = EC ++ z^|S'|` (both words `CycAdj`, `EC` carried by `C`: part of being carried loops). -/
  | vertex (u v : CLoop N c) (z : Fin n) (hz : V z) (C S S' : List (Cross n)) (EC : List (Fin n))
      (hS : ∀ x ∈ S ++ S', x.e.1 = z ∨ x.e.2 = z)
      (hX : u.X = C ++ S) (hX' : v.X = C ++ S')
      (hE : u.E = EC ++ List.replicate S.length z) (hE' : v.E = EC ++ List.replicate S'.length z) :
      MLink N c V u v

/-- Chains of `MLink`s. -/
def MChain (N : Net n) (c : ℕ) (V : Fin n → Prop) : CLoop N c → CLoop N c → Prop :=
  Relation.ReflTransGen (MLink N c V)

end Chambers.R244O
