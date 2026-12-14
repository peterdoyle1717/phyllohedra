import Chambers.Hex.Surface
import Chambers.SixNetPackage

/-!
# Tubes and phyllohedra (G1 spec 2026-12-14 r2, notes/g1-specs/2026-12-14-tube-definitions-r2.md)

A lattice point `(x, y) : ℤ × ℤ` stands for `x + yω`, `ω = e^{iπ/3}`, and a real point `(u, v) : ℝ × ℝ` for `u + vω`.
The lattice triangles are the up-triangles `(i,j), (i+1,j), (i,j+1)` and the down-triangles `(i+1,j), (i+1,j+1),
(i,j+1)`, each listed counterclockwise.

A *tube* of period `τ ≠ 0` and length `T` in a net `N` is a `τ`-periodic map `φ` from lattice points to vertices
such that every lattice triangle meeting the open strip `0 < t < T` (`t(u,v) = q u − p v` for `τ = (p, q)`) goes to a
face of `N`, all with one orientation sign `ε`; the piecewise-affine extension `Fφ` is injective on the open strip
modulo `τ`; lattice points inside the strip go to vertices of degree 6; and each of the two boundary lines carries a
lattice point going to a vertex of degree other than 6 (the tube cannot be widened). Its length `T` is its area in
pairs of faces, and its circumference is the hex norm of `τ`.

A *phyllohedron of type `(a, b)`* (Appendix D of the report) is a 6-net with a tube whose period has type `(a, b)` and
whose length exceeds half the square of its circumference.
-/

namespace Chambers

variable {n : ℕ}

namespace Tube

/-- The height of a lattice point for the period `τ = (p, q)`: `t(x, y) = q x − p y`, constant along `τ`. -/
def height (τ z : ℤ × ℤ) : ℤ := τ.2 * z.1 - τ.1 * z.2

/-- The height of a real point. -/
noncomputable def heightR (τ : ℤ × ℤ) (P : ℝ × ℝ) : ℝ := (τ.2 : ℝ) * P.1 - (τ.1 : ℝ) * P.2

/-- The hex norm of a lattice vector: the number of lattice edges of a shortest lattice path along it. -/
def hexNorm (τ : ℤ × ℤ) : ℕ := max (max τ.1.natAbs τ.2.natAbs) (τ.1 + τ.2).natAbs

/-- The three corners, counterclockwise, of the lattice triangle `(up, (i, j))`: the up-triangle at `(i, j)` when
`up`, the down-triangle above it otherwise. -/
def corners : Bool × (ℤ × ℤ) → (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)
  | (true, (i, j)) => ((i, j), (i + 1, j), (i, j + 1))
  | (false, (i, j)) => ((i + 1, j), (i + 1, j + 1), (i, j + 1))

/-- The lattice triangle `Δ` meets the open strip `0 < t < T`. -/
def Active (τ : ℤ × ℤ) (T : ℕ) (Δ : Bool × (ℤ × ℤ)) : Prop :=
  let c := corners Δ
  min (min (height τ c.1) (height τ c.2.1)) (height τ c.2.2) < T ∧
    0 < max (max (height τ c.1) (height τ c.2.1)) (height τ c.2.2)

/-- The piecewise-affine extension of a vertex map: barycentric on each lattice triangle, with the up-triangle
taken when the fractional parts sum to at most `1`. -/
noncomputable def extend (φ : ℤ × ℤ → Fin n) (P : ℝ × ℝ) : Fin n → ℝ :=
  let i := ⌊P.1⌋
  let j := ⌊P.2⌋
  let α := P.1 - i
  let β := P.2 - j
  if α + β ≤ 1 then
    Pi.single (φ (i, j)) (1 - α - β) + Pi.single (φ (i + 1, j)) α + Pi.single (φ (i, j + 1)) β
  else
    Pi.single (φ (i + 1, j + 1)) (α + β - 1) + Pi.single (φ (i + 1, j)) (1 - β) +
      Pi.single (φ (i, j + 1)) (1 - α)

/-- The twelve symmetries of the lattice fixing `0`: the six rotations, powers of `(x, y) ↦ (−y, x + y)`, and the six
reflections, the rotations composed with complex conjugation `(x, y) ↦ (x + y, −y)`. -/
def symmetries : List (ℤ × ℤ → ℤ × ℤ) :=
  [fun z => (z.1, z.2), fun z => (-z.2, z.1 + z.2), fun z => (-z.1 - z.2, z.1), fun z => (-z.1, -z.2),
   fun z => (z.2, -z.1 - z.2), fun z => (z.1 + z.2, -z.1),
   fun z => (z.1 + z.2, -z.2), fun z => (z.2, z.1), fun z => (-z.1, z.1 + z.2), fun z => (-z.1 - z.2, z.2),
   fun z => (-z.2, -z.1), fun z => (z.1, -z.1 - z.2)]

/-- The period `τ` has type `(a, b)`: some symmetry of the lattice carries it to `(a, b)` with `a ≥ b ≥ 0`. -/
def HasType (τ : ℤ × ℤ) (a b : ℕ) : Prop := b ≤ a ∧ ∃ g ∈ symmetries, g τ = ((a : ℤ), (b : ℤ))

end Tube

open Tube

/-- A tube of period `τ`, length `T` and orientation sign `ε` in the net `N` (spec r2, §1). -/
structure NetTube (N : Net n) (τ : ℤ × ℤ) (T : ℕ) (ε : ℤ) where
  /-- The vertex map. -/
  φ : ℤ × ℤ → Fin n
  tau_ne : τ ≠ 0
  T_pos : 0 < T
  eps : ε = 1 ∨ ε = -1
  /-- (1.1) periodic. -/
  periodic : ∀ z, φ (z + τ) = φ z
  /-- (1.2) every lattice triangle meeting the open strip goes to a face of `N`, with orientation sign `ε`. -/
  faces : ∀ Δ, Active τ T Δ →
    ∃ f ∈ N.faces, faceMatch (φ (corners Δ).1, φ (corners Δ).2.1, φ (corners Δ).2.2) f = ε
  /-- (1.3) the open strip embeds modulo `τ`. -/
  embedded : ∀ P Q : ℝ × ℝ, 0 < heightR τ P → heightR τ P < T → 0 < heightR τ Q → heightR τ Q < T →
    extend φ P = extend φ Q → ∃ k : ℤ, P - Q = (((k * τ.1 : ℤ) : ℝ), ((k * τ.2 : ℤ) : ℝ))
  /-- (1.4) no cone inside the strip. -/
  flat : ∀ z, 0 < height τ z → height τ z < T → (linkOf N.faces (φ z)).length = 6
  /-- (1.5) a vertex of degree other than 6 on each boundary line. -/
  end0 : ∃ z, height τ z = 0 ∧ (linkOf N.faces (φ z)).length ≠ 6
  end1 : ∃ z, height τ z = T ∧ (linkOf N.faces (φ z)).length ≠ 6

/-- The net `N` is a phyllohedron of type `(a, b)` (Appendix D): a 6-net with a tube of type `(a, b)` and length
`T > (a + b)² / 2`. -/
def Net.Phyllohedron (N : Net n) (a b : ℕ) : Prop :=
  N.SixNet ∧ ∃ (τ : ℤ × ℤ) (T : ℕ) (ε : ℤ), HasType τ a b ∧ Nonempty (NetTube N τ T ε) ∧ (a + b) ^ 2 < 2 * T

/-- **Target C1** (the tetvol boundary; source phyllohedra.md Theorem 3(a) and caps.md Theorem 2): a 6-net of
circumference `g` with `3 ≤ g ≤ 6` and at least 42 vertices (30 when `g ≤ 5`) has a tube whose circumference `c` lies
between 3 and `g` and whose length is at least `c`. (This is what the tetvol side needs to read the net as a gluing of
two listed caps; the sharper `c = g < T` of caps.md Theorem 2 rests on the cap catalogue, which is tetvol's.) -/
def TargetC1 (N : Net n) : Prop :=
  N.SixNet → ∀ g : ℕ, cDisc N = g → 3 ≤ g → g ≤ 6 → (if g ≤ 5 then 30 ≤ n else 42 ≤ n) →
    ∃ (τ : ℤ × ℤ) (T : ℕ) (ε : ℤ), 3 ≤ hexNorm τ ∧ hexNorm τ ≤ g ∧ hexNorm τ ≤ T ∧ Nonempty (NetTube N τ T ε)

end Chambers
