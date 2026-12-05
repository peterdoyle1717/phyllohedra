import Chambers.Hex.Length

/-!
# The filled-in map of a sweepout by edge loops

The time `t` runs over `T` equal steps and the parameter `s` over `c` equal slots. On the square of step `k` and
slot `i`, with corners `A = row k i`, `B = row k (i + 1)`, `C = row (k + 1) (i + 1)`, `D' = row (k + 1) i` (slots
mod `c`), the map is affine on each of the square's two triangles, cut by the square's diagonal, with `x` the
position in the slot and `u` the position in the step.
-/

/-- The unit interval (the scoped notation of `unitInterval` would also make `σ` a token). -/
local notation "I" => unitInterval

noncomputable section

namespace Chambers

variable {n : ℕ}

theorem min_lt_of_pos {T : ℕ} (hT : 0 < T) (a : ℕ) : min a (T - 1) < T :=
  lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hT Nat.one_pos)

/-- The filled-in map of a sweepout by edge loops `W` of length `c > 0` with `T > 0` steps, in the coordinates
`e_v = Pi.single v 1`: at the time `t` and parameter `s`, with `k = min ⌊T t⌋ (T − 1)`, `u = T t − k`,
`i = ⌊c s⌋`, `x = c s − i`, on the triangle of the square `(k, i)` that contains `(x, u)`. -/
def fillPath {N : Net n} {c : ℕ} (W : EdgeSweep N c) (hc : 0 < c) (hT : 0 < W.T) (t s : I) : Fin n → ℝ :=
  let k := min ⌊(W.T : ℝ) * (t : ℝ)⌋₊ (W.T - 1)
  have hk : k < W.T := min_lt_of_pos hT _
  let u := (W.T : ℝ) * (t : ℝ) - k
  let i := ⌊(c : ℝ) * (s : ℝ)⌋₊
  let x := (c : ℝ) * (s : ℝ) - i
  let A : Fin n → ℝ := Pi.single (W.row ⟨k, Nat.lt_succ_of_lt hk⟩ (slotMod hc i)) 1
  let B : Fin n → ℝ := Pi.single (W.row ⟨k, Nat.lt_succ_of_lt hk⟩ (slotMod hc (i + 1))) 1
  let C : Fin n → ℝ := Pi.single (W.row ⟨k + 1, Nat.succ_lt_succ hk⟩ (slotMod hc (i + 1))) 1
  let D' : Fin n → ℝ := Pi.single (W.row ⟨k + 1, Nat.succ_lt_succ hk⟩ (slotMod hc i)) 1
  let d := W.diag ⟨k, hk⟩ (slotMod hc i)
  if d = false then
    if u ≤ x then (1 - x) • A + (x - u) • B + u • C else (1 - u) • A + x • C + (u - x) • D'
  else
    if x + u ≤ 1 then (1 - x - u) • A + x • B + u • D' else (1 - u) • B + (x + u - 1) • C + (1 - x) • D'

end Chambers
