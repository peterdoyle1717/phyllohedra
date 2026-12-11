import Chambers.Hex.Lower.Round240
import Chambers.Hex.Lower.Poly239

/-!
# From a closed real chain to a polygon over `k` (round 240, Opus seat)

`rpoly hn k L` rounds the points of a list of real entries. For a closed chain `RCh N x L x` of surface points with
`k x v ≥ 1` at every positive coordinate of every point (`KLarge`):
* `isPoly_rpoly`: the rounded list is a polygon (`IsPoly`) with first face the last face of `L`;
* `lenP_rpoly_le`: its `l1` length is at most `2 k rlen x L x + 4 n |L|`.
-/

namespace Chambers.Ch240

variable {n : ℕ}

open Chambers.Lat

/-- The rounded polygon. -/
noncomputable def rpoly (hn : 0 < n) (k : ℕ) (L : List ((Fin n → ℝ) × Tri n)) : List (PEnt n) :=
  L.map fun e => (rnd hn k e.1, e.2)

/-- `k` is large for the points of `L`. -/
def KLarge (k : ℕ) (L : List ((Fin n → ℝ) × Tri n)) : Prop := ∀ e ∈ L, ∀ v, 0 < e.1 v → 1 ≤ (k : ℝ) * e.1 v

variable {N : Net n}

theorem verts_iff_corner (f : Tri n) (v : Fin n) : v ∈ f.verts ↔ IsCorner f v := by
  obtain ⟨a, b, c⟩ := f
  simp [Tri.verts, IsCorner]

theorem rnd_pos_imp (hn : 0 < n) {k : ℕ} {x : Fin n → ℝ} (hx : x ∈ N.Surface)
    (hk : ∀ v, 0 < x v → 1 ≤ (k : ℝ) * x v) {v : Fin n} (h : 0 < rnd hn k x v) : x v ≠ 0 :=
  ((rnd_pos_iff hn k hx.1 hx.2.1 hk v).1 h).ne'

theorem fits_rpoly (hn : 0 < n) (k : ℕ) : ∀ {x y : Fin n → ℝ} {L : List ((Fin n → ℝ) × Tri n)} {F : Tri n},
    RCh N x L y → (∀ e ∈ L, e.1 ∈ N.Surface) → KLarge k L → InFace F x →
    Fits N k F (rpoly hn k L) ∧ InFace (lastF F (rpoly hn k L)) y
  | x, y, [], F, h, _, _, hF => by
    have : x = y := h
    subst this; exact ⟨trivial, hF⟩
  | x, y, e :: L, F, h, hs, hk, hF => by
    obtain ⟨he, hf, hx, hy, hL⟩ := h
    have ih := fits_rpoly hn k (F := e.2) hL (fun e' h' => hs e' (List.mem_cons_of_mem _ h'))
      (fun e' h' => hk e' (List.mem_cons_of_mem _ h')) hy
    refine ⟨⟨hf, rnd_sum hn k (hs e List.mem_cons_self).1 (hs e List.mem_cons_self).2.1, fun v hv => ?_, ih.1⟩, ih.2⟩
    have := rnd_pos_imp hn (hs e List.mem_cons_self) (hk e List.mem_cons_self) hv
    rw [he] at this
    exact ⟨(verts_iff_corner F v).1 (hF v this), (verts_iff_corner e.2 v).1 (hx v this)⟩

theorem ps_rpoly_le (hn : 0 < n) (k : ℕ) : ∀ {x y : Fin n → ℝ} {e : (Fin n → ℝ) × Tri n}
    {L : List ((Fin n → ℝ) × Tri n)}, RCh N x (e :: L) y → (∀ e' ∈ e :: L, e'.1 ∈ N.Surface) → y ∈ N.Surface →
    (ps l1 (rnd hn k x) (L.map fun e => rnd hn k e.1) (rnd hn k y) : ℝ) ≤
      2 * k * rlen x (e :: L) y + 4 * n * (L.length + 1)
  | x, y, e, [], h, hs, hy => by
    obtain ⟨he, -, -, -, h'⟩ := h
    have hxy : headPt [] y = y := rfl
    simp only [List.map_nil, ps, rlen, hxy, add_zero, List.length_nil, Nat.cast_zero, zero_add, mul_one]
    have hx := hs e List.mem_cons_self
    rw [he] at hx
    exact l1_rnd hn k hx.1 hx.2.1 hy.1 hy.2.1
  | x, y, e, e' :: L, h, hs, hy => by
    obtain ⟨he, -, -, -, h'⟩ := h
    have ih := ps_rpoly_le hn k h' (fun e'' h'' => hs e'' (List.mem_cons_of_mem _ h'')) hy
    have hx := hs e List.mem_cons_self
    rw [he] at hx
    have hx' := hs e' (List.mem_cons_of_mem _ List.mem_cons_self)
    have hh : headPt (e' :: L) y = e'.1 := rfl
    simp only [List.map_cons, ps, rlen, hh, List.length_cons] at ih ⊢
    push_cast at ih ⊢
    have := l1_rnd hn k hx.1 hx.2.1 hx'.1 hx'.2.1
    nlinarith

/-- **A closed chain rounds to a polygon.** -/
theorem isPoly_rpoly (hn : 0 < n) (k : ℕ) {x : Fin n → ℝ} {e : (Fin n → ℝ) × Tri n}
    {L : List ((Fin n → ℝ) × Tri n)} (h : RCh N x (e :: L) x) (hs : ∀ e' ∈ e :: L, e'.1 ∈ N.Surface)
    (hk : KLarge k (e :: L)) :
    IsPoly N k ((e :: L).getLast (List.cons_ne_nil _ _)).2 (rpoly hn k (e :: L)) := by
  -- the last face holds `x`
  have last : ∀ {x y : Fin n → ℝ} {e : (Fin n → ℝ) × Tri n} {L : List ((Fin n → ℝ) × Tri n)},
      RCh N x (e :: L) y → ((e :: L).getLast (List.cons_ne_nil _ _)).2 ∈ N.faces ∧
        InFace ((e :: L).getLast (List.cons_ne_nil _ _)).2 y ∧
        ∀ F, lastF F (rpoly hn k (e :: L)) = ((e :: L).getLast (List.cons_ne_nil _ _)).2 := by
    intro x y e L h
    induction L generalizing x e with
    | nil =>
      obtain ⟨-, hf, -, hy, -⟩ := h
      exact ⟨hf, hy, fun F => rfl⟩
    | cons e' L ih =>
      obtain ⟨-, -, -, -, h'⟩ := h
      obtain ⟨a, b, c⟩ := ih h'
      refine ⟨by simpa using a, by simpa using b, fun F => ?_⟩
      simp only [rpoly, List.map_cons, lastF] at c ⊢
      simpa using c e'.2
  obtain ⟨hf, hy, hl⟩ := last h
  have hx : x = e.1 := h.1.symm
  refine ⟨hf, (fits_rpoly hn k h hs hk hy).1, hl _⟩

theorem lenP_rpoly_le (hn : 0 < n) (k : ℕ) {x : Fin n → ℝ} {e : (Fin n → ℝ) × Tri n}
    {L : List ((Fin n → ℝ) × Tri n)} (h : RCh N x (e :: L) x) (hs : ∀ e' ∈ e :: L, e'.1 ∈ N.Surface) :
    (lenP (rpoly hn k (e :: L)) : ℝ) ≤ 2 * k * rlen x (e :: L) x + 4 * n * (e :: L).length := by
  have hx : e.1 = x := h.1
  have hxs : x ∈ N.Surface := hx ▸ hs e List.mem_cons_self
  unfold lenP
  simp only [rpoly, List.map_cons, List.map_map, cycSum_cons, hx]
  have := ps_rpoly_le hn k h hs hxs
  simp only [List.length_cons] at this ⊢
  push_cast at this ⊢
  convert this using 3

end Chambers.Ch240
