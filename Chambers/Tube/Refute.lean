import Chambers.Tube.Converse

/-!
# A finite check that a net has no tube of a given period (spec notes/g1-specs/2026-12-16-sharp-r0.md, r2)

A tube has a point of degree other than 6 at height 0. One edge there fixes the whole vertex map, triangle by triangle. A
*walk* lists triangles that meet the strip `0 < h < T`, each on an edge between two points met before, so that its third point
is new. The check follows the walk on the net until it meets what no tube allows: an inner vertex of degree other than 6, or
two images of one point up to the period. `noTube_sound`: if this happens from every starting edge, there is no tube of period
`(c − b, b)` and length at least `T`. Vertices are numbers here, and the neighbours are read from a table. -/

namespace Chambers

open Tube Grow

namespace Refute

/-- The entry after `y` in a cyclic list with first entry `h`. -/
def after (h y : ℕ) : List ℕ → ℕ
  | [] => h
  | a :: l => if Nat.beq a y then l.headD h else after h y l

/-- The neighbour of `x` after `y`, from the table of neighbours in counterclockwise order. -/
def succ (R : List (List ℕ)) (x y : ℕ) : ℕ := after ((R.getD x []).headD 0) y (R.getD x [])

/-- The vertex has degree 6 in the table. -/
def six (R : List (List ℕ)) (x : ℕ) : Bool := Nat.beq (R.getD x []).length 6

/-- A step `(u, v, j, f)` of a walk: the triangle on the left of the edge from point `u` to point `v`, the points counted back
from the last one; its third point is inner if `f`, and equal to point `j` up to the period if there is a point `j`. -/
abbrev Step := ℕ × ℕ × ℕ × Bool

/-- `p` lies strictly inside the strip. -/
def inn (c b T : ℕ) (p : ℤ × ℤ) : Bool := decide (0 < height (Strip.per c b) p ∧ height (Strip.per c b) p < T)

/-- `p` and `q` are equal up to the period. -/
def same (c b : ℕ) (p q : ℤ × ℤ) : Bool := decide (p = q + ((p.1 - q.1) / ((c : ℤ) - b)) • Strip.per c b)

instance (τ : ℤ × ℤ) (T : ℕ) (p v : ℤ × ℤ) : Decidable (Act τ T p v) := by unfold Act; infer_instance

/-- The steps are what they claim to be; `P` lists the points met so far, the last one first. -/
def geo (c b T : ℕ) : List Step → List (ℤ × ℤ) → Bool
  | [], _ => true
  | (u, v, j, f) :: w, P =>
    let p := P.getD u 0
    let d := P.getD v 0 - p
    decide (u < P.length) && decide (v < P.length) && decide (d ∈ dirs) && decide (Act (Strip.per c b) T p d) &&
      (!f || inn c b T (p + rot d)) && (decide (P.length ≤ j) || same c b (p + rot d) (P.getD j 0)) &&
      geo c b T w ((p + rot d) :: P)

/-- `f z`, with `z` evaluated first. -/
def force (z : ℕ) (f : ℕ → Bool) : Bool :=
  match z with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem force_eq (z : ℕ) (f : ℕ → Bool) : force z f = f z := by cases z <;> rfl

theorem beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

/-- The walk meets a contradiction; `L` lists the vertices at the points met so far. -/
def run (R : List (List ℕ)) : List Step → List ℕ → Bool
  | [], _ => false
  | (u, v, j, f) :: w, L =>
    force (succ R (L.getD u 0) (L.getD v 0)) fun z => (f && !six R z) || !Nat.beq (L.getD j z) z || run R w (z :: L)

/-- The walk `w` is right, and from every edge at a vertex of degree other than 6 it meets a contradiction. The edge goes from a
point of height 0 in the direction `(0, −1)`. -/
def noTube (n : ℕ) (R : List (List ℕ)) (c b T : ℕ) (w : List Step) : Bool :=
  geo c b T w [(0, -1), (0, 0)] && (List.range n).all fun x => six R x || (R.getD x []).all fun y =>
    (inn c b T (0, -1) && !six R y) || run R w [y, x]

/-- The table `R` gives the neighbours of every vertex of `N`, in order. -/
def Table {n : ℕ} (N : Net n) (R : List (List ℕ)) : Prop := ∀ x : Fin n, (R.getD x []).length = (linkOf N.faces x).length ∧
  ∀ e ∈ linkOf N.faces x, (e.1 : ℕ) ∈ R.getD x [] ∧ succ R x e.1 = e.2

/-- The check of a table. -/
def table {n : ℕ} (N : Net n) (R : List (List ℕ)) : Bool := (List.finRange n).all fun x =>
  Nat.beq (R.getD x []).length (linkOf N.faces x).length &&
    (linkOf N.faces x).all fun e => (R.getD x []).elem (e.1 : ℕ) && Nat.beq (succ R x e.1) e.2

theorem table_sound {n : ℕ} {N : Net n} {R : List (List ℕ)} (h : table N R = true) : Table N R := fun x => by
  simp only [table, List.all_eq_true, Bool.and_eq_true, beq_iff, List.elem_eq_mem, decide_eq_true_eq] at h
  exact h x (List.mem_finRange x)

/-! ## Soundness -/

variable {n : ℕ} {N : Net n} {c b T T' : ℕ} {R : List (List ℕ)}

theorem six_iff (hR : Table N R) (x : Fin n) : six R x = true ↔ (linkOf N.faces x).length = 6 := by
  rw [six, beq_iff, (hR x).1]

section
variable (Z : NetTube N (Strip.per c b) T' 1) {z₀ : ℤ × ℤ} (hz : height (Strip.per c b) z₀ = 0) (hT : T ≤ T') (hR : Table N R)
include hz

theorem ht0 (p : ℤ × ℤ) : height (Strip.per c b) (z₀ + p) = height (Strip.per c b) p := by rw [height_add, hz, zero_add]

include hT

theorem act_shift {p d : ℤ × ℤ} (h : Act (Strip.per c b) T p d) : Act (Strip.per c b) T' (z₀ + p) d := by
  simp only [Act, add_assoc, ht0 hz] at h ⊢
  omega

include hR

theorem inner_six {p : ℤ × ℤ} (h : inn c b T p = true) : six R (Z.φ (z₀ + p)) = true := by
  simp only [inn, decide_eq_true_eq] at h
  exact (six_iff hR _).mpr (Z.flat _ (by rw [ht0 hz]; exact h.1) (by rw [ht0 hz]; omega))

/-- The vertex at the third point of a triangle of the tube. -/
theorem succ_eq {p d : ℤ × ℤ} (hd : d ∈ dirs) (h : Act (Strip.per c b) T p d) :
    succ R (Z.φ (z₀ + p)) (Z.φ (z₀ + (p + d))) = Z.φ (z₀ + (p + rot d)) := by
  obtain ⟨h1, h2⟩ := Z.ccw hd (act_shift hz hT h)
  obtain ⟨⟨y, y'⟩, hm, hy⟩ := List.mem_map.mp (N.mem_linkSupport_iff.mpr h1)
  simp only at hy
  rw [add_assoc] at hy h2
  rw [add_assoc] at h2
  rw [← hy] at h2 ⊢
  rw [(((hR _).2 _ hm).2 : succ R _ (y : ℕ) = y'), ← h2, N.succAt_eq_of_mem hm]

theorem not_run (w : List Step) : ∀ P : List (ℤ × ℤ), geo c b T w P = true →
    run R w (P.map fun p => (Z.φ (z₀ + p) : ℕ)) = false := by
  induction w with
  | nil => intro P _; rfl
  | cons s w ih =>
    obtain ⟨u, v, j, f⟩ := s
    intro P h
    simp only [geo, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨hu, hv⟩, hd⟩, hA⟩, hf⟩, hj⟩, hw⟩ := h
    have get : ∀ i, i < P.length → ∀ x, (P.map fun p => (Z.φ (z₀ + p) : ℕ)).getD i x = Z.φ (z₀ + P.getD i 0) := fun i hi x => by
      simp [List.getD_eq_getElem?_getD, hi]
    have e := succ_eq Z hz hT hR hd hA
    rw [add_sub_cancel] at e
    simp only [run, force_eq]
    rw [get u hu, get v hv, e]
    simp only [Bool.or_eq_false_iff]
    refine ⟨⟨?_, ?_⟩, ih _ hw⟩
    · rcases hf with rfl | hf
      · rfl
      · rw [inner_six Z hz hT hR hf]; simp
    · rw [Bool.not_eq_false', beq_iff]
      rcases Nat.lt_or_ge j P.length with k | k
      · rw [get j k]
        have hs := hj.resolve_left (by omega)
        simp only [same, decide_eq_true_eq] at hs
        rw [hs, ← add_assoc, Z.periodic_mul]
      · simp [List.getD_eq_getElem?_getD, k]

end

/-- **Soundness**: no tube of period `(c − b, b)` and sign 1 is at least as long as the length tested. -/
theorem noTube_sound {w : List Step} (hT0 : 0 < T) (hb : b < c) (hR : Table N R) (h : noTube n R c b T w = true) (hT : T ≤ T')
    (Z : NetTube N (Strip.per c b) T' 1) : False := by
  obtain ⟨z₀, hz, hd⟩ := Z.end0
  have hA : Act (Strip.per c b) T (0, 0) (0, -1) := by
    simp only [Act, height, Strip.per, rot, Prod.mk_add_mk]
    constructor
    · left; simp; omega
    · right; left; simp; omega
  have hcc := (Z.ccw (by simp) (act_shift hz hT hA)).1
  obtain ⟨⟨y, y'⟩, hm, hy⟩ := List.mem_map.mp (N.mem_linkSupport_iff.mpr hcc)
  have e0 : z₀ + (0, 0) = z₀ := by ext <;> simp
  simp only [e0] at hy hm
  simp only [noTube, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at h
  have hr := ((h.2 (Z.φ z₀) (Fin.is_lt _)).resolve_left fun k => hd ((six_iff hR _).mp k)) y ((hR _).2 _ hm).1
  rw [hy] at hr
  rcases hr with ⟨h1, h2⟩ | hr
  · rw [inner_six Z hz hT hR h1] at h2; simp at h2
  · have := not_run Z hz hT hR w _ h.1
    simp only [List.map_cons, List.map_nil, e0] at this
    rw [this] at hr; simp at hr

end Refute

end Chambers
