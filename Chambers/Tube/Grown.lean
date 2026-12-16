import Chambers.Tube.Target
import Chambers.Grow.Ends

/-!
# Large 6-nets have tubes (target `TargetTube`, notes/g1-specs/2026-12-16-tube-target-r5.md)

The strip of `Chambers.Grow.Strip` in the coordinates of `Chambers.Tube.Defs`: the lattice point `(x, y)` is the point
`(x + y + s₀, y + y₀)` of the strip, where `(s₀, y₀)` has a vertex of degree less than 6 at the lower end. The period is
`(c − b, b)` and the length `u − l` (`Strip.tube`). The main result is `targetTube`: a 6-net whose shortest balanced
closed walk has length `g`, `3 ≤ g ≤ 6`, with at least `g² − 1` vertices (9 for `g = 3`), has a tube of circumference `g`
and length at least `g`, whose two end pieces have at most `(g² − g) / 2` vertices each (`(g² + g − 2) / 2` when the
period is a multiple of a lattice edge). -/

namespace Chambers

open Classical Tube Grow Chambers.Disc

variable {n c b : ℕ} {N : Net n} {φ : ℤ → ℤ → Fin n} {l u s₀ y₀ : ℤ} {A B : Finset (Tri n)}

namespace Grow.Strip

/-- The lattice point of the strip. -/
def lat (s₀ y₀ : ℤ) (z : ℤ × ℤ) : ℤ × ℤ := (z.1 + z.2 + s₀, z.2 + y₀)

/-- The vertex map in the coordinates of a tube. -/
def vert (φ : ℤ → ℤ → Fin n) (s₀ y₀ : ℤ) (z : ℤ × ℤ) : Fin n := φ (lat s₀ y₀ z).1 (lat s₀ y₀ z).2

/-- The period. -/
def per (c b : ℕ) : ℤ × ℤ := ((c : ℤ) - b, b)

/-- The triangle of the strip. -/
def idx (s₀ y₀ : ℤ) (Δ : Bool × (ℤ × ℤ)) : Bool × ℤ × ℤ := (!Δ.1, Δ.2.1 + Δ.2.2 + 1 + s₀, Δ.2.2 + y₀)

theorem ht_lat (h0 : ht c b s₀ y₀ = l) (z : ℤ × ℤ) :
    ht c b (lat s₀ y₀ z).1 (lat s₀ y₀ z).2 = height (per c b) z + l := by
  rw [← h0]; simp only [ht, lat, height, per]; ring

theorem pts_idx (Δ : Bool × (ℤ × ℤ)) : pts (idx s₀ y₀ Δ) =
    [lat s₀ y₀ (corners Δ).1, lat s₀ y₀ (corners Δ).2.1, lat s₀ y₀ (corners Δ).2.2] := by
  obtain ⟨t, i, j⟩ := Δ
  cases t <;> simp only [idx, pts, corners, lat, Bool.not_true, Bool.not_false, List.cons.injEq, Prod.mk.injEq, and_true] <;>
    and_intros <;> first | trivial | ring

/-- Every triangle of the strip is a lattice triangle of the tube. -/
theorem exists_idx (t : Bool) (s y : ℤ) : ∃ Δ, idx s₀ y₀ Δ = (t, s, y) :=
  ⟨(!t, (s - 1 - s₀ - (y - y₀), y - y₀)), by simp only [idx, Bool.not_not, Prod.mk.injEq, true_and]; constructor <;> ring⟩

theorem active_iff (h0 : ht c b s₀ y₀ = l) (hb : b ≤ c) {T : ℕ} (hT : (T : ℤ) = u - l) (Δ : Bool × (ℤ × ℤ)) :
    Active (per c b) T Δ ↔ l < ht c b (idx s₀ y₀ Δ).2.1 (idx s₀ y₀ Δ).2.2 ∧
      ht c b (idx s₀ y₀ Δ).2.1 (idx s₀ y₀ Δ).2.2 < u + c := by
  have hb' : (b : ℤ) ≤ c := by exact_mod_cast hb
  obtain ⟨t, i, j⟩ := Δ
  have e : ht c b (i + j + 1 + s₀) (j + y₀) = height (per c b) (i, j) + b + l := by
    rw [← h0]; simp only [ht, height, per]; ring
  have e1 : height (per c b) (i + 1, j) = height (per c b) (i, j) + b := by simp only [height, per]; ring
  have e2 : height (per c b) (i, j + 1) = height (per c b) (i, j) + b - c := by simp only [height, per]; ring
  have e3 : height (per c b) (i + 1, j + 1) = height (per c b) (i, j) + 2 * b - c := by simp only [height, per]; ring
  cases t <;> simp only [Active, corners, idx, e, e1, e2, e3] <;> omega

theorem rung_idx (hR : ∀ s y, l < ht c b s y → ht c b s y < u + c → Rung N φ s y) {Δ : Bool × (ℤ × ℤ)}
    (h1 : l < ht c b (idx s₀ y₀ Δ).2.1 (idx s₀ y₀ Δ).2.2) (h2 : ht c b (idx s₀ y₀ Δ).2.1 (idx s₀ y₀ Δ).2.2 < u + c) :
    Ccw N (vert φ s₀ y₀ (corners Δ).1) (vert φ s₀ y₀ (corners Δ).2.1) (vert φ s₀ y₀ (corners Δ).2.2) ∧
      rungFace N φ (idx s₀ y₀ Δ) = N.faceOf (vert φ s₀ y₀ (corners Δ).1) (vert φ s₀ y₀ (corners Δ).2.1) := by
  obtain ⟨p, q, r, e, hN, hF⟩ := corners_ccw (hR _ _ h1 h2) (idx s₀ y₀ Δ).1
  have := (pts_idx (s₀ := s₀) (y₀ := y₀) Δ).symm.trans e
  simp only [List.cons.injEq, and_true] at this
  obtain ⟨rfl, rfl, rfl⟩ := this
  exact ⟨hN, hF⟩

/-- A real point of the open strip has weights in a triangle. -/
theorem lift_extend (h0 : ht c b s₀ y₀ = l) (hb : b ≤ c) {T : ℕ} (hT : (T : ℤ) = u - l)
    (hR : ∀ s y, l < ht c b s y → ht c b s y < u + c → Rung N φ s y) (P : ℝ × ℝ) (hP : 0 < heightR (per c b) P)
    (hP' : heightR (per c b) P < T) : ∃ t s y, l < ht c b s y ∧ ht c b s y < u + c ∧
      Lift φ (extend (vert φ s₀ y₀) P) (t, s, y) (P.1 + P.2 + s₀) (P.2 + y₀) ∧
      (∀ v, 0 ≤ extend (vert φ s₀ y₀) P v) ∧
      ∀ v, extend (vert φ s₀ y₀) P v ≠ 0 → v ∈ (rungFace N φ (t, s, y)).verts := by
  have hb' : (b : ℝ) ≤ c := by exact_mod_cast hb
  have hb0 : (0 : ℝ) ≤ b := by positivity
  have hTR : (T : ℝ) = u - l := by exact_mod_cast hT
  obtain ⟨X, Y⟩ := P
  set i := ⌊X⌋ with hi
  set j := ⌊Y⌋ with hj
  set α := X - i with hα
  set β := Y - j with hβ
  have a0 : 0 ≤ α := sub_nonneg.mpr (Int.floor_le X)
  have b0 : 0 ≤ β := sub_nonneg.mpr (Int.floor_le Y)
  have a1 : α < 1 := by have := Int.lt_floor_add_one X; rw [← hi] at this; linarith
  have b1 : β < 1 := by have := Int.lt_floor_add_one Y; rw [← hj] at this; linarith
  -- the height of the upper end of the rung
  have eH : ((ht c b (i + j + 1 + s₀) (j + y₀) : ℤ) : ℝ) = heightR (per c b) (X, Y) - b * α + (c - b) * β + b + l := by
    rw [← h0]
    simp only [ht, heightR, per, hα, hβ]
    push_cast; ring
  have m1 : (b : ℝ) * α ≤ b := by nlinarith
  have m2 : 0 ≤ (b : ℝ) * α := by positivity
  have m3 : 0 ≤ ((c : ℝ) - b) * β := mul_nonneg (by linarith) b0
  have m4 : ((c : ℝ) - b) * β ≤ c - b := by nlinarith
  have k1 : l < ht c b (i + j + 1 + s₀) (j + y₀) := by
    have : (l : ℝ) < ((ht c b (i + j + 1 + s₀) (j + y₀) : ℤ) : ℝ) := by rw [eH]; linarith
    exact_mod_cast this
  have k2 : ht c b (i + j + 1 + s₀) (j + y₀) < u + c := by
    have : ((ht c b (i + j + 1 + s₀) (j + y₀) : ℤ) : ℝ) < u + c := by rw [eH]; linarith
    exact_mod_cast this
  -- weights `p`, `q`, `r` at the corners
  have key : ∀ (Δ : Bool × (ℤ × ℤ)) (p q r : ℝ), Δ.2 = (i, j) → 0 ≤ p → 0 ≤ q → 0 ≤ r → p + q + r = 1 →
      extend (vert φ s₀ y₀) (X, Y) = Pi.single (vert φ s₀ y₀ (corners Δ).1) p +
        Pi.single (vert φ s₀ y₀ (corners Δ).2.1) q + Pi.single (vert φ s₀ y₀ (corners Δ).2.2) r →
      p * (corners Δ).1.1 + q * (corners Δ).2.1.1 + r * (corners Δ).2.2.1 = X →
      p * (corners Δ).1.2 + q * (corners Δ).2.1.2 + r * (corners Δ).2.2.2 = Y →
      ∃ t s y, l < ht c b s y ∧ ht c b s y < u + c ∧
      Lift φ (extend (vert φ s₀ y₀) (X, Y)) (t, s, y) (X + Y + s₀) (Y + y₀) ∧
      (∀ v, 0 ≤ extend (vert φ s₀ y₀) (X, Y) v) ∧
      ∀ v, extend (vert φ s₀ y₀) (X, Y) v ≠ 0 → v ∈ (rungFace N φ (t, s, y)).verts := by
    intro Δ p q r hΔ p0 q0 r0 h1 he hX hY
    have k1' : l < ht c b (idx s₀ y₀ Δ).2.1 (idx s₀ y₀ Δ).2.2 := by simp only [idx, hΔ]; exact k1
    have k2' : ht c b (idx s₀ y₀ Δ).2.1 (idx s₀ y₀ Δ).2.2 < u + c := by simp only [idx, hΔ]; exact k2
    obtain ⟨hN, hF⟩ := rung_idx hR k1' k2'
    have d1 := hN.ne
    have d2 := hN.rot.ne
    have d3 := hN.rot.rot.ne
    rw [he]
    have w1 : (Pi.single (vert φ s₀ y₀ (corners Δ).1) p + Pi.single (vert φ s₀ y₀ (corners Δ).2.1) q +
        Pi.single (vert φ s₀ y₀ (corners Δ).2.2) r : Fin n → ℝ) (vert φ s₀ y₀ (corners Δ).1) = p := by
      simp [d1, d3.symm]
    have w2 : (Pi.single (vert φ s₀ y₀ (corners Δ).1) p + Pi.single (vert φ s₀ y₀ (corners Δ).2.1) q +
        Pi.single (vert φ s₀ y₀ (corners Δ).2.2) r : Fin n → ℝ) (vert φ s₀ y₀ (corners Δ).2.1) = q := by
      simp [d1.symm, d2]
    have w3 : (Pi.single (vert φ s₀ y₀ (corners Δ).1) p + Pi.single (vert φ s₀ y₀ (corners Δ).2.1) q +
        Pi.single (vert φ s₀ y₀ (corners Δ).2.2) r : Fin n → ℝ) (vert φ s₀ y₀ (corners Δ).2.2) = r := by
      simp [d2.symm, d3]
    set w : Fin n → ℝ := Pi.single (vert φ s₀ y₀ (corners Δ).1) p + Pi.single (vert φ s₀ y₀ (corners Δ).2.1) q +
        Pi.single (vert φ s₀ y₀ (corners Δ).2.2) r with hw
    have hav : ∀ g, ave φ w (idx s₀ y₀ Δ) g = p * g (lat s₀ y₀ (corners Δ).1) + q * g (lat s₀ y₀ (corners Δ).2.1) +
        r * g (lat s₀ y₀ (corners Δ).2.2) := fun g => by
      rw [ave_eq (N := N) (pts_idx Δ) hN]
      change w (vert φ s₀ y₀ _) * _ + w (vert φ s₀ y₀ _) * _ + w (vert φ s₀ y₀ _) * _ = _
      rw [w1, w2, w3]
    refine ⟨(idx s₀ y₀ Δ).1, (idx s₀ y₀ Δ).2.1, (idx s₀ y₀ Δ).2.2, k1', k2', ⟨?_, ?_, ?_⟩, fun v => ?_, fun v hv => ?_⟩
    · change ave φ w (idx s₀ y₀ Δ) _ = 1
      rw [hav]; linarith
    · change ave φ w (idx s₀ y₀ Δ) _ = _
      rw [hav]; simp only [lat]; push_cast; linear_combination hX + hY + (s₀ : ℝ) * h1
    · change ave φ w (idx s₀ y₀ Δ) _ = _
      rw [hav]; simp only [lat]; push_cast; linear_combination hY + (y₀ : ℝ) * h1
    · simp only [hw, Pi.add_apply, Pi.single_apply]; split_ifs <;> positivity
    · change v ∈ (rungFace N φ (idx s₀ y₀ Δ)).verts
      rw [hF, hN.verts]
      by_contra hcon
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcon
      exact hv (by simp [hw, hcon.1, hcon.2.1, hcon.2.2])
  by_cases hs : α + β ≤ 1
  · refine key (true, (i, j)) (1 - α - β) α β rfl (by linarith) a0 b0 (by ring) ?_ ?_ ?_
    · unfold extend; simp only [← hi, ← hj, ← hα, ← hβ, if_pos hs, corners]
    · simp only [corners]; push_cast; rw [hα]; ring
    · simp only [corners]; push_cast; rw [hβ]; ring
  · refine key (false, (i, j)) (1 - β) (α + β - 1) (1 - α) rfl (by linarith) (by linarith) (by linarith) (by ring) ?_ ?_ ?_
    · unfold extend; simp only [← hi, ← hj, ← hα, ← hβ, if_neg hs, corners]
      exact congrArg (· + _) (add_comm _ _)
    · simp only [corners]; push_cast; rw [hα]; ring
    · simp only [corners]; push_cast; rw [hβ]; ring

variable (h : Strip N c b φ l u A B) (hL : Long N c b)

/-- **The tube.** -/
def tube (h0 : ht c b s₀ y₀ = l) (hcone : (linkOf N.faces (φ s₀ y₀)).length ≠ 6) :
    NetTube N (per c b) (u - l).toNat 1 := by
  have hc := pos hL
  have hbc := hL.lt
  have hT : ((u - l).toNat : ℤ) = u - l := Int.toNat_of_nonneg (by have := h.lt; omega)
  have hR : ∀ s y, l < ht c b s y → ht c b s y < u + c → Rung N φ s y := fun s y k1 k2 => h.dev.rung s y k1 (by omega)
  refine ⟨vert φ s₀ y₀, fun he => ?_, by have := h.lt; omega, .inl rfl, fun z => ?_, fun Δ hΔ => ?_,
    fun P Q h1 h2 h3 h4 he => ?_, fun z h1 h2 => ?_, ?_, ?_⟩
  · have := congrArg Prod.fst he
    simp only [per, Prod.fst_zero] at this; omega
  · have := h.dev.per (lat s₀ y₀ z).1 (lat s₀ y₀ z).2
    rw [vert, vert, ← this]
    congr 1 <;> simp only [lat, per, Prod.fst_add, Prod.snd_add] <;> ring
  · obtain ⟨k1, k2⟩ := (active_iff h0 hbc.le hT Δ).mp hΔ
    obtain ⟨hN, -⟩ := rung_idx hR k1 k2
    exact ⟨_, hN.face, hN.match_one⟩
  · obtain ⟨t, s, y, a1, a2, a3, a4, a5⟩ := lift_extend h0 hbc.le hT hR P h1 h2
    obtain ⟨t', s', y', b1, b2, b3, b4, b5⟩ := lift_extend h0 hbc.le hT hR Q h3 h4
    rw [← he] at b3 b4 b5
    have hTR : ((u - l).toNat : ℝ) = u - l := by exact_mod_cast hT
    have hh : ∀ P : ℝ × ℝ, (b : ℝ) * (P.1 + P.2 + s₀) - c * (P.2 + y₀) = heightR (per c b) P + l := fun P => by
      rw [← h0]; simp only [ht, heightR, per]; push_cast; ring
    obtain ⟨t'', s'', y'', c1, c2, c3, c4⟩ := h.star hbc.le b4 b3 (hR _ _ b1 b2) (by rw [hh]; linarith)
      (by rw [hh]; linarith) b5 (rungFace_mem (hR _ _ a1 a2) t) a5
    have hs := h.unique hL a4 c3 a3 c1 c2 a1 a2 (by rw [hh]; linarith) (by rw [hh]; linarith) (by rw [hh]; linarith)
      (by rw [hh]; linarith) c4
    obtain ⟨d1, k, d2, d3⟩ := hs
    simp only at d1 d2 d3
    subst d1 d2 d3
    -- the two points differ by `k` periods
    obtain ⟨p, q, r, e, hN, -⟩ := corners_ccw (hR _ _ c1 c2) t''
    have e' : pts (t'', s'' + k * c, y'' + k * b) =
        [(p.1 + k * c, p.2 + k * b), (q.1 + k * c, q.2 + k * b), (r.1 + k * c, r.2 + k * b)] := by
      cases t'' <;> simp only [pts, List.cons.injEq, and_true] at e ⊢ <;> obtain ⟨rfl, rfl, rfl⟩ := e <;>
        simp only [Prod.mk.injEq] <;> and_intros <;> first | trivial | ring
    have hm := per_mul₂ h.dev.per k
    have hN' : Ccw N (φ (p.1 + k * c) (p.2 + k * b)) (φ (q.1 + k * c) (q.2 + k * b)) (φ (r.1 + k * c) (r.2 + k * b)) := by
      rw [hm, hm, hm]; exact hN
    have o1 := c3.one
    have o2 := c3.fst
    have o3 := c3.snd
    have o4 := a3.fst
    have o5 := a3.snd
    rw [ave_eq e hN] at o1 o2 o3
    rw [ave_eq e' hN'] at o4 o5
    simp only [hm] at o4 o5
    push_cast at o1 o2 o3 o4 o5
    refine ⟨k, Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_sub, per]; push_cast
      linear_combination o2 - o3 - o4 + o5 + (k : ℝ) * (c - b) * o1
    · simp only [Prod.snd_sub, per]; push_cast
      linear_combination o3 - o5 + (k : ℝ) * b * o1
  · have e := ht_lat h0 z
    exact h.flat _ _ (by omega) (by omega)
  · refine ⟨(0, 0), by simp [height], ?_⟩
    simpa [vert, lat] using hcone
  · have hex := h.cone1
    obtain ⟨s, y, k1, k2⟩ := hex
    refine ⟨(s - s₀ - (y - y₀), y - y₀), ?_, ?_⟩
    · have e := ht_lat h0 (s - s₀ - (y - y₀), y - y₀)
      simp only [lat] at e
      rw [show s - s₀ - (y - y₀) + (y - y₀) + s₀ = s by ring, show y - y₀ + y₀ = y by ring, k1] at e
      omega
    · simp only [vert, lat]
      rwa [show s - s₀ - (y - y₀) + (y - y₀) + s₀ = s by ring, show y - y₀ + y₀ = y by ring]

theorem tube_φ (h0 : ht c b s₀ y₀ = l) (hcone : (linkOf N.faces (φ s₀ y₀)).length ≠ 6) :
    (h.tube hL h0 hcone).φ = vert φ s₀ y₀ := rfl

/-- **The end pieces of the tube.** -/
theorem tube_ends (h0 : ht c b s₀ y₀ = l) (hcone : (linkOf N.faces (φ s₀ y₀)).length ≠ 6) :
    (h.tube hL h0 hcone).Ends (piece N c b φ l A) (piece N c b (rev φ) (-u) B) := by
  have hbc := hL.lt
  have hT : ((u - l).toNat : ℤ) = u - l := Int.toNat_of_nonneg (by have := h.lt; omega)
  have hR : ∀ s y, l < ht c b s y → ht c b s y < u + c → Rung N φ s y := fun s y k1 k2 => h.dev.rung s y k1 (by omega)
  have hinner : ∀ v, (h.tube hL h0 hcone).Inner v ↔ Inner c b φ l u v := fun v => by
    constructor
    · rintro ⟨z, k1, k2, k3⟩
      have e := ht_lat h0 z
      exact ⟨_, _, by omega, by omega, k3⟩
    · rintro ⟨s, y, k1, k2, k3⟩
      have e1 : lat s₀ y₀ (s - s₀ - (y - y₀), y - y₀) = (s, y) := by simp [lat]
      have e := ht_lat h0 (s - s₀ - (y - y₀), y - y₀)
      rw [e1] at e
      simp only at e
      refine ⟨(s - s₀ - (y - y₀), y - y₀), by omega, by omega, ?_⟩
      rw [tube_φ, vert, e1]; exact k3
  have hmem : ∀ Δ, ∀ z ∈ [(corners Δ).1, (corners Δ).2.1, (corners Δ).2.2], lat s₀ y₀ z ∈ pts (idx s₀ y₀ Δ) := by
    intro Δ z hz
    rw [pts_idx]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
    rcases hz with rfl | rfl | rfl <;> simp
  refine ⟨h.disjoint hL, fun v => by rw [hinner]; exact h.cover' hL, fun Δ hΔ z hz k1 k2 => ?_, fun Δ hΔ z hz k1 k2 => ?_,
    fun f hf hn => h.beyond hL hf ?_⟩
  · obtain ⟨a1, a2⟩ := (active_iff h0 hbc.le hT Δ).mp hΔ
    have e := ht_lat h0 z
    exact h.near hL a1 a2 (hmem Δ z hz) (by omega) (by rw [← hinner]; exact k2)
  · obtain ⟨a1, a2⟩ := (active_iff h0 hbc.le hT Δ).mp hΔ
    have e := ht_lat h0 z
    exact h.near' hL a1 a2 (hmem Δ z hz) (by omega) (by rw [← hinner]; exact k2)
  · rintro ⟨t, s, y, a1, a2, rfl⟩
    obtain ⟨Δ, hΔ⟩ := exists_idx (s₀ := s₀) (y₀ := y₀) t s y
    have a1' : l < ht c b (idx s₀ y₀ Δ).2.1 (idx s₀ y₀ Δ).2.2 := by rw [hΔ]; exact a1
    have a2' : ht c b (idx s₀ y₀ Δ).2.1 (idx s₀ y₀ Δ).2.2 < u + c := by rw [hΔ]; exact a2
    obtain ⟨hN, hF⟩ := rung_idx hR a1' a2'
    refine hn ⟨Δ, (active_iff h0 hbc.le hT Δ).mpr ⟨a1', a2'⟩, ?_⟩
    rw [← hΔ, hF, tube_φ, hN.match_one]; exact one_ne_zero

end Grow.Strip

/-- The strip that makes the tube, with its bounds. -/
theorem exists_tube_strip (N : Net n) (h6 : N.SixNet) {g : ℕ} (hg : N.balLen = g) (h3 : 3 ≤ g) (hg6 : g ≤ 6)
    (hn : (if g = 3 then 9 else g ^ 2 - 1) ≤ n) :
    ∃ (b : ℕ) (φ : ℤ → ℤ → Fin n) (l u : ℤ) (A B : Finset (Tri n)), Grow.Strip N g b φ l u A B ∧ Grow.Strip.Long N g b ∧
      (2 * (Grow.Strip.piece N g b φ l A).card ≤ if b = 0 then g ^ 2 + g - 2 else g ^ 2 - g) ∧
      2 * (Grow.Strip.piece N g b (Grow.rev φ) (-u) B).card ≤ if b = 0 then g ^ 2 + g - 2 else g ^ 2 - g := by
  have hn' : g ^ 2 ≤ n + 1 := by
    split_ifs at hn with k
    · subst k; omega
    · omega
  obtain ⟨b, Ψ, m, A₀, hbc, hC⟩ := exists_core h6 hg h3 hg6 hn'
  obtain ⟨φ, l, u, A, B, h⟩ := exists_strip hC h3 hbc h6 hg6 hg
  have hL : Strip.Long N g b := ⟨h6, hg, h3, hg6, hbc, hn⟩
  have k0 := h.count hL
  have k1 := (h.reverse (Strip.pos hL) hbc.le).count hL
  have hsq : 9 ≤ g ^ 2 := by nlinarith
  have hbound : ∀ K C : ℕ, 2 * K + g ≤ C + 2 → (C ≤ if b = 0 then g ^ 2 + 2 * g - 4 else g ^ 2 - 2) →
      2 * K ≤ if b = 0 then g ^ 2 + g - 2 else g ^ 2 - g := by
    intro K C k1 k2
    split_ifs at k2 ⊢ <;> omega
  exact ⟨b, φ, l, u, A, B, h, hL, hbound _ _ k0 h.cardA, hbound _ _ k1 h.cardB⟩

theorem per_eq {g b : ℕ} (h : b ≤ g) : Grow.Strip.per g b = (((g - b : ℕ) : ℤ), (b : ℤ)) := by
  simp only [Strip.per]; rw [Nat.cast_sub h]

/-- **Large 6-nets have tubes**, with the period `(g − b, b)` and the orientation sign 1. -/
theorem exists_tube_per (N : Net n) (h6 : N.SixNet) {g : ℕ} (hg : N.balLen = g) (h3 : 3 ≤ g) (hg6 : g ≤ 6)
    (hn : (if g = 3 then 9 else g ^ 2 - 1) ≤ n) :
    ∃ (b T : ℕ) (Z : NetTube N (((g - b : ℕ) : ℤ), (b : ℤ)) T 1) (K₀ K₁ : Finset (Fin n)), b < g ∧ g ≤ T ∧ Z.Ends K₀ K₁ ∧
      (2 * K₀.card ≤ if b = 0 then g ^ 2 + g - 2 else g ^ 2 - g) ∧
      2 * K₁.card ≤ if b = 0 then g ^ 2 + g - 2 else g ^ 2 - g := by
  obtain ⟨b, φ, l, u, A, B, h, hL, k0, k1⟩ := exists_tube_strip N h6 hg h3 hg6 hn
  obtain ⟨s₀, y₀, h0, hcone⟩ := h.cone0
  have hlong := h.long' hL
  have key : ∃ (T : ℕ) (Z : NetTube N (Strip.per g b) T 1) (K₀ K₁ : Finset (Fin n)), b < g ∧ g ≤ T ∧ Z.Ends K₀ K₁ ∧
      (2 * K₀.card ≤ if b = 0 then g ^ 2 + g - 2 else g ^ 2 - g) ∧
      2 * K₁.card ≤ if b = 0 then g ^ 2 + g - 2 else g ^ 2 - g :=
    ⟨(u - l).toNat, h.tube hL h0 hcone, _, _, hL.lt, by omega, h.tube_ends hL h0 hcone, k0, k1⟩
  rw [per_eq hL.lt.le] at key
  exact ⟨b, key⟩

/-- **Large 6-nets have tubes.** -/
theorem targetTube (N : Net n) : TargetTube N := by
  intro h6 g hg h3 hg6 hn
  obtain ⟨b, T, Z, K₀, K₁, hbc, hT, hE, b0, b1⟩ := exists_tube_per N h6 hg h3 hg6 hn
  by_cases hab : b ≤ g - b
  · refine ⟨_, g - b, b, T, 1, Z, K₀, K₁, ⟨hab, fun z => (z.1, z.2), by simp [symmetries], rfl⟩, by omega, hT, hE, ?_, ?_⟩ <;>
      rwa [endBound, show g - b + b = g by omega]
  · have hb : b ≠ 0 := by omega
    rw [if_neg hb] at b0 b1
    refine ⟨_, b, g - b, T, 1, Z, K₀, K₁, ⟨by omega, fun z => (z.2, z.1), by simp [symmetries], rfl⟩, by omega, hT, hE, ?_, ?_⟩ <;>
      rwa [endBound, show b + (g - b) = g by omega, if_neg (by omega)]

/-- The earlier target. -/
theorem targetC1 (N : Net n) : TargetC1 N := (targetTube N).targetC1

end Chambers
