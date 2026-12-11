import Chambers.SixNet.Upper.Chain203
import Chambers.SixNet.Upper.Proof204

/-! Round 205 (Opus seat). Sol's lemma list (PLAN204) as the chain of record, in Lean. The actual contour of the complex
`K` (the support edges of a row `r` and the closed faces of `F`) is described by its darts (`ContourDart`), the row that
traverses each dart once (`DartCounts`), and the dart successor read off the cyclic links (`contourSucc`). Proved here:
the finite part of lemma 8 (a row with `DartCounts` has the chain, the visited set, the support and the `ContourData` of
`r`, is balanced with `r`, and is no longer than `r`); the assembly of lemma 0 through the targets `ContourOrbit`
(lemma 8, the single boundary orbit) and `ActualContourPeel` (lemma 9, fact (f) for actual contours); the octahedral
row of round 204 is not an actual contour and is not of length `balLen`. Add-only; no target is assumed: every target
is a `def … : Prop`. -/

namespace Chambers.R205
open PC Classical
variable {n : ℕ}

/-- `ContourDart N r F a b`: `a → b` is a dart of the boundary of the complex `K` (support edges of `r`, closed faces
of `F`): `{a, b}` is a support edge of `r` and the face on the right of `a → b`, `N.faceOf b a`, is not in `F`. Under
`ContourData`, a frontier edge of `F` gives one dart (with `F` on its left), a wire gives two, an interior edge none. -/
def ContourDart (N : Net n) {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)) (a b : Fin n) : Prop :=
  Net.SuppEdge r a b ∧ N.faceOf b a ∉ F

/-- `DartCounts N r F s`: the row `s` has no pause, and for every ordered pair `(a, b)` the number of slots `i` with
`s i = a`, `s (next i) = b` is `1` if `a → b` is a dart of `ContourDart N r F` and `0` otherwise. -/
def DartCounts (N : Net n) {c d : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)) (s : Fin d → Fin n) : Prop :=
  (∀ i, s i ≠ s (next i)) ∧
    ∀ a b, (Finset.univ.filter fun i => s i = a ∧ s (next i) = b).card = if ContourDart N r F a b then 1 else 0

/-- The successor of the dart `a → b` on the contour of `K`: scanning the cyclic link of `b` from `a` by `N.succAt b`
(through the faces on the right of `a → b`), the first `z = (N.succAt b)^[k] a`, `1 ≤ k ≤ deg b`, with `{b, z}` a
support edge of `r`; `a` if there is none. At `k = deg b` the scan returns to `a` (a wire tip). -/
noncomputable def contourSucc (N : Net n) {c : ℕ} (r : Fin c → Fin n) (a b : Fin n) : Fin n :=
  (((List.range' 1 (linkOf N.faces b).length).find? fun k =>
    decide (Net.SuppEdge r b ((N.succAt b)^[k] a))).map fun k => (N.succAt b)^[k] a).getD a

/-- `ActualContour N r F s`: `s` lists the darts of `ContourDart N r F` once each (`DartCounts`), consecutive darts
following the link successor `contourSucc`: `s` is the boundary walk of a regular neighbourhood of `K`. -/
def ActualContour (N : Net n) {c d : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)) (s : Fin d → Fin n) : Prop :=
  DartCounts N r F s ∧ ∀ i, s (next (next i)) = contourSucc N r (s i) (s (next i))

/-- A support edge of a valid row is an edge of the net, in both directions. -/
theorem suppEdge_dir {N : Net n} {c : ℕ} {r : Fin c → Fin n} (hr : N.IsRow r) {a b : Fin n}
    (h : Net.SuppEdge r a b) : (a, b) ∈ dirEdges N.faces := by
  obtain ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · have := (hr i).resolve_left hi
    rwa [h1, h2] at this
  · have := N.dirEdges_symm _ ((hr i).resolve_left hi)
    rwa [h1, h2] at this

theorem dart_of_count {N : Net n} {c d : ℕ} {r : Fin c → Fin n} {F : Finset (Tri n)} {s : Fin d → Fin n}
    (hD : DartCounts N r F s) (i : Fin d) : ContourDart N r F (s i) (s (next i)) := by
  by_contra h
  have hc := hD.2 (s i) (s (next i))
  rw [if_neg h] at hc
  have : i ∈ Finset.univ.filter fun j => s j = s i ∧ s (next j) = s (next i) := by simp
  rw [Finset.card_eq_zero.mp hc] at this
  simp at this

theorem exists_of_dart {N : Net n} {c d : ℕ} {r : Fin c → Fin n} {F : Finset (Tri n)} {s : Fin d → Fin n}
    (hD : DartCounts N r F s) {a b : Fin n} (h : ContourDart N r F a b) : ∃ i, s i = a ∧ s (next i) = b := by
  have hc := hD.2 a b
  rw [if_pos h] at hc
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun i => s i = a ∧ s (next i) = b).card)
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- Under `ContourData`, every support edge has a dart in at least one direction. -/
theorem dart_of_supp {N : Net n} {c : ℕ} {r : Fin c → Fin n} {F : Finset (Tri n)} (hC : R203.ContourData N r F)
    {a b : Fin n} (h : Net.SuppEdge r a b) : ContourDart N r F a b ∨ ContourDart N r F b a := by
  rcases hC.2.2.2.2 a b h with h1 | h1
  · exact Or.inr ⟨(R185.supp_symm r a b).mp h, h1⟩
  · exact Or.inl ⟨h, h1⟩

/-- Lemma 8, finite part. A row `s` with `DartCounts N r F s`, for a row `r` with `ContourData N r F` that moves, is
a row with the edge chain, the visited set and the support of `r`, satisfies `ContourData N s F`, is balanced when `r`
is, and is no longer than `r` (Sol's `contour_dart_bound`). -/
theorem dartCounts_facts {N : Net n} {c d : ℕ} {r : Fin c → Fin n} {F : Finset (Tri n)} {s : Fin d → Fin n}
    (hr : N.IsRow r) (hm : ∃ i, r i ≠ r (next i)) (hC : R203.ContourData N r F) (hD : DartCounts N r F s) :
    N.IsRow s ∧ Net.walkChain s = Net.walkChain r ∧ Finset.univ.image s = Finset.univ.image r ∧
      (∀ a b, Net.SuppEdge s a b ↔ Net.SuppEdge r a b) ∧ R203.ContourData N s F ∧
      Net.rowLen s ≤ Net.rowLen r ∧ (N.Balanced r → N.Balanced s) := by
  have hrow : N.IsRow s := fun i => Or.inr (suppEdge_dir hr (dart_of_count hD i).1)
  -- the chain
  have hcnt : ∀ a b, ((Finset.univ.filter fun i => s i = a ∧ s (next i) = b).card : ℤ) =
      if ContourDart N r F a b then 1 else 0 := fun a b => by rw [hD.2 a b]; split_ifs <;> rfl
  have hchain : Net.walkChain s = Net.walkChain r := by
    funext ⟨a, b⟩
    rw [R194.chain_counts s, hcnt, hcnt]
    by_cases hs : Net.SuppEdge r a b
    · have hs' := (R185.supp_symm r a b).mp hs
      have hw := R180.winding_differences hC.2.2.1 (suppEdge_dir hr hs)
      rw [← hw]
      have hnot := hC.2.2.2.2 a b hs
      by_cases h1 : N.faceOf a b ∈ F <;> by_cases h2 : N.faceOf b a ∈ F <;>
        simp_all [ContourDart]
    · rw [R184.chain_zero_of_not_support r a b hs]
      have h1 : ¬ ContourDart N r F a b := fun h => hs h.1
      have h2 : ¬ ContourDart N r F b a := fun h => hs ((R185.supp_symm r b a).mp h.1)
      simp [h1, h2]
  -- the visited set
  have himage : Finset.univ.image s = Finset.univ.image r := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, -, ⟨h1, -⟩ | ⟨-, h2⟩⟩ := (dart_of_count hD i).1
      · exact ⟨j, h1⟩
      · exact ⟨next j, h2⟩
    · rintro ⟨k, hk⟩
      obtain ⟨j, hj, hjn⟩ := R200.visited_departure r hm v ⟨k, hk⟩
      have hs : Net.SuppEdge r v (r (next j)) := ⟨j, by rw [hj]; exact fun h => hjn h.symm, Or.inl ⟨hj, rfl⟩⟩
      rcases dart_of_supp hC hs with h | h
      · obtain ⟨i, hi, -⟩ := exists_of_dart hD h
        exact ⟨i, hi⟩
      · obtain ⟨i, -, hi⟩ := exists_of_dart hD h
        exact ⟨next i, hi⟩
  -- the support
  have hsupp : ∀ a b, Net.SuppEdge s a b ↔ Net.SuppEdge r a b := by
    intro a b
    constructor
    · rintro ⟨i, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have := (dart_of_count hD i).1; rwa [h1, h2] at this
      · have := (dart_of_count hD i).1; rw [h1, h2] at this; exact (R185.supp_symm r b a).mp this
    · intro h
      rcases dart_of_supp hC h with h' | h'
      · obtain ⟨i, h1, h2⟩ := exists_of_dart hD h'
        exact ⟨i, hD.1 i, Or.inl ⟨h1, h2⟩⟩
      · obtain ⟨i, h1, h2⟩ := exists_of_dart hD h'
        exact ⟨i, hD.1 i, Or.inr ⟨h1, h2⟩⟩
  have hreg : N.RegionAdj s = N.RegionAdj r := by
    funext f g
    simp only [Net.RegionAdj, hsupp]
  have hCs : R203.ContourData N s F :=
    ⟨hC.1, hC.2.1, fun e => (hC.2.2.1 e).trans (congrFun hchain e).symm,
      by rw [hreg]; exact hC.2.2.2.1, fun a b h => hC.2.2.2.2 a b ((hsupp a b).mp h)⟩
  -- the length
  have hlen : Net.rowLen s ≤ Net.rowLen r := by
    rw [← R196.count_total s]
    refine le_trans ?_ (R204.contour_dart_bound r F hr hC.2.2.1)
    apply Finset.sum_le_sum; intro a _; apply Finset.sum_le_sum; intro b _
    by_cases hab : a ≠ b
    · rw [if_pos hab, hD.2 a b]
      by_cases h : Net.SuppEdge r a b ∧ N.faceOf b a ∉ F
      · have h' : ContourDart N r F a b := h
        rw [if_pos h', if_pos h]
      · have h' : ¬ ContourDart N r F a b := h
        rw [if_neg h', if_neg h]
    · rw [if_neg hab]; exact Nat.zero_le _
  exact ⟨hrow, hchain, himage, hsupp, hCs, hlen,
    fun hb => R196.balanced_of_chain_image r s hrow hchain himage hb⟩

/-- A balanced row has a moving slot. -/
theorem exists_move_of_balanced {N : Net n} {c : ℕ} {r : Fin c → Fin n} (hb : N.Balanced r) :
    ∃ i, r i ≠ r (next i) := by
  have h2 := R180.balanced_two_le_rowLen hb
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by unfold Net.rowLen at h2; omega :
    0 < (Finset.univ.filter fun i => r i ≠ r (next i)).card)
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- Lemma 8, topological part (Sol, PLAN204 lemma 8; checked on paper by Opus in round
205). For a balanced pause-free row `r` with `ContourData N r F`, the complex `K` (support of `r`, closed faces of `F`)
is connected with connected complement, so the boundary of a regular neighbourhood of `K` is one circle: some row `s`
lists the darts of `K` once each in the successor order `contourSucc` (`ActualContour`). -/
def ContourOrbit (N : Net n) : Prop :=
  N.SixNet → ∀ {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)), N.Balanced r → (∀ i, r i ≠ r (next i)) →
    R203.ContourData N r F → ∃ (d : ℕ) (s : Fin d → Fin n), ActualContour N r F s

/-- Lemma 9, fact (f) for actual contours (Sol, PLAN204 lemma 9; the 21 November report
section 3, Sol's write-out checked by Opus and GLM in round 204). An actual contour `s` of `K`, for a balanced
pause-free row `r` with `ContourData N r F`, has two same-slot contractions: one recording each face of `F` once with
sign `+1` and no other face, one recording each face off `F` once with sign `-1` and no face of `F`. -/
def ActualContourPeel (N : Net n) : Prop :=
  N.SixNet → ∀ {c d : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)) (s : Fin d → Fin n), N.Balanced r →
    (∀ i, r i ≠ r (next i)) → R203.ContourData N r F → ActualContour N r F s →
    (∃ a, R188.Peels N F s a) ∧ ∃ b ys, GPath N s (fun _ => b) ys ∧ ∀ f ∈ N.faces,
      sgn f ys = (if f ∈ F then 0 else -1) ∧ cov f ys = (if f ∈ F then 0 else 1)

/-- Lemmas 8 and 9 give the scalar form of (f) used by the chain (`R203.ContourPeel`): the actual contour is no longer
than `r` (`dartCounts_facts`), and its two contractions glue (`R180.glue_peeling_paths`). -/
theorem contourPeel_of_actual {N : Net n} (hO : ContourOrbit N) (hP : ActualContourPeel N) :
    R203.ContourPeel N := by
  intro h6 c r F hb hm hC
  obtain ⟨d, s, hA⟩ := hO h6 r F hb hm hC
  obtain ⟨-, -, -, -, -, hlen, -⟩ := dartCounts_facts hb.1 (exists_move_of_balanced hb) hC hA.1
  obtain ⟨⟨a, xs, hxs, hx⟩, b, ys, hys, hy⟩ := hP h6 r F s hb hm hC hA
  obtain ⟨S, hS⟩ := R180.glue_peeling_paths hxs hys
    (Or.inr fun f hf => by rw [(hx f hf).1, (hy f hf).1]; split_ifs <;> norm_num)
    (fun f hf => by rw [(hx f hf).2, (hy f hf).2]; split_ifs <;> rfl)
  have hd : Net.rowLen s = d := by simp [Net.rowLen, hA.1.1]
  calc cFF N ≤ (d : ℕ∞) := iInf₂_le d ⟨S, hS⟩
    _ ≤ (Net.rowLen r : ℕ∞) := by exact_mod_cast (hd ▸ hlen)

/-- Lemma 0 with lemmas 7, 8 and 9 as targets: route (i) to a contour row (`R203.RouteContour`, lemmas 1 to 7), its
actual contour (`ContourOrbit`, lemma 8) and fact (f) for actual contours (`ActualContourPeel`, lemma 9) give the
upper bound of the 6-net theorem. -/
theorem sixNetUpper_of_actual {N : Net n} (hR : R203.RouteContour N) (hO : ContourOrbit N)
    (hP : ActualContourPeel N) : SixNetUpper N :=
  R203.sixNetUpper_of_route hR (R203.contourPeelShortest_of_contourPeel (contourPeel_of_actual hO hP))

/-! ### Reversing the slots of a grid path -/

theorem next_rev_next {c : ℕ} (j : Fin c) : next (Fin.rev (next j)) = Fin.rev j := by
  apply Fin.ext
  have hj := j.isLt
  simp only [next, Fin.val_rev]
  by_cases h : j.val + 1 < c
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h' : j.val + 1 = c := by omega
    rw [h', Nat.mod_self, show c - (0 + 1) + 1 = c by omega, Nat.mod_self]
    omega

theorem pair_neg {f : Tri n} {x y x' y' : Tri n} (hx : faceMatch x' f = -faceMatch x f)
    (hy : faceMatch y' f = -faceMatch y f) :
    sgn f [x', y'] = -sgn f [x, y] ∧ cov f [x', y'] = cov f [x, y] := by
  constructor
  · simp only [sgn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hx, hy]; ring
  · simp only [cov, List.filter_cons, List.filter_nil, hx, hy, ne_eq, neg_eq_zero]
    split_ifs <;> rfl

/-- Reading a square with its slots reversed (corners `B A D' C`, the other diagonal) reverses the orientation of both
of its triangles: on every face of the net the signed count changes sign and the cover count is kept. -/
theorem square_rev {N : Net n} (A B C D : Fin n) (d : Bool) {f : Tri n} (hf : f ∈ N.faces) :
    sgn f (squareTriangles B A D C (!d)) = -sgn f (squareTriangles A B C D d) ∧
      cov f (squareTriangles B A D C (!d)) = cov f (squareTriangles A B C D d) := by
  have sw1 : ∀ x y z : Fin n, faceMatch (y, x, z) f = -faceMatch (x, y, z) f := fun x y z => by
    rw [faceMatch_rot z y x, faceMatch_rev hf]
  have sw2 : ∀ x y z : Fin n, faceMatch (x, z, y) f = -faceMatch (x, y, z) f := fun x y z => by
    rw [faceMatch_rev hf (x := y) (y := z) (z := x), faceMatch_rot x y z]
  cases d
  · exact pair_neg (sw1 A B C) (sw2 A C D)
  · exact pair_neg (sw1 A B D) (sw2 B C D)

theorem square_rev_spans {N : Net n} (A B C D : Fin n) (d : Bool)
    (h : ∀ x ∈ squareTriangles A B C D d, N.Spans x.1 x.2.1 x.2.2) :
    ∀ x ∈ squareTriangles B A D C (!d), N.Spans x.1 x.2.1 x.2.2 := by
  have s1 : ∀ x y z : Fin n, N.Spans x y z → N.Spans y x z := fun x y z h => spans_rot (spans_rev h)
  have s2 : ∀ x y z : Fin n, N.Spans x y z → N.Spans x z y := fun x y z h => spans_rev (spans_rot h)
  cases d
  · have h1 := h (A, B, C) (by simp [squareTriangles])
    have h2 := h (A, C, D) (by simp [squareTriangles])
    intro x hx
    simp only [squareTriangles, Bool.not_false, if_true, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact s1 _ _ _ h1
    · exact s2 _ _ _ h2
  · have h1 := h (A, B, D) (by simp [squareTriangles])
    have h2 := h (B, C, D) (by simp [squareTriangles])
    intro x hx
    simp only [squareTriangles, Bool.not_true, Bool.false_eq_true, if_false, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl
    · exact s1 _ _ _ h1
    · exact s2 _ _ _ h2

theorem isRow_rev {N : Net n} {c : ℕ} {R : Fin c → Fin n} (h : N.IsRow R) : N.IsRow (R ∘ Fin.rev) := by
  intro j
  have := h (Fin.rev (next j))
  rw [next_rev_next] at this
  exact near_symm this

theorem bij_rev_next {c : ℕ} : Function.Bijective (fun j : Fin c => Fin.rev (next j)) := by
  have hi : Function.Injective (fun j : Fin c => Fin.rev (next j)) :=
    fun a b h => EdgeSweep.scJ_next_inj (Fin.rev_injective h)
  exact ⟨hi, Finite.surjective_of_injective hi⟩

/-- One grid step read with its slots reversed is a grid step (diagonals exchanged), whose recorded triangles have
the opposite signed counts and the same cover counts on every face of the net. -/
theorem gstep_rev {N : Net n} {c : ℕ} {R W : Fin c → Fin n} {dg : Fin c → Bool} (h : GStep N R W dg) :
    GStep N (R ∘ Fin.rev) (W ∘ Fin.rev) (fun j => !dg (Fin.rev (next j))) ∧
      ∀ f ∈ N.faces, sgn f (stepTris (R ∘ Fin.rev) (W ∘ Fin.rev) (fun j => !dg (Fin.rev (next j)))) =
          -sgn f (stepTris R W dg) ∧
        cov f (stepTris (R ∘ Fin.rev) (W ∘ Fin.rev) (fun j => !dg (Fin.rev (next j)))) =
          cov f (stepTris R W dg) := by
  have hsq : ∀ j : Fin c, squareTriangles ((R ∘ Fin.rev) j) ((R ∘ Fin.rev) (next j)) ((W ∘ Fin.rev) (next j))
      ((W ∘ Fin.rev) j) (!dg (Fin.rev (next j))) =
      squareTriangles (R (next (Fin.rev (next j)))) (R (Fin.rev (next j))) (W (Fin.rev (next j)))
        (W (next (Fin.rev (next j)))) (!dg (Fin.rev (next j))) := by
    intro j
    simp only [Function.comp_apply, next_rev_next]
  refine ⟨⟨isRow_rev h.1, isRow_rev h.2.1, fun j => h.2.2.1 _, fun x hx => ?_⟩, fun f hf => ?_⟩
  · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hx
    rw [hsq j] at hj
    refine square_rev_spans _ _ _ _ _ (fun y hy => h.2.2.2 y ?_) x hj
    exact List.mem_flatMap.mpr ⟨_, List.mem_finRange _, hy⟩
  · unfold stepTris
    rw [sgn_flatMap, sgn_flatMap, cov_flatMap, cov_flatMap, ← Fin.sum_univ_def, ← Fin.sum_univ_def,
      ← Fin.sum_univ_def, ← Fin.sum_univ_def]
    simp only [hsq]
    have e1 := bij_rev_next.sum_comp (fun i : Fin c =>
      sgn f (squareTriangles (R i) (R (next i)) (W (next i)) (W i) (dg i)))
    have e2 := bij_rev_next.sum_comp (fun i : Fin c =>
      cov f (squareTriangles (R i) (R (next i)) (W (next i)) (W i) (dg i)))
    simp only at e1 e2
    constructor
    · rw [← e1, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => (square_rev _ _ _ _ _ hf).1
    · rw [← e2]
      exact Finset.sum_congr rfl fun j _ => (square_rev _ _ _ _ _ hf).2

/-- A grid path read with its slots reversed is a grid path with opposite signed counts and the same cover counts. -/
theorem gpath_rev {N : Net n} {c : ℕ} {R R' : Fin c → Fin n} {xs : List (Tri n)} (h : GPath N R R' xs) :
    ∃ ys, GPath N (R ∘ Fin.rev) (R' ∘ Fin.rev) ys ∧
      ∀ f ∈ N.faces, sgn f ys = -sgn f xs ∧ cov f ys = cov f xs := by
  induction h with
  | refl R hR => exact ⟨[], .refl _ (isRow_rev hR), fun f _ => by simp [sgn, cov]⟩
  | cons R R' R'' d xs hs _ ih =>
    obtain ⟨ys, hys, hy⟩ := ih
    obtain ⟨hs', hc⟩ := gstep_rev hs
    refine ⟨_, .cons _ _ _ _ _ hs' hys, fun f hf => ?_⟩
    rw [sgn_append, cov_append, sgn_append, cov_append, (hc f hf).1, (hc f hf).2, (hy f hf).1, (hy f hf).2]
    exact ⟨by ring, rfl⟩

/-- A positive peel of the face set `G` from the slot-reversed row `R ∘ Fin.rev` gives a contraction of `R` itself
recording each face of `G` once with sign `-1` and no other face: the negative half of (f) is a positive peel of the
other side, read backwards. -/
theorem negative_of_reversed_peel {N : Net n} {c : ℕ} {G : Finset (Tri n)} {R : Fin c → Fin n} {a : Fin n}
    (h : R188.Peels N G (R ∘ Fin.rev) a) :
    ∃ ys, GPath N R (fun _ => a) ys ∧ ∀ f ∈ N.faces,
      sgn f ys = (if f ∈ G then -1 else 0) ∧ cov f ys = (if f ∈ G then 1 else 0) := by
  obtain ⟨xs, hp, hx⟩ := h
  obtain ⟨ys, hys, hy⟩ := gpath_rev hp
  have e : (R ∘ Fin.rev) ∘ Fin.rev = R := funext fun i => by simp
  rw [e] at hys
  refine ⟨ys, hys, fun f hf => ?_⟩
  rw [(hy f hf).1, (hy f hf).2, (hx f hf).1, (hx f hf).2]
  split_ifs <;> simp

/-- Lemma 9 with both sides as positive peels. The face set `F` on the left of an actual
contour `s` peels positively from `s`; the faces off `F`, on the left of `s` read backwards, peel positively from
`s ∘ Fin.rev`. -/
def LeftPeels (N : Net n) : Prop :=
  N.SixNet → ∀ {c d : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)) (s : Fin d → Fin n), N.Balanced r →
    (∀ i, r i ≠ r (next i)) → R203.ContourData N r F → ActualContour N r F s →
    (∃ a, R188.Peels N F s a) ∧ ∃ b, R188.Peels N (N.faces.toFinset \ F) (s ∘ Fin.rev) b

/-- The two positive peels give lemma 9 as stated (`ActualContourPeel`). -/
theorem actualContourPeel_of_leftPeels {N : Net n} (h : LeftPeels N) : ActualContourPeel N := by
  intro h6 c d r F s hb hm hC hA
  obtain ⟨hin, b, hout⟩ := h h6 r F s hb hm hC hA
  obtain ⟨ys, hys, hy⟩ := negative_of_reversed_peel hout
  refine ⟨hin, b, ys, hys, fun f hf => ?_⟩
  have hmem : f ∈ N.faces.toFinset \ F ↔ f ∉ F := by simp [hf]
  rw [(hy f hf).1, (hy f hf).2]
  by_cases hF : f ∈ F
  · have : f ∉ N.faces.toFinset \ F := fun h' => (hmem.mp h') hF
    simp [hF, this]
  · have : f ∈ N.faces.toFinset \ F := hmem.mpr hF
    simp [hF, this]

end Chambers.R205
