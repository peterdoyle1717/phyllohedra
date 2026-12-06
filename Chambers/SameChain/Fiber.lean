import Chambers.SameChain.Domain

namespace Chambers

variable {n : ℕ}

namespace EdgeSweep

variable {N : Net n} {c : ℕ} (S : EdgeSweep N c)

open Matrix

/-- Old labels; the poles take slot 0 of the end rows. -/
def lab (x : DV S.T c) : Fin n :=
  match x with
  | .grid t i => S.row t i
  | .lo => if h : 0 < c then S.row 0 ⟨0, h⟩ else N.v0
  | .hi => if h : 0 < c then S.row (Fin.last _) ⟨0, h⟩ else N.v0

/-- The old labels of the corners of a triangle, in order. -/
def labTri (τ : DT S.T c) : Tri n := let v := (S.cell τ).1; (S.lab v.1, S.lab v.2.1, S.lab v.2.2)

/-- A triangle is a copy when its three old labels are distinct. -/
def isCopy (τ : DT S.T c) : Bool := let x := S.labTri τ; x.1 ≠ x.2.1 && x.2.1 ≠ x.2.2 && x.2.2 ≠ x.1

/-- The old labels of the ends of `e` are `a` and `b`, in either order. -/
def onEdge (a b : Fin n) (e : DE S.T c) : Bool :=
  let p := (S.lab (S.ends e).1, S.lab (S.ends e).2)
  (p.1 = a && p.2 = b) || (p.1 = b && p.2 = a)

/-- The first triangle of `allDT` whose old labels match `f` (nonzero `faceMatch`), or `none`. Under `FoldFree`,
C3 shows that a face of the Net matches exactly one triangle, in a square, with sign `sigma`. -/
def copy? (f : Tri n) : Option (DT S.T c) := S.allDT.find? fun τ => faceMatch (S.labTri τ) f ≠ 0

/-- The triangles having `e` as a side. -/
def trisAt (e : DE S.T c) : List (DT S.T c) := S.allDT.filter fun τ => e ∈ S.sides τ

/-- One step along the fiber over the midpoint of `{a, b}`: across `e` out of `τ`, then out of the far triangle by
its other `{a, b}` side; `none` at a copy. -/
def nextNode (a b : Fin n) (e : DE S.T c) (τ : DT S.T c) : Option (DE S.T c × DT S.T c) :=
  match (S.trisAt e).find? (· ≠ τ) with
  | none => none
  | some τ' =>
    if S.isCopy τ' then none
    else ((S.sides τ').find? fun e' => e' ≠ e && S.onEdge a b e').map fun e' => (e', τ')

/-- The fiber from the node `e`, entered from the triangle `τ`: `e`, then `nextNode` repeatedly, for at most the
given number of further steps. -/
def follow (a b : Fin n) : ℕ → DE S.T c → DT S.T c → List (DE S.T c)
  | 0, e, _ => [e]
  | k + 1, e, τ =>
    match S.nextNode a b e τ with
    | none => [e]
    | some (e', τ') => e :: follow a b k e' τ'

/-- From the `{a, b}` side of the triangle `copy? (faceOf a b)`, `follow` for at most `allDE.length` further
steps; `[]` if either search fails. Under `FoldFree`, D1 shows that for an edge of the Net this is the kept
interval: a path of edges labelled `{a, b}` from a side of the copy of `faceOf a b` to a side of the copy of
`faceOf b a`. -/
def fiberPath (a b : Fin n) : List (DE S.T c) :=
  match S.copy? (N.faceOf a b) with
  | none => []
  | some τ =>
    match (S.sides τ).find? (S.onEdge a b) with
    | none => []
    | some e => S.follow a b S.allDE.length e τ

/-- An edge is kept when it is a node of the kept interval of some edge of the Net. -/
def kept (e : DE S.T c) : Bool := N.uedges.any fun ab => decide (e ∈ S.fiberPath ab.1 ab.2)

/-- The signed count of the first face of the Net, `1` if it has none. Under `FoldFree`, C2 shows it is the sign
of the movie (`FoldFreeSign`). -/
def sigma : ℤ := match N.faces with
  | [] => 1
  | f :: _ => S.signedCount f

/-- C1: the old-label triangles of the two triangles of the square at strip `t`, slot `i` (`false`, then `true`) are
the two triangles of `S.square t i`, in that order. -/
theorem labTri_square (t : Fin S.T) (i : Fin c) :
    [S.labTri (.sq t i false), S.labTri (.sq t i true)] = S.square t i := by
  rcases hd : S.diag t i with _ | _ <;> simp [labTri, cell, square, squareTriangles, lab, hd]

/-- C2: a fold-free sweepout is fold-free with the sign `S.sigma`. -/
theorem sigma_spec (hS : S.FoldFree) : S.FoldFreeSign S.sigma := by
  refine ⟨hS, fun g hg => ?_⟩
  obtain ⟨f, rest, hfr⟩ := List.exists_cons_of_ne_nil N.faces_ne_nil
  have hf : f ∈ N.faces := by rw [hfr]; exact List.mem_cons_self
  have hsig : S.sigma = S.signedCount f := by simp only [sigma, hfr]
  rw [hsig]
  rcases hS.1.2 with h | h <;> rw [h g hg, h f hf]

/-- The triangles of the movie are the old labels of the square triangles of `X`, in the order of `allDT`. -/
theorem scE_triangles_eq :
    S.triangles = ((List.finRange S.T).flatMap fun t => (List.finRange c).flatMap fun i =>
      [DT.sq t i false, DT.sq t i true]).map S.labTri := by
  simp only [triangles, List.map_flatMap, List.map_cons, List.map_nil, labTri_square]

/-- Every triangle of `X` is listed in `allDT`. -/
theorem scE_mem_allDT (τ : DT S.T c) : τ ∈ S.allDT := by
  unfold allDT
  cases τ with
  | sq t i h =>
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, List.mem_finRange t,
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩⟩)
    cases h <;> simp
  | lo i => exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩)
  | hi i => exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩)

/-- A triangle whose first two corners are equal matches no face of the Net. -/
theorem scE_faceMatch_of_fst_eq {x f : Tri n} (hf : f ∈ N.faces) (h : x.1 = x.2.1) : faceMatch x f = 0 := by
  obtain ⟨a, b, d⟩ := x
  exact faceMatch_eq_zero_of_degenerate (N.distinct f hf) (Or.inl h)

/-- On a valid movie each cap triangle has the same old label at its first two corners: the end rows are
constant. -/
theorem scE_cap_degenerate (hV : S.ValidFamily) (i : Fin c) :
    (S.labTri (.lo i)).1 = (S.labTri (.lo i)).2.1 ∧ (S.labTri (.hi i)).1 = (S.labTri (.hi i)).2.1 := by
  have hc : 0 < c := Nat.zero_lt_of_lt i.isLt
  constructor
  · show (if h : 0 < c then S.row 0 ⟨0, h⟩ else N.v0) = S.row 0 (next i)
    rw [dif_pos hc]
    exact hV.2.1 _ _
  · show (if h : 0 < c then S.row (Fin.last _) ⟨0, h⟩ else N.v0) = S.row (Fin.last _) i
    rw [dif_pos hc]
    exact hV.2.2.1 _ _

/-- On a valid movie no cap triangle matches a face of the Net. -/
theorem scE_cap_faceMatch (hV : S.ValidFamily) {f : Tri n} (hf : f ∈ N.faces) (i : Fin c) :
    faceMatch (S.labTri (.lo i)) f = 0 ∧ faceMatch (S.labTri (.hi i)) f = 0 :=
  ⟨scE_faceMatch_of_fst_eq hf (S.scE_cap_degenerate hV i).1,
    scE_faceMatch_of_fst_eq hf (S.scE_cap_degenerate hV i).2⟩

/-- If the entries of `l` with nonzero value under `g` form the list `[a]`, the sum of `g` over `l` is `g a`. -/
theorem scE_sum_map_of_filter_eq {α : Type*} {l : List α} {g : α → ℤ} {a : α}
    (h : l.filter (fun x => decide (g x ≠ 0)) = [a]) : (l.map g).sum = g a := by
  have key : ∀ l : List α, (l.map g).sum = ((l.filter fun x => decide (g x ≠ 0)).map g).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih =>
      by_cases hb : g b = 0
      · simp [hb, ih]
      · simp [hb, ih]
  rw [key l, h]
  simp

/-- C3 (Opus `copy_spec` = Sol `copies`). -/
theorem copy_spec (hS : S.FoldFree) {f : Tri n} (hf : f ∈ N.faces) :
    ∃ t i h, S.copy? f = some (.sq t i h) ∧ faceMatch (S.labTri (.sq t i h)) f = S.sigma ∧
      ∀ τ, faceMatch (S.labTri τ) f ≠ 0 → τ = .sq t i h := by
  obtain ⟨sqL, capL, hall, htri, hcap⟩ : ∃ sqL capL : List (DT S.T c), S.allDT = sqL ++ capL ∧
      S.triangles = sqL.map S.labTri ∧ ∀ τ ∈ capL, faceMatch (S.labTri τ) f = 0 := by
    refine ⟨_, _, rfl, S.scE_triangles_eq, ?_⟩
    intro τ hτ
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
      or_false] at hτ
    obtain ⟨i, rfl | rfl⟩ := hτ
    · exact (S.scE_cap_faceMatch hS.1.1 hf i).1
    · exact (S.scE_cap_faceMatch hS.1.1 hf i).2
  have hcover : (S.triangles.filter fun x => decide (faceMatch x f ≠ 0)).length = 1 := hS.2 f hf
  rw [htri, List.filter_map, List.length_map, List.length_eq_one_iff] at hcover
  obtain ⟨τ0, hτ0⟩ := hcover
  have hcapF : capL.filter (fun τ => decide (faceMatch (S.labTri τ) f ≠ 0)) = [] :=
    List.filter_eq_nil_iff.mpr fun τ hτ => by simp [hcap τ hτ]
  have hfilt : S.allDT.filter (fun τ => decide (faceMatch (S.labTri τ) f ≠ 0)) = [τ0] := by
    rw [hall, List.filter_append, hcapF, List.append_nil]
    exact hτ0
  have huniq : ∀ τ, faceMatch (S.labTri τ) f ≠ 0 → τ = τ0 := by
    intro τ hτ
    have hm : τ ∈ S.allDT.filter (fun τ => decide (faceMatch (S.labTri τ) f ≠ 0)) :=
      List.mem_filter.mpr ⟨S.scE_mem_allDT τ, decide_eq_true hτ⟩
    rw [hfilt] at hm
    exact List.mem_singleton.mp hm
  have hτ0m : faceMatch (S.labTri τ0) f ≠ 0 := by
    have hm : τ0 ∈ S.allDT.filter (fun τ => decide (faceMatch (S.labTri τ) f ≠ 0)) := by
      rw [hfilt]
      exact List.mem_singleton_self _
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  obtain ⟨t, i, h, rfl⟩ : ∃ t i h, τ0 = DT.sq t i h := by
    cases τ0 with
    | sq t i h => exact ⟨t, i, h, rfl⟩
    | lo i => exact absurd (S.scE_cap_faceMatch hS.1.1 hf i).1 hτ0m
    | hi i => exact absurd (S.scE_cap_faceMatch hS.1.1 hf i).2 hτ0m
  refine ⟨t, i, h, ?_, ?_, huniq⟩
  · have h1 := congrArg List.head? hfilt
    rw [List.head?_filter] at h1
    exact h1
  · calc faceMatch (S.labTri (.sq t i h)) f
        = (sqL.map fun τ => faceMatch (S.labTri τ) f).sum :=
          (scE_sum_map_of_filter_eq (g := fun τ => faceMatch (S.labTri τ) f) hτ0).symm
      _ = S.signedCount f := by simp only [signedCount, htri, List.map_map, Function.comp_def]
      _ = S.sigma := (S.sigma_spec hS).2 f hf

/-- A triangle matching a face of the Net has three distinct corners. -/
theorem scE_distinct_of_faceMatch {x f : Tri n} (hf : f ∈ N.faces) (h : faceMatch x f ≠ 0) :
    x.1 ≠ x.2.1 ∧ x.2.1 ≠ x.2.2 ∧ x.2.2 ≠ x.1 := by
  obtain ⟨a, b, d⟩ := x
  exact ⟨fun e => h (faceMatch_eq_zero_of_degenerate (N.distinct f hf) (Or.inl e)),
    fun e => h (faceMatch_eq_zero_of_degenerate (N.distinct f hf) (Or.inr (Or.inl e))),
    fun e => h (faceMatch_eq_zero_of_degenerate (N.distinct f hf) (Or.inr (Or.inr e)))⟩

/-- The old labels of a square triangle form one of the triangles of the movie. -/
theorem scE_labTri_mem_triangles (t : Fin S.T) (i : Fin c) (h : Bool) :
    S.labTri (.sq t i h) ∈ S.triangles := by
  unfold triangles
  refine List.mem_flatMap.mpr ⟨t, List.mem_finRange t, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩⟩
  show S.labTri (.sq t i h) ∈ S.square t i
  rw [← S.labTri_square t i]
  cases h <;> simp

/-- C4: a triangle `τ` of the domain is a copy (`isCopy τ = true`) exactly when it is `copy? f` for some face `f` of
the net. -/
theorem isCopy_iff (hS : S.FoldFree) (τ : DT S.T c) :
    S.isCopy τ = true ↔ ∃ f ∈ N.faces, S.copy? f = some τ := by
  constructor
  · intro hc
    have hd : (S.labTri τ).1 ≠ (S.labTri τ).2.1 ∧ (S.labTri τ).2.1 ≠ (S.labTri τ).2.2 ∧
        (S.labTri τ).2.2 ≠ (S.labTri τ).1 := by
      simpa [isCopy, and_assoc] using hc
    obtain ⟨t, i, h, rfl⟩ : ∃ t i h, τ = DT.sq t i h := by
      cases τ with
      | sq t i h => exact ⟨t, i, h, rfl⟩
      | lo i => exact absurd (S.scE_cap_degenerate hS.1.1 i).1 hd.1
      | hi i => exact absurd (S.scE_cap_degenerate hS.1.1 i).2 hd.1
    obtain ⟨f, hf, hfm⟩ : ∃ f ∈ N.faces, faceMatch (S.labTri (.sq t i h)) f ≠ 0 := by
      rcases hS.1.1.2.2.2.2 _ (S.scE_labTri_mem_triangles t i h) with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | h1
      · exact absurd h1 hd.1
      · exact absurd h1 hd.2.1
      · exact absurd h1 hd.2.2
      · exact h1
    obtain ⟨t', i', h', hcopy, -, huniq⟩ := S.copy_spec hS hf
    exact ⟨f, hf, by rw [hcopy, huniq _ hfm]⟩
  · rintro ⟨f, hf, hcopy⟩
    unfold copy? at hcopy
    have h0 := List.find?_some hcopy
    have hfm : faceMatch (S.labTri τ) f ≠ 0 := of_decide_eq_true h0
    simpa [isCopy, and_assoc] using scE_distinct_of_faceMatch hf hfm

theorem scF_mem_allDT (τ : DT S.T c) : τ ∈ S.allDT := by
  rcases τ with ⟨t, i, h⟩ | i | i
  · cases h <;> simp [allDT]
  · simp [allDT]
  · simp [allDT]

theorem scF_mem_allDE (e : DE S.T c) : e ∈ S.allDE := by
  rcases e with ⟨t, i⟩ | ⟨t, i⟩ | ⟨t, i⟩ | i | i <;> simp [allDE]

theorem scF_next_ne (hc : 2 ≤ c) (i : Fin c) : next i ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  simp only [next] at h'
  rcases Nat.lt_or_ge (i.val + 1) c with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h'
    omega
  · rw [show i.val + 1 = c by omega, Nat.mod_self] at h'
    omega

theorem scF_sides_nodup (hc : 2 ≤ c) (τ : DT S.T c) : (S.sides τ).Nodup := by
  rcases τ with ⟨t, i, h⟩ | i | i
  · simp only [sides, cell]
    split <;> simp
  · have := scF_next_ne hc i
    simp [sides, cell, this]
  · have := scF_next_ne hc i
    simp [sides, cell, Ne.symm this]

theorem scF_two_tris (hc : 2 ≤ c) (e : DE S.T c) :
    ∃ τ₁ τ₂ : DT S.T c, τ₁ ≠ τ₂ ∧ ∀ τ, e ∈ S.sides τ ↔ (τ = τ₁ ∨ τ = τ₂) := by
  have h := (S.cx_sphere hc).two_faces e
  obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp h
  refine ⟨x, y, hxy, fun τ => ?_⟩
  have := Finset.ext_iff.mp hs τ
  simpa [cx] using this

theorem scF_tri_cases (hc : 2 ≤ c) {e : DE S.T c} {τ τ' τ'' : DT S.T c}
    (h : e ∈ S.sides τ) (h' : e ∈ S.sides τ') (h'' : e ∈ S.sides τ'') (hne : τ' ≠ τ) :
    τ'' = τ ∨ τ'' = τ' := by
  obtain ⟨x, y, hxy, hiff⟩ := S.scF_two_tris hc e
  rcases (hiff τ).mp h with rfl | rfl <;> rcases (hiff τ').mp h' with rfl | rfl <;>
    rcases (hiff τ'').mp h'' with rfl | rfl <;> simp_all

theorem scF_other_tri (hc : 2 ≤ c) {e : DE S.T c} {τ : DT S.T c} (h : e ∈ S.sides τ) :
    ∃ τ', τ' ≠ τ ∧ e ∈ S.sides τ' := by
  obtain ⟨x, y, hxy, hiff⟩ := S.scF_two_tris hc e
  rcases (hiff τ).mp h with rfl | rfl
  · exact ⟨y, Ne.symm hxy, (hiff y).mpr (Or.inr rfl)⟩
  · exact ⟨x, hxy, (hiff x).mpr (Or.inl rfl)⟩


theorem scF_onEdge_iff {a b : Fin n} {e : DE S.T c} :
    S.onEdge a b e = true ↔ ((S.lab (S.ends e).1 = a ∧ S.lab (S.ends e).2 = b) ∨
      (S.lab (S.ends e).1 = b ∧ S.lab (S.ends e).2 = a)) := by
  simp [onEdge]

theorem scF_side_act (τ : DT S.T c) (a b : Fin n) :
    (S.onEdge a b (S.cell τ).2.1 = true ↔ ((S.lab (S.cell τ).1.1 = a ∧ S.lab (S.cell τ).1.2.1 = b) ∨
      (S.lab (S.cell τ).1.1 = b ∧ S.lab (S.cell τ).1.2.1 = a))) ∧
    (S.onEdge a b (S.cell τ).2.2.1 = true ↔ ((S.lab (S.cell τ).1.2.1 = a ∧ S.lab (S.cell τ).1.2.2 = b) ∨
      (S.lab (S.cell τ).1.2.1 = b ∧ S.lab (S.cell τ).1.2.2 = a))) ∧
    (S.onEdge a b (S.cell τ).2.2.2 = true ↔ ((S.lab (S.cell τ).1.2.2 = a ∧ S.lab (S.cell τ).1.1 = b) ∨
      (S.lab (S.cell τ).1.2.2 = b ∧ S.lab (S.cell τ).1.1 = a))) := by
  obtain ⟨h0, h1, h2⟩ := S.ends_sides τ
  refine ⟨?_, ?_, ?_⟩
  · rcases h0 with h | h <;> simp only [scF_onEdge_iff, h]
    all_goals tauto
  · rcases h1 with h | h <;> simp only [scF_onEdge_iff, h]
    all_goals tauto
  · rcases h2 with h | h <;> simp only [scF_onEdge_iff, h]
    all_goals tauto

theorem scF_P_chain {u v w a b : Fin n} (hab : a ≠ b)
    (h0 : (u = a ∧ v = b) ∨ (u = b ∧ v = a)) (h1 : (v = a ∧ w = b) ∨ (v = b ∧ w = a)) : w = u := by
  rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h1 with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact absurd h.symm hab
  · rfl
  · rfl
  · exact absurd h hab

theorem scF_P_ne {u v a b : Fin n} (hab : a ≠ b) (h : (u = a ∧ v = b) ∨ (u = b ∧ v = a)) : u ≠ v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab
  · exact Ne.symm hab

theorem scF_active_two {a b : Fin n} (hab : a ≠ b) {τ : DT S.T c} {e e' e'' : DE S.T c}
    (he : e ∈ S.sides τ) (he' : e' ∈ S.sides τ) (he'' : e'' ∈ S.sides τ)
    (ha : S.onEdge a b e = true) (ha' : S.onEdge a b e' = true) (ha'' : S.onEdge a b e'' = true)
    (h1 : e' ≠ e) (h2 : e'' ≠ e) : e' = e'' := by
  obtain ⟨k0, k1, k2⟩ := S.scF_side_act τ a b
  simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at he he' he''
  rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl <;> rcases he'' with rfl | rfl | rfl <;>
    first
    | rfl
    | exact absurd rfl h1
    | exact absurd rfl h2
    | exact absurd (scF_P_chain hab (k0.mp (by assumption)) (k1.mp (by assumption)))
        (scF_P_ne hab (k2.mp (by assumption)))

theorem scF_copy_active_unique {a b : Fin n} (hab : a ≠ b) {τ : DT S.T c} (hτ : S.isCopy τ = true)
    {e e' : DE S.T c} (he : e ∈ S.sides τ) (he' : e' ∈ S.sides τ)
    (ha : S.onEdge a b e = true) (ha' : S.onEdge a b e' = true) : e = e' := by
  obtain ⟨k0, k1, k2⟩ := S.scF_side_act τ a b
  simp only [isCopy, labTri, Bool.and_eq_true, decide_eq_true_eq] at hτ
  obtain ⟨⟨hxy, hyz⟩, hzx⟩ := hτ
  simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at he he'
  rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl <;>
    first
    | rfl
    | exact absurd (scF_P_chain hab (k0.mp (by assumption)) (k1.mp (by assumption))) hzx
    | exact absurd (scF_P_chain hab (k1.mp (by assumption)) (k2.mp (by assumption))) hxy
    | exact absurd (scF_P_chain hab (k2.mp (by assumption)) (k0.mp (by assumption))) hyz


theorem scF_P_other {u v w a b : Fin n} (hab : a ≠ b) (h : (u = a ∧ v = b) ∨ (u = b ∧ v = a))
    (hnc : u = v ∨ v = w ∨ w = u) :
    ((v = a ∧ w = b) ∨ (v = b ∧ w = a)) ∨ ((w = a ∧ u = b) ∨ (w = b ∧ u = a)) := by
  have huv := scF_P_ne hab h
  rcases hnc with h' | rfl | rfl
  · exact absurd h' huv
  · right
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · left
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩

theorem scF_noncopy_other (hc : 2 ≤ c) {a b : Fin n} (hab : a ≠ b) {τ : DT S.T c}
    (hτ : S.isCopy τ = false) {e : DE S.T c} (he : e ∈ S.sides τ) (ha : S.onEdge a b e = true) :
    ∃ e' ∈ S.sides τ, e' ≠ e ∧ S.onEdge a b e' = true := by
  obtain ⟨k0, k1, k2⟩ := S.scF_side_act τ a b
  have hnd := S.scF_sides_nodup hc τ
  have h01 : (S.cell τ).2.1 ≠ (S.cell τ).2.2.1 := by
    intro h; simp only [sides] at hnd; simp [h] at hnd
  have h02 : (S.cell τ).2.1 ≠ (S.cell τ).2.2.2 := by
    intro h; simp only [sides] at hnd; simp [h] at hnd
  have h12 : (S.cell τ).2.2.1 ≠ (S.cell τ).2.2.2 := by
    intro h; simp only [sides] at hnd; simp [h] at hnd
  simp only [isCopy, labTri, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not] at hτ
  simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · rcases scF_P_other hab (k0.mp ha) (by tauto) with h | h
    · exact ⟨_, by simp [sides], Ne.symm h01, k1.mpr h⟩
    · exact ⟨_, by simp [sides], Ne.symm h02, k2.mpr h⟩
  · rcases scF_P_other hab (k1.mp ha) (by tauto) with h | h
    · exact ⟨_, by simp [sides], Ne.symm h12, k2.mpr h⟩
    · exact ⟨_, by simp [sides], h01, k0.mpr h⟩
  · rcases scF_P_other hab (k2.mp ha) (by tauto) with h | h
    · exact ⟨_, by simp [sides], h02, k0.mpr h⟩
    · exact ⟨_, by simp [sides], h12, k1.mpr h⟩

theorem scF_active_verts {a b : Fin n} {τ : DT S.T c} {e : DE S.T c} (he : e ∈ S.sides τ)
    (ha : S.onEdge a b e = true) : a ∈ (S.labTri τ).verts ∧ b ∈ (S.labTri τ).verts := by
  obtain ⟨k0, k1, k2⟩ := S.scF_side_act τ a b
  simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at he
  simp only [labTri, Tri.verts, Finset.mem_insert, Finset.mem_singleton]
  rcases he with rfl | rfl | rfl
  · rcases k0.mp ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  · rcases k1.mp ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  · rcases k2.mp ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

theorem scF_exists_active {a b : Fin n} (hab : a ≠ b) {τ : DT S.T c}
    (ha : a ∈ (S.labTri τ).verts) (hb : b ∈ (S.labTri τ).verts) :
    ∃ e ∈ S.sides τ, S.onEdge a b e = true := by
  obtain ⟨k0, k1, k2⟩ := S.scF_side_act τ a b
  simp only [labTri, Tri.verts, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
  · exact absurd (ha.trans hb.symm) hab
  · exact ⟨_, by simp [sides], k0.mpr (Or.inl ⟨ha.symm, hb.symm⟩)⟩
  · exact ⟨_, by simp [sides], k2.mpr (Or.inr ⟨hb.symm, ha.symm⟩)⟩
  · exact ⟨_, by simp [sides], k0.mpr (Or.inr ⟨hb.symm, ha.symm⟩)⟩
  · exact absurd (ha.trans hb.symm) hab
  · exact ⟨_, by simp [sides], k1.mpr (Or.inl ⟨ha.symm, hb.symm⟩)⟩
  · exact ⟨_, by simp [sides], k2.mpr (Or.inl ⟨ha.symm, hb.symm⟩)⟩
  · exact ⟨_, by simp [sides], k1.mpr (Or.inr ⟨hb.symm, ha.symm⟩)⟩
  · exact absurd (ha.trans hb.symm) hab

theorem scF_copy_ends_ne {τ : DT S.T c} (hτ : S.isCopy τ = true) {e : DE S.T c} (he : e ∈ S.sides τ) :
    S.lab (S.ends e).1 ≠ S.lab (S.ends e).2 := by
  obtain ⟨h0, h1, h2⟩ := S.ends_sides τ
  simp only [isCopy, labTri, Bool.and_eq_true, decide_eq_true_eq] at hτ
  obtain ⟨⟨hxy, hyz⟩, hzx⟩ := hτ
  simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · rcases h0 with h | h
    · rw [h]; exact hxy
    · rw [h]; exact Ne.symm hxy
  · rcases h1 with h | h
    · rw [h]; exact hyz
    · rw [h]; exact Ne.symm hyz
  · rcases h2 with h | h
    · rw [h]; exact hzx
    · rw [h]; exact Ne.symm hzx

theorem scF_copy?_match {f : Tri n} {τ : DT S.T c} (h : S.copy? f = some τ) :
    faceMatch (S.labTri τ) f ≠ 0 := by
  have := List.find?_some h
  simpa using this

theorem scF_copy_cases (hS : S.FoldFree) {a b : Fin n} (hab : a ≠ b) {τ : DT S.T c}
    (hτ : S.isCopy τ = true) {e : DE S.T c} (he : e ∈ S.sides τ) (ha : S.onEdge a b e = true) :
    S.copy? (N.faceOf a b) = some τ ∨ S.copy? (N.faceOf b a) = some τ := by
  obtain ⟨f, hf, hcf⟩ := (S.isCopy_iff hS τ).mp hτ
  have hv := Tri.verts_of_faceMatch (S.scF_copy?_match hcf)
  obtain ⟨ha', hb'⟩ := S.scF_active_verts he ha
  rw [hv] at ha' hb'
  rcases Tri.mem_dirEdges_or_swap ha' hb' hab with h | h
  · left; rw [N.faceOf_eq_of_mem hf h]; exact hcf
  · right; rw [N.faceOf_eq_of_mem hf h]; exact hcf

theorem scF_find_other (hc : 2 ≤ c) {e : DE S.T c} {τ : DT S.T c} (he : e ∈ S.sides τ) :
    ∃ τ', (S.trisAt e).find? (· ≠ τ) = some τ' ∧ τ' ≠ τ ∧ e ∈ S.sides τ' := by
  obtain ⟨τ₀, hne₀, he₀⟩ := S.scF_other_tri hc he
  cases hf : (S.trisAt e).find? (· ≠ τ) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (decide_eq_true hne₀)
      (hf τ₀ (List.mem_filter.mpr ⟨S.scF_mem_allDT τ₀, decide_eq_true he₀⟩))
  | some τ' =>
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    simp only [trisAt, List.mem_filter, decide_eq_true_eq] at h2
    exact ⟨τ', rfl, of_decide_eq_true h1, h2.2⟩

theorem scF_nextNode_some {a b : Fin n} {e e' : DE S.T c} {τ τ' : DT S.T c}
    (h : S.nextNode a b e τ = some (e', τ')) :
    τ' ≠ τ ∧ e ∈ S.sides τ' ∧ S.isCopy τ' = false ∧ e' ∈ S.sides τ' ∧ e' ≠ e ∧
      S.onEdge a b e' = true := by
  unfold nextNode at h
  split at h
  · exact absurd h (by simp)
  · rename_i τ'' hfind
    split at h
    · exact absurd h (by simp)
    · rename_i hcopy
      obtain ⟨e'', hfind', heq⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have h1 := List.find?_some hfind
      have h2 := List.mem_of_find?_eq_some hfind
      have h3 := List.find?_some hfind'
      have h4 := List.mem_of_find?_eq_some hfind'
      simp only [trisAt, List.mem_filter, decide_eq_true_eq] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
      exact ⟨of_decide_eq_true h1, h2.2, by simpa using hcopy, h4, h3.1, h3.2⟩

theorem scF_nextNode_none (hc : 2 ≤ c) {a b : Fin n} (hab : a ≠ b) {e : DE S.T c} {τ : DT S.T c}
    (he : e ∈ S.sides τ) (ha : S.onEdge a b e = true) (h : S.nextNode a b e τ = none) :
    ∃ τ', τ' ≠ τ ∧ e ∈ S.sides τ' ∧ S.isCopy τ' = true := by
  obtain ⟨τ', hf, hne, he'⟩ := S.scF_find_other hc he
  unfold nextNode at h
  rw [hf] at h
  by_cases hcp : S.isCopy τ' = true
  · exact ⟨τ', hne, he', hcp⟩
  · exfalso
    simp only [hcp, Bool.false_eq_true, if_false, Option.map_eq_none_iff, List.find?_eq_none] at h
    obtain ⟨e'', he'', hne'', ha''⟩ := S.scF_noncopy_other hc hab (by simpa using hcp) he' ha
    exact h e'' he'' (by simp [hne'', ha''])

theorem scF_follow_struct (a b : Fin n) : ∀ (F : ℕ) (e : DE S.T c) (τ : DT S.T c),
    ∃ (m : ℕ) (es : ℕ → DE S.T c) (ts : ℕ → DT S.T c), m ≤ F ∧ es 0 = e ∧ ts 0 = τ ∧
      S.follow a b F e τ = (List.range (m + 1)).map es ∧
      (∀ k < m, S.nextNode a b (es k) (ts k) = some (es (k + 1), ts (k + 1))) ∧
      (m = F ∨ S.nextNode a b (es m) (ts m) = none) := by
  intro F
  induction F with
  | zero =>
    intro e τ
    exact ⟨0, fun _ => e, fun _ => τ, le_refl 0, rfl, rfl, by simp [follow],
      fun k hk => absurd hk (Nat.not_lt_zero k), Or.inl rfl⟩
  | succ F ih =>
    intro e τ
    cases hnx : S.nextNode a b e τ with
    | none =>
      refine ⟨0, fun _ => e, fun _ => τ, Nat.zero_le _, rfl, rfl, ?_,
        fun k hk => absurd hk (Nat.not_lt_zero k), Or.inr hnx⟩
      simp [follow, hnx]
    | some p =>
      obtain ⟨e', τ'⟩ := p
      obtain ⟨m, es, ts, hm, he, hτ, hfol, hstep, hend⟩ := ih e' τ'
      refine ⟨m + 1, fun k => match k with | 0 => e | k + 1 => es k,
        fun k => match k with | 0 => τ | k + 1 => ts k, by omega, rfl, rfl, ?_, ?_, ?_⟩
      · simp only [follow, hnx]
        rw [hfol]
        conv_rhs => rw [List.range_succ_eq_map]
        rw [List.map_cons, List.map_map]
        rfl
      · intro k hk
        cases k with
        | zero =>
          show S.nextNode a b e τ = some (es 0, ts 0)
          rw [hnx, he, hτ]
        | succ k => exact hstep k (by omega)
      · rcases hend with h | h
        · left; omega
        · right; exact h

theorem scF_walk (hS : S.FoldFree) {a b : Fin n} (hab : (a, b) ∈ N.uedges) :
    ∃ (m : ℕ) (es : ℕ → DE S.T c) (ts : ℕ → DT S.T c) (τ₂ : DT S.T c),
      S.fiberPath a b = (List.range (m + 1)).map es ∧
      S.copy? (N.faceOf a b) = some (ts 0) ∧ S.copy? (N.faceOf b a) = some τ₂ ∧
      S.isCopy (ts 0) = true ∧ S.isCopy τ₂ = true ∧
      (∀ k ≤ m, es k ∈ S.sides (ts k) ∧ S.onEdge a b (es k) = true) ∧
      (∀ k < m, ts (k + 1) ≠ ts k ∧ es k ∈ S.sides (ts (k + 1)) ∧ S.isCopy (ts (k + 1)) = false ∧
        es (k + 1) ≠ es k) ∧
      es m ∈ S.sides τ₂ ∧ τ₂ ≠ ts m ∧
      (∀ j ≤ m, ∀ k ≤ m, es j = es k → j = k) := by
  obtain ⟨hc, -⟩ := S.bounds hS
  obtain ⟨hd, hlt⟩ := N.mem_uedges.mp hab
  have hne : a ≠ b := ne_of_lt hlt
  obtain ⟨hf₁, hab₁⟩ := N.faceOf_spec hd
  obtain ⟨hf₂, -⟩ := N.faceOf_spec (N.dirEdges_symm _ hd)
  obtain ⟨t₁, i₁, h₁, hc₁, -, -⟩ := S.copy_spec hS hf₁
  obtain ⟨t₂, i₂, h₂, hc₂, -, -⟩ := S.copy_spec hS hf₂
  have hcp₁ : S.isCopy (DT.sq t₁ i₁ h₁) = true := (S.isCopy_iff hS _).mpr ⟨_, hf₁, hc₁⟩
  have hcp₂ : S.isCopy (DT.sq t₂ i₂ h₂) = true := (S.isCopy_iff hS _).mpr ⟨_, hf₂, hc₂⟩
  have hv₁ := Tri.verts_of_faceMatch (S.scF_copy?_match hc₁)
  obtain ⟨e₀, he₀s, he₀a⟩ := S.scF_exists_active hne
    (by rw [hv₁]; exact (Tri.mem_verts_of_mem_dirEdges hab₁).1)
    (by rw [hv₁]; exact (Tri.mem_verts_of_mem_dirEdges hab₁).2)
  obtain ⟨e₁, hfe⟩ : ∃ e₁, (S.sides (DT.sq t₁ i₁ h₁)).find? (S.onEdge a b) = some e₁ := by
    cases hfe : (S.sides (DT.sq t₁ i₁ h₁)).find? (S.onEdge a b) with
    | none =>
      rw [List.find?_eq_none] at hfe
      exact absurd he₀a (hfe e₀ he₀s)
    | some e₁ => exact ⟨e₁, rfl⟩
  have he₁s := List.mem_of_find?_eq_some hfe
  have he₁a := List.find?_some hfe
  have hfp : S.fiberPath a b = S.follow a b S.allDE.length e₁ (DT.sq t₁ i₁ h₁) := by
    simp only [fiberPath, hc₁, hfe]
  obtain ⟨m, es, ts, -, hes0, hts0, hfol, hstep, hend⟩ :=
    S.scF_follow_struct a b S.allDE.length e₁ (DT.sq t₁ i₁ h₁)
  have hinv : ∀ k ≤ m, es k ∈ S.sides (ts k) ∧ S.onEdge a b (es k) = true := by
    intro k hk
    cases k with
    | zero => rw [hes0, hts0]; exact ⟨he₁s, he₁a⟩
    | succ k =>
      obtain ⟨-, -, -, h4, -, h6⟩ := S.scF_nextNode_some (hstep k (by omega))
      exact ⟨h4, h6⟩
  have hst : ∀ k < m, ts (k + 1) ≠ ts k ∧ es k ∈ S.sides (ts (k + 1)) ∧
      S.isCopy (ts (k + 1)) = false ∧ es (k + 1) ≠ es k := by
    intro k hk
    obtain ⟨h1, h2, h3, -, h5, -⟩ := S.scF_nextNode_some (hstep k hk)
    exact ⟨h1, h2, h3, h5⟩
  have hcp0 : S.isCopy (ts 0) = true := by rw [hts0]; exact hcp₁
  have hdist : ∀ k ≤ m, ∀ j < k, es j ≠ es k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hkm j hjk hjeq
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨hA1, hA2, hA3, hA5⟩ := hst k' (by omega)
      obtain ⟨hB1, hB2, -, hB5⟩ := hst j (by omega)
      have hj := hinv j (by omega)
      have hk := hinv (k' + 1) hkm
      have hk' := hinv k' (by omega)
      have hjk1 : es j ∈ S.sides (ts (k' + 1)) := by rw [hjeq]; exact hk.1
      rcases S.scF_tri_cases hc hj.1 hB2 hjk1 hB1 with htk | htk
      · cases j with
        | zero =>
          rw [htk, hcp0] at hA3
          exact absurd hA3 (by simp)
        | succ j' =>
          obtain ⟨-, hC2, -, hC5⟩ := hst j' (by omega)
          have hj' := hinv j' (by omega)
          have hmem : es k' ∈ S.sides (ts (j' + 1)) := by rw [← htk]; exact hA2
          have heq := S.scF_active_two hne hj.1 hC2 hmem hj.2 hj'.2 hk'.2 (Ne.symm hC5)
            (fun h => hA5 (hjeq.symm.trans h.symm))
          exact ih k' (by omega) (by omega) j' (by omega) heq
      · rcases Nat.lt_or_ge j k' with hjk' | hjk'
        · have hmem : es k' ∈ S.sides (ts (j + 1)) := by rw [← htk]; exact hA2
          have hj1 := hinv (j + 1) (by omega)
          have heq := S.scF_active_two hne hB2 hj1.1 hmem hj.2 hj1.2 hk'.2 hB5
            (fun h => hA5 (hjeq.symm.trans h.symm))
          rcases Nat.lt_or_ge (j + 1) k' with hlt' | hge'
          · exact ih k' (by omega) (by omega) (j + 1) hlt' heq
          · have h' : j + 1 = k' := by omega
            subst h'
            exact hA1 htk
        · have h' : j = k' := by omega
          subst h'
          exact hA5 hjeq.symm
  have hinj : ∀ j ≤ m, ∀ k ≤ m, es j = es k → j = k := by
    intro j hj k hk h
    rcases Nat.lt_trichotomy j k with hlt | heq | hgt
    · exact absurd h (hdist k hk j hlt)
    · exact heq
    · exact absurd h.symm (hdist j hj k hgt)
  have hnd : ((List.range (m + 1)).map es).Nodup :=
    List.Nodup.map_on (fun x hx y hy h => hinj x (by simp at hx; omega) y (by simp at hy; omega) h)
      List.nodup_range
  have hlen : m + 1 ≤ S.allDE.length := by
    have := (hnd.subperm (fun x _ => S.scF_mem_allDE x)).length_le
    simpa using this
  have hnone : S.nextNode a b (es m) (ts m) = none := by
    rcases hend with h | h
    · omega
    · exact h
  obtain ⟨τ', hτ'ne, hτ'e, hτ'cp⟩ :=
    S.scF_nextNode_none hc hne (hinv m le_rfl).1 (hinv m le_rfl).2 hnone
  rcases S.scF_copy_cases hS hne hτ'cp hτ'e (hinv m le_rfl).2 with h | h
  · exfalso
    rw [hc₁, Option.some.injEq] at h
    have h0 : ts 0 = τ' := hts0.trans h
    have hm0 := S.scF_copy_active_unique hne hcp0 (hinv 0 (Nat.zero_le _)).1
      (by rw [h0]; exact hτ'e) (hinv 0 (Nat.zero_le _)).2 (hinv m le_rfl).2
    have h0m := hinj 0 (Nat.zero_le _) m le_rfl hm0
    subst h0m
    exact hτ'ne h0.symm
  · rw [hc₂, Option.some.injEq] at h
    subst h
    exact ⟨m, es, ts, _, hfp.trans hfol, by rw [hts0]; exact hc₁, hc₂, hcp0, hcp₂, hinv, hst, hτ'e,
      hτ'ne, hinj⟩

/-- D1 (Opus `fiberPath_spec`; Sol `fibers`). -/
theorem fiberPath_spec (hS : S.FoldFree) {a b : Fin n} (hab : (a, b) ∈ N.uedges) :
    S.fiberPath a b ≠ [] ∧ (S.fiberPath a b).Nodup ∧ (∀ e ∈ S.fiberPath a b, S.onEdge a b e = true) ∧
      (∃ τ, S.copy? (N.faceOf a b) = some τ ∧ ∃ e, (S.fiberPath a b).head? = some e ∧ e ∈ S.sides τ) ∧
      (∃ τ, S.copy? (N.faceOf b a) = some τ ∧ ∃ e, (S.fiberPath a b).getLast? = some e ∧ e ∈ S.sides τ) ∧
      ∀ k (hk : k + 1 < (S.fiberPath a b).length), ∃ τ, S.isCopy τ = false ∧
        (S.fiberPath a b)[k] ∈ S.sides τ ∧ (S.fiberPath a b)[k + 1] ∈ S.sides τ := by
  obtain ⟨m, es, ts, τ₂, hfp, hc₁, hc₂, -, -, hinv, hst, hlast, -, hinj⟩ := S.scF_walk hS hab
  suffices key : ∀ L : List (DE S.T c), L = (List.range (m + 1)).map es →
      L ≠ [] ∧ L.Nodup ∧ (∀ e ∈ L, S.onEdge a b e = true) ∧
      (∃ τ, S.copy? (N.faceOf a b) = some τ ∧ ∃ e, L.head? = some e ∧ e ∈ S.sides τ) ∧
      (∃ τ, S.copy? (N.faceOf b a) = some τ ∧ ∃ e, L.getLast? = some e ∧ e ∈ S.sides τ) ∧
      ∀ k (hk : k + 1 < L.length), ∃ τ, S.isCopy τ = false ∧ L[k] ∈ S.sides τ ∧ L[k + 1] ∈ S.sides τ from
    key _ hfp
  rintro L rfl
  refine ⟨by simp, ?_, ?_, ⟨ts 0, hc₁, es 0, by simp [List.head?_range], (hinv 0 (Nat.zero_le _)).1⟩,
    ⟨τ₂, hc₂, es m, by simp [List.getLast?_range], hlast⟩, ?_⟩
  · exact List.Nodup.map_on
      (fun x hx y hy h => hinj x (by simp at hx; omega) y (by simp at hy; omega) h) List.nodup_range
  · intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    exact (hinv k (by simp at hk; omega)).2
  · intro k hk
    simp only [List.length_map, List.length_range] at hk
    obtain ⟨-, h2, h3, -⟩ := hst k (by omega)
    refine ⟨ts (k + 1), h3, ?_, ?_⟩
    · simpa using h2
    · simpa using (hinv (k + 1) (by omega)).1

/-- D2: every side of a copy is kept. -/
theorem copy_sides_kept (hS : S.FoldFree) {τ : DT S.T c} (hτ : S.isCopy τ = true) :
    ∀ e ∈ S.sides τ, S.kept e = true := by
  intro e he
  obtain ⟨f, hf, hcf⟩ := (S.isCopy_iff hS τ).mp hτ
  have hv := Tri.verts_of_faceMatch (S.scF_copy?_match hcf)
  obtain ⟨u, hu⟩ : ∃ u, S.lab (S.ends e).1 = u := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, S.lab (S.ends e).2 = w := ⟨_, rfl⟩
  have huw : u ≠ w := by rw [← hu, ← hw]; exact S.scF_copy_ends_ne hτ he
  have hon0 : S.onEdge u w e = true := by rw [scF_onEdge_iff, hu, hw]; exact Or.inl ⟨rfl, rfl⟩
  obtain ⟨hu', hw'⟩ := S.scF_active_verts he hon0
  rw [hv] at hu' hw'
  have hab : (min u w, max u w) ∈ N.uedges := N.upair_mem_uedges_of_verts hf hu' hw' huw
  have hon : S.onEdge (min u w) (max u w) e = true := by
    rw [scF_onEdge_iff, hu, hw]
    rcases le_total u w with h | h
    · rw [min_eq_left h, max_eq_right h]; exact Or.inl ⟨rfl, rfl⟩
    · rw [min_eq_right h, max_eq_left h]; exact Or.inr ⟨rfl, rfl⟩
  have hne : min u w ≠ max u w := N.ne_of_mem_uedges hab
  obtain ⟨m, es, ts, τ₂, hfp, hc₁, hc₂, -, -, hinv, -, hlast, -, -⟩ := S.scF_walk hS hab
  have hmemk : ∀ j ≤ m, es j ∈ S.fiberPath (min u w) (max u w) := fun j hj => by
    rw [hfp]; exact List.mem_map.mpr ⟨j, by simp; omega, rfl⟩
  have hin : e ∈ S.fiberPath (min u w) (max u w) := by
    rcases S.scF_copy_cases hS hne hτ he hon with h | h
    · rw [hc₁, Option.some.injEq] at h
      rw [S.scF_copy_active_unique hne hτ he (by rw [← h]; exact (hinv 0 (Nat.zero_le _)).1) hon
        (hinv 0 (Nat.zero_le _)).2]
      exact hmemk 0 (Nat.zero_le _)
    · rw [hc₂, Option.some.injEq] at h
      rw [S.scF_copy_active_unique hne hτ he (by rw [← h]; exact hlast) hon (hinv m le_rfl).2]
      exact hmemk m le_rfl
  simp only [kept, List.any_eq_true, decide_eq_true_eq]
  exact ⟨_, hab, hin⟩

/-- D3 (Opus `kept_local`; Sol `fiber_local`). -/
theorem kept_local (hS : S.FoldFree) {τ : DT S.T c} (hτ : S.isCopy τ = false) {e : DE S.T c} (he : e ∈ S.sides τ)
    (hk : S.kept e = true) : ∃ a b, (a, b) ∈ N.uedges ∧ e ∈ S.fiberPath a b ∧
      ∀ e' ∈ S.sides τ, S.onEdge a b e' = true → e' ∈ S.fiberPath a b := by
  obtain ⟨hc, -⟩ := S.bounds hS
  simp only [kept, List.any_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨a, b⟩, hab, hmem⟩ := hk
  refine ⟨a, b, hab, hmem, ?_⟩
  intro e' he' ha'
  have hne : a ≠ b := N.ne_of_mem_uedges hab
  obtain ⟨m, es, ts, τ₂, hfp, -, -, hcp0, hcp₂, hinv, hst, hlast, hne2m, -⟩ := S.scF_walk hS hab
  rw [hfp] at hmem ⊢
  obtain ⟨k, hkr, rfl⟩ := List.mem_map.mp hmem
  have hkm : k ≤ m := by simp at hkr; omega
  have hmemk : ∀ j ≤ m, es j ∈ (List.range (m + 1)).map es :=
    fun j hj => List.mem_map.mpr ⟨j, by simp; omega, rfl⟩
  by_cases hee : e' = es k
  · rw [hee]; exact hmem
  have hin : ∀ j < m, τ = ts (j + 1) → (es k = es j ∨ es k = es (j + 1)) →
      e' = es j ∨ e' = es (j + 1) := by
    intro j hj hτj hk'
    obtain ⟨-, hsj, -, hjne⟩ := hst j hj
    have hsj1 := (hinv (j + 1) (by omega)).1
    have he'' : e' ∈ S.sides (ts (j + 1)) := by rw [← hτj]; exact he'
    rcases hk' with h | h
    · exact Or.inr (S.scF_active_two hne hsj hsj1 he'' (hinv j (by omega)).2 (hinv (j + 1) (by omega)).2
        ha' hjne (fun h' => hee (h'.trans h.symm))).symm
    · exact Or.inl (S.scF_active_two hne hsj1 hsj he'' (hinv (j + 1) (by omega)).2 (hinv j (by omega)).2
        ha' (Ne.symm hjne) (fun h' => hee (h'.trans h.symm))).symm
  have hfin : ∃ j < m, τ = ts (j + 1) ∧ (es k = es j ∨ es k = es (j + 1)) := by
    rcases Nat.lt_or_ge k m with hlt | hge
    · rcases S.scF_tri_cases hc (hinv k hkm).1 (hst k hlt).2.1 he (hst k hlt).1 with h | h
      · cases k with
        | zero =>
          rw [h, hcp0] at hτ
          exact absurd hτ (by simp)
        | succ k' => exact ⟨k', by omega, h, Or.inr rfl⟩
      · exact ⟨k, hlt, h, Or.inl rfl⟩
    · have hkm' : k = m := by omega
      subst hkm'
      rcases S.scF_tri_cases hc (hinv k hkm).1 hlast he hne2m with h | h
      · cases k with
        | zero =>
          rw [h, hcp0] at hτ
          exact absurd hτ (by simp)
        | succ k' => exact ⟨k', by omega, h, Or.inr rfl⟩
      · rw [h, hcp₂] at hτ
        exact absurd hτ (by simp)
  obtain ⟨j, hj, hτj, hk'⟩ := hfin
  rcases hin j hj hτj hk' with h | h
  · rw [h]; exact hmemk j (by omega)
  · rw [h]; exact hmemk (j + 1) (by omega)

end EdgeSweep

end Chambers
