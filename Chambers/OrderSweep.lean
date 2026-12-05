import Chambers.Strips

namespace Chambers

variable {n : ℕ}

namespace Net

variable (N : Net n)

/-- A step of a chain: flip one ring edge, or the whole ring at once (the tube). -/
inductive ChainStep where
  | flip (i : ℕ)
  | tube
deriving DecidableEq

/-- C5: flip the least ring index `i` with `e_i ∈ z \ x` and energy of `x ∪ {e_i}` at most `c`; if none, the tube. -/
def chainStep (σ : Order n) (X : Finset (Fin n)) (c : ℕ) (x z : Finset (Fin n × Fin n)) : ChainStep :=
  match (List.range (N.ring X).length).find? (fun i =>
      decide (N.ringU X i ∈ z ∧ N.ringU X i ∉ x ∧ N.energy σ (insert (N.ringU X i) x) ≤ c)) with
  | some i => .flip i
  | none => .tube

/-- The state after a chain step. -/
def applyStep (X : Finset (Fin n)) (x : Finset (Fin n × Fin n)) : ChainStep → Finset (Fin n × Fin n)
  | .flip i => insert (N.ringU X i) x
  | .tube => x ∪ N.ringSet X

/-- The states from `x` along `chainStep` toward `z`, stopping when `z` is reached (included) or the fuel runs out;
that it reaches `z` is `chain_spec`. -/
def chainStates (σ : Order n) (X : Finset (Fin n)) (c : ℕ) :
    ℕ → Finset (Fin n × Fin n) → Finset (Fin n × Fin n) → List (Finset (Fin n × Fin n))
  | 0, x, _ => [x]
  | fuel + 1, x, z =>
    if x = z then [x] else x :: chainStates σ X c fuel (N.applyStep X x (N.chainStep σ X c x z)) z

/-- The strip rows of one chain step from `x`: before and after (both `A–C`). -/
def stripRows (X : Finset (Fin n)) (c : ℕ) (x : Finset (Fin n × Fin n)) (st : ChainStep) :
    TRow n × TRow n :=
  let G := N.ringFaces X
  let W₀ := N.ringWord X x
  let W₁ := N.ringWord X (N.applyStep X x st)
  match st with
  | .flip j => let ss := flipSel W₀ W₁ j c; (N.selRow W₀ G ss.1, N.selRow W₁ G ss.2)
  | .tube => let ss := tubeSel X G c; (N.selRow W₀ G ss, N.selRow W₁ G ss)

end Net

/-- A frame of the movie: the row, its tags, the prefix `X` of the chain that produced it, and the state. -/
structure Frame (n : ℕ) where
  row : List (Fin n)
  tag : List (Option (Tri n))
  X : Finset (Fin n)
  Z : Finset (Fin n × Fin n)

namespace Net

variable (N : Net n)

/-- The block of frames for one chain step from `x`, each with the diagonal of the step that reaches it, where
`R_x, R_x'` are the `stripRows`: the frames of `toNF R_x` but the last, reversed, then `R_x` (all `A–C`); then `R_x'`
(`A–C`); then the frames of `toNF R_x'`. Following `NF x` in the movie, the block runs `NF x ⇝ R_x → R_x' ⇝ NF x'`
(`toNF_spec`). -/
def stepFrames (X : Finset (Fin n)) (c : ℕ) (x : Finset (Fin n × Fin n)) (st : ChainStep) :
    List (Frame n × Bool) :=
  let rr := N.stripRows X c x st
  let x' := N.applyStep X x st
  let fr₀ := (N.toNF rr.1).1
  let back : List (TRow n) := if fr₀.isEmpty then [] else fr₀.dropLast.reverse ++ [rr.1]
  let fwd := N.toNF rr.2
  (back.map fun r => (⟨r.1, r.2, X, x⟩, false)) ++ [(⟨rr.2.1, rr.2.2, X, x'⟩, false)] ++
    (fwd.1.zip fwd.2).map fun rd => (⟨rd.1.1, rd.1.2, X, x'⟩, rd.2)

/-- C11, the movie: the first frame, `NF` of the empty state on the ring of `σ.X 1`, then for `k = 0, …, n - 2` the
blocks of `stepFrames` along the states of `chainStates` on the ring of `σ.X (k + 1)` from `A_k` toward `A_{k+1}`;
that each chain arrives is `chain_spec`. -/
def movieFrames (σ : Order n) (c : ℕ) : Frame n × List (Frame n × Bool) :=
  let r := N.nfRow (N.ringWord (σ.X 1) ∅) (N.ringFaces (σ.X 1)) c
  (⟨r.1, r.2, σ.X 1, ∅⟩, (List.range (n - 1)).flatMap fun k =>
    let X := σ.X (k + 1)
    let z := N.boxMin σ (k + 1)
    (N.chainStates σ X c (N.ring X).length (N.boxMin σ k) z).dropLast.flatMap fun x =>
      N.stepFrames X c x (N.chainStep σ X c x z))

/-- The frames of the movie, in order. -/
def frameList (σ : Order n) (c : ℕ) : List (Frame n) := (N.movieFrames σ c).1 :: (N.movieFrames σ c).2.map Prod.fst

/-- Frame `t`; the empty frame past the last. -/
def frameAt (σ : Order n) (c t : ℕ) : Frame n := (N.frameList σ c).getD t ⟨[], [], ∅, ∅⟩

/-- The `EdgeSweep` data read from the movie of any order: the rows of the frames, and the diagonal of the step
reaching each frame in every slot. Its properties are proved for an order good at `c`. -/
def orderSweep (σ : Order n) (c : ℕ) : EdgeSweep N c where
  T := (N.movieFrames σ c).2.length
  row t i := (N.frameAt σ c t).row.getD i N.v0
  diag t _ := ((N.movieFrames σ c).2.getD t (⟨[], [], ∅, ∅⟩, false)).2

/-- The triangles of one step between rows `r` and `r'` with one diagonal `d` for every slot. -/
def stepTris (r r' : List (Fin n)) (d : Bool) : List (Tri n) :=
  (List.range r.length).flatMap fun i => squareTriangles (r.getD i N.v0) (r.getD ((i + 1) % r.length) N.v0)
    (r'.getD ((i + 1) % r.length) N.v0) (r'.getD i N.v0) d

/-- A list read off index by index over its length, through a map, is the mapped list. -/
theorem osA_map_range_getD {α β : Type*} (l : List α) (d : α) (g : α → β) :
    (List.range l.length).map (fun i => g (l.getD i d)) = l.map g := by
  apply List.ext_getElem
  · simp
  · intro i _ h2
    have hi : i < l.length := by simpa using h2
    simp [List.getElem?_eq_getElem hi]

/-- A sum over a list equals the sum over the members passing a test when the others count zero. -/
theorem osA_sum_map_filter {α : Type*} (l : List α) (p : α → Bool) (g : α → ℕ)
    (h : ∀ a ∈ l, p a = false → g a = 0) : ((l.filter p).map g).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    by_cases ha : p a = true
    · simp [ha, ih']
    · have h0 : g a = 0 := h a (by simp) (by simpa using ha)
      simp [ha, ih', h0]

/-- A face with a vertex in `X` and a vertex outside has a directed edge from `X` to its complement. -/
theorem osA_exists_cut_dirEdge {X : Finset (Fin n)} {f : Tri n} (h : IsCutFace X f) :
    ∃ u w, (u, w) ∈ f.dirEdges ∧ u ∈ X ∧ w ∉ X := by
  obtain ⟨a, b, c⟩ := f
  simp only [IsCutFace] at h
  by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> by_cases hc : c ∈ X
  · simp [ha, hb, hc] at h
  · exact ⟨b, c, by simp [Tri.dirEdges], hb, hc⟩
  · exact ⟨a, b, by simp [Tri.dirEdges], ha, hb⟩
  · exact ⟨a, b, by simp [Tri.dirEdges], ha, hb⟩
  · exact ⟨c, a, by simp [Tri.dirEdges], hc, ha⟩
  · exact ⟨b, c, by simp [Tri.dirEdges], hb, hc⟩
  · exact ⟨c, a, by simp [Tri.dirEdges], hc, ha⟩
  · simp [ha, hb, hc] at h

/-- The directed edges of a face `x → y → z` with distinct corners are `x → y`, `y → z`, `z → x`. -/
theorem osA_mem_dirEdges_iff {F : Tri n} (hd : F.1 ≠ F.2.1 ∧ F.2.1 ≠ F.2.2 ∧ F.2.2 ≠ F.1) {x y z : Fin n}
    (h1 : (x, y) ∈ F.dirEdges) (h2 : (y, z) ∈ F.dirEdges) (u w : Fin n) :
    (u, w) ∈ F.dirEdges ↔ (u = x ∧ w = y) ∨ (u = y ∧ w = z) ∨ (u = z ∧ w = x) := by
  rcases Tri.eq_rot hd h1 h2 with rfl | rfl | rfl <;>
    simp only [Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] <;> tauto

/-- On a state of chain `k`, a face not cut by `σ.X (k + 1)` costs nothing: its three bits are all `1` when its
vertices are inside, all `0` when they are outside. -/
theorem osA_cost_not_cut {σ : Order n} {k : ℕ} {Z : Finset (Fin n × Fin n)} (hZ : N.Between σ k Z) {f : Tri n}
    (hf : f ∈ N.faces) (hc : ¬ IsCutFace (σ.X (k + 1)) f) : faceCost (faceBits σ Z f) = 0 := by
  obtain ⟨p, q, r, hs, hpq, hqr, hv⟩ := N.rankSort_spec σ hf
  have hp : p ∈ f.verts := by rw [hv]; simp
  have hq : q ∈ f.verts := by rw [hv]; simp
  have hr : r ∈ f.verts := by rw [hv]; simp
  have pq : p ≠ q := fun h => by subst h; omega
  have pr : p ≠ r := fun h => by subst h; omega
  have qr : q ≠ r := fun h => by subst h; omega
  have forced : ∀ u w, u ∈ f.verts → w ∈ f.verts → u ≠ w → σ.rk u ≤ k → σ.rk w ≤ k → upair u w ∈ Z :=
    fun u w hu hw huw h1 h2 => hZ.2 _ (N.upair_mem_uedges_of_verts hf hu hw huw) (by rw [σ.late_upair]; omega)
  have excl : ∀ u w, k < σ.rk u → k < σ.rk w → upair u w ∉ Z := fun u w h1 h2 h => by
    have := (hZ.1 _ h).2
    rw [σ.early_upair] at this
    omega
  simp only [faceBits, hs]
  rw [isCutFace_iff] at hc
  by_cases h3 : σ.rk r ≤ k
  · simp [faceCost, forced p q hp hq pq (by omega) (by omega), forced p r hp hr pr (by omega) h3,
      forced q r hq hr qr (by omega) h3]
  · by_cases h1 : k < σ.rk p
    · simp [faceCost, excl p q h1 (by omega), excl p r h1 (by omega), excl q r (by omega) (by omega)]
    · exact absurd ⟨⟨p, hp, σ.mem_X.mpr (by omega)⟩, ⟨r, hr, fun h => by have := σ.mem_X.mp h; omega⟩⟩ hc

/-- On a state of chain `k`, write a face as `x → y → z` with `x` in `σ.X (k + 1)` and `y` outside. If `z` is inside,
its bits are `1` and those of `{x, y}` and `{z, y}`, in some order; if `z` is outside, they are those of `{x, y}` and
`{x, z}`, in some order, and `0`. -/
theorem osA_faceBits_cut {σ : Order n} {k : ℕ} {Z : Finset (Fin n × Fin n)} (hZ : N.Between σ k Z)
    {F : Tri n} (hF : F ∈ N.faces) {x y z : Fin n} (h1 : (x, y) ∈ F.dirEdges) (h2 : (y, z) ∈ F.dirEdges)
    (h3 : (z, x) ∈ F.dirEdges) (hx : x ∈ σ.X (k + 1)) (hy : y ∉ σ.X (k + 1)) :
    (z ∈ σ.X (k + 1) → faceBits σ Z F = (true, decide (upair x y ∈ Z), decide (upair z y ∈ Z)) ∨
        faceBits σ Z F = (true, decide (upair z y ∈ Z), decide (upair x y ∈ Z))) ∧
      (z ∉ σ.X (k + 1) → faceBits σ Z F = (decide (upair x y ∈ Z), decide (upair x z ∈ Z), false) ∨
        faceBits σ Z F = (decide (upair x z ∈ Z), decide (upair x y ∈ Z), false)) := by
  obtain ⟨p, q, r, hs, hpq, hqr, hv⟩ := N.rankSort_spec σ hF
  have hd := N.distinct F hF
  have xy : x ≠ y := Tri.ne_of_mem_dirEdges hd h1
  have yz : y ≠ z := Tri.ne_of_mem_dirEdges hd h2
  have zx : z ≠ x := Tri.ne_of_mem_dirEdges hd h3
  have hxv : x ∈ F.verts := (Tri.mem_verts_of_mem_dirEdges h1).1
  have hyv : y ∈ F.verts := (Tri.mem_verts_of_mem_dirEdges h1).2
  have hzv : z ∈ F.verts := (Tri.mem_verts_of_mem_dirEdges h2).2
  have rx : σ.rk x ≤ k := by have := σ.mem_X.mp hx; omega
  have ry : k < σ.rk y := by
    by_contra h
    exact hy (σ.mem_X.mpr (by omega))
  have hbits : faceBits σ Z F = (decide (upair p q ∈ Z), decide (upair p r ∈ Z), decide (upair q r ∈ Z)) := by
    simp only [faceBits, hs]
  rw [hbits]
  constructor
  · intro hz
    have rz : σ.rk z ≤ k := by have := σ.mem_X.mp hz; omega
    have hxz : upair x z ∈ Z :=
      hZ.2 _ (N.upair_mem_uedges_of_verts hF hxv hzv zx.symm) (by rw [σ.late_upair]; omega)
    have hzx : upair z x ∈ Z := by rw [upair_comm]; exact hxz
    rw [hv] at hxv hyv hzv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxv hyv hzv
    rcases hxv with rfl | rfl | rfl <;> rcases hyv with rfl | rfl | rfl <;> rcases hzv with rfl | rfl | rfl <;>
      first
      | exact absurd rfl xy
      | exact absurd rfl yz
      | exact absurd rfl zx
      | omega
      | simp [hxz, hzx]
  · intro hz
    have rz : k < σ.rk z := by
      by_contra h
      exact hz (σ.mem_X.mpr (by omega))
    have hyz : upair y z ∉ Z := fun h => by
      have := (hZ.1 _ h).2
      rw [σ.early_upair] at this
      omega
    have hzy : upair z y ∉ Z := by rw [upair_comm]; exact hyz
    rw [hv] at hxv hyv hzv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxv hyv hzv
    rcases hxv with rfl | rfl | rfl <;> rcases hyv with rfl | rfl | rfl <;> rcases hzv with rfl | rfl | rfl <;>
      first
      | exact absurd rfl xy
      | exact absurd rfl yz
      | exact absurd rfl zx
      | omega
      | simp [hyz, hzy]

/-- On a state of chain `k`, the face of a cut edge `e` of `σ.X (k + 1)` costs `1` when the chosen ends of `e` and of
its ring successor differ, and `0` otherwise; the chosen end of `(x, y)` is `y` when `{x, y}` is in the state, `x`
when not. -/
theorem osA_cost_cut {σ : Order n} {k : ℕ} {Z : Finset (Fin n × Fin n)} (hZ : N.Between σ k Z)
    {e : Fin n × Fin n} (he : e ∈ N.cutList (σ.X (k + 1))) :
    faceCost (faceBits σ Z (N.faceOf e.1 e.2)) =
      if (if upair e.1 e.2 ∈ Z then e.2 else e.1) ≠
          (if upair (N.ringSucc (σ.X (k + 1)) e).1 (N.ringSucc (σ.X (k + 1)) e).2 ∈ Z
            then (N.ringSucc (σ.X (k + 1)) e).2 else (N.ringSucc (σ.X (k + 1)) e).1) then 1 else 0 := by
  obtain ⟨x, y⟩ := e
  obtain ⟨hx, hy, h⟩ : x ∈ σ.X (k + 1) ∧ y ∉ σ.X (k + 1) ∧ (x, y) ∈ dirEdges N.faces := N.mem_cutList.mp he
  obtain ⟨z, -, h2, h3, hs⟩ := N.ringSucc_spec hx hy h
  have hF := N.faceOf_spec h
  have hd := N.distinct _ hF.1
  have xy : x ≠ y := Tri.ne_of_mem_dirEdges hd hF.2
  have yz : y ≠ z := Tri.ne_of_mem_dirEdges hd h2
  have zx : z ≠ x := Tri.ne_of_mem_dirEdges hd h3
  have hb := N.osA_faceBits_cut hZ hF.1 hF.2 h2 h3 hx hy
  dsimp only
  rw [hs]
  by_cases hz : z ∈ σ.X (k + 1)
  · rcases hb.1 hz with hb' | hb' <;> rw [hb'] <;>
      by_cases e1 : upair x y ∈ Z <;> by_cases e2 : upair z y ∈ Z <;>
      simp [faceCost, hz, e1, e2, xy, yz, zx.symm]
  · rcases hb.2 hz with hb' | hb' <;> rw [hb'] <;>
      by_cases e1 : upair x y ∈ Z <;> by_cases e2 : upair x z ∈ Z <;>
      simp [faceCost, hz, e1, e2, xy.symm, yz, zx.symm]

/-- On a state of chain `k`, at a cut edge `e` of `σ.X (k + 1)` whose chosen end differs from that of its ring
successor `e'`, the step from the end of `e` to the end of `e'` runs along the face of `e` when its majority is `1`,
against it when its majority is `0`. -/
theorem osA_orient_cut {σ : Order n} {k : ℕ} {Z : Finset (Fin n × Fin n)} (hZ : N.Between σ k Z)
    {e e' : Fin n × Fin n} (he : e ∈ N.cutList (σ.X (k + 1))) (he' : N.ringSucc (σ.X (k + 1)) e = e')
    (hne : (if upair e.1 e.2 ∈ Z then e.2 else e.1) ≠ (if upair e'.1 e'.2 ∈ Z then e'.2 else e'.1)) :
    ((if upair e.1 e.2 ∈ Z then e.2 else e.1, if upair e'.1 e'.2 ∈ Z then e'.2 else e'.1) ∈
        (N.faceOf e.1 e.2).dirEdges ↔ majority (faceBits σ Z (N.faceOf e.1 e.2)) = true) ∧
      ((if upair e'.1 e'.2 ∈ Z then e'.2 else e'.1, if upair e.1 e.2 ∈ Z then e.2 else e.1) ∈
        (N.faceOf e.1 e.2).dirEdges ↔ majority (faceBits σ Z (N.faceOf e.1 e.2)) = false) := by
  subst he'
  obtain ⟨x, y⟩ := e
  obtain ⟨hx, hy, h⟩ : x ∈ σ.X (k + 1) ∧ y ∉ σ.X (k + 1) ∧ (x, y) ∈ dirEdges N.faces := N.mem_cutList.mp he
  obtain ⟨z, -, h2, h3, hs⟩ := N.ringSucc_spec hx hy h
  have hF := N.faceOf_spec h
  have hd := N.distinct _ hF.1
  have xy : x ≠ y := Tri.ne_of_mem_dirEdges hd hF.2
  have yz : y ≠ z := Tri.ne_of_mem_dirEdges hd h2
  have zx : z ≠ x := Tri.ne_of_mem_dirEdges hd h3
  have hb := N.osA_faceBits_cut hZ hF.1 hF.2 h2 h3 hx hy
  have hmem := osA_mem_dirEdges_iff hd hF.2 h2
  revert hne
  dsimp only
  rw [hs, hmem, hmem]
  by_cases hz : z ∈ σ.X (k + 1)
  · rcases hb.1 hz with hb' | hb' <;> rw [hb'] <;>
      by_cases e1 : upair x y ∈ Z <;> by_cases e2 : upair z y ∈ Z <;>
      simp [majority, hz, e1, e2, xy, xy.symm, yz, yz.symm, zx, zx.symm]
  · rcases hb.2 hz with hb' | hb' <;> rw [hb'] <;>
      by_cases e1 : upair x y ∈ Z <;> by_cases e2 : upair x z ∈ Z <;>
      simp [majority, hz, e1, e2, xy, xy.symm, yz, yz.symm, zx, zx.symm]

/-- The faces of the ring of a good set `X` are the faces cut by `X`, each once. -/
theorem osA_ringFaces_perm {X : Finset (Fin n)} (hX : N.Good X) :
    (N.ringFaces X).Perm (N.faces.filter fun f => decide (IsCutFace X f)) := by
  obtain ⟨hperm, -, -⟩ := N.ring_cycle hX
  have hnd : (N.ring X).Nodup := hperm.nodup_iff.mpr (N.cutList_nodup X)
  have hnd1 : (N.ringFaces X).Nodup := by
    refine List.Nodup.map_on ?_ hnd
    rintro ⟨x, y⟩ he ⟨x', y'⟩ he' heq
    obtain ⟨hx, hy, h⟩ : x ∈ X ∧ y ∉ X ∧ (x, y) ∈ dirEdges N.faces := N.mem_cutList.mp (hperm.subset he)
    obtain ⟨hx', hy', h'⟩ : x' ∈ X ∧ y' ∉ X ∧ (x', y') ∈ dirEdges N.faces := N.mem_cutList.mp (hperm.subset he')
    have g1 := (N.faceOf_spec h).2
    have g2 := (N.faceOf_spec h').2
    simp only at heq
    rw [← heq] at g2
    exact Tri.out_edge_unique g1 g2 hx hy hx' hy'
  rw [List.perm_ext_iff_of_nodup hnd1 (N.nodup_faces.filter _)]
  intro f
  simp only [Net.ringFaces, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x, y⟩, he, rfl⟩
    obtain ⟨hx, hy, h⟩ : x ∈ X ∧ y ∉ X ∧ (x, y) ∈ dirEdges N.faces := N.mem_cutList.mp (hperm.subset he)
    have hF := N.faceOf_spec h
    exact ⟨hF.1, isCutFace_iff.mpr ⟨⟨x, (Tri.mem_verts_of_mem_dirEdges hF.2).1, hx⟩,
      ⟨y, (Tri.mem_verts_of_mem_dirEdges hF.2).2, hy⟩⟩⟩
  · rintro ⟨hf, hc⟩
    obtain ⟨u, w, h, hu, hw⟩ := osA_exists_cut_dirEdge hc
    exact ⟨(u, w), hperm.mem_iff.mpr (N.mem_cutList.mpr ⟨hu, hw, N.mem_dirEdges_of_mem_face hf h⟩),
      N.faceOf_eq_of_mem hf h⟩

/-- On a state of chain `k`, the word on the ring of a good `σ.X (k + 1)` moves at position `i` exactly when the face
of the `i`-th ring edge costs `1`. -/
theorem osA_cost_index {σ : Order n} {k : ℕ} (hX : N.Good (σ.X (k + 1))) {Z : Finset (Fin n × Fin n)}
    (hZ : N.Between σ k Z) {i : ℕ} (hi : i < (N.ring (σ.X (k + 1))).length) :
    (if (N.ringWord (σ.X (k + 1)) Z)[i]? ≠
        (N.ringWord (σ.X (k + 1)) Z)[(i + 1) % (N.ring (σ.X (k + 1))).length]? then 1 else 0) =
      faceCost (faceBits σ Z (N.faceOf (N.ring (σ.X (k + 1)))[i].1 (N.ring (σ.X (k + 1)))[i].2)) := by
  obtain ⟨hperm, -, hsucc⟩ := N.ring_cycle hX
  have hi1 : (i + 1) % (N.ring (σ.X (k + 1))).length < (N.ring (σ.X (k + 1))).length := Nat.mod_lt _ (by omega)
  rw [N.osA_cost_cut hZ (hperm.subset (List.getElem_mem hi)), hsucc i hi]
  simp [Net.ringWord, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi1]

/-- C3: on a state of chain `k`, the ring word moves as many times as the energy. -/
theorem moves_eq_energy {σ : Order n} {k : ℕ} (hX : N.Good (σ.X (k + 1))) {Z : Finset (Fin n × Fin n)}
    (hZ : N.Between σ k Z) : (moveCols (N.ringWord (σ.X (k + 1)) Z)).length = N.energy σ Z := by
  have hWlen : (N.ringWord (σ.X (k + 1)) Z).length = (N.ring (σ.X (k + 1))).length := List.length_map _
  calc (moveCols (N.ringWord (σ.X (k + 1)) Z)).length
      = ((List.range (N.ringWord (σ.X (k + 1)) Z).length).map fun i =>
          if (N.ringWord (σ.X (k + 1)) Z)[i]? ≠
            (N.ringWord (σ.X (k + 1)) Z)[(i + 1) % (N.ringWord (σ.X (k + 1)) Z).length]? then 1 else 0).sum :=
        (sum_map_ite_eq_length_filter _ _).symm
    _ = ((List.range (N.ring (σ.X (k + 1))).length).map fun i =>
          faceCost (faceBits σ Z (N.faceOf ((N.ring (σ.X (k + 1))).getD i (N.v0, N.v0)).1
            ((N.ring (σ.X (k + 1))).getD i (N.v0, N.v0)).2))).sum := by
        rw [hWlen]
        congr 1
        apply List.map_congr_left
        intro i hi
        have hi' : i < (N.ring (σ.X (k + 1))).length := List.mem_range.mp hi
        rw [N.osA_cost_index hX hZ hi']
        simp [List.getElem?_eq_getElem hi']
    _ = ((N.ring (σ.X (k + 1))).map fun e => faceCost (faceBits σ Z (N.faceOf e.1 e.2))).sum := by
        rw [osA_map_range_getD (N.ring (σ.X (k + 1))) (N.v0, N.v0)
          fun e => faceCost (faceBits σ Z (N.faceOf e.1 e.2))]
    _ = ((N.ringFaces (σ.X (k + 1))).map fun f => faceCost (faceBits σ Z f)).sum := by
        rw [Net.ringFaces, List.map_map]
        rfl
    _ = ((N.faces.filter fun f => decide (IsCutFace (σ.X (k + 1)) f)).map
          fun f => faceCost (faceBits σ Z f)).sum :=
        ((N.osA_ringFaces_perm hX).map _).sum_eq
    _ = N.energy σ Z := by
        rw [osA_sum_map_filter]
        · rfl
        · intro f hf hc
          exact N.osA_cost_not_cut hZ hf (by simpa using hc)

/-- On a state of chain `k`, `d ≤ a` on every face (Sol 14). -/
theorem between_bits {σ : Order n} {k : ℕ} {Z : Finset (Fin n × Fin n)} (hZ : N.Between σ k Z) {f : Tri n}
    (hf : f ∈ N.faces) : (faceBits σ Z f).2.2 = true → (faceBits σ Z f).1 = true := by
  obtain ⟨p, q, r, hs, hpq, hqr, hv⟩ := N.rankSort_spec σ hf
  have hp : p ∈ f.verts := by rw [hv]; simp
  have hq : q ∈ f.verts := by rw [hv]; simp
  have pq : p ≠ q := fun h => by subst h; omega
  simp only [faceBits, hs, decide_eq_true_eq]
  intro hd
  have h1 := (hZ.1 _ hd).2
  rw [σ.early_upair] at h1
  exact hZ.2 _ (N.upair_mem_uedges_of_verts hf hp hq pq) (by rw [σ.late_upair]; omega)

/-- C6: the passage of the word at a move column `i` runs along `g_i` when the majority on `g_i` is 1, against it
when 0. -/
theorem ring_orient {σ : Order n} {k : ℕ} (hX : N.Good (σ.X (k + 1))) {Z : Finset (Fin n × Fin n)}
    (hZ : N.Between σ k Z) {i : ℕ} (hi : i ∈ moveCols (N.ringWord (σ.X (k + 1)) Z)) :
    let W := N.ringWord (σ.X (k + 1)) Z
    let g := (N.ringFaces (σ.X (k + 1))).getD i (N.v0, N.v0, N.v0)
    ((W.getD i N.v0, W.getD ((i + 1) % W.length) N.v0) ∈ g.dirEdges ↔ majority (faceBits σ Z g) = true) ∧
      ((W.getD ((i + 1) % W.length) N.v0, W.getD i N.v0) ∈ g.dirEdges ↔ majority (faceBits σ Z g) = false) := by
  obtain ⟨hperm, -, hsucc⟩ := N.ring_cycle hX
  have hWlen : (N.ringWord (σ.X (k + 1)) Z).length = (N.ring (σ.X (k + 1))).length := List.length_map _
  obtain ⟨hi0, hmv⟩ := List.mem_filter.mp hi
  have hi' : i < (N.ring (σ.X (k + 1))).length := by
    rw [List.mem_range, hWlen] at hi0
    exact hi0
  have hi1 : (i + 1) % (N.ring (σ.X (k + 1))).length < (N.ring (σ.X (k + 1))).length := Nat.mod_lt _ (by omega)
  have hW : ∀ j (hj : j < (N.ring (σ.X (k + 1))).length), (N.ringWord (σ.X (k + 1)) Z)[j]? =
      some (if upair (N.ring (σ.X (k + 1)))[j].1 (N.ring (σ.X (k + 1)))[j].2 ∈ Z then (N.ring (σ.X (k + 1)))[j].2
        else (N.ring (σ.X (k + 1)))[j].1) := fun j hj => by
    simp [Net.ringWord, List.getElem?_eq_getElem hj]
  have hg : (N.ringFaces (σ.X (k + 1))).getD i (N.v0, N.v0, N.v0) =
      N.faceOf (N.ring (σ.X (k + 1)))[i].1 (N.ring (σ.X (k + 1)))[i].2 := by
    simp [Net.ringFaces, List.getElem?_eq_getElem hi']
  simp only [decide_eq_true_eq] at hmv
  simp only [hWlen, hW i hi', hW _ hi1, ne_eq, Option.some.injEq] at hmv
  have key := N.osA_orient_cut hZ (hperm.subset (List.getElem_mem hi')) (hsucc i hi') hmv
  dsimp only
  simp only [hg, List.getD_eq_getElem?_getD, hWlen, hW i hi', hW _ hi1, Option.getD_some]
  exact key

/-- The passages of a cyclic word `W` with tags `G`: for each move column `i` of `W`, in increasing order, the letter
`W.getD i N.v0` and the tag `G[i]?` (`none` past the end of `G`); `[]` when `W` has no move column. -/
private def osB_pass (W : List (Fin n)) (G : List (Tri n)) : List (Fin n × Option (Tri n)) :=
  (moveCols W).map fun i => (W.getD i N.v0, G[i]?)

/-- Filtering commutes with rotation up to rotation. -/
private theorem osB_filter_rotate {α : Type*} (l : List α) (p : α → Bool) (a : ℕ) :
    (l.rotate a).filter p ~r l.filter p := by
  rcases Nat.eq_zero_or_pos l.length with hl | hl
  · rw [List.length_eq_zero_iff.mp hl]
    simp
  · have h1 : (l.rotate a).filter p =
        (l.drop (a % l.length)).filter p ++ (l.take (a % l.length)).filter p := by
      rw [← List.rotate_mod, List.rotate_eq_drop_append_take (Nat.mod_lt _ hl).le, List.filter_append]
    have h2 : l.filter p = (l.take (a % l.length)).filter p ++ (l.drop (a % l.length)).filter p := by
      rw [← List.filter_append, List.take_append_drop]
    rw [h1, h2]
    exact List.isRotated_append

/-- Rotating a word and its tags together rotates its passages. -/
private theorem osB_pass_rotate (W : List (Fin n)) (G : List (Tri n)) (hl : W.length = G.length) (a : ℕ) :
    N.osB_pass (W.rotate a) (G.rotate a) ~r N.osB_pass W G := by
  rcases Nat.eq_zero_or_pos W.length with h0 | hL
  · have hW : W = [] := List.length_eq_zero_iff.mp h0
    have hG : G = [] := List.length_eq_zero_iff.mp (hl ▸ h0)
    subst hW
    subst hG
    simp only [List.rotate_nil]
    exact ⟨0, List.rotate_zero _⟩
  have hmv : moveCols (W.rotate a) = (List.range W.length).filter
      (fun i => decide (W[(i + a) % W.length]? ≠ W[((i + a) % W.length + 1) % W.length]?)) := by
    unfold moveCols
    rw [List.length_rotate]
    apply List.filter_congr
    intro i hi
    have hi' := List.mem_range.mp hi
    rw [List.getElem?_rotate hi', List.getElem?_rotate (Nat.mod_lt _ hL), Nat.mod_add_mod, Nat.mod_add_mod,
      show i + 1 + a = i + a + 1 by omega]
  have hrange : (List.range W.length).map (fun i => (i + a) % W.length) = (List.range W.length).rotate a := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [List.getElem_rotate]
  have hmap : ((List.range W.length).filter
      (fun i => decide (W[(i + a) % W.length]? ≠ W[((i + a) % W.length + 1) % W.length]?))).map
        (fun i => ((W.rotate a).getD i N.v0, (G.rotate a)[i]?)) =
      (((List.range W.length).map (fun i => (i + a) % W.length)).filter
        (fun j => decide (W[j]? ≠ W[(j + 1) % W.length]?))).map (fun j => (W.getD j N.v0, G[j]?)) := by
    rw [List.filter_map, List.map_map]
    apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp (List.mem_of_mem_filter hi)
    simp only [Function.comp, List.getD_eq_getElem?_getD]
    rw [List.getElem?_rotate hi', List.getElem?_rotate (hl ▸ hi'), hl]
  unfold osB_pass
  rw [hmv, hmap, hrange]
  exact (osB_filter_rotate _ _ a).map _

/-- The passages of a word and tags read off functions on `0, …, L - 1`. -/
private theorem osB_pass_range (w : ℕ → Fin n) (g : ℕ → Tri n) (L : ℕ) :
    N.osB_pass ((List.range L).map w) ((List.range L).map g) =
      ((List.range L).filter (fun i => decide (w i ≠ w ((i + 1) % L)))).map (fun i => (w i, some (g i))) := by
  unfold osB_pass moveCols
  rw [List.length_map, List.length_range]
  have hf : (List.range L).filter
      (fun i => decide (((List.range L).map w)[i]? ≠ ((List.range L).map w)[(i + 1) % L]?)) =
      (List.range L).filter (fun i => decide (w i ≠ w ((i + 1) % L))) := by
    apply List.filter_congr
    intro i hi
    have hi' := List.mem_range.mp hi
    have hL : (i + 1) % L < L := Nat.mod_lt _ (by omega)
    simp [List.getElem?_map, List.getElem?_range hi', List.getElem?_range hL]
  rw [hf]
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp (List.mem_of_mem_filter hi)
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi']

/-- The moves of a cyclic word on `0, …, L - 1` whose letters avoid `v` before `m` and equal `v` from `m` on: the
moves before `m` and the move at `L - 1`. -/
private theorem osB_split {β : Type*} (w : ℕ → Fin n) (h : ℕ → β) (v : Fin n) {m L : ℕ}
    (hm : 1 ≤ m) (hmL : m < L) (hlo : ∀ i < m, w i ≠ v) (hhi : ∀ i, m ≤ i → i < L → w i = v) :
    ((List.range L).filter (fun i => decide (w i ≠ w ((i + 1) % L)))).map h =
      ((List.range m).filter (fun i => decide (w i ≠ w (i + 1)))).map h ++ [h (L - 1)] := by
  obtain ⟨r, rfl⟩ : ∃ r, L = m + (r + 1) := ⟨L - m - 1, by omega⟩
  have e1 : (List.range m).filter (fun i => decide (w i ≠ w ((i + 1) % (m + (r + 1))))) =
      (List.range m).filter (fun i => decide (w i ≠ w (i + 1))) := by
    apply List.filter_congr
    intro i hi
    have := List.mem_range.mp hi
    rw [Nat.mod_eq_of_lt (by omega)]
  have e2 : ((List.range r).map (fun j => m + j)).filter
      (fun i => decide (w i ≠ w ((i + 1) % (m + (r + 1))))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    have hj' := List.mem_range.mp hj
    rw [Nat.mod_eq_of_lt (by omega), hhi _ (by omega) (by omega), hhi _ (by omega) (by omega)]
    simp
  have e3 : [m + r].filter (fun i => decide (w i ≠ w ((i + 1) % (m + (r + 1))))) = [m + r] := by
    have h1 : (m + r + 1) % (m + (r + 1)) = 0 := by rw [show m + r + 1 = m + (r + 1) by omega, Nat.mod_self]
    have h2 : w (m + r) ≠ w 0 := by
      rw [hhi (m + r) (by omega) (by omega)]
      exact (hlo 0 (by omega)).symm
    simp [h1, h2]
  rw [List.range_add, List.range_succ, List.map_append, List.filter_append, List.filter_append, e1, e2]
  simp only [List.map_cons, List.map_nil]
  rw [e3, show m + (r + 1) - 1 = m + r by omega]
  simp

/-- Two rotations of a list whose keys are distinct, each starting at an entry of least key, are equal. -/
private theorem osB_rot_unique {α : Type*} (key : α → ℕ) (d : α) {Q Q' : List α} (h : Q ~r Q')
    (hnd : (Q.map key).Nodup) (hne : Q ≠ [])
    (hQ : ∀ p ∈ Q, key (Q.headD d) ≤ key p) (hQ' : ∀ p ∈ Q', key (Q'.headD d) ≤ key p) : Q = Q' := by
  obtain ⟨s, rfl⟩ := h
  have hL : 0 < Q.length := List.length_pos_of_ne_nil hne
  have hsL : s % Q.length < Q.length := Nat.mod_lt _ hL
  rw [← List.rotate_mod] at hQ' ⊢
  have hh : (Q.rotate (s % Q.length)).headD d = Q[s % Q.length] := by
    rw [List.headD_eq_head?_getD, List.head?_rotate hsL, List.getElem?_eq_getElem hsL]
    rfl
  have h0 : Q.headD d = Q[0] := by
    obtain ⟨q, qs, rfl⟩ := List.exists_cons_of_ne_nil hne
    rfl
  rw [hh] at hQ'
  rw [h0] at hQ
  have e1 := hQ' Q[0] (List.mem_rotate.mpr (List.getElem_mem hL))
  have e2 := hQ Q[s % Q.length] (List.getElem_mem hsL)
  have heq : (Q.map key)[s % Q.length]'(by simpa using hsL) = (Q.map key)[0]'(by simpa using hL) := by
    simp only [List.getElem_map]
    exact le_antisymm e1 e2
  have hs0 : s % Q.length = 0 := (hnd.getElem_inj_iff).mp heq
  rw [hs0, List.rotate_zero]

/-- `nfRow` of a word with a move: the passages rotated to start at a passage of least tag index, padded. -/
private theorem osB_nfRow (W : List (Fin n)) (G : List (Tri n)) (c : ℕ) (hne : moveCols W ≠ []) :
    ∃ t, (∀ p ∈ (N.osB_pass W G).rotate t,
        ((((N.osB_pass W G).rotate t).headD (N.v0, none)).2.map N.faceIdx).getD 0 ≤ (p.2.map N.faceIdx).getD 0) ∧
      N.nfRow W G c = ((((N.osB_pass W G).rotate t).map Prod.fst ++
          List.replicate (c - ((N.osB_pass W G).rotate t).length) (((N.osB_pass W G).rotate t).headD (N.v0, none)).1),
        ((N.osB_pass W G).rotate t).map Prod.snd ++ List.replicate (c - ((N.osB_pass W G).rotate t).length) none) := by
  cases hmin : (moveCols W).argmin (fun i => (G[i]?.map N.faceIdx).getD 0) with
  | none => exact absurd (List.argmin_eq_none.mp hmin) hne
  | some i₀ =>
    have hi₀ : i₀ ∈ moveCols W := List.argmin_mem hmin
    have ht : (moveCols W).idxOf i₀ < (moveCols W).length := List.idxOf_lt_length_iff.mpr hi₀
    refine ⟨(moveCols W).idxOf i₀, ?_, ?_⟩
    · have hhead : ((N.osB_pass W G).rotate ((moveCols W).idxOf i₀)).headD (N.v0, none) =
          (W.getD i₀ N.v0, G[i₀]?) := by
        unfold osB_pass
        rw [← List.map_rotate, List.headD_eq_head?_getD, List.head?_map, List.head?_rotate ht,
          List.getElem?_eq_getElem ht, List.getElem_idxOf ht]
        rfl
      rw [hhead]
      intro p hp
      unfold osB_pass at hp
      rw [List.mem_rotate] at hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      exact List.le_of_mem_argmin hi hmin
    · have hhead : ((N.osB_pass W G).rotate ((moveCols W).idxOf i₀)).headD (N.v0, none) =
          (W.getD i₀ N.v0, G[i₀]?) := by
        unfold osB_pass
        rw [← List.map_rotate, List.headD_eq_head?_getD, List.head?_map, List.head?_rotate ht,
          List.getElem?_eq_getElem ht, List.getElem_idxOf ht]
        rfl
      rw [hhead]
      unfold osB_pass
      rw [← List.map_rotate, List.map_map, List.map_map, List.length_map, List.length_rotate]
      simp only [Net.nfRow, hmin]
      rfl

/-- On the ring of a good set, the tag indices of the passages of any word of the ring's length are distinct. -/
private theorem osB_keys_nodup {X : Finset (Fin n)} (hX : N.Good X) (W : List (Fin n))
    (hW : W.length = (N.ring X).length) :
    ((N.osB_pass W (N.ringFaces X)).map fun p => (p.2.map N.faceIdx).getD 0).Nodup := by
  obtain ⟨hperm, -, -⟩ := N.ring_cycle hX
  have hRnd : (N.ring X).Nodup := hperm.nodup_iff.mpr (N.cutList_nodup X)
  have hcut : ∀ e ∈ N.ring X, e.1 ∈ X ∧ e.2 ∉ X ∧ e ∈ dirEdges N.faces := fun e he =>
    N.mem_cutList.mp (hperm.mem_iff.mp he)
  have hGnd : (N.ringFaces X).Nodup := by
    unfold ringFaces
    refine List.Nodup.map_on ?_ hRnd
    rintro ⟨x, y⟩ he ⟨x', y'⟩ he' heq
    obtain ⟨hx, hy, hd⟩ := hcut _ he
    obtain ⟨hx', hy', hd'⟩ := hcut _ he'
    have hf := (N.faceOf_spec hd).2
    have hf' := (N.faceOf_spec hd').2
    simp only at heq
    rw [heq] at hf
    exact Tri.out_edge_unique hf hf' hx hy hx' hy'
  have hGlen : (N.ringFaces X).length = W.length := by rw [hW, ringFaces, List.length_map]
  have hGmem : ∀ (i : ℕ) (hi : i < (N.ringFaces X).length), (N.ringFaces X)[i] ∈ N.faces := by
    intro i hi
    unfold ringFaces
    rw [List.getElem_map]
    exact (N.faceOf_spec (hcut _ (List.getElem_mem _)).2.2).1
  unfold osB_pass
  rw [List.map_map]
  refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
  intro i hi j hj hij
  have hi' : i < (N.ringFaces X).length := hGlen ▸ List.mem_range.mp (List.mem_of_mem_filter hi)
  have hj' : j < (N.ringFaces X).length := hGlen ▸ List.mem_range.mp (List.mem_of_mem_filter hj)
  simp only [Function.comp, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj', Option.map_some,
    Option.getD_some, faceIdx] at hij
  have hG : (N.ringFaces X)[i] = (N.ringFaces X)[j] := (List.idxOf_inj (hGmem i hi')).mp hij
  exact (hGnd.getElem_inj_iff).mp hG

/-- In a set whose induced graph is connected, a vertex `u` with another vertex of the set has a neighbour in it. -/
private theorem osB_exists_nbr {Y : Set (Fin n)} (hY : (N.graph.induce Y).Connected) {u w : Fin n} (hu : u ∈ Y)
    (hw : w ∈ Y) (huw : u ≠ w) : ∃ y ∈ Y, y ≠ u ∧ N.graph.Adj u y := by
  by_contra hno
  have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hY.preconnected ⟨u, hu⟩ ⟨w, hw⟩)
  have hc := reflTransGen_closed (s := fun z : Y => z.val = u) ?_ hr rfl
  · exact huw hc.symm
  · intro a b hab ha
    have hadj : N.graph.Adj a.val b.val := hab
    rw [ha] at hadj
    by_contra hb
    exact hno ⟨b.val, b.2, hb, hadj⟩

/-- Around `v`, a neighbour in `X` and a neighbour outside give a neighbour `y ∉ X` followed by one in `X`. -/
private theorem osB_trans_exists {X : Finset (Fin n)} {v x₀ y₀ : Fin n} (hx₀ : x₀ ∈ X) (hy₀ : y₀ ∉ X)
    (h₁ : (v, x₀) ∈ dirEdges N.faces) (h₂ : (v, y₀) ∈ dirEdges N.faces) :
    ∃ y, (v, y) ∈ dirEdges N.faces ∧ y ∉ X ∧ N.succAt v y ∈ X := by
  obtain ⟨j, hj⟩ := N.exists_iterate_of_reflTransGen
    ((N.link v).2 y₀ (N.mem_linkSupport_iff.mpr h₂) x₀ (N.mem_linkSupport_iff.mpr h₁))
  have hmem : ∀ i, (v, (N.succAt v)^[i] y₀) ∈ dirEdges N.faces := by
    intro i
    induction i with
    | zero => exact h₂
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact N.succAt_mem ih
  have key : ∀ i, (N.succAt v)^[i] y₀ ∈ X → ∃ y, (v, y) ∈ dirEdges N.faces ∧ y ∉ X ∧ N.succAt v y ∈ X := by
    intro i
    induction i with
    | zero => exact fun h => absurd h hy₀
    | succ i ih =>
      intro h
      by_cases hi : (N.succAt v)^[i] y₀ ∈ X
      · exact ih hi
      · refine ⟨_, hmem i, hi, ?_⟩
        rwa [Function.iterate_succ_apply'] at h
  exact key j (hj ▸ hx₀)

/-- Positions `p ≠ q` around a cycle of length `d`, with `p + 1` not at `q` and `q + 1` not at `p`: the chords from
`p + 1` to `q + 1` and from `p` to `q` cross. -/
private theorem osB_interleave {p q d : ℕ} (hp : p < d) (hq : q < d) (hpq : p ≠ q)
    (hAq : (p + 1) % d ≠ q) (hBp : (q + 1) % d ≠ p) : Interleave ((p + 1) % d) ((q + 1) % d) p q := by
  unfold Interleave
  rcases Nat.lt_or_ge (p + 1) d with h1 | h1 <;> rcases Nat.lt_or_ge (q + 1) d with h2 | h2
  · rw [Nat.mod_eq_of_lt h1] at hAq ⊢
    rw [Nat.mod_eq_of_lt h2] at hBp ⊢
    omega
  · have e2 : (q + 1) % d = 0 := by rw [show q + 1 = d by omega, Nat.mod_self]
    rw [Nat.mod_eq_of_lt h1] at hAq ⊢
    rw [e2] at hBp ⊢
    omega
  · have e1 : (p + 1) % d = 0 := by rw [show p + 1 = d by omega, Nat.mod_self]
    rw [e1] at hAq ⊢
    rw [Nat.mod_eq_of_lt h2] at hBp ⊢
    omega
  · omega

/-- If `X` and `X + v` are good, `v ∉ X`, only one neighbour `y ∉ X` of `v` is followed around `v` by one in `X`. -/
private theorem osB_trans_unique {X : Finset (Fin n)} {v : Fin n} (hX : N.Good X) (hXv : N.Good (insert v X))
    (hv : v ∉ X) {y₁ y₂ : Fin n} (h₁ : (v, y₁) ∈ dirEdges N.faces) (hy₁ : y₁ ∉ X) (hs₁ : N.succAt v y₁ ∈ X)
    (h₂ : (v, y₂) ∈ dirEdges N.faces) (hy₂ : y₂ ∉ X) (hs₂ : N.succAt v y₂ ∈ X) : y₁ = y₂ := by
  by_contra hne
  apply N.link_cut_interval hX hXv hv hs₁ hs₂ hy₁ hy₂ (N.succAt_mem h₁) (N.succAt_mem h₂) h₁ h₂
  rw [N.nbrPos_succAt h₁, N.nbrPos_succAt h₂]
  have hAq : N.nbrPos v (N.succAt v y₁) ≠ N.nbrPos v y₂ := by
    intro h
    have := N.nbrPos_inj (N.succAt_mem h₁) h₂ h
    rw [this] at hs₁
    exact hy₂ hs₁
  have hBp : N.nbrPos v (N.succAt v y₂) ≠ N.nbrPos v y₁ := by
    intro h
    have := N.nbrPos_inj (N.succAt_mem h₂) h₁ h
    rw [this] at hs₂
    exact hy₁ hs₂
  rw [N.nbrPos_succAt h₁] at hAq
  rw [N.nbrPos_succAt h₂] at hBp
  exact osB_interleave (N.nbrPos_lt h₁) (N.nbrPos_lt h₂) (fun h => hne (N.nbrPos_inj h₁ h₂ h)) hAq hBp

/-- The ring successor of a cut edge `(x', v)` of `X`, `v ∉ X`, ends at `v` unless it is the edge `(succAt v y, y)`
of the unique neighbour `y ∉ X` of `v` followed by one in `X`, and then `x' = succAt v y`. -/
private theorem osB_stepX {X : Finset (Fin n)} {v y : Fin n} (hv : v ∉ X)
    (huniq : ∀ y', (v, y') ∈ dirEdges N.faces → y' ∉ X → N.succAt v y' ∈ X → y' = y)
    {x' : Fin n} (hx' : x' ∈ X) (h : (x', v) ∈ dirEdges N.faces) :
    (N.ringSucc X (x', v)).2 = v ∨ (x' = N.succAt v y ∧ N.ringSucc X (x', v) = (N.succAt v y, y)) := by
  obtain ⟨z, -, h2, h3, hs⟩ := N.ringSucc_spec hx' hv h
  rw [hs]
  split_ifs with hz
  · exact Or.inl rfl
  · right
    have hF := (N.faceOf_spec h).1
    have hl : (z, x') ∈ linkOf N.faces v := N.mem_linkOf_of_face hF h2 h3
    have hvz : (v, z) ∈ dirEdges N.faces := N.mem_dirEdges_of_mem_face hF h2
    have hsz : N.succAt v z = x' := N.succAt_eq_of_mem hl
    have hzy := huniq z hvz hz (hsz ▸ hx')
    subst hzy
    exact ⟨hsz.symm, by rw [hsz]⟩

/-- The ring successor of a cut edge `(v, y')` of `X + v` starts at `v` unless `y' = y`, and then it is
`(succAt v y, y)`. -/
private theorem osB_stepXv {X : Finset (Fin n)} {v y : Fin n}
    (huniq : ∀ y', (v, y') ∈ dirEdges N.faces → y' ∉ X → N.succAt v y' ∈ X → y' = y)
    {y' : Fin n} (hy' : y' ∉ insert v X) (h : (v, y') ∈ dirEdges N.faces) :
    (N.ringSucc (insert v X) (v, y')).1 = v ∨
      (y' = y ∧ N.ringSucc (insert v X) (v, y') = (N.succAt v y, y)) := by
  obtain ⟨z, hl, -, h3, hs⟩ := N.ringSucc_spec (Finset.mem_insert_self v X) hy' h
  rw [hs]
  split_ifs with hz
  · right
    have hsz : N.succAt v y' = z := N.succAt_eq_of_mem hl
    have hF := (N.faceOf_spec h).1
    have hzv : z ≠ v := N.dirEdge_ne (N.mem_dirEdges_of_mem_face hF h3)
    have hzX : z ∈ X := (Finset.mem_insert.mp hz).resolve_left hzv
    have hy'X : y' ∉ X := fun h' => hy' (Finset.mem_insert_of_mem h')
    have hyy := huniq y' h hy'X (hsz ▸ hzX)
    subst hyy
    exact ⟨rfl, by rw [hsz]⟩
  · exact Or.inl rfl

/-- A cut edge `(x, y)` of `X` with `y ≠ v` has the same ring successor for `X` and `X + v` unless that successor
for `X` ends at `v`; then the successor for `X + v` starts at `v`. -/
private theorem osB_stepBoth {X : Finset (Fin n)} {v x y : Fin n} (hx : x ∈ X) (hy : y ∉ X) (hyv : y ≠ v)
    (h : (x, y) ∈ dirEdges N.faces) :
    ((N.ringSucc X (x, y)).2 ≠ v → N.ringSucc (insert v X) (x, y) = N.ringSucc X (x, y)) ∧
      ((N.ringSucc X (x, y)).2 = v → (N.ringSucc (insert v X) (x, y)).1 = v) := by
  obtain ⟨z, -, h2, -, hs⟩ := N.ringSucc_spec hx hy h
  have hF := N.faceOf_spec h
  have hy' : y ∉ insert v X := by simp [hy, hyv]
  have hs' := N.ringSucc_eq_of hF.1 (Finset.mem_insert_of_mem hx) hy' hF.2 h2
  rw [hs, hs']
  by_cases hz : z ∈ X
  · simp [hz, hyv]
  · by_cases hzv : z = v
    · subst hzv
      simp [hz]
    · simp [hz, hzv]

/-- The ring of a good set, rotated to start at a cut edge `s`, is the orbit of `s` under `ringSucc`, which returns
to `s` after the ring's length. -/
private theorem osB_orbit {X : Finset (Fin n)} (hX : N.Good X) {s : Fin n × Fin n} (hs : s ∈ N.cutList X) :
    ∃ a, (N.ring X).rotate a = (List.range (N.ring X).length).map (fun i => (N.ringSucc X)^[i] s) ∧
      (N.ringSucc X)^[(N.ring X).length] s = s := by
  obtain ⟨hperm, hlen, hsucc⟩ := N.ring_cycle hX
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem (hperm.mem_iff.mpr hs)
  have hL : 0 < (N.ring X).length := by omega
  have key : ∀ j, (N.ringSucc X)^[j] (N.ring X)[a] =
      (N.ring X)[(a + j) % (N.ring X).length]'(Nat.mod_lt _ hL) := by
    intro j
    induction j with
    | zero => simp [Nat.mod_eq_of_lt ha]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, hsucc _ (Nat.mod_lt _ hL)]
      simp only [Nat.mod_add_mod, Nat.add_assoc]
  refine ⟨a, ?_, ?_⟩
  · apply List.ext_getElem
    · simp
    · intro i h1 h2
      rw [List.getElem_rotate, List.getElem_map, List.getElem_range, key]
      simp only [Nat.add_comm i a]
  · rw [key]
    simp [Nat.mod_eq_of_lt ha]


/-- The orbit of a cut edge under `ringSucc` stays among the cut edges. -/
private theorem osB_iter_mem {X : Finset (Fin n)} {s : Fin n × Fin n} (hs : s ∈ N.cutList X) :
    ∀ i, (N.ringSucc X)^[i] s ∈ N.cutList X := by
  intro i
  induction i with
  | zero => exact hs
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact N.ringSucc_mem ih

/-- Along the ring of a good set, the orbit of a cut edge does not repeat before the ring's length. -/
private theorem osB_orbit_inj {X : Finset (Fin n)} (hX : N.Good X) {a : ℕ} {s : Fin n × Fin n}
    (hrot : (N.ring X).rotate a = (List.range (N.ring X).length).map (fun i => (N.ringSucc X)^[i] s))
    {i j : ℕ} (hi : i < (N.ring X).length) (hj : j < (N.ring X).length)
    (h : (N.ringSucc X)^[i] s = (N.ringSucc X)^[j] s) : i = j := by
  have hnd : ((List.range (N.ring X).length).map (fun i => (N.ringSucc X)^[i] s)).Nodup := by
    rw [← hrot, List.nodup_rotate]
    exact (N.ring_cycle hX).1.nodup_iff.mpr (N.cutList_nodup X)
  exact List.inj_on_of_nodup_map hnd (List.mem_range.mpr hi) (List.mem_range.mpr hj) h

/-- Along the ring of a good set, the orbit of a cut edge meets every cut edge before the ring's length. -/
private theorem osB_orbit_cover {X : Finset (Fin n)} (hX : N.Good X) {a : ℕ} {s : Fin n × Fin n}
    (hrot : (N.ring X).rotate a = (List.range (N.ring X).length).map (fun i => (N.ringSucc X)^[i] s))
    {e : Fin n × Fin n} (he : e ∈ N.cutList X) : ∃ j < (N.ring X).length, (N.ringSucc X)^[j] s = e := by
  have h : e ∈ (N.ring X).rotate a := List.mem_rotate.mpr ((N.ring_cycle hX).1.mem_iff.mpr he)
  rw [hrot] at h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  exact ⟨j, List.mem_range.mp hj, rfl⟩

/-- The ring of `X` read from `s = (succAt v y, y)`: its edges avoid `v` before some `m ≥ 1`, end at `v` from `m` to
the last, and the last is `(succAt v y, v)`. -/
private theorem osB_sideX {X : Finset (Fin n)} {v y : Fin n} (hX : N.Good X) (hv : v ∉ X)
    (huniq : ∀ y', (v, y') ∈ dirEdges N.faces → y' ∉ X → N.succAt v y' ∈ X → y' = y)
    (hyv : y ≠ v) (hs : (N.succAt v y, y) ∈ N.cutList X) (hxv : (N.succAt v y, v) ∈ dirEdges N.faces) {a : ℕ}
    (hrot : (N.ring X).rotate a =
      (List.range (N.ring X).length).map (fun i => (N.ringSucc X)^[i] (N.succAt v y, y)))
    (hper : (N.ringSucc X)^[(N.ring X).length] (N.succAt v y, y) = (N.succAt v y, y)) :
    ∃ m, 1 ≤ m ∧ m < (N.ring X).length ∧
      (∀ i < m, ((N.ringSucc X)^[i] (N.succAt v y, y)).2 ≠ v) ∧
      (∀ i, m ≤ i → i < (N.ring X).length → ((N.ringSucc X)^[i] (N.succAt v y, y)).2 = v) ∧
      (N.ringSucc X)^[(N.ring X).length - 1] (N.succAt v y, y) = (N.succAt v y, v) := by
  classical
  have hsX : N.succAt v y ∈ X := (N.mem_cutList.mp hs).1
  obtain ⟨j, hjL, hj⟩ := N.osB_orbit_cover hX hrot ((N.mem_cutList (e := (N.succAt v y, v))).mpr ⟨hsX, hv, hxv⟩)
  have hex : ∃ i, ((N.ringSucc X)^[i] (N.succAt v y, y)).2 = v := ⟨j, by rw [hj]⟩
  have hstep : ∀ i, ((N.ringSucc X)^[i] (N.succAt v y, y)).2 = v →
      ((N.ringSucc X)^[i + 1] (N.succAt v y, y)).2 = v ∨
        (((N.ringSucc X)^[i] (N.succAt v y, y)).1 = N.succAt v y ∧
          (N.ringSucc X)^[i + 1] (N.succAt v y, y) = (N.succAt v y, y)) := by
    intro i hi
    have hmem := N.mem_cutList.mp (N.osB_iter_mem hs i)
    rw [Function.iterate_succ_apply']
    generalize (N.ringSucc X)^[i] (N.succAt v y, y) = e at hi hmem ⊢
    obtain ⟨p, q⟩ := e
    dsimp only at hi hmem ⊢
    rw [hi] at hmem ⊢
    exact N.osB_stepX hv huniq hmem.1 hmem.2.2
  have hmL : Nat.find hex < (N.ring X).length := lt_of_le_of_lt (Nat.find_min' hex (by rw [hj])) hjL
  have hhi : ∀ d, Nat.find hex + d < (N.ring X).length →
      ((N.ringSucc X)^[Nat.find hex + d] (N.succAt v y, y)).2 = v := by
    intro d
    induction d with
    | zero => exact fun _ => Nat.find_spec hex
    | succ d ih =>
      intro hd
      rcases hstep _ (ih (by omega)) with h | ⟨-, h⟩
      · exact h
      · exfalso
        have := N.osB_orbit_inj hX hrot (i := Nat.find hex + d + 1) (j := 0) (by omega) (by omega)
          (by rw [h]; rfl)
        omega
  refine ⟨Nat.find hex, ?_, hmL, fun i hi => Nat.find_min hex hi, fun i hi1 hi2 => ?_, ?_⟩
  · by_contra h0
    have h := Nat.find_spec hex
    rw [show Nat.find hex = 0 by omega] at h
    exact hyv h
  · have h := hhi (i - Nat.find hex) (by omega)
    rwa [show Nat.find hex + (i - Nat.find hex) = i by omega] at h
  · have hL := hhi ((N.ring X).length - 1 - Nat.find hex) (by omega)
    rw [show Nat.find hex + ((N.ring X).length - 1 - Nat.find hex) = (N.ring X).length - 1 by omega] at hL
    rcases hstep _ hL with h | ⟨h1, -⟩
    · exfalso
      rw [show (N.ring X).length - 1 + 1 = (N.ring X).length by omega, hper] at h
      exact hyv h
    · exact Prod.ext h1 hL

/-- The ring of `X + v` read from `s = (succAt v y, y)`, against the ring of `X` read from `s` as in `osB_sideX`:
the two agree before `m`, the edges of `X + v` start at `v` from `m` to the last, and the last is `(v, y)`. -/
private theorem osB_sideXv {X : Finset (Fin n)} {v y : Fin n} (hX : N.Good X) (hXv : N.Good (insert v X))
    (hv : v ∉ X) (huniq : ∀ y', (v, y') ∈ dirEdges N.faces → y' ∉ X → N.succAt v y' ∈ X → y' = y)
    (hs : (N.succAt v y, y) ∈ N.cutList X) (hs' : (N.succAt v y, y) ∈ N.cutList (insert v X)) {a a' : ℕ}
    (hrot : (N.ring X).rotate a =
      (List.range (N.ring X).length).map (fun i => (N.ringSucc X)^[i] (N.succAt v y, y)))
    (hrot' : (N.ring (insert v X)).rotate a' = (List.range (N.ring (insert v X)).length).map
      (fun i => (N.ringSucc (insert v X))^[i] (N.succAt v y, y)))
    (hper' : (N.ringSucc (insert v X))^[(N.ring (insert v X)).length] (N.succAt v y, y) = (N.succAt v y, y))
    {m : ℕ} (hm1 : 1 ≤ m) (hmL : m < (N.ring X).length)
    (hlo : ∀ i < m, ((N.ringSucc X)^[i] (N.succAt v y, y)).2 ≠ v)
    (hm : ((N.ringSucc X)^[m] (N.succAt v y, y)).2 = v) :
    m < (N.ring (insert v X)).length ∧
      (∀ i < m, (N.ringSucc (insert v X))^[i] (N.succAt v y, y) = (N.ringSucc X)^[i] (N.succAt v y, y)) ∧
      (∀ i, m ≤ i → i < (N.ring (insert v X)).length →
        ((N.ringSucc (insert v X))^[i] (N.succAt v y, y)).1 = v) ∧
      (N.ringSucc (insert v X))^[(N.ring (insert v X)).length - 1] (N.succAt v y, y) = (v, y) := by
  have hagree : ∀ i < m,
      (N.ringSucc (insert v X))^[i] (N.succAt v y, y) = (N.ringSucc X)^[i] (N.succAt v y, y) := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      have hmem := N.mem_cutList.mp (N.osB_iter_mem hs i)
      have hne := hlo i (by omega)
      have hne' := hlo (i + 1) hi
      rw [Function.iterate_succ_apply'] at hne'
      generalize (N.ringSucc X)^[i] (N.succAt v y, y) = e at hmem hne hne' ⊢
      obtain ⟨p, q⟩ := e
      exact (N.osB_stepBoth hmem.1 hmem.2.1 hne hmem.2.2).1 hne'
  have hm' : ((N.ringSucc (insert v X))^[m] (N.succAt v y, y)).1 = v := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Function.iterate_succ_apply', hagree k (by omega)]
    have hmem := N.mem_cutList.mp (N.osB_iter_mem hs k)
    have hne := hlo k (by omega)
    rw [Function.iterate_succ_apply'] at hm
    generalize (N.ringSucc X)^[k] (N.succAt v y, y) = e at hmem hne hm ⊢
    obtain ⟨p, q⟩ := e
    exact (N.osB_stepBoth hmem.1 hmem.2.1 hne hmem.2.2).2 hm
  have hL3' := (N.ring_cycle hXv).2.1
  have hsX : N.succAt v y ∈ X := (N.mem_cutList.mp hs).1
  have hmL' : m < (N.ring (insert v X)).length := by
    by_contra hge
    rcases Nat.lt_or_ge (N.ring (insert v X)).length m with hlt | hle
    · have h1 := hagree _ hlt
      rw [hper'] at h1
      have := N.osB_orbit_inj hX hrot (i := (N.ring (insert v X)).length) (j := 0) (by omega) (by omega) h1.symm
      omega
    · rw [show m = (N.ring (insert v X)).length by omega, hper'] at hm'
      exact hv (hm' ▸ hsX)
  have hstep : ∀ i, ((N.ringSucc (insert v X))^[i] (N.succAt v y, y)).1 = v →
      ((N.ringSucc (insert v X))^[i + 1] (N.succAt v y, y)).1 = v ∨
        (((N.ringSucc (insert v X))^[i] (N.succAt v y, y)).2 = y ∧
          (N.ringSucc (insert v X))^[i + 1] (N.succAt v y, y) = (N.succAt v y, y)) := by
    intro i hi
    have hmem := N.mem_cutList.mp (N.osB_iter_mem hs' i)
    rw [Function.iterate_succ_apply']
    generalize (N.ringSucc (insert v X))^[i] (N.succAt v y, y) = e at hi hmem ⊢
    obtain ⟨p, q⟩ := e
    dsimp only at hi hmem ⊢
    rw [hi] at hmem ⊢
    exact N.osB_stepXv huniq hmem.2.1 hmem.2.2
  have hhi : ∀ d, m + d < (N.ring (insert v X)).length →
      ((N.ringSucc (insert v X))^[m + d] (N.succAt v y, y)).1 = v := by
    intro d
    induction d with
    | zero => exact fun _ => hm'
    | succ d ih =>
      intro hd
      rcases hstep _ (ih (by omega)) with h | ⟨-, h⟩
      · exact h
      · exfalso
        have := N.osB_orbit_inj hXv hrot' (i := m + d + 1) (j := 0) (by omega) (by omega) (by rw [h]; rfl)
        omega
  refine ⟨hmL', hagree, fun i hi1 hi2 => ?_, ?_⟩
  · have h := hhi (i - m) (by omega)
    rwa [show m + (i - m) = i by omega] at h
  · have hL := hhi ((N.ring (insert v X)).length - 1 - m) (by omega)
    rw [show m + ((N.ring (insert v X)).length - 1 - m) = (N.ring (insert v X)).length - 1 by omega] at hL
    rcases hstep _ hL with h | ⟨h1, -⟩
    · exfalso
      rw [show (N.ring (insert v X)).length - 1 + 1 = (N.ring (insert v X)).length by omega, hper'] at h
      exact hv (h ▸ hsX)
    · exact Prod.ext hL h1

/-- Two cyclic words on `0, …, L - 1` and `0, …, L' - 1` that agree with their tags before `m`, have letter `v`
from `m` on (and not before), and end with the same tag, have the same passages. -/
private theorem osB_assemble {L L' m : ℕ} (w w' : ℕ → Fin n) (g g' : ℕ → Tri n) (v : Fin n)
    (hm : 1 ≤ m) (hmL : m < L) (hmL' : m < L')
    (hlo : ∀ i < m, w i ≠ v) (hhi : ∀ i, m ≤ i → i < L → w i = v) (hhi' : ∀ i, m ≤ i → i < L' → w' i = v)
    (hw : ∀ i < m, w' i = w i) (hg : ∀ i < m, g' i = g i) (hlast : g' (L' - 1) = g (L - 1)) :
    ((List.range L).filter (fun i => decide (w i ≠ w ((i + 1) % L)))).map (fun i => (w i, some (g i))) =
      ((List.range L').filter (fun i => decide (w' i ≠ w' ((i + 1) % L')))).map
        (fun i => (w' i, some (g' i))) := by
  rw [osB_split w (fun i => (w i, some (g i))) v hm hmL hlo hhi,
    osB_split w' (fun i => (w' i, some (g' i))) v hm hmL' (fun i hi => hw i hi ▸ hlo i hi) hhi']
  have hfil : (List.range m).filter (fun i => decide (w i ≠ w (i + 1))) =
      (List.range m).filter (fun i => decide (w' i ≠ w' (i + 1))) := by
    apply List.filter_congr
    intro i hi
    have hi' := List.mem_range.mp hi
    have h1 : w' (i + 1) = w (i + 1) := by
      rcases Nat.lt_or_ge (i + 1) m with h | h
      · exact hw _ h
      · rw [hhi' _ h (by omega), hhi _ h (by omega)]
    rw [hw i hi', h1]
  rw [hfil]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp (List.mem_of_mem_filter hi)
    rw [hw i hi', hg i hi']
  · show [(w (L - 1), some (g (L - 1)))] = [(w' (L' - 1), some (g' (L' - 1)))]
    rw [hhi (L - 1) (by omega) (by omega), hhi' (L' - 1) (by omega) (by omega), hlast]

/-- The letter `if e ∈ Z then y else x` of a cut edge `e = (x, v)` of `X` is `v` when `Z` holds the edges from `X` to
`v`. -/
private theorem osB_letter_in {X : Finset (Fin n)} {v : Fin n} {Z : Finset (Fin n × Fin n)}
    (hZin : ∀ x ∈ X, (x, v) ∈ dirEdges N.faces → upair x v ∈ Z) {e : Fin n × Fin n} (he : e ∈ N.cutList X)
    (hev : e.2 = v) : (if upair e.1 e.2 ∈ Z then e.2 else e.1) = v := by
  obtain ⟨p, q⟩ := e
  obtain ⟨hp, -, hd⟩ := N.mem_cutList.mp he
  dsimp only at hev hp hd ⊢
  rw [hev] at hd ⊢
  rw [if_pos (hZin p hp hd)]

/-- The letter of a cut edge `e = (v, y)` of `X + v` is `v` when `Z` holds no edge from `v` out of `X + v`. -/
private theorem osB_letter_out {X : Finset (Fin n)} {v : Fin n} {Z : Finset (Fin n × Fin n)}
    (hZout : ∀ y, y ∉ insert v X → (v, y) ∈ dirEdges N.faces → upair v y ∉ Z) {e : Fin n × Fin n}
    (he : e ∈ N.cutList (insert v X)) (hev : e.1 = v) : (if upair e.1 e.2 ∈ Z then e.2 else e.1) = v := by
  obtain ⟨p, q⟩ := e
  obtain ⟨-, hq, hd⟩ := N.mem_cutList.mp he
  dsimp only at hev hq hd ⊢
  rw [hev] at hd ⊢
  rw [if_neg (hZout q hq hd)]

/-- The letter of a cut edge of `X` not ending at `v ∉ X` is not `v`. -/
private theorem osB_letter_ne {X : Finset (Fin n)} {v : Fin n} (hv : v ∉ X) (Z : Finset (Fin n × Fin n))
    {e : Fin n × Fin n} (he : e ∈ N.cutList X) (hev : e.2 ≠ v) : (if upair e.1 e.2 ∈ Z then e.2 else e.1) ≠ v := by
  have h1 := (N.mem_cutList.mp he).1
  split_ifs
  · exact hev
  · exact fun h => hv (h ▸ h1)

/-- A word with the tags of the ring of a good set, and any word with tags, whose passages are rotations of each other
and not empty, have the same normal form. -/
private theorem osB_nfRow_congr {X : Finset (Fin n)} (hX : N.Good X) {W W' : List (Fin n)} {G' : List (Tri n)}
    (c : ℕ) (hW : W.length = (N.ring X).length) (hrot : N.osB_pass W (N.ringFaces X) ~r N.osB_pass W' G')
    (hne : N.osB_pass W (N.ringFaces X) ≠ []) :
    N.nfRow W (N.ringFaces X) c = N.nfRow W' G' c := by
  have hmv : moveCols W ≠ [] := by
    intro h
    apply hne
    rw [osB_pass, h, List.map_nil]
  have hne' : N.osB_pass W' G' ≠ [] := by
    intro h
    apply hne
    rw [← List.length_eq_zero_iff, hrot.perm.length_eq, h, List.length_nil]
  have hmv' : moveCols W' ≠ [] := by
    intro h
    apply hne'
    rw [osB_pass, h, List.map_nil]
  obtain ⟨t, hmin, heq⟩ := N.osB_nfRow W (N.ringFaces X) c hmv
  obtain ⟨t', hmin', heq'⟩ := N.osB_nfRow W' G' c hmv'
  have h1 : N.osB_pass W (N.ringFaces X) ~r (N.osB_pass W (N.ringFaces X)).rotate t := ⟨t, rfl⟩
  have h2 : N.osB_pass W' G' ~r (N.osB_pass W' G').rotate t' := ⟨t', rfl⟩
  have hQ : (N.osB_pass W (N.ringFaces X)).rotate t = (N.osB_pass W' G').rotate t' := by
    refine osB_rot_unique (fun p : Fin n × Option (Tri n) => (p.2.map N.faceIdx).getD 0) (N.v0, none)
      ((h1.symm.trans hrot).trans h2) ?_ ?_ hmin hmin'
    · rw [List.map_rotate, List.nodup_rotate]
      exact N.osB_keys_nodup hX W hW
    · intro h
      apply hne
      rw [← List.length_eq_zero_iff, ← List.length_rotate _ t, h, List.length_nil]
  rw [heq, heq', hQ]

/-- For a set `X`, a vertex `v ∉ X` with `X` and `X + v` good, and a state `Z` holding every edge from `X` to `v` and
no edge from `v` out of `X + v`: the normal forms on the rings of `X` and `X + v` agree. -/
private theorem osB_common {X : Finset (Fin n)} {v : Fin n} {Z : Finset (Fin n × Fin n)} (c : ℕ)
    (hX : N.Good X) (hXv : N.Good (insert v X)) (hv : v ∉ X)
    (hZin : ∀ x ∈ X, (x, v) ∈ dirEdges N.faces → upair x v ∈ Z)
    (hZout : ∀ y, y ∉ insert v X → (v, y) ∈ dirEdges N.faces → upair v y ∉ Z) :
    N.nfRow (N.ringWord X Z) (N.ringFaces X) c =
      N.nfRow (N.ringWord (insert v X) Z) (N.ringFaces (insert v X)) c := by
  -- a neighbour of `v` in `X` and one outside `X + v`
  obtain ⟨xX, hxX⟩ := hX.1
  obtain ⟨x₀, hx₀Y, hx₀v, hadj₀⟩ := N.osB_exists_nbr hXv.2.2.1 (u := v) (w := xX)
    (by simp) (by simp [hxX]) (fun h => hv (h ▸ hxX))
  have hx₀X : x₀ ∈ X := (Finset.mem_insert.mp (Finset.mem_coe.mp hx₀Y)).resolve_left hx₀v
  obtain ⟨wo, hwo⟩ := hXv.2.1
  have hwo' : wo ∉ insert v X := Finset.mem_compl.mp hwo
  have hwoX : wo ∈ (X : Set (Fin n))ᶜ := fun h => hwo' (Finset.mem_insert_of_mem (Finset.mem_coe.mp h))
  obtain ⟨y₀, hy₀Y, -, hadj₁⟩ := N.osB_exists_nbr hX.2.2.2 (u := v) (w := wo)
    (by simp [hv]) hwoX (fun h => hwo' (h ▸ Finset.mem_insert_self v X))
  have hy₀X : y₀ ∉ X := by simpa using hy₀Y
  -- the neighbour `y ∉ X` of `v` followed by one in `X`, unique
  obtain ⟨y, hvy, hyX, hsy⟩ :=
    N.osB_trans_exists hx₀X hy₀X (N.mem_dirEdges_of_adj hadj₀) (N.mem_dirEdges_of_adj hadj₁)
  have huniq : ∀ y', (v, y') ∈ dirEdges N.faces → y' ∉ X → N.succAt v y' ∈ X → y' = y :=
    fun y' h1 h2 h3 => N.osB_trans_unique hX hXv hv h1 h2 h3 hvy hyX hsy
  obtain ⟨Fc, hFc, hF1, hF2, hF3⟩ :=
    N.exists_face_of_mem_linkOf (N.mem_linkOf_succAt (N.mem_linkSupport_iff.mpr hvy))
  have hxy : (N.succAt v y, y) ∈ dirEdges N.faces := N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hFc hF2)
  have hxv : (N.succAt v y, v) ∈ dirEdges N.faces := N.mem_dirEdges_of_mem_face hFc hF3
  have hyv : y ≠ v := (N.dirEdge_ne hvy).symm
  have hyXv : y ∉ insert v X := by simp [hyX, hyv]
  have hs : (N.succAt v y, y) ∈ N.cutList X := N.mem_cutList.mpr ⟨hsy, hyX, hxy⟩
  have hs' : (N.succAt v y, y) ∈ N.cutList (insert v X) :=
    N.mem_cutList.mpr ⟨Finset.mem_insert_of_mem hsy, hyXv, hxy⟩
  -- the two rings, read from `(succAt v y, y)`
  obtain ⟨a, hrot, hper⟩ := N.osB_orbit hX hs
  obtain ⟨a', hrot', hper'⟩ := N.osB_orbit hXv hs'
  obtain ⟨m, hm1, hmL, hlo, hhi, hlast⟩ := N.osB_sideX hX hv huniq hyv hs hxv hrot hper
  obtain ⟨hmL', hagree, hhi', hlast'⟩ :=
    N.osB_sideXv hX hXv hv huniq hs hs' hrot hrot' hper' hm1 hmL hlo (hhi m le_rfl hmL)
  have hP : ∀ X' : Finset (Fin n), ∀ {b : ℕ},
      (N.ring X').rotate b =
        (List.range (N.ring X').length).map (fun i => (N.ringSucc X')^[i] (N.succAt v y, y)) →
      N.osB_pass (N.ringWord X' Z) (N.ringFaces X') ~r
        ((List.range (N.ring X').length).filter (fun i => decide (
          (fun e : Fin n × Fin n => if upair e.1 e.2 ∈ Z then e.2 else e.1) ((N.ringSucc X')^[i] (N.succAt v y, y)) ≠
          (fun e : Fin n × Fin n => if upair e.1 e.2 ∈ Z then e.2 else e.1)
            ((N.ringSucc X')^[(i + 1) % (N.ring X').length] (N.succAt v y, y))))).map
          (fun i => ((fun e : Fin n × Fin n => if upair e.1 e.2 ∈ Z then e.2 else e.1)
            ((N.ringSucc X')^[i] (N.succAt v y, y)),
            some ((fun e : Fin n × Fin n => N.faceOf e.1 e.2) ((N.ringSucc X')^[i] (N.succAt v y, y))))) := by
    intro X' b hb
    have h := (N.osB_pass_rotate (N.ringWord X' Z) (N.ringFaces X') (by simp [ringWord, ringFaces]) b).symm
    rwa [ringWord, ringFaces, ← List.map_rotate, ← List.map_rotate, hb, List.map_map, List.map_map,
      ← ringWord, ← ringFaces, osB_pass_range] at h
  have hchain := osB_assemble
    (fun i => (fun e : Fin n × Fin n => if upair e.1 e.2 ∈ Z then e.2 else e.1) ((N.ringSucc X)^[i] (N.succAt v y, y)))
    (fun i => (fun e : Fin n × Fin n => if upair e.1 e.2 ∈ Z then e.2 else e.1)
      ((N.ringSucc (insert v X))^[i] (N.succAt v y, y)))
    (fun i => (fun e : Fin n × Fin n => N.faceOf e.1 e.2) ((N.ringSucc X)^[i] (N.succAt v y, y)))
    (fun i => (fun e : Fin n × Fin n => N.faceOf e.1 e.2) ((N.ringSucc (insert v X))^[i] (N.succAt v y, y)))
    v hm1 hmL hmL'
    (fun i hi => N.osB_letter_ne hv Z (N.osB_iter_mem hs i) (hlo i hi))
    (fun i hi1 hi2 => N.osB_letter_in hZin (N.osB_iter_mem hs i) (hhi i hi1 hi2))
    (fun i hi1 hi2 => N.osB_letter_out hZout (N.osB_iter_mem hs' i) (hhi' i hi1 hi2))
    (fun i hi => by simp only [hagree i hi])
    (fun i hi => by simp only [hagree i hi])
    (by simp only [hlast, hlast', N.faceOf_eq_of_mem hFc hF1, N.faceOf_eq_of_mem hFc hF3])
  refine N.osB_nfRow_congr hX c (by simp [ringWord]) (((hP X hrot).trans ?_).trans (hP (insert v X) hrot').symm) ?_
  · rw [hchain]
  · intro h
    have hlen := (hP X hrot).perm.length_eq
    rw [h, List.length_nil, osB_split _ _ v hm1 hmL
      (fun i hi => N.osB_letter_ne hv Z (N.osB_iter_mem hs i) (hlo i hi))
      (fun i hi1 hi2 => N.osB_letter_in hZin (N.osB_iter_mem hs i) (hhi i hi1 hi2))] at hlen
    simp at hlen

/-- C4: at the passage of `σ[k]`, `A_k` gives the same normal form on the rings of `σ.X k` and `σ.X (k + 1)`. -/
theorem passage_common {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {k : ℕ} (hk : 1 ≤ k) (hk' : k + 2 ≤ n) :
    N.nfRow (N.ringWord (σ.X k) (N.boxMin σ k)) (N.ringFaces (σ.X k)) c =
      N.nfRow (N.ringWord (σ.X (k + 1)) (N.boxMin σ k)) (N.ringFaces (σ.X (k + 1))) c := by
  have hkn : k < n := by omega
  have hXk := σ.X_succ hkn
  have hgood := h.1 (k + 1) (by omega) (by omega)
  rw [hXk] at hgood ⊢
  have hrk : σ.rk (σ.val[k]'(by rw [σ.length_eq]; exact hkn)) = k := σ.rk_getElem _
  refine N.osB_common c (h.1 k hk hkn) hgood (σ.getElem_not_mem_X hkn) ?_ ?_
  · intro x hx hxv
    refine (N.boxMin_inBox σ k).2 _ (N.upair_mem_uedges hxv) ?_
    rw [σ.late_upair, hrk]
    have := σ.mem_X.mp hx
    omega
  · intro y hy hvy hmem
    have h1 := ((N.boxMin_inBox σ k).1 _ hmem).2
    rw [σ.early_upair, hrk] at h1
    have h2 : ¬ σ.rk y < k + 1 := by
      rw [← σ.mem_X, hXk]
      exact hy
    omega

/-- A set of positions of a cycle of length `m`, closed under the successor `i ↦ (i + 1) % m` and holding a position
`i₀ < m`, holds every position. -/
theorem osC_cycle_all {m : ℕ} {D : Finset ℕ} (hD : ∀ i ∈ D, (i + 1) % m ∈ D) {i₀ : ℕ} (hi₀ : i₀ ∈ D)
    (hi₀m : i₀ < m) : ∀ j < m, j ∈ D := by
  have key : ∀ t, (i₀ + t) % m ∈ D := by
    intro t
    induction t with
    | zero => simpa [Nat.mod_eq_of_lt hi₀m] using hi₀
    | succ t ih =>
      have h := hD _ ih
      rwa [Nat.mod_add_mod, Nat.add_assoc] at h
  intro j hj
  have h := key (j + m - i₀)
  rwa [show i₀ + (j + m - i₀) = j + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj] at h

/-- The counting core of a chain step. On a cycle of `m ≥ 2` positions, position `i` costs `F i a b`, where `a, b`
are the bits at `i` and `i + 1`; unequal bits cost `1`, and `F i 0 0 + F i 1 1 = 1`. Let `x ≤ b` be bit vectors of
total cost at most `c` that differ somewhere. If raising any one bit of `x` that is raised in `b` gives a total cost
above `c`, then `x` is `0` and `b` is `1` at every position, the cost of `x` is `c`, and `m = 2c`. -/
theorem osC_core {m c : ℕ} (hm : 2 ≤ m) (F : ℕ → Bool → Bool → ℕ)
    (hF : ∀ i < m, F i true false = 1 ∧ F i false true = 1 ∧ F i false false + F i true true = 1)
    {x b : ℕ → Bool} (hxb : ∀ i < m, x i = true → b i = true)
    (hne : ∃ i < m, x i = false ∧ b i = true)
    (hx : ∑ i ∈ Finset.range m, F i (x i) (x ((i + 1) % m)) ≤ c)
    (hb : ∑ i ∈ Finset.range m, F i (b i) (b ((i + 1) % m)) ≤ c)
    (hmin : ∀ j < m, x j = false → b j = true →
      c < ∑ i ∈ Finset.range m, F i (Function.update x j true i) (Function.update x j true ((i + 1) % m))) :
    (∀ i < m, x i = false ∧ b i = true) ∧ ∑ i ∈ Finset.range m, F i (x i) (x ((i + 1) % m)) = c ∧
      m = 2 * c := by
  classical
  set D := (Finset.range m).filter (fun i => x i = false ∧ b i = true) with hDdef
  have hmemD : ∀ j < m, (j ∈ D ↔ x j = false ∧ b j = true) := fun j hj => by
    simp [hDdef, hj]
  have hsucc_lt : ∀ i, (i + 1) % m < m := fun i => Nat.mod_lt _ (by omega)
  have hsucc_ne : ∀ i < m, i ≠ (i + 1) % m := by
    intro i hi h
    rcases Nat.lt_or_ge (i + 1) m with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at h
      omega
    · have h'' : i + 1 = m := by omega
      rw [h'', Nat.mod_self] at h
      omega
  -- raising the bits `j ∈ D` one at a time, the changes of the cost at position `i` add up to its change from `x`
  -- to `b`, plus `1` when both ends of `i` are in `D`
  have hloc : ∀ i < m, ∑ j ∈ D, ((F i (Function.update x j true i) (Function.update x j true ((i + 1) % m)) : ℤ) -
      F i (x i) (x ((i + 1) % m))) =
      (F i (b i) (b ((i + 1) % m)) : ℤ) - F i (x i) (x ((i + 1) % m)) +
        if i ∈ D ∧ (i + 1) % m ∈ D then 1 else 0 := by
    intro i hi
    have hne' := hsucc_ne i hi
    have hterm : ∀ j, ((F i (Function.update x j true i) (Function.update x j true ((i + 1) % m)) : ℤ) -
        F i (x i) (x ((i + 1) % m))) =
        (if j = i then ((F i true (x ((i + 1) % m)) : ℤ) - F i (x i) (x ((i + 1) % m))) else 0) +
        (if j = (i + 1) % m then ((F i (x i) true : ℤ) - F i (x i) (x ((i + 1) % m))) else 0) := by
      intro j
      by_cases h1 : j = i
      · subst h1
        simp [hne'.symm, hne']
      · by_cases h2 : j = (i + 1) % m
        · subst h2
          simp [hne', h1]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    obtain ⟨h10, h01, h0011⟩ := hF i hi
    have hxbi := hxb i hi
    have hxbi' := hxb _ (hsucc_lt i)
    simp only [hmemD i hi, hmemD _ (hsucc_lt i)]
    revert hxbi hxbi'
    cases x i <;> cases b i <;> cases x ((i + 1) % m) <;> cases b ((i + 1) % m) <;> simp
    omega
  -- summed over the positions
  have hid : ∑ j ∈ D, (((∑ i ∈ Finset.range m, F i (Function.update x j true i)
        (Function.update x j true ((i + 1) % m)) : ℕ) : ℤ) -
        ((∑ i ∈ Finset.range m, F i (x i) (x ((i + 1) % m)) : ℕ) : ℤ)) =
      ((∑ i ∈ Finset.range m, F i (b i) (b ((i + 1) % m)) : ℕ) : ℤ) -
        ((∑ i ∈ Finset.range m, F i (x i) (x ((i + 1) % m)) : ℕ) : ℤ) +
        (((Finset.range m).filter (fun i => i ∈ D ∧ (i + 1) % m ∈ D)).card : ℤ) := by
    have h1 : ∀ j ∈ D, (((∑ i ∈ Finset.range m, F i (Function.update x j true i)
        (Function.update x j true ((i + 1) % m)) : ℕ) : ℤ) -
        ((∑ i ∈ Finset.range m, F i (x i) (x ((i + 1) % m)) : ℕ) : ℤ)) =
        ∑ i ∈ Finset.range m, ((F i (Function.update x j true i) (Function.update x j true ((i + 1) % m)) : ℤ) -
          F i (x i) (x ((i + 1) % m))) := by
      intro j _
      push_cast
      rw [Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm,
      Finset.sum_congr rfl (fun i hi => hloc i (Finset.mem_range.mp hi)), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_boole]
    push_cast
    ring
  -- each raised bit costs more than `c`
  have hlow : (D.card : ℤ) * ((c : ℤ) + 1 - ((∑ i ∈ Finset.range m, F i (x i) (x ((i + 1) % m)) : ℕ) : ℤ)) ≤
      ∑ j ∈ D, (((∑ i ∈ Finset.range m, F i (Function.update x j true i)
        (Function.update x j true ((i + 1) % m)) : ℕ) : ℤ) -
        ((∑ i ∈ Finset.range m, F i (x i) (x ((i + 1) % m)) : ℕ) : ℤ)) := by
    have := Finset.card_nsmul_le_sum D (fun j => (((∑ i ∈ Finset.range m, F i (Function.update x j true i)
        (Function.update x j true ((i + 1) % m)) : ℕ) : ℤ) -
        ((∑ i ∈ Finset.range m, F i (x i) (x ((i + 1) % m)) : ℕ) : ℤ)))
      ((c : ℤ) + 1 - ((∑ i ∈ Finset.range m, F i (x i) (x ((i + 1) % m)) : ℕ) : ℤ)) (fun j hj => by
        have hjm : j < m := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        obtain ⟨h1, h2⟩ := (hmemD j hjm).mp hj
        have := hmin j hjm h1 h2
        simp only
        omega)
    simpa using this
  have key := hid ▸ hlow
  have hP : ((Finset.range m).filter (fun i => i ∈ D ∧ (i + 1) % m ∈ D)).card ≤ D.card :=
    Finset.card_le_card fun i hi => (Finset.mem_filter.mp hi).2.1
  have hcfg : ∀ i ∈ (Finset.range m).filter (fun i => i ∈ D ∧ (i + 1) % m ∈ D), i ∈ D :=
    fun i hi => (Finset.mem_filter.mp hi).2.1
  clear hid hlow hloc hmin
  set Ex := ∑ i ∈ Finset.range m, F i (x i) (x ((i + 1) % m)) with hExdef
  set Eb := ∑ i ∈ Finset.range m, F i (b i) (b ((i + 1) % m)) with hEbdef
  set P := ((Finset.range m).filter (fun i => i ∈ D ∧ (i + 1) % m ∈ D)).card with hPdef
  have hb' : (Eb : ℤ) ≤ c := by exact_mod_cast hb
  have hx' : (Ex : ℤ) ≤ c := by exact_mod_cast hx
  have hP' : (P : ℤ) ≤ D.card := by exact_mod_cast hP
  obtain ⟨i₀, hi₀, hxi₀, hbi₀⟩ := hne
  have hi₀D : i₀ ∈ D := (hmemD i₀ hi₀).mpr ⟨hxi₀, hbi₀⟩
  by_cases hall : ∀ i ∈ D, (i + 1) % m ∈ D
  · have hall' := osC_cycle_all hall hi₀D hi₀
    have hDm : m ≤ D.card := by
      have := Finset.card_le_card (s := Finset.range m) (t := D) fun i hi => hall' i (Finset.mem_range.mp hi)
      simpa using this
    have h2 : (2 : ℤ) ≤ D.card := by exact_mod_cast le_trans hm hDm
    have hEx : Ex = c := by
      by_contra hne'
      have hlt : (Ex : ℤ) < c := by
        have := lt_of_le_of_ne hx hne'
        exact_mod_cast this
      nlinarith [mul_pos (show (0 : ℤ) < (D.card : ℤ) - 1 by linarith) (show (0 : ℤ) < (c : ℤ) - Ex by linarith)]
    have hEb : Eb = c := by
      rw [hEx, add_sub_cancel_left, mul_one] at key
      have : (c : ℤ) ≤ Eb := by linarith
      exact le_antisymm hb (by exact_mod_cast this)
    have hall2 : ∀ i < m, x i = false ∧ b i = true := fun i hi => (hmemD i hi).mp (hall' i hi)
    refine ⟨hall2, hEx, ?_⟩
    have e1 : Ex = ∑ i ∈ Finset.range m, F i false false :=
      Finset.sum_congr rfl fun i hi => by
        rw [(hall2 i (Finset.mem_range.mp hi)).1, (hall2 _ (hsucc_lt i)).1]
    have e2 : Eb = ∑ i ∈ Finset.range m, F i true true :=
      Finset.sum_congr rfl fun i hi => by
        rw [(hall2 i (Finset.mem_range.mp hi)).2, (hall2 _ (hsucc_lt i)).2]
    have e3 : ∑ i ∈ Finset.range m, (F i false false + F i true true) = m := by
      rw [Finset.sum_congr rfl fun i hi => (hF i (Finset.mem_range.mp hi)).2.2]
      simp
    rw [Finset.sum_add_distrib, ← e1, ← e2, hEx, hEb] at e3
    omega
  · exfalso
    obtain ⟨i₁, hi₁⟩ := not_forall.mp hall
    obtain ⟨hi₁D, hi₁'⟩ := Classical.not_imp.mp hi₁
    have hlt : P < D.card := by
      apply Finset.card_lt_card
      refine ⟨hcfg, fun hsub => ?_⟩
      exact hi₁' (Finset.mem_filter.mp (hsub hi₁D)).2.2
    have hlt' : (P : ℤ) + 1 ≤ D.card := by exact_mod_cast hlt
    have h1 : (1 : ℤ) ≤ D.card := by exact_mod_cast Finset.card_pos.mpr ⟨i₀, hi₀D⟩
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (D.card : ℤ) - 1 by linarith) (show (0 : ℤ) ≤ (c : ℤ) - Ex by linarith)]

/-- For `i` a ring position, `ringU X i` is the unordered pair of the `i`-th ring edge. -/
theorem osC_ringU_eq (X : Finset (Fin n)) {i : ℕ} (hi : i < (N.ring X).length) :
    N.ringU X i = upair (N.ring X)[i].1 (N.ring X)[i].2 := by
  simp [ringU, List.getElem?_eq_getElem hi]

/-- The ring edges of a good set are cut edges: first end inside, second end outside, a directed edge. -/
theorem osC_ring_cut {X : Finset (Fin n)} (hX : N.Good X) {i : ℕ} (hi : i < (N.ring X).length) :
    (N.ring X)[i].1 ∈ X ∧ (N.ring X)[i].2 ∉ X ∧ (N.ring X)[i] ∈ dirEdges N.faces :=
  N.mem_cutList.mp ((N.ring_cycle hX).1.subset (List.getElem_mem hi))

/-- Two pairs from `X` to its complement with the same unordered pair are equal. -/
theorem osC_upair_cut_inj {X : Finset (Fin n)} {p q p' q' : Fin n} (hp : p ∈ X) (hq : q ∉ X) (hp' : p' ∈ X)
    (hq' : q' ∉ X) (h : upair p q = upair p' q') : p = p' ∧ q = q' := by
  have e1 : min p q = min p' q' := congrArg Prod.fst h
  have e2 : max p q = max p' q' := congrArg Prod.snd h
  have hp1 : p = p' ∨ p = q' := by
    rcases le_total p q with a | a
    · rw [min_eq_left a] at e1
      rw [e1]
      exact min_choice p' q'
    · rw [max_eq_left a] at e2
      rw [e2]
      exact max_choice p' q'
  have hq1 : q = p' ∨ q = q' := by
    rcases le_total p q with a | a
    · rw [max_eq_right a] at e2
      rw [e2]
      exact max_choice p' q'
    · rw [min_eq_right a] at e1
      rw [e1]
      exact min_choice p' q'
  exact ⟨hp1.resolve_right (fun e => hq' (e ▸ hp)), hq1.resolve_left (fun e => hq (e ▸ hp'))⟩

/-- Distinct positions of the ring of a good set carry distinct unordered pairs. -/
theorem osC_ringU_inj {X : Finset (Fin n)} (hX : N.Good X) {i j : ℕ} (hi : i < (N.ring X).length)
    (hj : j < (N.ring X).length) (h : N.ringU X i = N.ringU X j) : i = j := by
  rw [N.osC_ringU_eq X hi, N.osC_ringU_eq X hj] at h
  obtain ⟨a1, a2, -⟩ := N.osC_ring_cut hX hi
  obtain ⟨b1, b2, -⟩ := N.osC_ring_cut hX hj
  obtain ⟨e1, e2⟩ := osC_upair_cut_inj a1 a2 b1 b2 h
  have hnd : (N.ring X).Nodup := (N.ring_cycle hX).1.nodup_iff.mpr (N.cutList_nodup X)
  exact hnd.getElem_inj_iff.mp (Prod.ext e1 e2)

/-- The members of `ringSet X` are the pairs `ringU X i` of the ring positions `i`. -/
theorem osC_mem_ringSet (X : Finset (Fin n)) {e : Fin n × Fin n} :
    e ∈ N.ringSet X ↔ ∃ i < (N.ring X).length, N.ringU X i = e := by
  simp only [ringSet, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact ⟨i, hi, N.osC_ringU_eq X hi⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, List.getElem_mem hi, (N.osC_ringU_eq X hi).symm⟩

/-- A directed edge from a good set `X` to its complement is, as an unordered pair, in `ringSet X`. -/
theorem osC_cut_mem_ringSet {X : Finset (Fin n)} (hX : N.Good X) {p q : Fin n} (hp : p ∈ X) (hq : q ∉ X)
    (hpq : (p, q) ∈ dirEdges N.faces) : upair p q ∈ N.ringSet X := by
  have hmem : (p, q) ∈ N.ring X := (N.ring_cycle hX).1.symm.subset (N.mem_cutList.mpr ⟨hp, hq, hpq⟩)
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(p, q), hmem, rfl⟩)

/-- Between two states of chain `k`, an edge of the second missing from the first is a ring edge of
`σ.X (k + 1)`: one end has rank at most `k`, the other rank above `k`. -/
theorem osC_sdiff_ringSet {σ : Order n} {k : ℕ} (hX : N.Good (σ.X (k + 1))) {x B : Finset (Fin n × Fin n)}
    (hx : N.Between σ k x) (hB : N.Between σ k B) {e : Fin n × Fin n} (heB : e ∈ B) (hex : e ∉ x) :
    e ∈ N.ringSet (σ.X (k + 1)) := by
  obtain ⟨heu, hearly⟩ := hB.1 e heB
  have hlate : ¬σ.late e ≤ k := fun h => hex (hx.2 e heu h)
  obtain ⟨hdir, hlt⟩ := N.mem_uedges.mp heu
  have hup : upair e.1 e.2 = e := by
    simp only [upair, min_eq_left hlt.le, max_eq_right hlt.le, Prod.mk.eta]
  simp only [Order.early, Order.late] at hearly hlate
  by_cases h1 : σ.rk e.1 < k + 1
  · have h2 : ¬σ.rk e.2 < k + 1 := by omega
    rw [← hup]
    exact N.osC_cut_mem_ringSet hX (σ.mem_X.mpr h1) (fun h => h2 (σ.mem_X.mp h)) hdir
  · have h2 : σ.rk e.2 < k + 1 := by omega
    rw [← hup, upair_comm]
    exact N.osC_cut_mem_ringSet hX (σ.mem_X.mpr h2) (fun h => h1 (σ.mem_X.mp h)) (N.dirEdges_symm _ hdir)

/-- Consecutive ring edges of a good set share exactly one end, in the same coordinate. -/
theorem osC_ring_next {X : Finset (Fin n)} (hX : N.Good X) {i : ℕ} (hi : i < (N.ring X).length) :
    ((N.ring X)[i].1 = ((N.ring X)[(i + 1) % (N.ring X).length]'(Nat.mod_lt _ (by omega))).1 ∨
      (N.ring X)[i].2 = ((N.ring X)[(i + 1) % (N.ring X).length]'(Nat.mod_lt _ (by omega))).2) ∧
    (N.ring X)[i] ≠ (N.ring X)[(i + 1) % (N.ring X).length]'(Nat.mod_lt _ (by omega)) := by
  rw [← (N.ring_cycle hX).2.2 i hi]
  have hcut : (N.ring X)[i] ∈ N.cutList X := (N.ring_cycle hX).1.subset (List.getElem_mem hi)
  have hne := N.ringSucc_ne hcut
  generalize (N.ring X)[i] = r at hcut hne ⊢
  obtain ⟨x, y⟩ := r
  obtain ⟨hx, hy, hxy⟩ := N.mem_cutList.mp hcut
  obtain ⟨z, -, -, -, hs⟩ := N.ringSucc_spec hx hy hxy
  refine ⟨?_, fun h => hne h.symm⟩
  rw [hs]
  split_ifs <;> simp

/-- Adding an edge of a state `B` of chain `k` to a state `x` of chain `k` gives a state of chain `k`. -/
theorem osC_between_insert {σ : Order n} {k : ℕ} {x B : Finset (Fin n × Fin n)} (hx : N.Between σ k x)
    (hB : N.Between σ k B) {e : Fin n × Fin n} (he : e ∈ B) : N.Between σ k (insert e x) := by
  refine ⟨fun e' he' => ?_, fun e' he' hl => Finset.mem_insert_of_mem (hx.2 e' he' hl)⟩
  rcases Finset.mem_insert.mp he' with rfl | h
  · exact hB.1 _ he
  · exact hx.1 e' h

/-- The two cases of a chain step: a flip of the least qualifying ring position, or the tube when no position
qualifies. -/
theorem osC_chainStep_cases (σ : Order n) (X : Finset (Fin n)) (c : ℕ) (x z : Finset (Fin n × Fin n)) :
    (∃ i, i < (N.ring X).length ∧ N.ringU X i ∈ z ∧ N.ringU X i ∉ x ∧
        N.energy σ (insert (N.ringU X i) x) ≤ c ∧ N.chainStep σ X c x z = .flip i) ∨
      (N.chainStep σ X c x z = .tube ∧ ∀ i < (N.ring X).length,
        ¬(N.ringU X i ∈ z ∧ N.ringU X i ∉ x ∧ N.energy σ (insert (N.ringU X i) x) ≤ c)) := by
  unfold chainStep
  split
  next i hfind =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    simp only [decide_eq_true_eq] at hp
    exact Or.inl ⟨i, List.mem_range.mp hmem, hp.1, hp.2.1, hp.2.2, rfl⟩
  next hfind =>
    refine Or.inr ⟨rfl, fun i hi => ?_⟩
    have := List.find?_eq_none.mp hfind i (List.mem_range.mpr hi)
    simpa using this

/-- The list of chain states starts at its initial state. -/
theorem osC_chainStates_cons (σ : Order n) (X : Finset (Fin n)) (c fuel : ℕ) (x z : Finset (Fin n × Fin n)) :
    ∃ t, N.chainStates σ X c fuel x z = x :: t := by
  cases fuel with
  | zero => exact ⟨[], by rw [chainStates]⟩
  | succ f =>
    rw [chainStates]
    split_ifs
    · exact ⟨[], rfl⟩
    · exact ⟨_, rfl⟩

/-- The tube case: if a state `x` of chain `k` below a state `B`, both of energy at most `c`, has no flip of a
ring edge of `B \ x` keeping the energy at most `c`, then `B` is `x` together with the whole ring, `x` misses the
ring, `x` has energy `c`, and the ring has `2c` edges. The energy is read off the ring word, one unit per position
where the word moves. -/
theorem osC_tube {σ : Order n} {k c : ℕ} {X : Finset (Fin n)} (hX : N.Good X)
    (hmoves : ∀ Z, N.Between σ k Z → (moveCols (N.ringWord X Z)).length = N.energy σ Z)
    (hcut : ∀ x B : Finset (Fin n × Fin n), ∀ e, N.Between σ k x → N.Between σ k B → e ∈ B → e ∉ x →
      e ∈ N.ringSet X)
    {B x : Finset (Fin n × Fin n)} (hB : N.Between σ k B) (hBc : N.energy σ B ≤ c)
    (hx : N.Between σ k x) (hxB : x ⊆ B) (hxc : N.energy σ x ≤ c) (hne : x ≠ B)
    (hnone : ∀ i < (N.ring X).length,
      ¬(N.ringU X i ∈ B ∧ N.ringU X i ∉ x ∧ N.energy σ (insert (N.ringU X i) x) ≤ c)) :
    Disjoint x (N.ringSet X) ∧ x ∪ N.ringSet X = B ∧ N.energy σ x = c ∧ (N.ring X).length = 2 * c := by
  classical
  have hm3 : 3 ≤ (N.ring X).length := (N.ring_cycle hX).2.1
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ → Bool → Bool → ℕ, ∀ i a b, F i a b =
      if (if a then ((N.ring X).getD i (N.v0, N.v0)).2 else ((N.ring X).getD i (N.v0, N.v0)).1) =
        (if b then ((N.ring X).getD ((i + 1) % (N.ring X).length) (N.v0, N.v0)).2
          else ((N.ring X).getD ((i + 1) % (N.ring X).length) (N.v0, N.v0)).1)
      then 0 else 1 := ⟨_, fun _ _ _ => rfl⟩
  have hgetD : ∀ i (hi : i < (N.ring X).length), (N.ring X).getD i (N.v0, N.v0) = (N.ring X)[i] :=
    fun i hi => (List.getElem_eq_getD (h := hi) (N.v0, N.v0)).symm
  have hF : ∀ i < (N.ring X).length,
      F i true false = 1 ∧ F i false true = 1 ∧ F i false false + F i true true = 1 := by
    intro i hi
    have hi1 : (i + 1) % (N.ring X).length < (N.ring X).length := Nat.mod_lt _ (by omega)
    obtain ⟨a1, a2, -⟩ := N.osC_ring_cut hX hi
    obtain ⟨b1, b2, -⟩ := N.osC_ring_cut hX hi1
    obtain ⟨hor, hne'⟩ := N.osC_ring_next hX hi
    simp only [hFdef, hgetD i hi, hgetD _ hi1, if_true, Bool.false_eq_true, if_false]
    refine ⟨?_, ?_, ?_⟩
    · rw [if_neg]
      intro h
      exact a2 (h ▸ b1)
    · rw [if_neg]
      intro h
      exact b2 (h ▸ a1)
    · rcases hor with h | h
      · have h' : (N.ring X)[i].2 ≠ ((N.ring X)[(i + 1) % (N.ring X).length]).2 :=
          fun h2 => hne' (Prod.ext h h2)
        rw [if_pos h, if_neg h']
      · have h' : (N.ring X)[i].1 ≠ ((N.ring X)[(i + 1) % (N.ring X).length]).1 :=
          fun h1 => hne' (Prod.ext h1 h)
        rw [if_neg h', if_pos h]
  have hE : ∀ Z, N.Between σ k Z → N.energy σ Z = ∑ i ∈ Finset.range (N.ring X).length,
      F i (decide (N.ringU X i ∈ Z)) (decide (N.ringU X ((i + 1) % (N.ring X).length) ∈ Z)) := by
    intro Z hZ
    rw [← hmoves Z hZ]
    have hlen : (N.ringWord X Z).length = (N.ring X).length := by simp [ringWord]
    unfold moveCols
    rw [hlen]
    rw [show ((List.range (N.ring X).length).filter fun i =>
        decide ((N.ringWord X Z)[i]? ≠ (N.ringWord X Z)[(i + 1) % (N.ring X).length]?)).length =
        ((Finset.range (N.ring X).length).filter fun i =>
          (N.ringWord X Z)[i]? ≠ (N.ringWord X Z)[(i + 1) % (N.ring X).length]?).card from rfl]
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hi1 : (i + 1) % (N.ring X).length < (N.ring X).length := Nat.mod_lt _ (by omega)
    rw [hFdef, hgetD i hi', hgetD _ hi1, N.osC_ringU_eq X hi', N.osC_ringU_eq X hi1]
    simp only [ringWord, List.getElem?_map, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi1,
      Option.map_some, ne_eq, Option.some.injEq]
    by_cases h1 : upair (N.ring X)[i].1 (N.ring X)[i].2 ∈ Z <;>
      by_cases h2 : upair ((N.ring X)[(i + 1) % (N.ring X).length]).1
        ((N.ring X)[(i + 1) % (N.ring X).length]).2 ∈ Z <;>
      simp [h1, h2]
  have hm2 : 2 ≤ (N.ring X).length := by omega
  have hins : ∀ j < (N.ring X).length, ∀ i < (N.ring X).length,
      decide (N.ringU X i ∈ insert (N.ringU X j) x) =
        Function.update (fun i => decide (N.ringU X i ∈ x)) j true i := by
    intro j hj i hi
    by_cases hij : i = j
    · subst hij
      simp
    · rw [Function.update_of_ne hij]
      have hne' : N.ringU X i ≠ N.ringU X j := fun h => hij (N.osC_ringU_inj hX hi hj h)
      simp [hne']
  obtain ⟨hall, hEx, hm⟩ := osC_core (c := c) hm2 F hF (x := fun i => decide (N.ringU X i ∈ x))
    (b := fun i => decide (N.ringU X i ∈ B))
    (fun i _ h => by
      simp only [decide_eq_true_eq] at h ⊢
      exact hxB h)
    (by
      obtain ⟨e, he⟩ : (B \ x).Nonempty :=
        Finset.sdiff_nonempty.mpr fun h => hne (Finset.Subset.antisymm hxB h)
      obtain ⟨heB, hex⟩ := Finset.mem_sdiff.mp he
      obtain ⟨i, hi, rfl⟩ := (N.osC_mem_ringSet X).mp (hcut x B e hx hB heB hex)
      exact ⟨i, hi, by simpa using hex, by simpa using heB⟩)
    (by
      rw [← hE x hx]
      exact hxc)
    (by
      rw [← hE B hB]
      exact hBc)
    (by
      intro j hj hxj hbj
      have hxj' : N.ringU X j ∉ x := by simpa using hxj
      have hbj' : N.ringU X j ∈ B := by simpa using hbj
      have hlt : c < N.energy σ (insert (N.ringU X j) x) := by
        by_contra hle
        exact hnone j hj ⟨hbj', hxj', not_lt.mp hle⟩
      rw [hE _ (N.osC_between_insert hx hB hbj')] at hlt
      have hsum : ∑ i ∈ Finset.range (N.ring X).length,
          F i (decide (N.ringU X i ∈ insert (N.ringU X j) x))
            (decide (N.ringU X ((i + 1) % (N.ring X).length) ∈ insert (N.ringU X j) x)) =
          ∑ i ∈ Finset.range (N.ring X).length,
            F i (Function.update (fun i => decide (N.ringU X i ∈ x)) j true i)
              (Function.update (fun i => decide (N.ringU X i ∈ x)) j true ((i + 1) % (N.ring X).length)) :=
        Finset.sum_congr rfl fun i hi => by
          rw [hins j hj i (Finset.mem_range.mp hi), hins j hj _ (Nat.mod_lt _ (by omega))]
      rw [hsum] at hlt
      exact hlt)
  refine ⟨?_, ?_, ?_, hm⟩
  · rw [Finset.disjoint_left]
    intro e hex her
    obtain ⟨i, hi, rfl⟩ := (N.osC_mem_ringSet X).mp her
    have h := (hall i hi).1
    simp only [decide_eq_false_iff_not] at h
    exact h hex
  · apply Finset.Subset.antisymm
    · intro e he
      rcases Finset.mem_union.mp he with h | h
      · exact hxB h
      · obtain ⟨i, hi, rfl⟩ := (N.osC_mem_ringSet X).mp h
        have h' := (hall i hi).2
        simpa using h'
    · intro e he
      by_cases hex : e ∈ x
      · exact Finset.mem_union_left _ hex
      · exact Finset.mem_union_right _ (hcut x B e hx hB he hex)
  · rw [hE x hx]
    exact hEx

/-- One chain step from a state `x ≠ B` below the target `B`: the next state is again a state of chain `k` below
`B` of energy at most `c`, strictly closer to `B`; the step is a flip of a new ring edge, or the tube. -/
theorem osC_step {σ : Order n} {k c : ℕ} {X : Finset (Fin n)} (hX : N.Good X)
    (hmoves : ∀ Z, N.Between σ k Z → (moveCols (N.ringWord X Z)).length = N.energy σ Z)
    (hcut : ∀ x B : Finset (Fin n × Fin n), ∀ e, N.Between σ k x → N.Between σ k B → e ∈ B → e ∉ x →
      e ∈ N.ringSet X)
    {B x : Finset (Fin n × Fin n)} (hB : N.Between σ k B) (hBc : N.energy σ B ≤ c)
    (hx : N.Between σ k x) (hxB : x ⊆ B) (hxc : N.energy σ x ≤ c) (hne : x ≠ B) :
    (N.Between σ k (N.applyStep X x (N.chainStep σ X c x B)) ∧ N.applyStep X x (N.chainStep σ X c x B) ⊆ B ∧
      N.energy σ (N.applyStep X x (N.chainStep σ X c x B)) ≤ c ∧
      (B \ N.applyStep X x (N.chainStep σ X c x B)).card < (B \ x).card) ∧
    ((∃ j, N.chainStep σ X c x B = .flip j ∧ N.ringU X j ∉ x ∧
        N.applyStep X x (N.chainStep σ X c x B) = insert (N.ringU X j) x) ∨
      (N.chainStep σ X c x B = .tube ∧ Disjoint x (N.ringSet X) ∧
        N.applyStep X x (N.chainStep σ X c x B) = x ∪ N.ringSet X ∧ N.energy σ x = c ∧
        (N.ring X).length = 2 * c)) := by
  rcases N.osC_chainStep_cases σ X c x B with ⟨i, -, hiB, hix, hic, hst⟩ | ⟨hst, hnone⟩
  · have hap : N.applyStep X x (N.chainStep σ X c x B) = insert (N.ringU X i) x := by
      rw [hst]
      rfl
    rw [hap]
    refine ⟨⟨N.osC_between_insert hx hB hiB, Finset.insert_subset_iff.mpr ⟨hiB, hxB⟩, hic, ?_⟩,
      Or.inl ⟨i, hst, hix, rfl⟩⟩
    rw [Finset.sdiff_insert]
    exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨hiB, hix⟩)
  · obtain ⟨hdisj, hunion, hxc', hm⟩ := N.osC_tube hX hmoves hcut hB hBc hx hxB hxc hne hnone
    have hap : N.applyStep X x (N.chainStep σ X c x B) = x ∪ N.ringSet X := by
      rw [hst]
      rfl
    rw [hap]
    refine ⟨⟨by rw [hunion]; exact hB, by rw [hunion], by rw [hunion]; exact hBc, ?_⟩,
      Or.inr ⟨hst, hdisj, rfl, hxc', hm⟩⟩
    rw [hunion, Finset.sdiff_self, Finset.card_empty]
    exact Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr fun h => hne (Finset.Subset.antisymm hxB h))

/-- The chain from a state `x` below the target `B`, with fuel at least `|B \ x|`: it starts at `x`, ends at `B`,
stays among states of chain `k` of energy at most `c`, and each step is a flip of a new ring edge or the tube. -/
theorem osC_chain {σ : Order n} {k c : ℕ} {X : Finset (Fin n)} (hX : N.Good X)
    (hmoves : ∀ Z, N.Between σ k Z → (moveCols (N.ringWord X Z)).length = N.energy σ Z)
    (hcut : ∀ x B : Finset (Fin n × Fin n), ∀ e, N.Between σ k x → N.Between σ k B → e ∈ B → e ∉ x →
      e ∈ N.ringSet X)
    {B : Finset (Fin n × Fin n)} (hB : N.Between σ k B) (hBc : N.energy σ B ≤ c) :
    ∀ (fuel : ℕ) (x : Finset (Fin n × Fin n)), N.Between σ k x → x ⊆ B → N.energy σ x ≤ c →
      (B \ x).card ≤ fuel → ∀ xs, xs = N.chainStates σ X c fuel x B →
      xs.head? = some x ∧ xs.getLast? = some B ∧ (∀ y ∈ xs, N.Between σ k y ∧ N.energy σ y ≤ c) ∧
      ∀ (i : ℕ) (hi : i + 1 < xs.length),
        (∃ j, N.chainStep σ X c xs[i] B = .flip j ∧ N.ringU X j ∉ xs[i] ∧
            xs[i + 1] = insert (N.ringU X j) xs[i]) ∨
        (N.chainStep σ X c xs[i] B = .tube ∧ Disjoint xs[i] (N.ringSet X) ∧
            xs[i + 1] = xs[i] ∪ N.ringSet X ∧ N.energy σ xs[i] = c ∧ (N.ring X).length = 2 * c) := by
  have hend : ∀ x : Finset (Fin n × Fin n), N.Between σ k x → N.energy σ x ≤ c → x = B →
      [x].head? = some x ∧ [x].getLast? = some B ∧ (∀ y ∈ [x], N.Between σ k y ∧ N.energy σ y ≤ c) ∧
      ∀ (i : ℕ) (hi : i + 1 < [x].length),
        (∃ j, N.chainStep σ X c [x][i] B = .flip j ∧ N.ringU X j ∉ [x][i] ∧
            [x][i + 1] = insert (N.ringU X j) [x][i]) ∨
        (N.chainStep σ X c [x][i] B = .tube ∧ Disjoint [x][i] (N.ringSet X) ∧
            [x][i + 1] = [x][i] ∪ N.ringSet X ∧ N.energy σ [x][i] = c ∧ (N.ring X).length = 2 * c) := by
    intro x hx hxc hxeq
    refine ⟨rfl, by rw [hxeq]; rfl, ?_, ?_⟩
    · intro y hy
      rw [List.mem_singleton] at hy
      rw [hy]
      exact ⟨hx, hxc⟩
    · intro i hi
      simp at hi
  intro fuel
  induction fuel with
  | zero =>
    intro x hx hxB hxc hcard xs hxs
    have hxeq : x = B := by
      apply Finset.Subset.antisymm hxB
      intro e he
      by_contra hex
      have h1 : (B \ x).Nonempty := ⟨e, Finset.mem_sdiff.mpr ⟨he, hex⟩⟩
      have h2 := Finset.card_pos.mpr h1
      omega
    rw [chainStates] at hxs
    subst hxs
    exact hend x hx hxc hxeq
  | succ f ih =>
    intro x hx hxB hxc hcard xs hxs
    by_cases hxeq : x = B
    · rw [chainStates, if_pos hxeq] at hxs
      subst hxs
      exact hend x hx hxc hxeq
    · rw [chainStates, if_neg hxeq] at hxs
      obtain ⟨⟨hx', hx'B, hx'c, hcard'⟩, hstep⟩ := N.osC_step hX hmoves hcut hB hBc hx hxB hxc hxeq
      obtain ⟨t, ht⟩ := N.osC_chainStates_cons σ X c f (N.applyStep X x (N.chainStep σ X c x B)) B
      obtain ⟨-, h2, h3, h4⟩ := ih _ hx' hx'B hx'c (by omega) _ ht.symm
      rw [ht] at hxs
      subst hxs
      refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [List.getLast?_cons_cons]
        exact h2
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨hx, hxc⟩
        · exact h3 y hy
      · intro i hi
        cases i with
        | zero => simpa using hstep
        | succ i => exact h4 i (by simpa using hi)

/-- The empty state has energy `0`: every face has bits `(0, 0, 0)`. -/
theorem osC_energy_empty (σ : Order n) : N.energy σ ∅ = 0 := by
  unfold energy
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨f, -, rfl⟩ := List.mem_map.mp ha
  unfold faceBits
  split <;> simp [faceCost]

/-- The state of all edges has energy `0`: every face has bits `(1, 1, 1)`. -/
theorem osC_energy_full (σ : Order n) : N.energy σ N.uedges.toFinset = 0 := by
  unfold energy
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
  obtain ⟨p, q, r, hs, hpq, hqr, hv⟩ := N.rankSort_spec σ hf
  have hp : p ∈ f.verts := by rw [hv]; simp
  have hq : q ∈ f.verts := by rw [hv]; simp
  have hr : r ∈ f.verts := by rw [hv]; simp
  have hpq' : p ≠ q := fun h => by rw [h] at hpq; omega
  have hqr' : q ≠ r := fun h => by rw [h] at hqr; omega
  have hpr' : p ≠ r := fun h => by rw [h] at hpq; omega
  unfold faceBits
  rw [hs]
  simp [faceCost, N.upair_mem_uedges_of_verts hf hp hq hpq', N.upair_mem_uedges_of_verts hf hp hr hpr',
    N.upair_mem_uedges_of_verts hf hq hr hqr']

/-- Under `GoodAt σ c`, every `A_j` with `j + 1 ≤ n` has energy at most `c`; the ends `A_0 = ∅` and
`A_{n-1}` (all edges) have energy `0`. -/
theorem osC_energy_boxMin {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {j : ℕ} (hj : j + 1 ≤ n) :
    N.energy σ (N.boxMin σ j) ≤ c := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [N.boxMin_zero, N.osC_energy_empty]
    exact Nat.zero_le _
  · by_cases hj2 : j + 2 ≤ n
    · exact N.energy_boxMin_le h hj0 hj2
    · have hjn : j = n - 1 := by omega
      rw [hjn, N.boxMin_last, N.osC_energy_full]
      exact Nat.zero_le _

/-- C5: chain `k` runs from `A_k` to `A_{k+1}` through states of energy at most `c`, each step a flip of a new ring
edge or the tube on an alternating ring of `2c` edges. -/
theorem chain_spec {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {k : ℕ} (hk : k + 2 ≤ n) :
    let X := σ.X (k + 1)
    let xs := N.chainStates σ X c (N.ring X).length (N.boxMin σ k) (N.boxMin σ (k + 1))
    xs.head? = some (N.boxMin σ k) ∧ xs.getLast? = some (N.boxMin σ (k + 1)) ∧
      (∀ y ∈ xs, N.Between σ k y ∧ N.energy σ y ≤ c) ∧
      ∀ (i : ℕ) (hi : i + 1 < xs.length),
        (∃ j, N.chainStep σ X c xs[i] (N.boxMin σ (k + 1)) = .flip j ∧ N.ringU X j ∉ xs[i] ∧
            xs[i + 1] = insert (N.ringU X j) xs[i]) ∨
        (N.chainStep σ X c xs[i] (N.boxMin σ (k + 1)) = .tube ∧ Disjoint xs[i] (N.ringSet X) ∧
            xs[i + 1] = xs[i] ∪ N.ringSet X ∧ N.energy σ xs[i] = c ∧ (N.ring X).length = 2 * c) := by
  intro X xs
  have hX : N.Good X := h.1 (k + 1) (by omega) (by omega)
  obtain ⟨hA, hB⟩ := N.between_boxMin σ k
  have hAc : N.energy σ (N.boxMin σ k) ≤ c := N.osC_energy_boxMin h (by omega)
  have hBc : N.energy σ (N.boxMin σ (k + 1)) ≤ c := N.osC_energy_boxMin h (by omega)
  have hcut : ∀ x B : Finset (Fin n × Fin n), ∀ e, N.Between σ k x → N.Between σ k B → e ∈ B → e ∉ x →
      e ∈ N.ringSet X := fun x B e hx hB he hex => N.osC_sdiff_ringSet hX hx hB he hex
  have hcard : (N.boxMin σ (k + 1) \ N.boxMin σ k).card ≤ (N.ring X).length := by
    calc (N.boxMin σ (k + 1) \ N.boxMin σ k).card ≤ (N.ringSet X).card := by
          apply Finset.card_le_card
          intro e he
          obtain ⟨he1, he2⟩ := Finset.mem_sdiff.mp he
          exact hcut _ _ e hA hB he1 he2
      _ ≤ (N.ring X).length := by
          unfold ringSet
          exact (List.toFinset_card_le _).trans (by simp)
  exact N.osC_chain hX (fun Z hZ => N.moves_eq_energy hX hZ) hcut hB hBc _ _ hA (N.boxMin_mono σ k) hAc hcard
    xs rfl

/-- `faceMatch` is unchanged by an injective relabelling of the vertices. -/
theorem osD_faceMatch_map {m : ℕ} {φ : Fin m → Fin n} (hφ : Function.Injective φ) (a b c p q r : Fin m) :
    faceMatch (φ a, φ b, φ c) (φ p, φ q, φ r) = faceMatch (a, b, c) (p, q, r) := by
  simp only [faceMatch, List.mem_cons, Prod.mk.injEq, hφ.eq_iff, List.not_mem_nil, or_false]

/-- `faceMatch` against a face depends on the face only up to rotation. -/
theorem osD_faceMatch_rot (t : Tri n) (p q r : Fin n) : faceMatch t (q, r, p) = faceMatch t (p, q, r) := by
  obtain ⟨x, y, z⟩ := t
  have h1 : (x, y, z) ∈ [(q, r, p), (r, p, q), (p, q, r)] ↔ (x, y, z) ∈ [(p, q, r), (q, r, p), (r, p, q)] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    tauto
  have h2 : (x, y, z) ∈ [(q, p, r), (p, r, q), (r, q, p)] ↔ (x, y, z) ∈ [(p, r, q), (r, q, p), (q, p, r)] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    tauto
  simp only [faceMatch, h1, h2]

/-- A triangle meeting a face, in either orientation, has the vertices of the face. -/
theorem osD_verts_of_faceMatch {a b c : Fin n} {f : Tri n} (h : faceMatch (a, b, c) f ≠ 0) :
    ({a, b, c} : Finset (Fin n)) = f.verts := by
  obtain ⟨p, q, r⟩ := f
  simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  simp only [Tri.verts]
  split_ifs at h with h1 h2
  · rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ext v <;> simp <;> tauto
  · rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ext v <;> simp <;> tauto
  · exact absurd rfl h

/-- A triangle on vertices of a face `g` meets no other face. -/
theorem osD_faceMatch_eq_zero {f g : Tri n} (hf : f ∈ N.faces) (hg : g ∈ N.faces) (hfg : f ≠ g) {a b c : Fin n}
    (ha : a ∈ g.verts) (hb : b ∈ g.verts) (hc : c ∈ g.verts) : faceMatch (a, b, c) f = 0 := by
  by_contra hne
  have hv := osD_verts_of_faceMatch hne
  have hdeg : ¬ (a = b ∨ b = c ∨ c = a) := fun h => hne (faceMatch_eq_zero_of_degenerate (N.distinct f hf) h)
  have h3 : ({a, b, c} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨a, b, c, fun h => hdeg (Or.inl h), fun h => hdeg (Or.inr (Or.inr h.symm)),
      fun h => hdeg (Or.inr (Or.inl h)), rfl⟩
  have hsub : ({a, b, c} : Finset (Fin n)) ⊆ g.verts := by
    intro v hv'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
    rcases hv' with rfl | rfl | rfl <;> assumption
  have hg3 : g.verts.card ≤ 3 := by
    simp only [Tri.verts]
    exact Finset.card_le_three
  have heq : ({a, b, c} : Finset (Fin n)) = g.verts := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact hfg (N.face_eq_of_verts hf hg (hv.symm.trans heq))

/-- Triangles that all have a repeated vertex cover no face. -/
theorem osD_degen_zero {f : Tri n} (hf : f ∈ N.faces) {l : List (Tri n)} (hl : ∀ t ∈ l, Degen t) :
    (l.map (faceMatch · f)).sum = 0 ∧ (l.filter fun t => faceMatch t f ≠ 0).length = 0 := by
  have h0 : ∀ t ∈ l, faceMatch t f = 0 := fun t ht => by
    obtain ⟨a, b, c⟩ := t
    exact faceMatch_eq_zero_of_degenerate (N.distinct f hf) (hl _ ht)
  constructor
  · rw [List.sum_eq_zero]
    intro z hz
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
    exact h0 t ht
  · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro t ht
    simp [h0 t ht]

/-- For a face `f` and a list `L` of triangles: the sum of `faceMatch y f` over the entries `y` of `L`, and the number
of entries, with repetitions, with `faceMatch y f ≠ 0`; `(0, 0)` for the empty list. -/
def osD_cnt (f : Tri n) (L : List (Tri n)) : ℤ × ℕ :=
  ((L.map (faceMatch · f)).sum, (L.filter fun y => faceMatch y f ≠ 0).length)

theorem osD_cnt_append (f : Tri n) (L L' : List (Tri n)) :
    osD_cnt f (L ++ L') = osD_cnt f L + osD_cnt f L' := by
  simp only [osD_cnt, List.map_append, List.sum_append, List.filter_append, List.length_append, Prod.mk_add_mk]

theorem osD_cnt_flatMap {α : Type*} (f : Tri n) (l : List α) (g : α → List (Tri n)) :
    osD_cnt f (l.flatMap g) = (l.map fun a => osD_cnt f (g a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, osD_cnt_append, ih, List.map_cons, List.sum_cons]

theorem osD_cnt_degen {f : Tri n} (hf : f ∈ N.faces) {L : List (Tri n)} (hL : ∀ t ∈ L, Degen t) :
    osD_cnt f L = 0 := by
  obtain ⟨h1, h2⟩ := N.osD_degen_zero hf hL
  simp only [osD_cnt, h1, h2]
  rfl

theorem osD_of_cnt {f : Tri n} {L : List (Tri n)} {b : Bool}
    (h : osD_cnt f L = if b then ((-1 : ℤ), 1) else 0) :
    (L.map (faceMatch · f)).sum = (if b then -1 else 0) ∧
      (L.filter fun y => faceMatch y f ≠ 0).length = (if b then 1 else 0) := by
  cases b <;> simpa [osD_cnt, Prod.ext_iff] using h

/-- Relabelling the corners by an injective map keeps the counts. -/
theorem osD_cnt_map {m : ℕ} {φ : Fin m → Fin n} (hφ : Function.Injective φ) (p q r : Fin m) (L : List (Tri m)) :
    osD_cnt (φ p, φ q, φ r) (L.map fun t => (φ t.1, φ t.2.1, φ t.2.2)) = osD_cnt (p, q, r) L := by
  have key : ∀ t : Tri m, faceMatch (φ t.1, φ t.2.1, φ t.2.2) (φ p, φ q, φ r) = faceMatch t (p, q, r) := by
    rintro ⟨a, b, c⟩
    exact osD_faceMatch_map hφ a b c p q r
  simp only [osD_cnt, List.map_map, Function.comp_def, key, List.filter_map, List.length_map]

theorem osD_cnt_rot (p q r : Fin n) (L : List (Tri n)) : osD_cnt (q, r, p) L = osD_cnt (p, q, r) L := by
  simp only [osD_cnt, osD_faceMatch_rot]

theorem osD_square_map {m : ℕ} (φ : Fin m → Fin n) (A B C D : Fin m) (d : Bool) :
    squareTriangles (φ A) (φ B) (φ C) (φ D) d =
      (squareTriangles A B C D d).map fun t => (φ t.1, φ t.2.1, φ t.2.2) := by
  cases d <;> rfl

theorem osD_succ_mod {i m : ℕ} (hi : i < m) : (i + 1) % m = if i + 1 = m then 0 else i + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem osD_pred_mod {j m : ℕ} (hj : j < m) : (j + m - 1) % m = if j = 0 then m - 1 else j - 1 := by
  split_ifs with h
  · subst h
    rw [Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [show j + m - 1 = (j - 1) + m by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

/-- Ring position `i` of a good set: the cut edge `(x, y)`, its face `x → y → z`, and the next position. -/
theorem osD_pos {X : Finset (Fin n)} (hX : N.Good X) {i : ℕ} (hi : i < (N.ring X).length) :
    ∃ x y z : Fin n, (N.ring X)[i]? = some (x, y) ∧ x ∈ X ∧ y ∉ X ∧ N.faceOf x y ∈ N.faces ∧
      (x, y) ∈ (N.faceOf x y).dirEdges ∧ (y, z) ∈ (N.faceOf x y).dirEdges ∧ (z, x) ∈ (N.faceOf x y).dirEdges ∧
      (N.ring X)[(i + 1) % (N.ring X).length]? = some (if z ∈ X then (z, y) else (x, z)) := by
  have hc := N.ring_cycle hX
  have hmem : (N.ring X)[i] ∈ N.cutList X := hc.1.mem_iff.mp (List.getElem_mem hi)
  have hsucc := hc.2.2 i hi
  have hget := List.getElem?_eq_getElem hi
  have hget' := List.getElem?_eq_getElem (l := N.ring X) (Nat.mod_lt (i + 1) (by omega : 0 < (N.ring X).length))
  rw [← hsucc] at hget'
  generalize (N.ring X)[i] = e at hmem hget hget'
  obtain ⟨x, y⟩ := e
  obtain ⟨hx, hy, hd⟩ := N.mem_cutList.mp hmem
  obtain ⟨z, -, h2, h3, hs⟩ := N.ringSucc_spec hx hy hd
  have hF := N.faceOf_spec hd
  refine ⟨x, y, z, hget, hx, hy, hF.1, hF.2, h2, h3, ?_⟩
  rw [hget', hs]

theorem osD_ringU {X : Finset (Fin n)} {i : ℕ} {x y : Fin n} (h : (N.ring X)[i]? = some (x, y)) :
    N.ringU X i = upair x y := by
  simp [ringU, h]

theorem osD_word {X : Finset (Fin n)} (Z : Finset (Fin n × Fin n)) {i : ℕ} {x y : Fin n}
    (h : (N.ring X)[i]? = some (x, y)) : (N.ringWord X Z).getD i N.v0 = if upair x y ∈ Z then y else x := by
  simp [ringWord, List.getD_eq_getElem?_getD, List.getElem?_map, h]

theorem osD_face {X : Finset (Fin n)} {i : ℕ} {x y : Fin n} (h : (N.ring X)[i]? = some (x, y)) :
    (N.ringFaces X).getD i (N.v0, N.v0, N.v0) = N.faceOf x y := by
  simp [ringFaces, List.getD_eq_getElem?_getD, List.getElem?_map, h]

theorem osD_verts_rot {g : Tri n} {x y z : Fin n} (h : g = (x, y, z) ∨ g = (y, z, x) ∨ g = (z, x, y)) :
    g.verts = {x, y, z} := by
  rcases h with rfl | rfl | rfl <;> ext v <;> simp [Tri.verts] <;> tauto

/-- On a state of chain `k`, a face with one vertex `a` in `σ.X (k + 1)` has majority `[ab ∈ Z] ∧ [ac ∈ Z]`. -/
theorem osD_maj_I {σ : Order n} {k : ℕ} {Z : Finset (Fin n × Fin n)} (hZ : N.Between σ k Z) {f : Tri n}
    (hf : f ∈ N.faces) {a b c : Fin n} (hv : f.verts = {a, b, c}) (ha : a ∈ σ.X (k + 1)) (hb : b ∉ σ.X (k + 1))
    (hc : c ∉ σ.X (k + 1)) : majority (faceBits σ Z f) = (decide (upair a b ∈ Z) && decide (upair a c ∈ Z)) := by
  obtain ⟨p, q, r, hs, hpq, hqr, hv'⟩ := N.rankSort_spec σ hf
  rw [σ.mem_X] at ha hb hc
  have hbc : upair b c ∉ Z := fun h => by
    have := (hZ.1 _ h).2
    rw [σ.early_upair] at this
    omega
  have hcb : upair c b ∉ Z := by rwa [upair_comm]
  have hmem : ∀ v, v ∈ ({p, q, r} : Finset (Fin n)) ↔ v ∈ ({a, b, c} : Finset (Fin n)) := by
    intro v
    rw [← hv', hv]
  have hp := (hmem p).mp (by simp)
  have hq := (hmem q).mp (by simp)
  have hr := (hmem r).mp (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hr
  unfold faceBits
  rw [hs]
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
    first | omega | simp [majority, hbc, hcb, Bool.and_comm]

/-- On a state of chain `k`, a face with two vertices `a, b` in `σ.X (k + 1)` has majority `[ac ∈ Z] ∨ [bc ∈ Z]`. -/
theorem osD_maj_O {σ : Order n} {k : ℕ} {Z : Finset (Fin n × Fin n)} (hZ : N.Between σ k Z) {f : Tri n}
    (hf : f ∈ N.faces) {a b c : Fin n} (hv : f.verts = {a, b, c}) (hab : a ≠ b) (ha : a ∈ σ.X (k + 1))
    (hb : b ∈ σ.X (k + 1)) (hc : c ∉ σ.X (k + 1)) :
    majority (faceBits σ Z f) = (decide (upair a c ∈ Z) || decide (upair b c ∈ Z)) := by
  obtain ⟨p, q, r, hs, hpq, hqr, hv'⟩ := N.rankSort_spec σ hf
  have hau : a ∈ f.verts := by rw [hv]; simp
  have hbu : b ∈ f.verts := by rw [hv]; simp
  rw [σ.mem_X] at ha hb hc
  have hab' : upair a b ∈ Z := hZ.2 _ (N.upair_mem_uedges_of_verts hf hau hbu hab) (by
    rw [σ.late_upair]
    omega)
  have hba' : upair b a ∈ Z := by rwa [upair_comm]
  have hmem : ∀ v, v ∈ ({p, q, r} : Finset (Fin n)) ↔ v ∈ ({a, b, c} : Finset (Fin n)) := by
    intro v
    rw [← hv', hv]
  have hp := (hmem p).mp (by simp)
  have hq := (hmem q).mp (by simp)
  have hr := (hmem r).mp (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hr
  unfold faceBits
  rw [hs]
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
    first | omega | (simp [majority, hab', hba', Bool.or_comm]; try tauto)

/-- On a state of chain `k`, a face not cut by `σ.X (k + 1)` has all bits `1` (inside) or all `0` (outside). -/
theorem osD_bits_uncut {σ : Order n} {k : ℕ} {Z : Finset (Fin n × Fin n)} (hZ : N.Between σ k Z) {f : Tri n}
    (hf : f ∈ N.faces) (hcut : ¬ IsCutFace (σ.X (k + 1)) f) :
    faceBits σ Z f = if f.1 ∈ σ.X (k + 1) then (true, true, true) else (false, false, false) := by
  obtain ⟨p, q, r, hs, hpq, hqr, hv'⟩ := N.rankSort_spec σ hf
  have hd := N.distinct f hf
  have hp : p ∈ f.verts := by rw [hv']; simp
  have hq : q ∈ f.verts := by rw [hv']; simp
  have hr : r ∈ f.verts := by rw [hv']; simp
  have hpq' : p ≠ q := fun h => by rw [h] at hpq; omega
  have hqr' : q ≠ r := fun h => by rw [h] at hqr; omega
  have hpr' : p ≠ r := fun h => by rw [h] at hpq; omega
  unfold faceBits
  rw [hs]
  obtain ⟨a, b, c⟩ := f
  simp only [IsCutFace, not_and_or, not_or, not_not] at hcut
  simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton] at hp hq hr
  rcases hcut with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · -- all outside
    have hout : ∀ v, v = a ∨ v = b ∨ v = c → σ.rk v ≥ k + 1 := by
      intro v hv
      have : v ∉ σ.X (k + 1) := by rcases hv with rfl | rfl | rfl <;> assumption
      rw [σ.mem_X] at this
      omega
    have hno : ∀ u w, (u = a ∨ u = b ∨ u = c) → (w = a ∨ w = b ∨ w = c) → upair u w ∉ Z := by
      intro u w hu hw h
      have := (hZ.1 _ h).2
      rw [σ.early_upair] at this
      have := hout u hu
      have := hout w hw
      omega
    simp [ha, hno p q hp hq, hno p r hp hr, hno q r hq hr]
  · -- all inside
    have hin : ∀ v, v = a ∨ v = b ∨ v = c → σ.rk v < k + 1 := by
      intro v hv
      have : v ∈ σ.X (k + 1) := by rcases hv with rfl | rfl | rfl <;> assumption
      exact σ.mem_X.mp this
    have hyes : ∀ u w, (u = a ∨ u = b ∨ u = c) → (w = a ∨ w = b ∨ w = c) → u ≠ w → upair u w ∈ Z := by
      intro u w hu hw huw
      have hu' : u ∈ Tri.verts (a, b, c) := by simp only [Tri.verts]; rcases hu with rfl | rfl | rfl <;> simp
      have hw' : w ∈ Tri.verts (a, b, c) := by simp only [Tri.verts]; rcases hw with rfl | rfl | rfl <;> simp
      refine hZ.2 _ (N.upair_mem_uedges_of_verts hf hu' hw' huw) ?_
      rw [σ.late_upair]
      have := hin u hu
      have := hin w hw
      omega
    simp [ha, hyes p q hp hq hpq', hyes p r hp hr hpr', hyes q r hq hr hqr']

theorem osD_inj3 {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) : Function.Injective ![x, y, z] := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [hxy.symm, hyz.symm, hzx.symm]

/-- `strip_table` for a face `x → y → z` with one vertex `x` inside, the cut edges `(x, y)` and `(x, z)`. -/
theorem osD_col_I {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) (b₁ b₂ b₁' b₂' : Bool)
    (h₁ : b₁ → b₁') (h₂ : b₂ → b₂') :
    osD_cnt (x, y, z) (squareTriangles (if b₁ then y else x) (if b₂ then z else x) (if b₂' then z else x)
      (if b₁' then y else x) false) = if (b₁ && b₂) ≠ (b₁' && b₂') then ((-1 : ℤ), 1) else 0 := by
  have hφ := osD_inj3 hxy hyz hzx
  have e1 : ∀ b : Bool, (if b then y else x) = ![x, y, z] (if b then 1 else 0) := by
    intro b; cases b <;> rfl
  have e2 : ∀ b : Bool, (if b then z else x) = ![x, y, z] (if b then 2 else 0) := by
    intro b; cases b <;> rfl
  rw [e1 b₁, e2 b₂, e2 b₂', e1 b₁', osD_square_map,
    show ((x, y, z) : Tri n) = (![x, y, z] 0, ![x, y, z] 1, ![x, y, z] 2) from rfl, osD_cnt_map hφ]
  have key := strip_table false b₁ b₂ b₁' b₂' false h₁ h₂
  simp only [Bool.false_eq_true, if_false] at key
  unfold osD_cnt
  rw [key.1, key.2]
  split_ifs <;> rfl

/-- `strip_table` for a face `x → y → z` with two vertices `x, z` inside, the cut edges `(x, y)` and `(z, y)`. -/
theorem osD_col_O {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) (b₁ b₂ b₁' b₂' : Bool)
    (h₁ : b₁ → b₁') (h₂ : b₂ → b₂') :
    osD_cnt (x, y, z) (squareTriangles (if b₁ then y else x) (if b₂ then y else z) (if b₂' then y else z)
      (if b₁' then y else x) false) = if (b₁ || b₂) ≠ (b₁' || b₂') then ((-1 : ℤ), 1) else 0 := by
  have hφ := osD_inj3 hyz hzx hxy
  have e1 : ∀ b : Bool, (if b then y else x) = ![y, z, x] (if b then 0 else 2) := by
    intro b; cases b <;> rfl
  have e2 : ∀ b : Bool, (if b then y else z) = ![y, z, x] (if b then 0 else 1) := by
    intro b; cases b <;> rfl
  rw [e1 b₁, e2 b₂, e2 b₂', e1 b₁', osD_square_map, ← osD_cnt_rot x y z,
    show ((y, z, x) : Tri n) = (![y, z, x] 0, ![y, z, x] 1, ![y, z, x] 2) from rfl, osD_cnt_map hφ]
  have key := strip_table true b₁ b₂ b₁' b₂' false h₁ h₂
  simp only [if_true] at key
  unfold osD_cnt
  rw [key.1, key.2]
  split_ifs <;> rfl

/-- A square with all four corners on a face `g` covers no other face. -/
theorem osD_cnt_square_zero {f g : Tri n} (hf : f ∈ N.faces) (hg : g ∈ N.faces) (hfg : f ≠ g) {A B C D : Fin n}
    (hA : A ∈ g.verts) (hB : B ∈ g.verts) (hC : C ∈ g.verts) (hD : D ∈ g.verts) (d : Bool) :
    osD_cnt f (squareTriangles A B C D d) = 0 := by
  have h : ∀ {a b c : Fin n}, a ∈ g.verts → b ∈ g.verts → c ∈ g.verts → faceMatch (a, b, c) f = 0 :=
    fun ha hb hc => N.osD_faceMatch_eq_zero hf hg hfg ha hb hc
  cases d <;> simp [osD_cnt, squareTriangles, h hA hB hC, h hA hC hD, h hA hB hD, h hB hC hD]

theorem osD_ring_nodup {X : Finset (Fin n)} (hX : N.Good X) : (N.ring X).Nodup :=
  (N.ring_cycle hX).1.nodup_iff.mpr (N.cutList_nodup X)

/-- Two ring positions with the same edge are equal. -/
theorem osD_pos_inj {X : Finset (Fin n)} (hX : N.Good X) {i i' : ℕ} (hi : i < (N.ring X).length)
    (hi' : i' < (N.ring X).length) {e : Fin n × Fin n} (h : (N.ring X)[i]? = some e) (h' : (N.ring X)[i']? = some e) :
    i = i' := by
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at h
  rw [List.getElem?_eq_getElem hi', Option.some.injEq] at h'
  exact (N.osD_ring_nodup hX).getElem_inj_iff.mp (h.trans h'.symm)

theorem osD_upair_eq {u w u' w' : Fin n} (h : upair u w = upair u' w') :
    (u = u' ∧ w = w') ∨ (u = w' ∧ w = u') := by
  simp only [upair, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rcases le_total u w with hle | hle <;> rcases le_total u' w' with hle' | hle'
  · rw [min_eq_left hle, min_eq_left hle'] at h1
    rw [max_eq_right hle, max_eq_right hle'] at h2
    exact Or.inl ⟨h1, h2⟩
  · rw [min_eq_left hle, min_eq_right hle'] at h1
    rw [max_eq_right hle, max_eq_left hle'] at h2
    exact Or.inr ⟨h1, h2⟩
  · rw [min_eq_right hle, min_eq_left hle'] at h1
    rw [max_eq_left hle, max_eq_right hle'] at h2
    exact Or.inr ⟨h2, h1⟩
  · rw [min_eq_right hle, min_eq_right hle'] at h1
    rw [max_eq_left hle, max_eq_left hle'] at h2
    exact Or.inl ⟨h2, h1⟩

/-- The ring faces of a good set are distinct. -/
theorem osD_face_inj {X : Finset (Fin n)} (hX : N.Good X) {i i' : ℕ} (hi : i < (N.ring X).length)
    (hi' : i' < (N.ring X).length)
    (h : (N.ringFaces X).getD i (N.v0, N.v0, N.v0) = (N.ringFaces X).getD i' (N.v0, N.v0, N.v0)) : i = i' := by
  obtain ⟨x, y, z, hR, hx, hy, hF, h1, -⟩ := N.osD_pos hX hi
  obtain ⟨x', y', z', hR', hx', hy', hF', h1', -⟩ := N.osD_pos hX hi'
  rw [N.osD_face hR, N.osD_face hR'] at h
  rw [h] at h1
  have he := Tri.out_edge_unique h1 h1' hx hy hx' hy'
  rw [he] at hR
  exact N.osD_pos_inj hX hi hi' hR hR'

/-- The ring edges of a good set are distinct. -/
theorem osD_ringU_inj {X : Finset (Fin n)} (hX : N.Good X) {i i' : ℕ} (hi : i < (N.ring X).length)
    (hi' : i' < (N.ring X).length) (h : N.ringU X i = N.ringU X i') : i = i' := by
  obtain ⟨x, y, z, hR, hx, hy, -⟩ := N.osD_pos hX hi
  obtain ⟨x', y', z', hR', hx', hy', -⟩ := N.osD_pos hX hi'
  rw [N.osD_ringU hR, N.osD_ringU hR'] at h
  rcases osD_upair_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact N.osD_pos_inj hX hi hi' hR hR'
  · exact absurd hx hy'

/-- Every face cut by a good set is a ring face. -/
theorem osD_cut_ring {X : Finset (Fin n)} (hX : N.Good X) {f : Tri n} (hf : f ∈ N.faces)
    (hcut : IsCutFace X f) : ∃ i < (N.ring X).length, (N.ringFaces X).getD i (N.v0, N.v0, N.v0) = f := by
  have hex : ∃ x y, (x, y) ∈ f.dirEdges ∧ x ∈ X ∧ y ∉ X := by
    obtain ⟨a, b, c⟩ := f
    by_cases h1 : a ∈ X ∧ b ∉ X
    · exact ⟨a, b, by simp [Tri.dirEdges], h1.1, h1.2⟩
    by_cases h2 : b ∈ X ∧ c ∉ X
    · exact ⟨b, c, by simp [Tri.dirEdges], h2.1, h2.2⟩
    by_cases h3 : c ∈ X ∧ a ∉ X
    · exact ⟨c, a, by simp [Tri.dirEdges], h3.1, h3.2⟩
    exfalso
    simp only [IsCutFace] at hcut
    tauto
  obtain ⟨x, y, hxy, hx, hy⟩ := hex
  have hcl : (x, y) ∈ N.cutList X := N.mem_cutList.mpr ⟨hx, hy, N.mem_dirEdges_of_mem_face hf hxy⟩
  have hr : (x, y) ∈ N.ring X := (N.ring_cycle hX).1.mem_iff.mpr hcl
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hr
  refine ⟨i, hi, ?_⟩
  rw [N.osD_face (by rw [List.getElem?_eq_getElem hi, hget]), N.faceOf_eq_of_mem hf hxy]

theorem osD_sum_range {M : Type*} [AddCommMonoid M] (F : ℕ → M) (m : ℕ) :
    ((List.range m).map F).sum = ∑ i ∈ Finset.range m, F i := rfl

/-- C7 for one column: between two states `Z ⊆ Z'` of chain `k`, the square at ring column `i`, cut `A–C`, covers
the face `g_i` once with sign `-1` if its majority changes, and nothing else. -/
theorem osD_col {σ : Order n} {k : ℕ} (hX : N.Good (σ.X (k + 1))) {Z Z' : Finset (Fin n × Fin n)}
    (hZ : N.Between σ k Z) (hZ' : N.Between σ k Z') (hsub : Z ⊆ Z') {i : ℕ}
    (hi : i < (N.ring (σ.X (k + 1))).length) {f : Tri n} (hf : f ∈ N.faces) :
    osD_cnt f (squareTriangles ((N.ringWord (σ.X (k + 1)) Z).getD i N.v0)
        ((N.ringWord (σ.X (k + 1)) Z).getD ((i + 1) % (N.ring (σ.X (k + 1))).length) N.v0)
        ((N.ringWord (σ.X (k + 1)) Z').getD ((i + 1) % (N.ring (σ.X (k + 1))).length) N.v0)
        ((N.ringWord (σ.X (k + 1)) Z').getD i N.v0) false) =
      if f = (N.ringFaces (σ.X (k + 1))).getD i (N.v0, N.v0, N.v0) ∧
          majority (faceBits σ Z f) ≠ majority (faceBits σ Z' f) then ((-1 : ℤ), 1) else 0 := by
  obtain ⟨x, y, z, hR, hx, hy, hF, h1, h2, h3, hR'⟩ := N.osD_pos hX hi
  have hd := N.distinct _ hF
  have hrot := Tri.eq_rot hd h1 h2
  have hv := osD_verts_rot hrot
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  have hyz : y ≠ z := Tri.ne_of_mem_dirEdges hd h2
  have hzx : z ≠ x := Tri.ne_of_mem_dirEdges hd h3
  have hcnt : ∀ L, osD_cnt (N.faceOf x y) L = osD_cnt (x, y, z) L := by
    intro L
    rcases hrot with h | h | h <;> rw [h]
    · exact osD_cnt_rot x y z L
    · exact (osD_cnt_rot z x y L).symm
  rw [N.osD_face hR]
  have hin : ∀ v, v = x ∨ v = y ∨ v = z → v ∈ (N.faceOf x y).verts := by
    intro v hv'
    rw [hv]
    rcases hv' with rfl | rfl | rfl <;> simp
  by_cases hz : z ∈ σ.X (k + 1)
  · rw [if_pos hz] at hR'
    rw [N.osD_word Z hR, N.osD_word Z' hR, N.osD_word Z hR', N.osD_word Z' hR']
    by_cases hfg : f = N.faceOf x y
    · subst hfg
      have hv' : (N.faceOf x y).verts = {x, z, y} := by
        rw [hv]
        ext v
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [hcnt, N.osD_maj_O hZ hF hv' hzx.symm hx hz hy, N.osD_maj_O hZ' hF hv' hzx.symm hx hz hy]
      have := osD_col_O hxy hyz hzx (decide (upair x y ∈ Z)) (decide (upair z y ∈ Z)) (decide (upair x y ∈ Z'))
        (decide (upair z y ∈ Z')) (by intro h; simp only [decide_eq_true_eq] at h ⊢; exact hsub h)
        (by intro h; simp only [decide_eq_true_eq] at h ⊢; exact hsub h)
      simp only [decide_eq_true_eq] at this
      rw [this]
      simp
    · rw [if_neg (show ¬(f = N.faceOf x y ∧ _) from fun h => hfg h.1)]
      refine N.osD_cnt_square_zero hf hF hfg ?_ ?_ ?_ ?_ false <;> split_ifs <;> apply hin <;> simp
  · rw [if_neg hz] at hR'
    rw [N.osD_word Z hR, N.osD_word Z' hR, N.osD_word Z hR', N.osD_word Z' hR']
    by_cases hfg : f = N.faceOf x y
    · subst hfg
      rw [hcnt, N.osD_maj_I hZ hF hv hx hy hz, N.osD_maj_I hZ' hF hv hx hy hz]
      have := osD_col_I hxy hyz hzx (decide (upair x y ∈ Z)) (decide (upair x z ∈ Z)) (decide (upair x y ∈ Z'))
        (decide (upair x z ∈ Z')) (by intro h; simp only [decide_eq_true_eq] at h ⊢; exact hsub h)
        (by intro h; simp only [decide_eq_true_eq] at h ⊢; exact hsub h)
      simp only [decide_eq_true_eq] at this
      rw [this]
      simp
    · rw [if_neg (show ¬(f = N.faceOf x y ∧ _) from fun h => hfg h.1)]
      refine N.osD_cnt_square_zero hf hF hfg ?_ ?_ ?_ ?_ false <;> split_ifs <;> apply hin <;> simp

/-- C7 summed over the ring: between two states `Z ⊆ Z'` of chain `k`, the full strip of all ring columns covers,
once and with sign `-1`, exactly the faces whose majority changes. -/
theorem osD_full {σ : Order n} {k : ℕ} (hX : N.Good (σ.X (k + 1))) {Z Z' : Finset (Fin n × Fin n)}
    (hZ : N.Between σ k Z) (hZ' : N.Between σ k Z') (hsub : Z ⊆ Z') {f : Tri n} (hf : f ∈ N.faces) :
    ((List.range (N.ring (σ.X (k + 1))).length).map fun i => osD_cnt f (squareTriangles
        ((N.ringWord (σ.X (k + 1)) Z).getD i N.v0)
        ((N.ringWord (σ.X (k + 1)) Z).getD ((i + 1) % (N.ring (σ.X (k + 1))).length) N.v0)
        ((N.ringWord (σ.X (k + 1)) Z').getD ((i + 1) % (N.ring (σ.X (k + 1))).length) N.v0)
        ((N.ringWord (σ.X (k + 1)) Z').getD i N.v0) false)).sum =
      if majority (faceBits σ Z f) ≠ majority (faceBits σ Z' f) then ((-1 : ℤ), 1) else 0 := by
  rw [List.map_congr_left (fun i hi => N.osD_col hX hZ hZ' hsub (List.mem_range.mp hi) hf), osD_sum_range]
  by_cases hcut : IsCutFace (σ.X (k + 1)) f
  · obtain ⟨i₀, hi₀, hg⟩ := N.osD_cut_ring hX hf hcut
    rw [Finset.sum_eq_single i₀]
    · rw [hg]
      simp
    · intro i hi hne
      rw [if_neg]
      rintro ⟨h, -⟩
      exact hne (N.osD_face_inj hX (Finset.mem_range.mp hi) hi₀ (h.symm.trans hg.symm))
    · intro h
      exact absurd (Finset.mem_range.mpr hi₀) h
  · rw [N.osD_bits_uncut hZ hf hcut, N.osD_bits_uncut hZ' hf hcut]
    simp

theorem osD_getD {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) (d : α) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem osD_getD_map {s : List ℕ} {F : ℕ → Fin n} {q : ℕ} (hq : q < s.length) (d : Fin n) :
    (s.map F).getD q d = F (s.getD q 0) := by
  rw [osD_getD (by simpa using hq), osD_getD hq, List.getElem_map]

/-- The move columns of a cyclic word, read with `getD`. -/
theorem osD_mem_moveCols {W : List (Fin n)} {d : Fin n} {i : ℕ} :
    i ∈ moveCols W ↔ i < W.length ∧ W.getD i d ≠ W.getD ((i + 1) % W.length) d := by
  unfold moveCols
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hi, h⟩
    refine ⟨hi, fun h' => h ?_⟩
    have hi' : (i + 1) % W.length < W.length := Nat.mod_lt _ (by omega)
    rw [osD_getD hi, osD_getD hi'] at h'
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', h']
  · rintro ⟨hi, h⟩
    refine ⟨hi, fun h' => h ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h']

theorem osD_succ_inj {i i' m : ℕ} (hi : i < m) (hi' : i' < m) (h : (i + 1) % m = (i' + 1) % m) : i = i' := by
  rw [osD_succ_mod hi, osD_succ_mod hi'] at h
  split_ifs at h <;> omega

/-- The column before `j`, cyclically. -/
theorem osD_jm {j m : ℕ} (hm : 2 ≤ m) (hj : j < m) :
    (j + m - 1) % m < m ∧ (j + m - 1) % m ≠ j ∧ ((j + m - 1) % m + 1) % m = j := by
  rw [osD_pred_mod hj]
  split_ifs with h
  · refine ⟨by omega, by omega, ?_⟩
    rw [osD_succ_mod (by omega)]
    split_ifs <;> omega
  · refine ⟨by omega, by omega, ?_⟩
    rw [osD_succ_mod (by omega)]
    split_ifs <;> omega

/-- Two words agreeing off column `j` have the same moves off the columns `j - 1` and `j`. -/
theorem osD_move_local {W₀ W₁ : List (Fin n)} {d : Fin n} (hl : W₁.length = W₀.length) {j : ℕ}
    (hagree : ∀ i < W₀.length, i ≠ j → W₁.getD i d = W₀.getD i d) {i : ℕ} (hi : i < W₀.length) (hij : i ≠ j)
    (hij' : (i + 1) % W₀.length ≠ j) : i ∈ moveCols W₁ ↔ i ∈ moveCols W₀ := by
  rw [osD_mem_moveCols (d := d), osD_mem_moveCols (d := d), hl, hagree i hi hij,
    hagree _ (Nat.mod_lt _ (by omega)) hij']

theorem osD_filter_moveCols (W : List (Fin n)) :
    (List.range W.length).filter (fun i => decide (i ∈ moveCols W)) = moveCols W := by
  conv_rhs => rw [moveCols]
  apply List.filter_congr
  intro i hi
  rw [List.mem_range] at hi
  simp only [moveCols, List.mem_filter, List.mem_range, hi, true_and, decide_eq_true_eq]

/-- In the flip of column `j`, the column `j` moves in one of the two words. -/
theorem osD_flip_j {W₀ W₁ : List (Fin n)} {d : Fin n} (hl : W₁.length = W₀.length) (hm : 2 ≤ W₀.length) {j : ℕ}
    (hj : j < W₀.length) (hagree : ∀ i < W₀.length, i ≠ j → W₁.getD i d = W₀.getD i d)
    (hdiff : W₀.getD j d ≠ W₁.getD j d) : j ∈ moveCols W₀ ∨ j ∈ moveCols W₁ := by
  by_contra hno
  simp only [not_or] at hno
  rw [osD_mem_moveCols (d := d), osD_mem_moveCols (d := d), hl] at hno
  have h1 : (j + 1) % W₀.length ≠ j := by
    rw [osD_succ_mod hj]
    split_ifs <;> omega
  have e := hagree _ (Nat.mod_lt _ (by omega)) h1
  apply hdiff
  have a := not_not.mp (fun h => hno.1 ⟨hj, h⟩)
  have b := not_not.mp (fun h => hno.2 ⟨hj, h⟩)
  rw [a, b, e]

/-- A word is constant along a run of columns that do not move. -/
theorem osD_run {w : ℕ → Fin n} {a : ℕ} : ∀ D : ℕ, (∀ e < D, w (a + e) = w (a + e + 1)) → w a = w (a + D)
  | 0, _ => rfl
  | D + 1, h => (osD_run D (fun e he => h e (by omega))).trans (h D (by omega))

/-- Between two cyclically consecutive selected columns no column moves, so the word at the next selected column is
the word one column after the current one. -/
theorem osD_arc {W : List (Fin n)} {d : Fin n} {K : List ℕ} (hK : K.Pairwise (· < ·))
    (hKm : ∀ i ∈ K, i < W.length)
    (hstab : ∀ i < W.length, i ∉ K → W.getD i d = W.getD ((i + 1) % W.length) d) {t : ℕ} (ht : t < K.length) :
    W.getD (K.getD ((t + 1) % K.length) 0) d = W.getD ((K.getD t 0 + 1) % W.length) d := by
  have hlt : ∀ s u (hs : s < K.length) (hu : u < K.length), K[s] < K[u] → s < u := by
    intro s u hs hu h
    by_contra hsu
    rcases Nat.lt_or_ge u s with h' | h'
    · have := List.pairwise_iff_getElem.mp hK u s hu hs h'
      omega
    · have : u = s := by omega
      subst this
      omega
  have hget : ∀ s (hs : s < K.length), K.getD s 0 = K[s] := fun s hs => osD_getD hs 0
  have hKm' : ∀ s (hs : s < K.length), K[s] < W.length := fun s hs => hKm _ (List.getElem_mem hs)
  have hm0 : 0 < W.length := lt_of_le_of_lt (Nat.zero_le _) (hKm' t ht)
  let w : ℕ → Fin n := fun i => W.getD (i % W.length) d
  have hw : ∀ i, (i % W.length) ∉ K → w i = w (i + 1) := by
    intro i hi
    show W.getD (i % W.length) d = W.getD ((i + 1) % W.length) d
    rw [hstab (i % W.length) (Nat.mod_lt _ hm0) hi, Nat.mod_add_mod]
  have hnot : ∀ i, (∀ s (hs : s < K.length), K[s] ≠ i % W.length) → i % W.length ∉ K := by
    intro i h hmem
    obtain ⟨s, hs, he⟩ := List.mem_iff_getElem.mp hmem
    exact h s hs he
  rw [hget t ht]
  rcases Nat.lt_or_ge (t + 1) K.length with h1 | h1
  · rw [Nat.mod_eq_of_lt h1, hget (t + 1) h1]
    have hab := List.pairwise_iff_getElem.mp hK t (t + 1) ht h1 (by omega)
    have hb := hKm' (t + 1) h1
    have run := osD_run (w := w) (a := K[t] + 1) (K[t + 1] - (K[t] + 1)) (by
      intro e he
      apply hw
      apply hnot
      intro s hs hse
      rw [Nat.mod_eq_of_lt (by omega)] at hse
      have h2 := hlt t s ht hs (by omega)
      have h3 := hlt s (t + 1) hs h1 (by omega)
      omega)
    rw [show K[t] + 1 + (K[t + 1] - (K[t] + 1)) = K[t + 1] by omega] at run
    simp only [w, Nat.mod_eq_of_lt hb] at run
    exact run.symm
  · have htp : t + 1 = K.length := by omega
    rw [htp, Nat.mod_self, hget 0 (by omega)]
    have hb := hKm' 0 (by omega)
    have ha := hKm' t ht
    have run := osD_run (w := w) (a := K[t] + 1) (K[0] + W.length - (K[t] + 1)) (by
      intro e he
      apply hw
      apply hnot
      intro s hs hse
      by_cases hlt' : K[t] + 1 + e < W.length
      · rw [Nat.mod_eq_of_lt hlt'] at hse
        have := hlt t s ht hs (by omega)
        omega
      · rw [show K[t] + 1 + e = (K[t] + 1 + e - W.length) + W.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hse
        have := hlt s 0 hs (by omega) (by omega)
        omega)
    rw [show K[t] + 1 + (K[0] + W.length - (K[t] + 1)) = K[0] + W.length by omega] at run
    simp only [w, Nat.add_mod_right, Nat.mod_eq_of_lt hb] at run
    exact run.symm

theorem osD_sum_filter {M : Type*} [AddCommMonoid M] (l : List ℕ) (P : ℕ → Bool) (F : ℕ → M)
    (h : ∀ i ∈ l, P i = false → F i = 0) : ((l.filter P).map F).sum = (l.map F).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    by_cases ha : P a = true
    · rw [List.filter_cons_of_pos ha, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih']
    · rw [List.filter_cons_of_neg ha, List.map_cons, List.sum_cons, h a List.mem_cons_self (by simpa using ha),
        zero_add, ih']

theorem osD_range_getD (K : List ℕ) : (List.range K.length).map (fun t => K.getD t 0) = K := by
  apply List.ext_getElem (by simp)
  intro t h1 h2
  rw [List.getElem_map, List.getElem_range, osD_getD h2]

/-- C7: when the columns `K` where either word moves number at most `c`, the strip on `K` (its first column repeated to
fill `c` slots) covers as the full strip of all ring columns. -/
theorem osD_sel_full {f : Tri n} (hf : f ∈ N.faces) {W₀ W₁ : List (Fin n)} (hl : W₁.length = W₀.length) {c : ℕ}
    {K : List ℕ} (hKdef : K = (List.range W₀.length).filter fun i => decide (i ∈ moveCols W₀ ∨ i ∈ moveCols W₁))
    (hp1 : 1 ≤ K.length) (hpc : K.length ≤ c) :
    osD_cnt f (N.stepTris ((List.replicate (c - K.length + 1) (K.headD 0) ++ K.tail).map fun i => W₀.getD i N.v0)
        ((List.replicate (c - K.length + 1) (K.headD 0) ++ K.tail).map fun i => W₁.getD i N.v0) false) =
      ((List.range W₀.length).map fun i => osD_cnt f (squareTriangles (W₀.getD i N.v0)
        (W₀.getD ((i + 1) % W₀.length) N.v0) (W₁.getD ((i + 1) % W₀.length) N.v0) (W₁.getD i N.v0) false)).sum := by
  set s := List.replicate (c - K.length + 1) (K.headD 0) ++ K.tail with hs
  have hslen : s.length = c := by
    simp only [hs, List.length_append, List.length_replicate, List.length_tail]
    omega
  have hsget : ∀ q < c, s.getD q 0 = K.getD (q + K.length - c) 0 := by
    intro q hq
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hs]
    by_cases hq' : q < c - K.length + 1
    · rw [List.getElem?_append_left (by simpa using hq'), List.getElem?_replicate, if_pos hq',
        show q + K.length - c = 0 by omega, Option.getD_some, List.headD_eq_head?_getD, List.head?_eq_getElem?]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_tail]
      simp only [List.length_replicate]
      congr 2
      omega
  have hKsorted : K.Pairwise (· < ·) := hKdef ▸ List.pairwise_lt_range.filter _
  have hKmem : ∀ i, i ∈ K ↔ i < W₀.length ∧ (i ∈ moveCols W₀ ∨ i ∈ moveCols W₁) := by
    intro i
    rw [hKdef]
    simp
  have hKm : ∀ i ∈ K, i < W₀.length := fun i hi => ((hKmem i).mp hi).1
  have hstab₀ : ∀ i < W₀.length, i ∉ K → W₀.getD i N.v0 = W₀.getD ((i + 1) % W₀.length) N.v0 := by
    intro i hi hK
    by_contra hne
    exact hK ((hKmem i).mpr ⟨hi, Or.inl (osD_mem_moveCols.mpr ⟨hi, hne⟩)⟩)
  have hstab₁ : ∀ i < W₁.length, i ∉ K → W₁.getD i N.v0 = W₁.getD ((i + 1) % W₁.length) N.v0 := by
    intro i hi hK
    by_contra hne
    exact hK ((hKmem i).mpr ⟨by omega, Or.inr (osD_mem_moveCols.mpr ⟨hi, hne⟩)⟩)
  have harc₀ := fun t (ht : t < K.length) => osD_arc hKsorted hKm hstab₀ ht
  have harc₁ := fun t (ht : t < K.length) => osD_arc hKsorted (by rw [hl]; exact hKm) hstab₁ ht
  unfold stepTris
  rw [osD_cnt_flatMap, List.length_map, hslen,
    show List.range c = List.range (c - K.length) ++ (List.range K.length).map (fun t => c - K.length + t) by
      rw [← List.range_add]
      congr 1
      omega,
    List.map_append, List.sum_append, List.map_map]
  have hzero : ((List.range (c - K.length)).map fun q => osD_cnt f (squareTriangles
      ((s.map fun i => W₀.getD i N.v0).getD q N.v0) ((s.map fun i => W₀.getD i N.v0).getD ((q + 1) % c) N.v0)
      ((s.map fun i => W₁.getD i N.v0).getD ((q + 1) % c) N.v0) ((s.map fun i => W₁.getD i N.v0).getD q N.v0)
      false)).sum = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
    rw [List.mem_range] at hq
    have h1 : (q + 1) % c = q + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, osD_getD_map (by omega), osD_getD_map (by omega), osD_getD_map (by omega), osD_getD_map (by omega),
      hsget q (by omega), hsget (q + 1) (by omega), show q + K.length - c = 0 by omega,
      show q + 1 + K.length - c = 0 by omega]
    apply N.osD_cnt_degen hf
    simp [squareTriangles, Degen]
  rw [hzero, zero_add]
  rw [← osD_sum_filter (List.range W₀.length) (fun i => decide (i ∈ moveCols W₀ ∨ i ∈ moveCols W₁)), ← hKdef]
  · conv_rhs => rw [← osD_range_getD K, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    rw [List.mem_range] at ht
    have hq : c - K.length + t < c := by omega
    have hnext : s.getD ((c - K.length + t + 1) % c) 0 = K.getD ((t + 1) % K.length) 0 := by
      rcases Nat.lt_or_ge (t + 1) K.length with h1 | h1
      · rw [Nat.mod_eq_of_lt (by omega), hsget _ (by omega), Nat.mod_eq_of_lt h1]
        congr 1
        omega
      · rw [show c - K.length + t + 1 = c by omega, Nat.mod_self, show t + 1 = K.length by omega, Nat.mod_self,
          hsget 0 (by omega), show 0 + K.length - c = 0 by omega]
    have hmap : ∀ (F : ℕ → Fin n) (q : ℕ), q < c → (s.map F).getD q N.v0 = F (s.getD q 0) :=
      fun F q hq => osD_getD_map (by rw [hslen]; exact hq) _
    have hmod : (c - K.length + t + 1) % c < c := Nat.mod_lt _ (by omega)
    simp only [Function.comp_apply]
    rw [hmap _ _ hq, hmap _ _ hq, hmap _ _ hmod, hmap _ _ hmod, hnext, hsget _ hq,
      show c - K.length + t + K.length - c = t by omega, harc₀ t ht, harc₁ t ht, hl]
  · intro i hi hP
    simp only [decide_eq_false_iff_not, not_or] at hP
    rw [List.mem_range] at hi
    have e₀ : W₀.getD i N.v0 = W₀.getD ((i + 1) % W₀.length) N.v0 := by
      by_contra hne
      exact hP.1 (osD_mem_moveCols.mpr ⟨hi, hne⟩)
    have e₁ : W₁.getD i N.v0 = W₁.getD ((i + 1) % W₀.length) N.v0 := by
      by_contra hne
      exact hP.2 (osD_mem_moveCols.mpr ⟨by omega, by rwa [hl]⟩)
    rw [← e₀, ← e₁]
    apply N.osD_cnt_degen hf
    simp [squareTriangles, Degen]

theorem osD_word_len (X : Finset (Fin n)) (Z : Finset (Fin n × Fin n)) :
    (N.ringWord X Z).length = (N.ring X).length := by
  simp [ringWord]

/-- A ring with a position has at least two. -/
theorem osD_two_le {X : Finset (Fin n)} (hX : N.Good X) {i : ℕ} (hi : i < (N.ring X).length) :
    2 ≤ (N.ring X).length := by
  by_contra hlt
  have hm : (N.ring X).length = 1 := by omega
  obtain rfl : i = 0 := by omega
  obtain ⟨x, y, z, hR, -, -, hF, -, h2, h3, hR'⟩ := N.osD_pos hX hi
  have hd := N.distinct _ hF
  have hyz : y ≠ z := Tri.ne_of_mem_dirEdges hd h2
  have hzx : z ≠ x := Tri.ne_of_mem_dirEdges hd h3
  rw [show (0 + 1) % (N.ring X).length = 0 by rw [hm], hR] at hR'
  split_ifs at hR' with hz
  · exact hzx (congrArg Prod.fst (Option.some.inj hR')).symm
  · exact hyz (congrArg Prod.snd (Option.some.inj hR'))

/-- Adding the ring edge `j` changes the ring word only at column `j`, from `x_j` to `y_j`. -/
theorem osD_flip_word {X : Finset (Fin n)} (hX : N.Good X) {x : Finset (Fin n × Fin n)} {j : ℕ}
    (hj : j < (N.ring X).length) (hu : N.ringU X j ∉ x) :
    (∀ i < (N.ringWord X x).length, i ≠ j →
      (N.ringWord X (insert (N.ringU X j) x)).getD i N.v0 = (N.ringWord X x).getD i N.v0) ∧
    (N.ringWord X x).getD j N.v0 ≠ (N.ringWord X (insert (N.ringU X j) x)).getD j N.v0 := by
  constructor
  · intro i hi hij
    rw [N.osD_word_len] at hi
    obtain ⟨u, w, z, hR, -⟩ := N.osD_pos hX hi
    rw [N.osD_word _ hR, N.osD_word _ hR, ← N.osD_ringU hR]
    have hne : N.ringU X i ≠ N.ringU X j := fun h => hij (N.osD_ringU_inj hX hi hj h)
    simp only [Finset.mem_insert, hne, false_or]
  · obtain ⟨u, w, z, hR, hu', hw, -⟩ := N.osD_pos hX hj
    rw [N.osD_word _ hR, N.osD_word _ hR, ← N.osD_ringU hR, if_neg hu, if_pos (Finset.mem_insert_self _ _)]
    exact fun h => hw (h ▸ hu')

/-- The move columns of `W'` are at most those of `W` when every move of `W'` is a move of `W`. -/
theorem osD_moveCols_le {W W' : List (Fin n)} (hl : W'.length = W.length)
    (h : ∀ i < W.length, i ∈ moveCols W' → i ∈ moveCols W) : (moveCols W').length ≤ (moveCols W).length := by
  rw [← osD_filter_moveCols W, ← osD_filter_moveCols W', hl, ← List.countP_eq_length_filter,
    ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro i hi hP
  simp only [decide_eq_true_eq] at hP ⊢
  exact h i (List.mem_range.mp hi) hP

/-- The relabel case of a flip at `j`: when more than `c` columns move in one of the two words while each word moves
at most `c` times, the columns `j - 1, j, j + 1` read `(p, p, q)` before and `(p, q, q)` after, or `(q, p, p)` before
and `(q, q, p)` after. -/
theorem osD_relabel_cases {W₀ W₁ : List (Fin n)} {d : Fin n} (hl : W₁.length = W₀.length) (hm : 2 ≤ W₀.length)
    {j c : ℕ} (hj : j < W₀.length) (hagree : ∀ i < W₀.length, i ≠ j → W₁.getD i d = W₀.getD i d)
    (hdiff : W₀.getD j d ≠ W₁.getD j d) (hc₀ : (moveCols W₀).length ≤ c) (hc₁ : (moveCols W₁).length ≤ c)
    (hK : c < ((List.range W₀.length).filter fun i => decide (i ∈ moveCols W₀ ∨ i ∈ moveCols W₁)).length) :
    (W₀.getD ((j + W₀.length - 1) % W₀.length) d = W₀.getD j d ∧
        W₀.getD ((j + 1) % W₀.length) d = W₁.getD j d) ∨
      (W₀.getD ((j + W₀.length - 1) % W₀.length) d = W₁.getD j d ∧
        W₀.getD ((j + 1) % W₀.length) d = W₀.getD j d) := by
  obtain ⟨hjm, hjmj, hjmn⟩ := osD_jm hm hj
  have hj1 : (j + 1) % W₀.length ≠ j := by
    rw [osD_succ_mod hj]
    split_ifs <;> omega
  have hj1m : (j + 1) % W₀.length < W₀.length := Nat.mod_lt _ (by omega)
  have hloc : ∀ i < W₀.length, i ≠ (j + W₀.length - 1) % W₀.length → i ≠ j →
      (i ∈ moveCols W₁ ↔ i ∈ moveCols W₀) := by
    intro i hi h1 h2
    exact osD_move_local hl hagree hi h2 fun h => h1 (osD_succ_inj hi hjm (h.trans hjmn.symm))
  have hle : ∀ W : List (Fin n), W.length = W₀.length →
      (∀ i < W₀.length, i ∈ moveCols W₀ ∨ i ∈ moveCols W₁ → i ∈ moveCols W) →
      ((List.range W₀.length).filter fun i => decide (i ∈ moveCols W₀ ∨ i ∈ moveCols W₁)).length ≤
        (moveCols W).length := by
    intro W hW hsub
    rw [← osD_filter_moveCols W, hW, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    apply List.countP_mono_left
    intro i hi hP
    simp only [decide_eq_true_eq] at hP ⊢
    exact hsub i (List.mem_range.mp hi) hP
  have hM₀jm : (j + W₀.length - 1) % W₀.length ∈ moveCols W₀ ↔
      W₀.getD ((j + W₀.length - 1) % W₀.length) d ≠ W₀.getD j d := by
    rw [osD_mem_moveCols (d := d), hjmn]
    exact ⟨fun h => h.2, fun h => ⟨hjm, h⟩⟩
  have hM₀j : j ∈ moveCols W₀ ↔ W₀.getD j d ≠ W₀.getD ((j + 1) % W₀.length) d := by
    rw [osD_mem_moveCols (d := d)]
    exact ⟨fun h => h.2, fun h => ⟨hj, h⟩⟩
  have hM₁jm : (j + W₀.length - 1) % W₀.length ∈ moveCols W₁ ↔
      W₀.getD ((j + W₀.length - 1) % W₀.length) d ≠ W₁.getD j d := by
    rw [osD_mem_moveCols (d := d), hl, hjmn, hagree _ hjm hjmj]
    exact ⟨fun h => h.2, fun h => ⟨hjm, h⟩⟩
  have hM₁j : j ∈ moveCols W₁ ↔ W₁.getD j d ≠ W₀.getD ((j + 1) % W₀.length) d := by
    rw [osD_mem_moveCols (d := d), hl, hagree _ hj1m hj1]
    exact ⟨fun h => h.2, fun h => ⟨hj, h⟩⟩
  have h₀ : ¬((j + W₀.length - 1) % W₀.length ∈ moveCols W₀ ∧ j ∈ moveCols W₀) := by
    rintro ⟨h1, h2⟩
    have := hle W₀ rfl fun i hi hK' => by
      by_cases e1 : i = (j + W₀.length - 1) % W₀.length
      · exact e1 ▸ h1
      by_cases e2 : i = j
      · exact e2 ▸ h2
      rcases hK' with h | h
      · exact h
      · exact (hloc i hi e1 e2).mp h
    omega
  have h₁ : ¬((j + W₀.length - 1) % W₀.length ∈ moveCols W₁ ∧ j ∈ moveCols W₁) := by
    rintro ⟨h1, h2⟩
    have := hle W₁ hl fun i hi hK' => by
      by_cases e1 : i = (j + W₀.length - 1) % W₀.length
      · exact e1 ▸ h1
      by_cases e2 : i = j
      · exact e2 ▸ h2
      rcases hK' with h | h
      · exact (hloc i hi e1 e2).mpr h
      · exact h
    omega
  rw [hM₀jm, hM₀j] at h₀
  rw [hM₁jm, hM₁j] at h₁
  by_cases hap : W₀.getD ((j + W₀.length - 1) % W₀.length) d = W₀.getD j d
  · left
    refine ⟨hap, ?_⟩
    by_contra hbq
    exact h₁ ⟨fun h => hdiff (hap.symm.trans h), fun h => hbq h.symm⟩
  · right
    have hpb : W₀.getD j d = W₀.getD ((j + 1) % W₀.length) d := by
      by_contra h
      exact h₀ ⟨hap, h⟩
    refine ⟨?_, hpb.symm⟩
    by_contra haq
    exact h₁ ⟨haq, fun h => hdiff (hpb.trans h.symm)⟩

/-- In the relabel case, the two strip rows are equal. -/
theorem osD_relabel_rows {W₀ W₁ : List (Fin n)} {d : Fin n} (hm : 2 ≤ W₀.length) {j : ℕ}
    (hj : j < W₀.length) (hagree : ∀ i < W₀.length, i ≠ j → W₁.getD i d = W₀.getD i d)
    (hdiff : W₀.getD j d ≠ W₁.getD j d)
    (hcase : (W₀.getD ((j + W₀.length - 1) % W₀.length) d = W₀.getD j d ∧
        W₀.getD ((j + 1) % W₀.length) d = W₁.getD j d) ∨
      (W₀.getD ((j + W₀.length - 1) % W₀.length) d = W₁.getD j d ∧
        W₀.getD ((j + 1) % W₀.length) d = W₀.getD j d)) :
    (moveCols W₀).map (fun i => W₀.getD i d) =
      ((moveCols W₀).map fun i => if (j + W₀.length - 1) % W₀.length ∈ moveCols W₀ then
        (if i = (j + W₀.length - 1) % W₀.length then j else i)
        else (if i = j then (j + W₀.length - 1) % W₀.length else i)).map fun i => W₁.getD i d := by
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  have hi' := (osD_mem_moveCols (d := d)).mp hi
  obtain ⟨hjm, hjmj, hjmn⟩ := osD_jm hm hj
  simp only [Function.comp_apply]
  rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hn : (j + W₀.length - 1) % W₀.length ∉ moveCols W₀ := by
      rw [osD_mem_moveCols (d := d), hjmn]
      exact fun h => h.2 ha
    rw [if_neg hn]
    by_cases hij : i = j
    · rw [if_pos hij, hij, hagree _ hjm hjmj, ha]
    · rw [if_neg hij, hagree i hi'.1 hij]
  · have hy : (j + W₀.length - 1) % W₀.length ∈ moveCols W₀ := by
      rw [osD_mem_moveCols (d := d), hjmn]
      exact ⟨hjm, fun h => hdiff (ha.symm.trans h).symm⟩
    rw [if_pos hy]
    by_cases hij : i = (j + W₀.length - 1) % W₀.length
    · rw [if_pos hij, hij, ha]
    · rw [if_neg hij]
      have hij' : i ≠ j := by
        rintro rfl
        exact hi'.2 hb.symm
      rw [hagree i hi'.1 hij']

/-- A square whose top is its bottom reversed is degenerate. -/
theorem osD_sq_aba (a b : Fin n) (d : Bool) : ∀ x ∈ squareTriangles a b b a d, Degen x :=
  (transport_degen a b a d).2.2.1

/-- In the relabel case, every square of the full strip is degenerate. -/
theorem osD_relabel_cols {W₀ W₁ : List (Fin n)} {d : Fin n} (hm : 2 ≤ W₀.length) {j : ℕ}
    (hj : j < W₀.length) (hagree : ∀ i < W₀.length, i ≠ j → W₁.getD i d = W₀.getD i d)
    (hcase : (W₀.getD ((j + W₀.length - 1) % W₀.length) d = W₀.getD j d ∧
        W₀.getD ((j + 1) % W₀.length) d = W₁.getD j d) ∨
      (W₀.getD ((j + W₀.length - 1) % W₀.length) d = W₁.getD j d ∧
        W₀.getD ((j + 1) % W₀.length) d = W₀.getD j d)) {i : ℕ} (hi : i < W₀.length) :
    ∀ t ∈ squareTriangles (W₀.getD i d) (W₀.getD ((i + 1) % W₀.length) d) (W₁.getD ((i + 1) % W₀.length) d)
      (W₁.getD i d) false, Degen t := by
  obtain ⟨hjm, hjmj, hjmn⟩ := osD_jm hm hj
  have hj1 : (j + 1) % W₀.length ≠ j := by
    rw [osD_succ_mod hj]
    split_ifs <;> omega
  by_cases e1 : i = (j + W₀.length - 1) % W₀.length
  · rw [e1, hjmn, hagree _ hjm hjmj]
    rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha] <;> simp [squareTriangles, Degen]
  by_cases e2 : i = j
  · rw [e2, hagree _ (Nat.mod_lt _ (by omega)) hj1]
    rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [hb] <;> simp [squareTriangles, Degen]
  · have e3 : (i + 1) % W₀.length ≠ j := fun h => e1 (osD_succ_inj hi hjm (h.trans hjmn.symm))
    rw [hagree i hi e2, hagree _ (Nat.mod_lt _ (by omega)) e3]
    exact osD_sq_aba _ _ false

/-- A step between equal rows covers nothing. -/
theorem osD_stepTris_self (r : List (Fin n)) (d : Bool) : ∀ t ∈ N.stepTris r r d, Degen t := by
  intro t ht
  simp only [stepTris, List.mem_flatMap, List.mem_range] at ht
  obtain ⟨i, -, ht⟩ := ht
  exact osD_sq_aba _ _ d t ht

/-- C7, C9 for words: the strip of a flip at `j` covers as the full strip, in both cases of `flipSel`. -/
theorem osD_flip_W {f : Tri n} (hf : f ∈ N.faces) {W₀ W₁ : List (Fin n)} (hl : W₁.length = W₀.length)
    (hm : 2 ≤ W₀.length) {j c : ℕ} (hj : j < W₀.length)
    (hagree : ∀ i < W₀.length, i ≠ j → W₁.getD i N.v0 = W₀.getD i N.v0)
    (hdiff : W₀.getD j N.v0 ≠ W₁.getD j N.v0) (hc₀ : (moveCols W₀).length ≤ c) (hc₁ : (moveCols W₁).length ≤ c)
    {R : ℤ × ℕ}
    (hfull : ((List.range W₀.length).map fun i => osD_cnt f (squareTriangles (W₀.getD i N.v0)
        (W₀.getD ((i + 1) % W₀.length) N.v0) (W₁.getD ((i + 1) % W₀.length) N.v0) (W₁.getD i N.v0) false)).sum = R) :
    osD_cnt f (N.stepTris ((flipSel W₀ W₁ j c).1.map fun i => W₀.getD i N.v0)
      ((flipSel W₀ W₁ j c).2.map fun i => W₁.getD i N.v0) false) = R := by
  rw [← hfull]
  by_cases hK : ((List.range W₀.length).filter fun i => decide (i ∈ moveCols W₀ ∨ i ∈ moveCols W₁)).length ≤ c
  · simp only [flipSel, hK, ↓reduceIte]
    refine N.osD_sel_full hf hl rfl ?_ hK
    apply List.length_pos_of_mem (a := j)
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hj, osD_flip_j hl hm hj hagree hdiff⟩
  · simp only [flipSel, hK, ↓reduceIte]
    rw [not_le] at hK
    have hcase := osD_relabel_cases hl hm hj hagree hdiff hc₀ hc₁ hK
    rw [← osD_relabel_rows hm hj hagree hdiff hcase, N.osD_cnt_degen hf (N.osD_stepTris_self _ false)]
    symm
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    exact N.osD_cnt_degen hf (osD_relabel_cols hm hj hagree hcase (List.mem_range.mp hi))

theorem osD_mem_ringSet {X : Finset (Fin n)} {i : ℕ} {u w : Fin n} (h : (N.ring X)[i]? = some (u, w)) :
    upair u w ∈ N.ringSet X :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨(u, w), List.mem_of_getElem? h, rfl⟩)

theorem osD_ringU_mem {X : Finset (Fin n)} {i : ℕ} (hi : i < (N.ring X).length) : N.ringU X i ∈ N.ringSet X := by
  have h : (N.ring X)[i]? = some ((N.ring X)[i].1, (N.ring X)[i].2) := List.getElem?_eq_getElem hi
  rw [N.osD_ringU h]
  exact N.osD_mem_ringSet h

theorem osD_out_word {X : Finset (Fin n)} {x : Finset (Fin n × Fin n)} (hdis : Disjoint x (N.ringSet X)) {i : ℕ}
    {u w : Fin n} (h : (N.ring X)[i]? = some (u, w)) : (N.ringWord X x).getD i N.v0 = u := by
  rw [N.osD_word x h, if_neg fun hm => Finset.disjoint_left.mp hdis hm (N.osD_mem_ringSet h)]

theorem osD_in_word {X : Finset (Fin n)} {x : Finset (Fin n × Fin n)} {i : ℕ} {u w : Fin n}
    (h : (N.ring X)[i]? = some (u, w)) : (N.ringWord X (x ∪ N.ringSet X)).getD i N.v0 = w := by
  rw [N.osD_word _ h, if_pos (Finset.mem_union_right _ (N.osD_mem_ringSet h))]

/-- A triangle that is a face reversed covers that face once, with sign `-1`, and no other face. -/
theorem osD_cnt_rev1 {f g : Tri n} (hf : f ∈ N.faces) (hg : g ∈ N.faces) {a b c : Fin n}
    (hrot : g = (a, b, c) ∨ g = (b, c, a) ∨ g = (c, a, b)) :
    osD_cnt f [(a, c, b)] = if f = g then ((-1 : ℤ), 1) else 0 := by
  by_cases hfg : f = g
  · subst hfg
    rw [if_pos rfl]
    have hd := N.distinct f hf
    have key : faceMatch (a, c, b) (a, b, c) = -1 → faceMatch (a, c, b) f = -1 := by
      intro h
      rcases hrot with rfl | rfl | rfl
      · exact h
      · rw [osD_faceMatch_rot]; exact h
      · rw [osD_faceMatch_rot, osD_faceMatch_rot]; exact h
    have habc : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
      rcases hrot with rfl | rfl | rfl
      · exact hd
      · exact ⟨hd.2.2, hd.1, hd.2.1⟩
      · exact ⟨hd.2.1, hd.2.2, hd.1⟩
    obtain ⟨hab, hbc, hca⟩ := habc
    have hm := key (by
      simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
      simp [hab, hbc, hca, hab.symm, hbc.symm, hca.symm])
    simp [osD_cnt, hm]
  · rw [if_neg hfg]
    have hv := osD_verts_rot hrot
    have h0 : faceMatch (a, c, b) f = 0 :=
      N.osD_faceMatch_eq_zero hf hg hfg (by rw [hv]; simp) (by rw [hv]; simp) (by rw [hv]; simp)
    simp [osD_cnt, h0]

/-- C10: on the tube, every column of the full strip covers its ring face once, with sign `-1`. -/
theorem osD_tube_col {X : Finset (Fin n)} (hX : N.Good X) {x : Finset (Fin n × Fin n)}
    (hdis : Disjoint x (N.ringSet X)) {i : ℕ} (hi : i < (N.ring X).length) {f : Tri n} (hf : f ∈ N.faces) :
    osD_cnt f (squareTriangles ((N.ringWord X x).getD i N.v0)
      ((N.ringWord X x).getD ((i + 1) % (N.ring X).length) N.v0)
      ((N.ringWord X (x ∪ N.ringSet X)).getD ((i + 1) % (N.ring X).length) N.v0)
      ((N.ringWord X (x ∪ N.ringSet X)).getD i N.v0) false) =
    if f = (N.ringFaces X).getD i (N.v0, N.v0, N.v0) then ((-1 : ℤ), 1) else 0 := by
  obtain ⟨u, w, z, hR, hu, hw, hF, h1, h2, h3, hR'⟩ := N.osD_pos hX hi
  have hrot := Tri.eq_rot (N.distinct _ hF) h1 h2
  rw [N.osD_out_word hdis hR, N.osD_in_word hR, N.osD_face hR]
  by_cases hz : z ∈ X
  · rw [if_pos hz] at hR'
    rw [N.osD_out_word hdis hR', N.osD_in_word hR']
    show osD_cnt f ([(u, z, w)] ++ [(u, w, w)]) = _
    rw [osD_cnt_append, N.osD_cnt_rev1 hf hF hrot, N.osD_cnt_degen hf (L := [(u, w, w)]) (by simp [Degen]),
      add_zero]
  · rw [if_neg hz] at hR'
    rw [N.osD_out_word hdis hR', N.osD_in_word hR']
    show osD_cnt f ([(u, u, z)] ++ [(u, z, w)]) = _
    rw [osD_cnt_append, N.osD_cnt_rev1 hf hF hrot, N.osD_cnt_degen hf (L := [(u, u, z)]) (by simp [Degen]),
      zero_add]

/-- C10: on the tube, the square from a column `a` whose face has one vertex inside to the column after next covers
the faces `g_a` and `g_{a+1}` once each, with sign `-1`. -/
theorem osD_tube_sq {X : Finset (Fin n)} (hX : N.Good X) {x : Finset (Fin n × Fin n)}
    (hdis : Disjoint x (N.ringSet X)) {a : ℕ} (ha : a < (N.ring X).length)
    (hI : a ∉ moveCols (N.ringWord X x)) (hO : (a + 1) % (N.ring X).length ∈ moveCols (N.ringWord X x))
    {f : Tri n} (hf : f ∈ N.faces) :
    osD_cnt f (squareTriangles ((N.ringWord X x).getD a N.v0)
      ((N.ringWord X x).getD (((a + 1) % (N.ring X).length + 1) % (N.ring X).length) N.v0)
      ((N.ringWord X (x ∪ N.ringSet X)).getD (((a + 1) % (N.ring X).length + 1) % (N.ring X).length) N.v0)
      ((N.ringWord X (x ∪ N.ringSet X)).getD a N.v0) false) =
    (if f = (N.ringFaces X).getD a (N.v0, N.v0, N.v0) then ((-1 : ℤ), 1) else 0) +
      (if f = (N.ringFaces X).getD ((a + 1) % (N.ring X).length) (N.v0, N.v0, N.v0) then ((-1 : ℤ), 1) else 0) := by
  have ha1 : (a + 1) % (N.ring X).length < (N.ring X).length := Nat.mod_lt _ (by omega)
  obtain ⟨xa, ya, za, hR, hxa, hya, hF, h1, h2, h3, hR'⟩ := N.osD_pos hX ha
  obtain ⟨x1, y1, z1, hR1, hx1, hy1, hF1, h1', h2', h3', hR1'⟩ := N.osD_pos hX ha1
  have hza : za ∉ X := by
    intro hz
    rw [if_pos hz] at hR'
    apply hI
    rw [osD_mem_moveCols (d := N.v0), N.osD_word_len, N.osD_out_word hdis hR, N.osD_out_word hdis hR']
    exact ⟨ha, (Tri.ne_of_mem_dirEdges (N.distinct _ hF) h3).symm⟩
  rw [if_neg hza, hR1] at hR'
  obtain ⟨rfl, rfl⟩ : x1 = xa ∧ y1 = za := by
    have e := Option.some.inj hR'
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  have hz1 : z1 ∈ X := by
    by_contra hz
    rw [if_neg hz] at hR1'
    rw [osD_mem_moveCols (d := N.v0), N.osD_word_len, N.osD_out_word hdis hR1, N.osD_out_word hdis hR1'] at hO
    exact hO.2 rfl
  rw [if_pos hz1] at hR1'
  rw [N.osD_out_word hdis hR, N.osD_out_word hdis hR1', N.osD_in_word hR1', N.osD_in_word hR, N.osD_face hR,
    N.osD_face hR1]
  show osD_cnt f ([(x1, z1, y1)] ++ [(x1, y1, ya)]) = _
  rw [osD_cnt_append, add_comm, N.osD_cnt_rev1 hf hF (Tri.eq_rot (N.distinct _ hF) h1 h2),
    N.osD_cnt_rev1 hf hF1 (Tri.eq_rot (N.distinct _ hF1) h1' h2')]

theorem osD_between_mid {σ : Order n} {k : ℕ} {Z Z' Z'' : Finset (Fin n × Fin n)} (hZ : N.Between σ k Z)
    (hZ'' : N.Between σ k Z'') (h1 : Z ⊆ Z') (h2 : Z' ⊆ Z'') : N.Between σ k Z' :=
  ⟨fun e he => hZ''.1 e (h2 he), fun e he hl => h1 (hZ.2 e he hl)⟩

/-- C10: at the tube no two consecutive ring faces have two vertices inside: else adding the ring edge between them
would not raise the energy above `c`. -/
theorem osD_no_OO {σ : Order n} {k c : ℕ} (hX : N.Good (σ.X (k + 1))) {x : Finset (Fin n × Fin n)}
    (hx : N.Between σ k x) (hx' : N.Between σ k (x ∪ N.ringSet (σ.X (k + 1))))
    (hdis : Disjoint x (N.ringSet (σ.X (k + 1)))) (hc : N.energy σ x = c)
    (hbig : ∀ i < (N.ring (σ.X (k + 1))).length, c < N.energy σ (insert (N.ringU (σ.X (k + 1)) i) x))
    {i : ℕ} (hi : i < (N.ring (σ.X (k + 1))).length) :
    ¬ (i ∈ moveCols (N.ringWord (σ.X (k + 1)) x) ∧
      (i + 1) % (N.ring (σ.X (k + 1))).length ∈ moveCols (N.ringWord (σ.X (k + 1)) x)) := by
  rintro ⟨h1, h2⟩
  have hj : (i + 1) % (N.ring (σ.X (k + 1))).length < (N.ring (σ.X (k + 1))).length := Nat.mod_lt _ (by omega)
  have hmem := N.osD_ringU_mem hj
  have hu : N.ringU (σ.X (k + 1)) ((i + 1) % (N.ring (σ.X (k + 1))).length) ∉ x :=
    fun h => Finset.disjoint_left.mp hdis h hmem
  have hB := N.osD_between_mid hx hx' (Finset.subset_insert _ _)
    (Finset.insert_subset (Finset.mem_union_right _ hmem) Finset.subset_union_left)
  have hlt := hbig _ hj
  rw [← moves_eq_energy N hX hB, ← hc, ← moves_eq_energy N hX hx] at hlt
  obtain ⟨hagree, -⟩ := N.osD_flip_word hX hj hu
  have hl : (N.ringWord (σ.X (k + 1)) (insert (N.ringU (σ.X (k + 1)) ((i + 1) % (N.ring (σ.X (k + 1))).length)) x)).length
      = (N.ringWord (σ.X (k + 1)) x).length := by rw [N.osD_word_len, N.osD_word_len]
  have hle := osD_moveCols_le hl fun l hl' hmv => by
    by_cases e1 : l = i
    · exact e1 ▸ h1
    by_cases e2 : l = (i + 1) % (N.ring (σ.X (k + 1))).length
    · exact e2 ▸ h2
    have hl'' : l < (N.ring (σ.X (k + 1))).length := by rwa [N.osD_word_len] at hl'
    refine (osD_move_local hl hagree hl' e2 ?_).mp hmv
    rw [N.osD_word_len]
    exact fun h => e1 (osD_succ_inj hl'' hi h)
  omega

theorem osD_len_filter (l : List ℕ) (p : ℕ → Bool) :
    (l.filter p).length = (l.map fun i => if p i then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a
    · rw [List.filter_cons_of_pos h, List.length_cons, ih, List.map_cons, List.sum_cons, if_pos h]
      omega
    · rw [List.filter_cons_of_neg h, ih, List.map_cons, List.sum_cons, if_neg h, zero_add]

theorem osD_shift_sum {M : Type*} [AddCommMonoid M] (F : ℕ → M) (m : ℕ) :
    ∑ i ∈ Finset.range m, F ((i + 1) % m) = ∑ i ∈ Finset.range m, F i := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.mod_self]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.mod_eq_of_lt (by omega)]

/-- A set of `c` of the `2c` positions of a cycle with no two consecutive alternates. -/
theorem osD_alt {P : ℕ → Prop} [DecidablePred P] {m c : ℕ} (hm : m = 2 * c)
    (hcount : ((List.range m).filter fun i => decide (P i)).length = c)
    (hno : ∀ i < m, ¬ (P i ∧ P ((i + 1) % m))) {i : ℕ} (hi : i < m) : P i ↔ ¬ P ((i + 1) % m) := by
  let o : ℕ → ℕ := fun i => if P i then 1 else 0
  have hsum : ∑ i ∈ Finset.range m, o i = c := by
    rw [← hcount, osD_len_filter, osD_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp [o]
  have hsum' : ∑ i ∈ Finset.range m, (o i + o ((i + 1) % m)) = ∑ i ∈ Finset.range m, 1 := by
    rw [Finset.sum_add_distrib, osD_shift_sum o m, hsum]
    simp
    omega
  have hle : ∀ i ∈ Finset.range m, o i + o ((i + 1) % m) ≤ 1 := by
    intro i hi
    have := hno i (Finset.mem_range.mp hi)
    simp only [o]
    split_ifs <;> simp_all
  have heq : ∀ i ∈ Finset.range m, o i + o ((i + 1) % m) = 1 := by
    by_contra hne
    simp only [not_forall] at hne
    obtain ⟨i₁, hi₁, hne₁⟩ := hne
    have := Finset.sum_lt_sum hle ⟨i₁, hi₁, lt_of_le_of_ne (hle i₁ hi₁) hne₁⟩
    omega
  have := heq i (Finset.mem_range.mpr hi)
  simp only [o] at this
  constructor
  · intro h h'
    rw [if_pos h, if_pos h'] at this
    omega
  · intro h
    by_contra h'
    rw [if_neg h', if_neg h] at this
    omega

/-- Pairing the terms of a sum over `2c` terms. -/
theorem osD_pair_sum {M : Type*} [AddCommMonoid M] (G : ℕ → M) (c : ℕ) :
    ∑ q ∈ Finset.range c, (G (2 * q) + G (2 * q + 1)) = ∑ p ∈ Finset.range (2 * c), G p := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (c + 1) = 2 * c + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, add_assoc]

/-- C10: the tube's pairs of columns `(i₀ + 2q, i₀ + 2q + 1)`, `q < c`, run once through the `2c` columns. -/
theorem osD_reindex {M : Type*} [AddCommMonoid M] (F : ℕ → M) {c i₀ : ℕ} (hi₀ : i₀ < 2) :
    ((List.range c).map fun q => F ((i₀ + 2 * q) % (2 * c)) + F (((i₀ + 2 * q) % (2 * c) + 1) % (2 * c))).sum =
      ((List.range (2 * c)).map F).sum := by
  rw [osD_sum_range, osD_sum_range]
  have h1 : ∀ q, F (((i₀ + 2 * q) % (2 * c) + 1) % (2 * c)) = F ((i₀ + (2 * q + 1)) % (2 * c)) := by
    intro q
    rw [Nat.mod_add_mod, Nat.add_assoc]
  simp only [h1]
  rw [osD_pair_sum (fun p => F ((i₀ + p) % (2 * c))) c]
  interval_cases i₀
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mem_range] at hp
    rw [Nat.zero_add, Nat.mod_eq_of_lt hp]
  · rw [← osD_shift_sum F (2 * c)]
    apply Finset.sum_congr rfl
    intro p _
    rw [Nat.add_comm 1 p]

theorem osD_tubeSel_cons (X : Finset (Fin n)) (g : Tri n) (G : List (Tri n)) (c : ℕ) :
    tubeSel X (g :: G) c = (List.range c).map fun k =>
      ((if ([g.1, g.2.1, g.2.2].filter (· ∈ X)).length = 1 then 0 else 1) + 2 * k) % (G.length + 1) := rfl

theorem osD_getD_range_map (h : ℕ → ℕ) {c q : ℕ} (hq : q < c) : ((List.range c).map h).getD q 0 = h q := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq]
  rfl

theorem osD_mod2 (a q L : ℕ) : (((a + 2 * q) % L + 1) % L + 1) % L = (a + 2 * (q + 1)) % L := by
  simp only [Nat.mod_add_mod]
  congr 1

theorem osD_tube_idx {c q i₀ : ℕ} (hq : q < c) :
    (i₀ + 2 * ((q + 1) % c)) % (2 * c) = (((i₀ + 2 * q) % (2 * c) + 1) % (2 * c) + 1) % (2 * c) := by
  simp only [Nat.mod_add_mod]
  rcases Nat.lt_or_ge (q + 1) c with h | h
  · rw [Nat.mod_eq_of_lt h]
    congr 1
  · have hqc : q + 1 = c := by omega
    rw [hqc, Nat.mod_self, show i₀ + 2 * q + 1 + 1 = i₀ + 2 * c by omega, Nat.mul_zero, Nat.add_zero,
      Nat.add_mod_right]

theorem osD_tube_sum {c i₀ : ℕ} (hi₀ : i₀ < 2) (F T : ℕ → ℤ × ℕ)
    (hT : ∀ q < c, T q = F ((i₀ + 2 * q) % (2 * c)) + F (((i₀ + 2 * q) % (2 * c) + 1) % (2 * c))) :
    ((List.range c).map T).sum = ((List.range (2 * c)).map F).sum := by
  rw [← osD_reindex F hi₀]
  congr 1
  apply List.map_congr_left
  intro q hq
  exact hT q (List.mem_range.mp hq)

/-- C10: the strip of the tube covers as the full strip of all ring columns. -/
theorem osD_tube_strip {X : Finset (Fin n)} (hX : N.Good X) {x : Finset (Fin n × Fin n)}
    (hdis : Disjoint x (N.ringSet X)) {c : ℕ} (hm : (N.ring X).length = 2 * c)
    (halt : ∀ i < (N.ring X).length,
      (i ∈ moveCols (N.ringWord X x) ↔ (i + 1) % (N.ring X).length ∉ moveCols (N.ringWord X x)))
    {f : Tri n} (hf : f ∈ N.faces) :
    osD_cnt f (N.stepTris ((tubeSel X (N.ringFaces X) c).map fun i => (N.ringWord X x).getD i N.v0)
      ((tubeSel X (N.ringFaces X) c).map fun i => (N.ringWord X (x ∪ N.ringSet X)).getD i N.v0) false) =
    ((List.range (N.ring X).length).map fun i => osD_cnt f (squareTriangles
        ((N.ringWord X x).getD i N.v0)
        ((N.ringWord X x).getD ((i + 1) % (N.ring X).length) N.v0)
        ((N.ringWord X (x ∪ N.ringSet X)).getD ((i + 1) % (N.ring X).length) N.v0)
        ((N.ringWord X (x ∪ N.ringSet X)).getD i N.v0) false)).sum := by
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · subst hc0
    have h0 : tubeSel X (N.ringFaces X) 0 = [] := rfl
    rw [h0, hm]
    rfl
  have hm2 : 2 ≤ (N.ring X).length := by omega
  obtain ⟨x0, y0, z0, hR0, hx0, hy0, hF0, h10, h20, h30, hR0'⟩ := N.osD_pos hX (i := 0) (by omega)
  have hne : N.ringFaces X ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [ringFaces, List.length_map, List.length_nil] at this
    omega
  obtain ⟨g, G', hG⟩ := List.exists_cons_of_ne_nil hne
  have hg : g = N.faceOf x0 y0 := by
    have h0 := N.osD_face hR0
    rw [hG] at h0
    exact h0
  have hlen : G'.length + 1 = (N.ring X).length := by
    have := congrArg List.length hG
    simp only [ringFaces, List.length_map, List.length_cons] at this
    omega
  obtain ⟨i₀, hi₀def⟩ : ∃ i₀, i₀ = if ([g.1, g.2.1, g.2.2].filter (· ∈ X)).length = 1 then 0 else 1 := ⟨_, rfl⟩
  have hsel : tubeSel X (N.ringFaces X) c = (List.range c).map fun q => (i₀ + 2 * q) % (N.ring X).length := by
    rw [hG, osD_tubeSel_cons, hlen, hi₀def]
  have hi₀2 : i₀ < 2 := by
    rw [hi₀def]
    split_ifs <;> omega
  have hcount : ([g.1, g.2.1, g.2.2].filter (· ∈ X)).length = if z0 ∈ X then 2 else 1 := by
    rw [hg]
    rcases Tri.eq_rot (N.distinct _ hF0) h10 h20 with h | h | h <;> rw [h] <;> by_cases hz : z0 ∈ X <;>
      simp [hx0, hy0, hz]
  have hmv0 : 0 ∈ moveCols (N.ringWord X x) ↔ z0 ∈ X := by
    rw [osD_mem_moveCols (d := N.v0), N.osD_word_len, N.osD_out_word hdis hR0]
    by_cases hz : z0 ∈ X
    · rw [if_pos hz] at hR0'
      rw [N.osD_out_word hdis hR0']
      exact ⟨fun _ => hz, fun _ => ⟨by omega, (Tri.ne_of_mem_dirEdges (N.distinct _ hF0) h30).symm⟩⟩
    · rw [if_neg hz] at hR0'
      rw [N.osD_out_word hdis hR0']
      exact ⟨fun h => absurd rfl h.2, fun h => absurd h hz⟩
  have hi₀I : i₀ ∉ moveCols (N.ringWord X x) := by
    rw [hi₀def, hcount]
    by_cases hz : z0 ∈ X
    · rw [if_pos hz, if_neg (show ¬((2 : ℕ) = 1) by decide)]
      have := (halt 0 (by omega)).mp (hmv0.mpr hz)
      rwa [Nat.zero_add, Nat.mod_eq_of_lt (show 1 < (N.ring X).length by omega)] at this
    · rw [if_neg hz, if_pos rfl]
      exact fun h => hz (hmv0.mp h)
  have hI : ∀ q, (i₀ + 2 * q) % (N.ring X).length ∉ moveCols (N.ringWord X x) := by
    intro q
    induction q with
    | zero => rwa [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt (show i₀ < (N.ring X).length by omega)]
    | succ q ih =>
      have ha : (i₀ + 2 * q) % (N.ring X).length < (N.ring X).length := Nat.mod_lt _ (by omega)
      have h1 : ((i₀ + 2 * q) % (N.ring X).length + 1) % (N.ring X).length ∈ moveCols (N.ringWord X x) := by
        by_contra h
        exact ih ((halt _ ha).mpr h)
      have h2 := (halt _ (Nat.mod_lt _ (by omega))).mp h1
      rwa [osD_mod2] at h2
  have hO : ∀ q, ((i₀ + 2 * q) % (N.ring X).length + 1) % (N.ring X).length ∈ moveCols (N.ringWord X x) := by
    intro q
    by_contra h
    exact hI q ((halt _ (Nat.mod_lt _ (by omega))).mpr h)
  rw [hsel]
  unfold stepTris
  rw [osD_cnt_flatMap]
  simp only [List.length_map, List.length_range]
  rw [hm]
  apply osD_tube_sum hi₀2
  intro q hq
  have ha : (i₀ + 2 * q) % (N.ring X).length < (N.ring X).length := Nat.mod_lt _ (by omega)
  have ha1 : ((i₀ + 2 * q) % (N.ring X).length + 1) % (N.ring X).length < (N.ring X).length :=
    Nat.mod_lt _ (by omega)
  have hq' : q < ((List.range c).map fun q => (i₀ + 2 * q) % (2 * c)).length := by simpa using hq
  have hq1 : (q + 1) % c < ((List.range c).map fun q => (i₀ + 2 * q) % (2 * c)).length := by
    simpa using Nat.mod_lt (q + 1) hcpos
  rw [osD_getD_map hq', osD_getD_map hq', osD_getD_map hq1, osD_getD_map hq1, osD_getD_range_map _ hq,
    osD_getD_range_map _ (Nat.mod_lt _ hcpos), osD_tube_idx hq, ← hm,
    N.osD_tube_sq hX hdis ha (hI q) (hO q) hf, N.osD_tube_col hX hdis ha hf, N.osD_tube_col hX hdis ha1 hf]

/-- C10: at the tube the ring faces alternate between one and two vertices inside. -/
theorem osD_tube_alt {σ : Order n} {k c : ℕ} (hX : N.Good (σ.X (k + 1))) {x : Finset (Fin n × Fin n)}
    (hx : N.Between σ k x) (hx' : N.Between σ k (x ∪ N.ringSet (σ.X (k + 1))))
    (hdis : Disjoint x (N.ringSet (σ.X (k + 1)))) (hc : N.energy σ x = c)
    (hm : (N.ring (σ.X (k + 1))).length = 2 * c)
    (hbig : ∀ i < (N.ring (σ.X (k + 1))).length, c < N.energy σ (insert (N.ringU (σ.X (k + 1)) i) x))
    {i : ℕ} (hi : i < (N.ring (σ.X (k + 1))).length) :
    i ∈ moveCols (N.ringWord (σ.X (k + 1)) x) ↔
      (i + 1) % (N.ring (σ.X (k + 1))).length ∉ moveCols (N.ringWord (σ.X (k + 1)) x) := by
  refine osD_alt (P := fun i => i ∈ moveCols (N.ringWord (σ.X (k + 1)) x)) hm ?_
    (fun i hi => N.osD_no_OO hX hx hx' hdis hc hbig hi) hi
  show ((List.range (N.ring (σ.X (k + 1))).length).filter
    fun i => decide (i ∈ moveCols (N.ringWord (σ.X (k + 1)) x))).length = c
  rw [← N.osD_word_len (σ.X (k + 1)) x, osD_filter_moveCols, moves_eq_energy N hX hx, hc]

theorem osD_flip_lt {σ : Order n} {X : Finset (Fin n)} {c : ℕ} {x z : Finset (Fin n × Fin n)} {j : ℕ}
    (h : N.chainStep σ X c x z = .flip j) : j < (N.ring X).length := by
  unfold chainStep at h
  split at h
  · rename_i i hi
    injection h with h
    subst h
    exact List.mem_range.mp (List.mem_of_find?_eq_some hi)
  · cases h

theorem osD_tube_big {σ : Order n} {X : Finset (Fin n)} {c : ℕ} {x z : Finset (Fin n × Fin n)}
    (h : N.chainStep σ X c x z = .tube) {i : ℕ} (hi : i < (N.ring X).length) (hz : N.ringU X i ∈ z)
    (hx : N.ringU X i ∉ x) : c < N.energy σ (insert (N.ringU X i) x) := by
  unfold chainStep at h
  split at h
  · cases h
  · rename_i hnone
    have := List.find?_eq_none.mp hnone i (List.mem_range.mpr hi)
    simp only [decide_eq_true_eq, not_and, not_le] at this
    exact this hz hx

theorem osD_chain_sub {xs : List (Finset (Fin n × Fin n))}
    (hstep : ∀ (i : ℕ) (hi : i + 1 < xs.length), xs[i] ⊆ xs[i + 1]) {z : Finset (Fin n × Fin n)}
    (hlast : xs.getLast? = some z) {i : ℕ} (hi : i < xs.length) : xs[i] ⊆ z := by
  have key : ∀ l (hl : l < xs.length) j (hjl : j ≤ l), xs[j]'(by omega) ⊆ xs[l] := by
    intro l
    induction l with
    | zero =>
      intro hl j hjl
      obtain rfl : j = 0 := by omega
      exact Finset.Subset.refl _
    | succ l ih =>
      intro hl j hjl
      rcases Nat.lt_or_ge j (l + 1) with h | h
      · exact (ih (by omega) j (by omega)).trans (hstep l hl)
      · obtain rfl : j = l + 1 := by omega
        exact Finset.Subset.refl _
  rw [List.getLast?_eq_getElem?] at hlast
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hlast
  rw [← heq]
  exact key _ hlt i (by omega)

theorem osD_ite_bne {M : Type*} (a b : Bool) (X Y : M) :
    (if a ≠ b then X else Y) = (if (a != b) = true then X else Y) := by
  cases a <;> cases b <;> rfl

/-- C7, C9, C10 along any list of states with the properties of a chain: the strip of the step at a state other
than the last covers as the full strip. -/
theorem osD_strip_of_chain {σ : Order n} {c k : ℕ} (hX : N.Good (σ.X (k + 1)))
    {z : Finset (Fin n × Fin n)} {xs : List (Finset (Fin n × Fin n))}
    (hlast : xs.getLast? = some z) (hall : ∀ y ∈ xs, N.Between σ k y ∧ N.energy σ y ≤ c)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < xs.length),
      (∃ j, N.chainStep σ (σ.X (k + 1)) c xs[i] z = .flip j ∧ N.ringU (σ.X (k + 1)) j ∉ xs[i] ∧
          xs[i + 1] = insert (N.ringU (σ.X (k + 1)) j) xs[i]) ∨
      (N.chainStep σ (σ.X (k + 1)) c xs[i] z = .tube ∧ Disjoint xs[i] (N.ringSet (σ.X (k + 1))) ∧
          xs[i + 1] = xs[i] ∪ N.ringSet (σ.X (k + 1)) ∧ N.energy σ xs[i] = c ∧
          (N.ring (σ.X (k + 1))).length = 2 * c))
    {x : Finset (Fin n × Fin n)} (hx : x ∈ xs.dropLast) {f : Tri n} (hf : f ∈ N.faces) :
    osD_cnt f (N.stepTris (N.stripRows (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x z)).1.1
      (N.stripRows (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x z)).2.1 false) =
    if majority (faceBits σ x f) ≠
        majority (faceBits σ (N.applyStep (σ.X (k + 1)) x (N.chainStep σ (σ.X (k + 1)) c x z)) f)
      then ((-1 : ℤ), 1) else 0 := by
  obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
  rw [List.getElem_dropLast] at hxi
  rw [List.length_dropLast] at hi
  have hi1 : i + 1 < xs.length := by omega
  have hmono : ∀ (j : ℕ) (hj : j + 1 < xs.length), xs[j] ⊆ xs[j + 1] := by
    intro j hj
    rcases hstep j hj with ⟨u, -, -, he⟩ | ⟨-, -, he, -⟩
    · rw [he]
      exact Finset.subset_insert _ _
    · rw [he]
      exact Finset.subset_union_left
  have hsubz := osD_chain_sub hmono hlast hi1
  have hxmem : xs[i] ∈ xs := List.getElem_mem _
  have hx1mem : xs[i + 1] ∈ xs := List.getElem_mem _
  have hcases := hstep i hi1
  rw [hxi] at hxmem hcases
  have hBx := (hall x hxmem).1
  rcases hcases with ⟨j, hst, hu, hnext⟩ | ⟨hst, hdis, hnext, hcE, hm⟩
  · rw [hst]
    rw [hnext] at hx1mem
    have hBx' := (hall _ hx1mem).1
    have hj := N.osD_flip_lt hst
    obtain ⟨hagree, hdiff⟩ := N.osD_flip_word hX hj hu
    have hfull := N.osD_full hX hBx hBx' (Finset.subset_insert _ _) hf
    rw [← N.osD_word_len (σ.X (k + 1)) x] at hfull
    have hl : (N.ringWord (σ.X (k + 1)) (insert (N.ringU (σ.X (k + 1)) j) x)).length =
        (N.ringWord (σ.X (k + 1)) x).length := by rw [N.osD_word_len, N.osD_word_len]
    have hm : 2 ≤ (N.ringWord (σ.X (k + 1)) x).length := by
      rw [N.osD_word_len]
      exact N.osD_two_le hX hj
    have hj' : j < (N.ringWord (σ.X (k + 1)) x).length := by
      rw [N.osD_word_len]
      exact hj
    have hc₀ : (moveCols (N.ringWord (σ.X (k + 1)) x)).length ≤ c := by
      rw [moves_eq_energy N hX hBx]
      exact (hall x hxmem).2
    have hc₁ : (moveCols (N.ringWord (σ.X (k + 1)) (insert (N.ringU (σ.X (k + 1)) j) x))).length ≤ c := by
      rw [moves_eq_energy N hX hBx']
      exact (hall _ hx1mem).2
    exact N.osD_flip_W hf hl hm hj' hagree hdiff hc₀ hc₁ hfull
  · rw [hst]
    rw [hnext] at hx1mem hsubz
    have hBx' := (hall _ hx1mem).1
    have hbig : ∀ l < (N.ring (σ.X (k + 1))).length,
        c < N.energy σ (insert (N.ringU (σ.X (k + 1)) l) x) := by
      intro l hl
      refine N.osD_tube_big hst hl (hsubz (Finset.mem_union_right _ (N.osD_ringU_mem hl))) ?_
      exact fun h' => Finset.disjoint_left.mp hdis h' (N.osD_ringU_mem hl)
    have halt := fun l (hl : l < (N.ring (σ.X (k + 1))).length) =>
      N.osD_tube_alt hX hBx hBx' hdis hcE hm hbig hl
    exact (N.osD_tube_strip hX hdis hm halt hf).trans (N.osD_full hX hBx hBx' Finset.subset_union_left hf)

/-- C7, C9, C10: the strip of a chain step covers, once and with sign `-1`, exactly the faces whose majority
changes. -/
theorem strip_cover {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {k : ℕ} (hk : k + 2 ≤ n)
    {x : Finset (Fin n × Fin n)}
    (hx : x ∈ (N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k)
      (N.boxMin σ (k + 1))).dropLast) {f : Tri n} (hf : f ∈ N.faces) :
    let st := N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1))
    let rr := N.stripRows (σ.X (k + 1)) c x st
    let flips := majority (faceBits σ x f) != majority (faceBits σ (N.applyStep (σ.X (k + 1)) x st) f)
    ((N.stepTris rr.1.1 rr.2.1 false).map (faceMatch · f)).sum = (if flips then -1 else 0) ∧
      ((N.stepTris rr.1.1 rr.2.1 false).filter fun y => faceMatch y f ≠ 0).length = (if flips then 1 else 0) := by
  have hX : N.Good (σ.X (k + 1)) := h.1 (k + 1) (by omega) (by omega)
  obtain ⟨-, hlast, hall, hstep⟩ := N.chain_spec h hk
  apply osD_of_cnt
  rw [← osD_ite_bne]
  exact N.osD_strip_of_chain hX hlast hall hstep hx hf

/-- Reading a rotated list. -/
theorem osA_getD_rotate {α : Type*} (l : List α) (k : ℕ) {i : ℕ} (hi : i < l.length) (d : α) :
    (l.rotate k).getD i d = l.getD ((i + k) % l.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_rotate hi, ← List.getD_eq_getElem?_getD]

/-- Reading a list after one entry is replaced. -/
theorem osA_getD_set {α : Type*} (l : List α) (p q : ℕ) (a d : α) :
    (l.set p a).getD q d = if p = q ∧ p < l.length then a else l.getD q d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
  by_cases h1 : p = q
  · subst h1
    by_cases h2 : p < l.length
    · simp [h2]
    · simp [h2]
  · simp [h1]

/-- Reading a list padded by copies of one entry. -/
theorem osA_getD_append_replicate {α : Type*} (l : List α) (k : ℕ) (a d : α) {q : ℕ} (hq : q < l.length + k) :
    (l ++ List.replicate k a).getD q d = if q < l.length then l.getD q d else a := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_replicate, if_pos (by omega)]
    rfl

/-- Two lists of one length that agree entry by entry are equal. -/
theorem osA_ext_getD {α : Type*} {l l' : List α} (d : α) (h : l.length = l'.length)
    (h' : ∀ q < l.length, l.getD q d = l'.getD q d) : l = l' := by
  apply List.ext_getElem h
  intro q h1 h2
  have := h' q h1
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2] at this
  simpa using this

/-- Filtering a rotated list gives a rotation of the filtered list. -/
theorem osA_filter_rotate {α : Type*} (l : List α) (p : α → Bool) (k : ℕ) :
    (l.filter p).IsRotated ((l.rotate k).filter p) := by
  rcases l with _ | ⟨a, l⟩
  · simp
  · have hk : k % (a :: l).length ≤ (a :: l).length := (Nat.mod_lt _ (by simp)).le
    rw [← List.rotate_mod, List.rotate_eq_drop_append_take hk, List.filter_append]
    conv_lhs => rw [← List.take_append_drop (k % (a :: l).length) (a :: l)]
    rw [List.filter_append]
    exact List.isRotated_append

/-- Two rotations of a list without repeats with the same first entry are equal. -/
theorem osA_rotate_eq_of_head {α : Type*} (l : List α) (hl : l.Nodup) (a b : ℕ)
    (h : (l.rotate a).head? = (l.rotate b).head?) : l.rotate a = l.rotate b := by
  rcases l with _ | ⟨x, l⟩
  · simp
  · have hpos : 0 < (x :: l).length := by simp
    rw [← List.rotate_mod (x :: l) a, ← List.rotate_mod (x :: l) b] at h ⊢
    rw [List.head?_rotate (Nat.mod_lt _ hpos), List.head?_rotate (Nat.mod_lt _ hpos),
      List.getElem?_eq_getElem (Nat.mod_lt _ hpos), List.getElem?_eq_getElem (Nat.mod_lt _ hpos)] at h
    rw [(hl.getElem_inj_iff).mp (Option.some.inj h)]

/-- A pause move at a slot `p ≥ 1` whose vertex equals that of slot `p - 1` (or past the end of the row) covers
nothing. -/
theorem osA_pause_degen (r : TRow n) (p : ℕ) (hp : 1 ≤ p)
    (h : p < r.1.length → r.1.getD (p - 1) N.v0 = r.1.getD p N.v0) :
    ∀ y ∈ N.stepTris r.1 (N.pauseMove r p).1 false, Degen y := by
  intro y hy
  simp only [Net.stepTris, Net.pauseMove, List.mem_flatMap, List.mem_range] at hy
  obtain ⟨i, hi, hy⟩ := hy
  rw [osA_getD_set, osA_getD_set] at hy
  simp only [squareTriangles, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil,
    or_false] at hy
  have hL : 0 < r.1.length := by omega
  by_cases hc1 : p = (i + 1) % r.1.length ∧ p < r.1.length
  · have hip : i + 1 = p := by
      rcases Nat.lt_or_ge (i + 1) r.1.length with h' | h'
      · rw [Nat.mod_eq_of_lt h'] at hc1
        omega
      · have h'' : i + 1 = r.1.length := by omega
        rw [h'', Nat.mod_self] at hc1
        omega
    have hpi : ¬ (p = i ∧ p < r.1.length) := by omega
    have hAB : r.1.getD i N.v0 = r.1.getD ((i + 1) % r.1.length) N.v0 := by
      rw [← hc1.1]
      have := h hc1.2
      rw [show p - 1 = i by omega] at this
      exact this
    rw [if_pos hc1, if_neg hpi] at hy
    unfold Degen
    rcases hy with rfl | rfl
    · exact Or.inl hAB
    · exact Or.inr (Or.inr rfl)
  · rw [if_neg hc1] at hy
    by_cases hc2 : p = i ∧ p < r.1.length
    · rw [if_pos hc2] at hy
      obtain ⟨rfl, -⟩ := hc2
      rcases hy with rfl | rfl <;> simp [Degen]
    · rw [if_neg hc2] at hy
      rcases hy with rfl | rfl <;> simp [Degen]

/-- Pause moves applied in turn from `r`: each move `p` has `p ≥ 1` and, when `p` is a slot of the current row, the
vertices of slots `p - 1` and `p` equal (read with default `N.v0`); the next move is tested on `N.pauseMove r p`.
The empty list satisfies it. -/
def osA_goodPauses : TRow n → List ℕ → Prop
  | _, [] => True
  | r, p :: ps => (1 ≤ p ∧ (p < r.1.length → r.1.getD (p - 1) N.v0 = r.1.getD p N.v0)) ∧
      osA_goodPauses (N.pauseMove r p) ps

theorem osA_goodPauses_append (r : TRow n) (A B : List ℕ) :
    N.osA_goodPauses r (A ++ B) ↔ N.osA_goodPauses r A ∧ N.osA_goodPauses (A.foldl N.pauseMove r) B := by
  induction A generalizing r with
  | nil => simp [osA_goodPauses]
  | cons p A ih => simp [osA_goodPauses, ih, and_assoc]

/-- Along good pause moves, every step covers nothing. -/
theorem osA_goodPauses_degen (ps : List ℕ) (r : TRow n) (h : N.osA_goodPauses r ps) (t : ℕ)
    (ht : t + 1 < (ps.scanl N.pauseMove r).length) :
    ∀ y ∈ N.stepTris (ps.scanl N.pauseMove r)[t].1 (ps.scanl N.pauseMove r)[t + 1].1 false, Degen y := by
  induction ps generalizing r t with
  | nil => simp at ht
  | cons p ps ih =>
    obtain ⟨hp, hrest⟩ := h
    cases t with
    | zero =>
      simp only [List.scanl_cons, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_scanl_zero]
      exact N.osA_pause_degen r p hp.1 hp.2
    | succ t =>
      simp only [List.scanl_cons, List.getElem_cons_succ]
      exact ih _ hrest t (by simpa using ht)

/-- A forward rotation, cut `B–D'`, covers nothing. -/
theorem osA_rot_degen (ρ : List (Fin n)) : ∀ y ∈ N.stepTris ρ (ρ.rotate 1) true, Degen y := by
  intro y hy
  simp only [Net.stepTris, List.mem_flatMap, List.mem_range] at hy
  obtain ⟨i, hi, hy⟩ := hy
  have hL : 0 < ρ.length := by omega
  rw [osA_getD_rotate _ _ (Nat.mod_lt _ hL), osA_getD_rotate _ _ hi] at hy
  exact (transport_degen _ _ _ true).1 y hy

/-- The pause moves that carry the passage at slot `j + t` down to slot `j` across the untagged slots `j, …, j + t - 1`,
all holding its vertex: the vertex after the passage fills slots `j + 1, …, j + t`, the tag lands at slot `j`, and the
moves are good. -/
theorem osA_packOne (L j : ℕ) : ∀ (t : ℕ) (S : TRow n), S.1.length = L → S.2.length = L → j + t < L →
    (∀ q, j ≤ q → q < j + t → S.2.getD q none = none ∧ S.1.getD q N.v0 = S.1.getD (j + t) N.v0) →
    (((List.range t).reverse.map fun d => j + d + 1).foldl N.pauseMove S).1.length = L ∧
    (((List.range t).reverse.map fun d => j + d + 1).foldl N.pauseMove S).2.length = L ∧
    (∀ q, (((List.range t).reverse.map fun d => j + d + 1).foldl N.pauseMove S).1.getD q N.v0 =
      if j < q ∧ q ≤ j + t then S.1.getD ((j + t + 1) % L) N.v0 else S.1.getD q N.v0) ∧
    (∀ q, (((List.range t).reverse.map fun d => j + d + 1).foldl N.pauseMove S).2.getD q none =
      if q = j then S.2.getD (j + t) none else if j < q ∧ q ≤ j + t then none else S.2.getD q none) ∧
    N.osA_goodPauses S ((List.range t).reverse.map fun d => j + d + 1) := by
  intro t
  induction t with
  | zero =>
    intro S h1 h2 _ _
    simp only [List.range_zero, List.reverse_nil, List.map_nil, List.foldl_nil, Nat.add_zero]
    refine ⟨h1, h2, fun q => ?_, fun q => ?_, trivial⟩
    · rw [if_neg (by omega)]
    · by_cases hq : q = j
      · subst hq
        simp
      · rw [if_neg hq, if_neg (by omega)]
  | succ t ih =>
    intro S h1 h2 hjt hS
    have hlist : (List.range (t + 1)).reverse.map (fun d => j + d + 1) =
        (j + t + 1) :: (List.range t).reverse.map (fun d => j + d + 1) := by
      rw [List.range_succ, List.reverse_append]
      simp
    rw [hlist, List.foldl_cons]
    have e : j + (t + 1) = j + t + 1 := by omega
    rw [e] at hjt hS ⊢
    have hS1 : ∀ q, (N.pauseMove S (j + t + 1)).1.getD q N.v0 =
        if j + t + 1 = q then S.1.getD ((j + t + 1 + 1) % L) N.v0 else S.1.getD q N.v0 := by
      intro q
      simp only [Net.pauseMove]
      rw [osA_getD_set, h1]
      by_cases hq : j + t + 1 = q
      · rw [if_pos ⟨hq, by omega⟩, if_pos hq]
      · rw [if_neg (fun h => hq h.1), if_neg hq]
    have hS2 : ∀ q, (N.pauseMove S (j + t + 1)).2.getD q none =
        if q = j + t + 1 then none else if q = j + t then S.2.getD (j + t + 1) none else S.2.getD q none := by
      intro q
      simp only [Net.pauseMove]
      rw [osA_getD_set, osA_getD_set, List.length_set, h2]
      by_cases hq : q = j + t + 1
      · subst hq
        rw [if_pos ⟨rfl, by omega⟩, if_pos rfl]
      · rw [if_neg (fun h => hq h.1.symm), if_neg hq]
        by_cases hq' : q = j + t
        · subst hq'
          rw [if_pos ⟨by omega, by omega⟩, if_pos rfl]
        · rw [if_neg (fun h => hq' (by omega)), if_neg hq']
    have hl1 : (N.pauseMove S (j + t + 1)).1.length = L := by simp [Net.pauseMove, h1]
    have hl2 : (N.pauseMove S (j + t + 1)).2.length = L := by simp [Net.pauseMove, h2]
    obtain ⟨g1, g2, g3, g4, g5⟩ := ih (N.pauseMove S (j + t + 1)) hl1 hl2 (by omega) (by
      intro q hq1 hq2
      rw [hS1, hS1, hS2, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact ⟨(hS q hq1 (by omega)).1, by rw [(hS q hq1 (by omega)).2, (hS (j + t) (by omega) (by omega)).2]⟩)
    refine ⟨g1, g2, fun q => ?_, fun q => ?_, ⟨⟨by omega, fun _ => ?_⟩, g5⟩⟩
    · rw [g3, hS1, hS1, if_pos (show j + t + 1 = (j + t + 1) % L from (Nat.mod_eq_of_lt hjt).symm)]
      by_cases hq : j < q ∧ q ≤ j + t
      · rw [if_pos hq, if_pos ⟨hq.1, by omega⟩]
      · rw [if_neg hq]
        by_cases hq' : j + t + 1 = q
        · rw [if_pos hq', if_pos ⟨by omega, by omega⟩]
        · rw [if_neg hq', if_neg (by omega)]
    · rw [g4, hS2, hS2]
      by_cases hq : q = j
      · rw [if_pos hq, if_pos hq, if_neg (by omega), if_pos rfl]
      · rw [if_neg hq, if_neg hq]
        by_cases hq' : j < q ∧ q ≤ j + t
        · rw [if_pos hq', if_pos ⟨hq'.1, by omega⟩]
        · rw [if_neg hq']
          by_cases hq'' : q = j + t + 1
          · rw [if_pos hq'', if_pos ⟨by omega, by omega⟩]
          · rw [if_neg hq'', if_neg (by omega), if_neg (by omega)]
    · rw [show j + t + 1 - 1 = j + t by omega]
      exact (hS (j + t) (by omega) (by omega)).2

/-- Entry `q` of a mapped list, for `q` below its length, whatever the defaults. -/
theorem osA_getD_map_of_lt {α β : Type*} (l : List α) (f : α → β) {q : ℕ} (hq : q < l.length) (d : β) (d' : α) :
    (l.map f).getD q d = f (l.getD q d') := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]

/-- The pause moves of `packMoves` on a row whose slot 0 is tagged and in which an untagged slot holds the vertex of
the next slot: the passages end packed into slots `0, …, T - 1` in their order, the other slots holding the vertex of
slot 0 and no tag, and every pause move is good. -/
theorem osA_pack (r : TRow n) (hlen : r.2.length = r.1.length) (h0 : (r.2.getD 0 none).isSome)
    (hinv : ∀ q < r.1.length, r.2.getD q none = none →
      r.1.getD q N.v0 = r.1.getD ((q + 1) % r.1.length) N.v0) :
    (packMoves r.2).foldl N.pauseMove r =
        (((List.range r.1.length).filter fun q => (r.2.getD q none).isSome).map (r.1.getD · N.v0) ++
          List.replicate (r.1.length - ((List.range r.1.length).filter fun q => (r.2.getD q none).isSome).length)
            (r.1.getD 0 N.v0),
         ((List.range r.1.length).filter fun q => (r.2.getD q none).isSome).map (r.2.getD · none) ++
          List.replicate (r.1.length - ((List.range r.1.length).filter fun q => (r.2.getD q none).isSome).length)
            none) ∧
      N.osA_goodPauses r (packMoves r.2) := by
  set L := r.1.length with hL
  set ps := (List.range L).filter fun q => (r.2.getD q none).isSome with hps
  have hL0 : 0 < L := by
    by_contra hc
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h0
    simp at h0
  have hmem : ∀ q, q ∈ ps ↔ q < L ∧ (r.2.getD q none).isSome = true := by
    intro q
    simp [hps]
  have hpw : ps.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hlt : ∀ i (hi : i < ps.length), ps[i] < L := fun i hi => ((hmem _).mp (List.getElem_mem hi)).1
  have hmono : ∀ i i' (hi : i < ps.length) (hi' : i' < ps.length), i < i' → ps[i] < ps[i'] :=
    fun i i' hi hi' h => List.pairwise_iff_getElem.mp hpw i i' hi hi' h
  have hall : ∀ q, q < L → (r.2.getD q none).isSome = true → ∃ i, ∃ hi : i < ps.length, ps[i] = q :=
    fun q hq ht => List.mem_iff_getElem.mp ((hmem q).mpr ⟨hq, ht⟩)
  obtain ⟨i0, hi0, hps0'⟩ := hall 0 hL0 h0
  have hT0 : 0 < ps.length := by omega
  have hps0 : ps[0] = 0 := by
    rcases Nat.eq_zero_or_pos i0 with rfl | hpos
    · exact hps0'
    · have := hmono 0 i0 hT0 hi0 hpos
      omega
  have hge : ∀ i (hi : i < ps.length), i ≤ ps[i] := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      have h1 := hmono i (i + 1) (by omega) hi (by omega)
      have h2 := ih (by omega)
      omega
  have hgetD : ∀ i (hi : i < ps.length) (d : ℕ), ps.getD i d = ps[i] := by
    intro i hi d
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  have hgetDT : ∀ d, ps.getD ps.length d = d := by
    intro d
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_refl _)]
    rfl
  have hnext : ∀ j (hj : j < ps.length), ps.getD (j + 1) L ≤ L ∧ ps[j] < ps.getD (j + 1) L := by
    intro j hj
    by_cases hj1 : j + 1 < ps.length
    · rw [hgetD _ hj1]
      exact ⟨(hlt _ hj1).le, hmono _ _ hj hj1 (by omega)⟩
    · rw [show j + 1 = ps.length by omega, hgetDT]
      exact ⟨le_refl _, hlt _ hj⟩
  have hgap : ∀ j (hj : j < ps.length) t, ps[j] < t → t < ps.getD (j + 1) L → r.2.getD t none = none := by
    intro j hj t h1 h2
    have htL : t < L := lt_of_lt_of_le h2 (hnext j hj).1
    by_contra hc
    have ht : (r.2.getD t none).isSome = true := Option.isSome_iff_ne_none.mpr hc
    obtain ⟨i, hi, rfl⟩ := hall t htL ht
    have hji : j < i := by
      rcases Nat.lt_or_ge i j with h' | h'
      · have := hmono i j hi hj h'
        omega
      · rcases Nat.eq_or_lt_of_le h' with h'' | h''
        · subst h''
          omega
        · exact h''
    by_cases hj1 : j + 1 < ps.length
    · rw [hgetD _ hj1] at h2
      rcases Nat.lt_or_ge (j + 1) i with h' | h'
      · have := hmono _ _ hj1 hi h'
        omega
      · have : i = j + 1 := by omega
        subst this
        omega
    · omega
  have hblock : ∀ d a, a + d ≤ L → (∀ t, a ≤ t → t < a + d → r.2.getD t none = none) →
      r.1.getD (a % L) N.v0 = r.1.getD ((a + d) % L) N.v0 := by
    intro d
    induction d with
    | zero => intro a _ _; rfl
    | succ d ih =>
      intro a had hun
      rw [Nat.mod_eq_of_lt (show a < L by omega), hinv a (by omega) (hun a le_rfl (by omega)),
        ih (a + 1) (by omega) (fun t h1 h2 => hun t (by omega) (by omega)), show a + 1 + d = a + (d + 1) by omega]
  set F : ℕ → List ℕ := fun j => (List.range (ps.getD j 0 - j)).reverse.map fun d => j + d + 1 with hF
  have hpm : packMoves r.2 = (List.range ps.length).flatMap F := by
    simp only [packMoves, hlen]
    rfl
  have main : ∀ j, j ≤ ps.length →
      (((List.range j).flatMap F).foldl N.pauseMove r).1.length = L ∧
      (((List.range j).flatMap F).foldl N.pauseMove r).2.length = L ∧
      (∀ q < L, (((List.range j).flatMap F).foldl N.pauseMove r).1.getD q N.v0 =
        if q < j then r.1.getD (ps.getD q 0) N.v0 else r.1.getD ((max q (ps.getD j L)) % L) N.v0) ∧
      (∀ q < L, (((List.range j).flatMap F).foldl N.pauseMove r).2.getD q none =
        if q < j then r.2.getD (ps.getD q 0) none else if q < ps.getD j L then none else r.2.getD q none) ∧
      N.osA_goodPauses r ((List.range j).flatMap F) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [List.range_zero, List.flatMap_nil, List.foldl_nil]
      refine ⟨rfl, hlen, fun q hq => ?_, fun q hq => ?_, trivial⟩
      · rw [if_neg (by omega), hgetD 0 hT0, hps0, max_eq_left (Nat.zero_le q), Nat.mod_eq_of_lt hq]
      · rw [if_neg (by omega), hgetD 0 hT0, hps0, if_neg (by omega)]
    | succ j ih =>
      intro hj
      have hjT : j < ps.length := by omega
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih (by omega)
      have hPj := hge j hjT
      have hPL := hlt j hjT
      have hFj : F j = (List.range (ps[j] - j)).reverse.map fun d => j + d + 1 := by
        simp only [hF, hgetD j hjT 0]
      have hflat : (List.range (j + 1)).flatMap F = (List.range j).flatMap F ++ F j := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [hflat, List.foldl_append, hFj]
      have hst : ∀ q, j ≤ q → q < j + (ps[j] - j) →
          (((List.range j).flatMap F).foldl N.pauseMove r).2.getD q none = none ∧
          (((List.range j).flatMap F).foldl N.pauseMove r).1.getD q N.v0 =
            (((List.range j).flatMap F).foldl N.pauseMove r).1.getD (j + (ps[j] - j)) N.v0 := by
        intro q hq1 hq2
        have hjP : j + (ps[j] - j) = ps[j] := by omega
        rw [hjP] at hq2 ⊢
        rw [i3 q (by omega), i3 ps[j] hPL, i4 q (by omega), hgetD j hjT L,
          if_neg (show ¬ q < j by omega), if_neg (show ¬ ps[j] < j by omega),
          if_neg (show ¬ q < j by omega), if_pos hq2, max_eq_right hq2.le, max_self]
        exact ⟨rfl, rfl⟩
      obtain ⟨g1, g2, g3, g4, g5⟩ := N.osA_packOne L j (ps[j] - j) _ i1 i2 (by omega) hst
      rw [show j + (ps[j] - j) = ps[j] by omega] at g3 g4
      have hK1 : (((List.range j).flatMap F).foldl N.pauseMove r).1.getD ((ps[j] + 1) % L) N.v0 =
          r.1.getD ((ps[j] + 1) % L) N.v0 := by
        rw [i3 _ (Nat.mod_lt _ hL0), hgetD j hjT L]
        by_cases h' : ps[j] + 1 < L
        · rw [Nat.mod_eq_of_lt h', if_neg (show ¬ ps[j] + 1 < j by omega),
            max_eq_left (show ps[j] ≤ ps[j] + 1 by omega), Nat.mod_eq_of_lt h']
        · have he : ps[j] + 1 = L := by omega
          rw [he, Nat.mod_self]
          by_cases hj0 : 0 < j
          · rw [if_pos hj0, hgetD 0 hT0, hps0]
          · have hj0' : j = 0 := by omega
            have h00 : ps[j] = 0 := by subst hj0'; exact hps0
            rw [if_neg hj0, h00, max_self, Nat.zero_mod]
      have hK2 : r.1.getD ((ps[j] + 1) % L) N.v0 = r.1.getD (ps.getD (j + 1) L % L) N.v0 := by
        have h' := hblock (ps.getD (j + 1) L - (ps[j] + 1)) (ps[j] + 1) (by have := hnext j hjT; omega)
          (fun t h1 h2 => hgap j hjT t (by omega) (by have := hnext j hjT; omega))
        rwa [show ps[j] + 1 + (ps.getD (j + 1) L - (ps[j] + 1)) = ps.getD (j + 1) L by
          have := hnext j hjT; omega] at h'
      have hnx := hnext j hjT
      refine ⟨g1, g2, fun q hq => ?_, fun q hq => ?_, (N.osA_goodPauses_append r _ _).mpr ⟨i5, g5⟩⟩
      · rw [g3 q]
        by_cases ha : q < j
        · rw [if_neg (by omega), i3 q hq, if_pos ha, if_pos (by omega)]
        by_cases hb : q = j
        · rw [hb, if_neg (by omega), i3 j (by omega), if_neg (by omega), if_pos (by omega), hgetD j hjT 0,
            hgetD j hjT L, max_eq_right hPj, Nat.mod_eq_of_lt hPL]
        by_cases hc : q ≤ ps[j]
        · rw [if_pos ⟨by omega, hc⟩, hK1, hK2, if_neg (by omega), max_eq_right (by omega)]
        · rw [if_neg (by omega), i3 q hq, if_neg (by omega), if_neg (by omega), hgetD j hjT L,
            max_eq_left (by omega)]
          by_cases hd : ps.getD (j + 1) L ≤ q
          · rw [max_eq_left hd]
          · rw [max_eq_right (by omega)]
            have h' := hblock (ps.getD (j + 1) L - q) q (by omega)
              (fun t h1 h2 => hgap j hjT t (by omega) (by omega))
            rwa [show q + (ps.getD (j + 1) L - q) = ps.getD (j + 1) L by omega] at h'
      · rw [g4 q]
        by_cases ha : q < j
        · rw [if_neg (by omega), if_neg (by omega), i4 q hq, if_pos ha, if_pos (by omega)]
        by_cases hb : q = j
        · rw [if_pos hb, i4 _ hPL, if_neg (by omega), hgetD j hjT L, if_neg (lt_irrefl _), if_pos (by omega), hb,
            hgetD j hjT 0]
        by_cases hc : q ≤ ps[j]
        · rw [if_neg hb, if_pos ⟨by omega, hc⟩, if_neg (by omega), if_pos (by omega)]
        · rw [if_neg hb, if_neg (by omega), i4 q hq, if_neg (by omega), hgetD j hjT L, if_neg (by omega),
            if_neg (by omega)]
          by_cases hd : q < ps.getD (j + 1) L
          · rw [if_pos hd]
            exact hgap j hjT q (by omega) hd
          · rw [if_neg hd]
  obtain ⟨f1, f2, f3, f4, f5⟩ := main ps.length le_rfl
  rw [← hpm] at f1 f2 f3 f4 f5
  have hTL : ps.length ≤ L := by
    have := List.length_filter_le (fun q => (r.2.getD q none).isSome) (List.range L)
    simpa using this
  refine ⟨Prod.ext ?_ ?_, f5⟩
  · apply osA_ext_getD N.v0
    · rw [f1]
      simp
      omega
    · intro q hq
      rw [f1] at hq
      rw [f3 q hq, osA_getD_append_replicate _ _ _ _ (by simp; omega), hgetDT, List.length_map]
      by_cases hqT : q < ps.length
      · rw [if_pos hqT, if_pos hqT, osA_getD_map_of_lt _ _ hqT _ 0]
      · rw [if_neg hqT, if_neg hqT, max_eq_right hq.le, Nat.mod_self]
  · apply osA_ext_getD none
    · rw [f2]
      simp
      omega
    · intro q hq
      rw [f2] at hq
      rw [f4 q hq, osA_getD_append_replicate _ _ _ _ (by simp; omega), hgetDT, List.length_map]
      by_cases hqT : q < ps.length
      · rw [if_pos hqT, if_pos hqT, osA_getD_map_of_lt _ _ hqT _ 0]
      · rw [if_neg hqT, if_neg hqT, if_pos hq]

/-- A scan begins with its initial value. -/
theorem osA_scanl_eq_cons {α β : Type*} (f : β → α → β) (b : β) (l : List α) :
    l.scanl f b = b :: (l.scanl f b).tail := by
  cases l <;> simp

/-- The rotations of a pair of lists by `1, …, q`, after the pair itself, are its rotations by `0, …, q - 1` and then
by `q`. -/
theorem osA_cons_map_rotate {α β : Type*} (p : List α × List β) (q : ℕ) :
    p :: (List.range q).map (fun k => (p.1.rotate (k + 1), p.2.rotate (k + 1))) =
      (List.range q).map (fun k => (p.1.rotate k, p.2.rotate k)) ++ [(p.1.rotate q, p.2.rotate q)] := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ, List.map_append, List.map_append, ← List.cons_append, ih]
    simp

/-- Rotations by `0, …, q₀ - 1` (diagonal `true`) followed by a scan of good pause moves from the rotation by `q₀`
(diagonal `false`): every step covers nothing. -/
theorem osA_steps_degen (ρ : TRow n) (q₀ : ℕ) (pm : List ℕ)
    (hgood : N.osA_goodPauses (ρ.1.rotate q₀, ρ.2.rotate q₀) pm) (Ls : List (TRow n)) (ds : List Bool)
    (hLs : Ls = (List.range q₀).map (fun k => (ρ.1.rotate k, ρ.2.rotate k)) ++
        pm.scanl N.pauseMove (ρ.1.rotate q₀, ρ.2.rotate q₀))
    (hds : ds = List.replicate q₀ true ++ List.replicate pm.length false) :
    ∀ (i : ℕ) (hi : i + 1 < Ls.length), ∀ y ∈ N.stepTris Ls[i].1 Ls[i + 1].1 (ds.getD i false), Degen y := by
  intro i hi y hy
  have hlen : Ls.length = q₀ + (pm.length + 1) := by simp [hLs]
  have hrot : ∀ j (hj : j < Ls.length), j ≤ q₀ → Ls[j].1 = ρ.1.rotate j := by
    intro j hj hjq
    have h' : Ls[j]? = some (ρ.1.rotate j, ρ.2.rotate j) := by
      rw [hLs]
      rcases Nat.lt_or_ge j q₀ with h'' | h''
      · rw [List.getElem?_append_left (by simpa using h'')]
        simp [h'']
      · have hjq' : j = q₀ := by omega
        rw [List.getElem?_append_right (by simpa using h''), List.length_map, List.length_range, hjq',
          Nat.sub_self, List.getElem?_scanl_zero]
    rw [List.getElem?_eq_getElem hj] at h'
    rw [Option.some.inj h']
  have hsc : ∀ j (hj : j < Ls.length), q₀ ≤ j →
      Ls[j] = (pm.scanl N.pauseMove (ρ.1.rotate q₀, ρ.2.rotate q₀))[j - q₀]'(by
        rw [List.length_scanl]; omega) := by
    intro j hj hjq
    have h' : Ls[j]? = (pm.scanl N.pauseMove (ρ.1.rotate q₀, ρ.2.rotate q₀))[j - q₀]? := by
      rw [hLs, List.getElem?_append_right (by simpa using hjq), List.length_map, List.length_range]
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by rw [List.length_scanl]; omega)] at h'
    exact Option.some.inj h'
  by_cases hiq : i < q₀
  · have hd : ds.getD i false = true := by
      rw [hds, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hiq)]
      simp [hiq]
    rw [hd, hrot i (by omega) (by omega), hrot (i + 1) hi (by omega), ← List.rotate_rotate] at hy
    exact N.osA_rot_degen _ y hy
  · have hd : ds.getD i false = false := by
      rw [hds, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega), List.getElem?_replicate]
      split_ifs <;> rfl
    rw [hd, hsc i (by omega) (by omega), hsc (i + 1) hi (by omega)] at hy
    have e : i + 1 - q₀ = i - q₀ + 1 := by omega
    simp only [e] at hy
    exact N.osA_goodPauses_degen pm _ hgood (i - q₀) (by rw [List.length_scanl]; omega) y hy

/-- The transport of a row with a tag: its frames after the start are the rotations up to the least tag and then the
pause moves, so it ends where the pause moves end, and with good pause moves every step covers nothing. -/
theorem osA_toNF_some (r : TRow n) {q₀ : ℕ}
    (hq : ((List.range r.2.length).filter fun q => (r.2.getD q none).isSome).argmin
      (fun q => ((r.2.getD q none).map N.faceIdx).getD 0) = some q₀)
    (hgood : N.osA_goodPauses (r.1.rotate q₀, r.2.rotate q₀) (packMoves (r.2.rotate q₀))) :
    (N.toNF r).1.getLast?.getD r =
        (packMoves (r.2.rotate q₀)).foldl N.pauseMove (r.1.rotate q₀, r.2.rotate q₀) ∧
      ∀ (i : ℕ) (hi : i + 1 < (r :: (N.toNF r).1).length),
        ∀ y ∈ N.stepTris (r :: (N.toNF r).1)[i].1 (r :: (N.toNF r).1)[i + 1].1 ((N.toNF r).2.getD i false),
          Degen y := by
  have hT : N.toNF r = ((List.range q₀).map (fun k => (r.1.rotate (k + 1), r.2.rotate (k + 1))) ++
        ((packMoves (r.2.rotate q₀)).scanl N.pauseMove (r.1.rotate q₀, r.2.rotate q₀)).tail,
      List.replicate q₀ true ++ List.replicate (packMoves (r.2.rotate q₀)).length false) := by
    simp only [Net.toNF, hq]
  have hcons : r :: (N.toNF r).1 = (List.range q₀).map (fun k => (r.1.rotate k, r.2.rotate k)) ++
      (packMoves (r.2.rotate q₀)).scanl N.pauseMove (r.1.rotate q₀, r.2.rotate q₀) := by
    rw [hT]
    conv_rhs => rw [osA_scanl_eq_cons N.pauseMove (r.1.rotate q₀, r.2.rotate q₀) (packMoves (r.2.rotate q₀))]
    rw [← List.cons_append, osA_cons_map_rotate r q₀, List.append_assoc, List.singleton_append]
  have hlast : (r :: (N.toNF r).1).getLast? =
      some ((packMoves (r.2.rotate q₀)).foldl N.pauseMove (r.1.rotate q₀, r.2.rotate q₀)) := by
    rw [hcons, List.getLast?_append, List.getLast?_scanl, Option.some_or]
  rw [List.getLast?_cons] at hlast
  refine ⟨Option.some.inj hlast, ?_⟩
  exact N.osA_steps_degen r q₀ _ hgood (r :: (N.toNF r).1) (N.toNF r).2 hcons (by rw [hT])

/-- A list whose entries agree with their successors is constant. -/
theorem osA_getD_const {α : Type*} (l : List α) (d : α)
    (h : ∀ q, q + 1 < l.length → l.getD q d = l.getD (q + 1) d) : ∀ q < l.length, l.getD q d = l.getD 0 d := by
  intro q
  induction q with
  | zero => intro _; rfl
  | succ q ih => intro hq; rw [← h q hq, ih (by omega)]

/-- Reading `List.range c` below `c`. -/
theorem osA_range_getD {c q : ℕ} (hq : q < c) (d : ℕ) : (List.range c).getD q d = q := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_range hq]
  rfl

/-- The end of the transport of a row of `c` slots whose untagged slots repeat the next slot's vertex, whose vertices
are letters of `W`, and whose passages, read in the order of its slots, are a rotation of the passages of `W` with
their tags from `G` (distinct faces): the transport ends at `nfRow W G c` and every step covers nothing. -/
theorem osA_toNF_end (W : List (Fin n)) (G : List (Tri n)) (c : ℕ) (r : TRow n)
    (hG : G.length = W.length) (hGn : G.Nodup) (hGf : ∀ g ∈ G, g ∈ N.faces)
    (h1 : r.1.length = c) (h2 : r.2.length = c)
    (hinv : ∀ q < c, r.2.getD q none = none → r.1.getD q N.v0 = r.1.getD ((q + 1) % c) N.v0)
    (hrow : ∀ q < c, ∃ i < W.length, r.1.getD q N.v0 = W.getD i N.v0)
    (hpas : (((List.range c).filter fun q => (r.2.getD q none).isSome).map
        fun q => (r.1.getD q N.v0, r.2.getD q none)).IsRotated
      ((moveCols W).map fun i => (W.getD i N.v0, G[i]?))) :
    (N.toNF r).1.getLast?.getD r = N.nfRow W G c ∧
      ∀ (i : ℕ) (hi : i + 1 < (r :: (N.toNF r).1).length),
        ∀ y ∈ N.stepTris (r :: (N.toNF r).1)[i].1 (r :: (N.toNF r).1)[i + 1].1 ((N.toNF r).2.getD i false),
          Degen y := by
  have hmvlt : ∀ i ∈ moveCols W, i < W.length := fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1
  rcases hA : ((List.range r.2.length).filter fun q => (r.2.getD q none).isSome).argmin
      (fun q => ((r.2.getD q none).map N.faceIdx).getD 0) with _ | q₀
  · have hT : N.toNF r = ([], []) := by simp only [Net.toNF, hA]
    have hps : ((List.range c).filter fun q => (r.2.getD q none).isSome) = [] := by
      rw [← h2]; exact List.argmin_eq_none.mp hA
    have hnone : ∀ q < c, r.2.getD q none = none := by
      intro q hq
      by_contra hc
      have hq' : q ∈ ((List.range c).filter fun q => (r.2.getD q none).isSome) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hq, Option.isSome_iff_ne_none.mpr hc⟩
      rw [hps] at hq'
      simp at hq'
    have hmv : moveCols W = [] := by
      rw [hps, List.map_nil] at hpas
      exact List.map_eq_nil_iff.mp (List.isRotated_nil_iff'.mp hpas).symm
    have hWc : ∀ i, i + 1 < W.length → W.getD i N.v0 = W.getD (i + 1) N.v0 := by
      intro i hi
      have hni : i ∉ moveCols W := by rw [hmv]; simp
      simp only [moveCols, List.mem_filter, List.mem_range, decide_eq_true_eq, not_and, not_not] at hni
      have h' := hni (by omega)
      rw [Nat.mod_eq_of_lt hi] at h'
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h']
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hT]
      show r = N.nfRow W G c
      simp only [Net.nfRow, hmv, List.argmin_nil]
      refine Prod.ext ?_ ?_
      · show r.1 = List.replicate c (W.headD N.v0)
        rw [List.eq_replicate_iff]
        refine ⟨h1, fun b hb => ?_⟩
        obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hb
        have hqc : q < c := h1 ▸ hq
        have hc0 : 0 < c := by omega
        have e1 : r.1[q] = r.1.getD q N.v0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]; rfl
        rw [e1, osA_getD_const r.1 N.v0 (fun q' hq' => by
            rw [hinv q' (by omega) (hnone q' (by omega)), Nat.mod_eq_of_lt (by omega)]) q hq]
        obtain ⟨i, hi, hiW⟩ := hrow 0 hc0
        rw [hiW, osA_getD_const W N.v0 hWc i hi, List.headD_eq_head?_getD, List.head?_eq_getElem?,
          ← List.getD_eq_getElem?_getD]
      · show r.2 = List.replicate c none
        rw [List.eq_replicate_iff]
        refine ⟨h2, fun b hb => ?_⟩
        obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hb
        have := hnone q (by omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq] at this
        exact this
    · exfalso
      have : (r :: (N.toNF r).1).length = 1 := by simp [hT]
      omega
  · have hA' := hA
    rw [h2] at hA'
    have hq₀mem := List.argmin_mem hA'
    rw [List.mem_filter, List.mem_range] at hq₀mem
    obtain ⟨hq₀c, hq₀t⟩ := hq₀mem
    have hc0 : 0 < c := by omega
    have e1 : (r.1.rotate q₀).length = c := by rw [List.length_rotate, h1]
    have e2 : (r.2.rotate q₀).length = (r.1.rotate q₀).length := by
      rw [List.length_rotate, List.length_rotate, h1, h2]
    have hR1 : ∀ q < c, (r.1.rotate q₀).getD q N.v0 = r.1.getD ((q + q₀) % c) N.v0 := by
      intro q hq
      rw [osA_getD_rotate _ _ (by omega), h1]
    have hR2 : ∀ q < c, (r.2.rotate q₀).getD q none = r.2.getD ((q + q₀) % c) none := by
      intro q hq
      rw [osA_getD_rotate _ _ (by omega), h2]
    have hr0 : ((r.2.rotate q₀).getD 0 none).isSome = true := by
      rw [hR2 0 hc0, Nat.zero_add, Nat.mod_eq_of_lt hq₀c]
      exact hq₀t
    have hrinv : ∀ q < (r.1.rotate q₀).length, (r.2.rotate q₀).getD q none = none →
        (r.1.rotate q₀).getD q N.v0 = (r.1.rotate q₀).getD ((q + 1) % (r.1.rotate q₀).length) N.v0 := by
      intro q hq ht
      rw [e1] at hq ⊢
      rw [hR2 q hq] at ht
      rw [hR1 q hq, hR1 _ (Nat.mod_lt _ hc0), hinv _ (Nat.mod_lt _ hc0) ht, Nat.mod_add_mod, Nat.mod_add_mod,
        show q + q₀ + 1 = q + 1 + q₀ by omega]
    obtain ⟨hpack, hgood⟩ := N.osA_pack (r.1.rotate q₀, r.2.rotate q₀) e2 hr0 hrinv
    dsimp only at hpack
    obtain ⟨hend, hdeg⟩ := N.osA_toNF_some r hA hgood
    refine ⟨?_, hdeg⟩
    have hfz : ∀ (f : ℕ → Fin n × Option (Tri n)),
        ((List.range c).map f).filter (fun p => p.2.isSome) =
          ((List.range c).filter fun q => (f q).2.isSome).map f := by
      intro f
      rw [List.filter_map]
      rfl
    have hzrot : (List.range c).map (fun q => ((r.1.rotate q₀).getD q N.v0, (r.2.rotate q₀).getD q none)) =
        ((List.range c).map (fun q => (r.1.getD q N.v0, r.2.getD q none))).rotate q₀ := by
      apply osA_ext_getD (N.v0, none) (by simp)
      intro q hq
      rw [List.length_map, List.length_range] at hq
      have hqc : (q + q₀) % c < c := Nat.mod_lt _ hc0
      rw [osA_getD_rotate ((List.range c).map (fun q => (r.1.getD q N.v0, r.2.getD q none))) q₀
          (by simpa using hq), List.length_map, List.length_range,
        osA_getD_map_of_lt (List.range c) (fun q => (r.1.getD q N.v0, r.2.getD q none)) (by simpa using hqc) _ 0,
        osA_range_getD hqc,
        osA_getD_map_of_lt (List.range c) (fun q => ((r.1.rotate q₀).getD q N.v0, (r.2.rotate q₀).getD q none))
          (by simpa using hq) _ 0,
        osA_range_getD hq, hR1 q hq, hR2 q hq]
    have hrotP : (((List.range c).filter fun q => (r.2.getD q none).isSome).map
          fun q => (r.1.getD q N.v0, r.2.getD q none)).IsRotated
        (((List.range c).filter fun q => ((r.2.rotate q₀).getD q none).isSome).map
          fun q => ((r.1.rotate q₀).getD q N.v0, (r.2.rotate q₀).getD q none)) := by
      have := osA_filter_rotate ((List.range c).map (fun q => (r.1.getD q N.v0, r.2.getD q none)))
        (fun p => p.2.isSome) q₀
      rw [← hzrot, hfz, hfz] at this
      exact this
    have hQn : ((moveCols W).map fun i => (W.getD i N.v0, G[i]?)).Nodup := by
      refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
      intro i hi i' hi' h
      have hi1 : i < G.length := by rw [hG]; exact hmvlt i hi
      have hi1' : i' < G.length := by rw [hG]; exact hmvlt i' hi'
      have h' := congrArg Prod.snd h
      simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi1', Option.some.injEq] at h'
      exact (hGn.getElem_inj_iff).mp h'
    have hPS0 : ((List.range c).filter fun q => ((r.2.rotate q₀).getD q none).isSome).head? = some 0 := by
      rw [List.head?_filter, List.find?_eq_some_iff_getElem]
      exact ⟨hr0, 0, by simpa using hc0, by simp, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    rcases hB : (moveCols W).argmin (fun i => (G[i]?.map N.faceIdx).getD 0) with _ | i₀
    · exfalso
      have hmv : moveCols W = [] := List.argmin_eq_none.mp hB
      have hmem : (r.1.getD q₀ N.v0, r.2.getD q₀ none) ∈ ((moveCols W).map fun i => (W.getD i N.v0, G[i]?)) :=
        hpas.mem_iff.mp (List.mem_map.mpr ⟨q₀, List.mem_filter.mpr ⟨List.mem_range.mpr hq₀c, hq₀t⟩, rfl⟩)
      rw [hmv] at hmem
      simp at hmem
    · have hi₀ : i₀ ∈ moveCols W := List.argmin_mem hB
      have hmem1 : (r.1.getD q₀ N.v0, r.2.getD q₀ none) ∈ ((moveCols W).map fun i => (W.getD i N.v0, G[i]?)) :=
        hpas.mem_iff.mp (List.mem_map.mpr ⟨q₀, List.mem_filter.mpr ⟨List.mem_range.mpr hq₀c, hq₀t⟩, rfl⟩)
      obtain ⟨i, hi, hiφ⟩ := List.mem_map.mp hmem1
      have hmem2 : (W.getD i₀ N.v0, G[i₀]?) ∈ (((List.range c).filter fun q => (r.2.getD q none).isSome).map
          fun q => (r.1.getD q N.v0, r.2.getD q none)) :=
        hpas.mem_iff.mpr (List.mem_map.mpr ⟨i₀, hi₀, rfl⟩)
      obtain ⟨q, hq, hqφ⟩ := List.mem_map.mp hmem2
      have k1 : ((r.2.getD q₀ none).map N.faceIdx).getD 0 ≤ ((r.2.getD q none).map N.faceIdx).getD 0 :=
        List.le_of_mem_argmin hq hA'
      have k2 : (G[i₀]?.map N.faceIdx).getD 0 ≤ (G[i]?.map N.faceIdx).getD 0 :=
        List.le_of_mem_argmin hi hB
      have hiq₀ : G[i]? = r.2.getD q₀ none := (Prod.mk.inj hiφ).2
      have hqi₀ : r.2.getD q none = G[i₀]? := (Prod.mk.inj hqφ).2
      rw [← hiq₀, hqi₀] at k1
      have hiG : i < G.length := by rw [hG]; exact hmvlt i hi
      have hi₀G : i₀ < G.length := by rw [hG]; exact hmvlt i₀ hi₀
      rw [List.getElem?_eq_getElem hiG, List.getElem?_eq_getElem hi₀G] at k1 k2
      have k1' : N.faceIdx G[i] ≤ N.faceIdx G[i₀] := k1
      have k2' : N.faceIdx G[i₀] ≤ N.faceIdx G[i] := k2
      have hii : i = i₀ := by
        have heq : N.faces.idxOf G[i] = N.faces.idxOf G[i₀] := le_antisymm k1' k2'
        have := (List.idxOf_inj (hGf _ (List.getElem_mem hiG))).mp heq
        exact (hGn.getElem_inj_iff).mp this
      rw [hii] at hiφ
      have hhead : ((r.1.rotate q₀).getD 0 N.v0, (r.2.rotate q₀).getD 0 none) = (W.getD i₀ N.v0, G[i₀]?) := by
        rw [hR1 0 hc0, hR2 0 hc0, Nat.zero_add, Nat.mod_eq_of_lt hq₀c]
        exact hiφ.symm
      have hk : (moveCols W).idxOf i₀ < ((moveCols W).map fun i => (W.getD i N.v0, G[i]?)).length := by
        rw [List.length_map]; exact List.idxOf_lt_length_iff.mpr hi₀
      obtain ⟨a, ha⟩ := hpas.symm.trans hrotP
      have hP'head : (((List.range c).filter fun q => ((r.2.rotate q₀).getD q none).isSome).map
          fun q => ((r.1.rotate q₀).getD q N.v0, (r.2.rotate q₀).getD q none)).head? =
            some (W.getD i₀ N.v0, G[i₀]?) := by
        rw [List.head?_map, hPS0]
        exact congrArg some hhead
      have hQhead : (((moveCols W).map fun i => (W.getD i N.v0, G[i]?)).rotate ((moveCols W).idxOf i₀)).head? =
          some (W.getD i₀ N.v0, G[i₀]?) := by
        rw [List.head?_rotate hk, List.getElem?_map, List.getElem?_idxOf hi₀]
        rfl
      have F1 : (((List.range c).filter fun q => ((r.2.rotate q₀).getD q none).isSome).map
            fun q => ((r.1.rotate q₀).getD q N.v0, (r.2.rotate q₀).getD q none)) =
          ((moveCols W).map fun i => (W.getD i N.v0, G[i]?)).rotate ((moveCols W).idxOf i₀) := by
        rw [← ha]
        exact osA_rotate_eq_of_head _ hQn _ _ (by rw [ha, hP'head, hQhead])
      have hlenPS : ((List.range c).filter fun q => ((r.2.rotate q₀).getD q none).isSome).length =
          (moveCols W).length := by
        have := congrArg List.length F1
        rw [List.length_map, List.length_rotate, List.length_map] at this
        exact this
      have hfst := congrArg (List.map Prod.fst) F1
      have hsnd := congrArg (List.map Prod.snd) F1
      rw [List.map_map, List.map_rotate, List.map_map] at hfst hsnd
      rw [hend, hpack]
      simp only [Net.nfRow, hB, e1]
      rw [List.map_rotate, List.map_rotate, hlenPS, (Prod.mk.inj hhead).1]
      congr 1
      · congr 1
      · congr 1

/-- Membership in the move columns of a word. -/
theorem osA_mem_moveCols {W : List (Fin n)} {i : ℕ} :
    i ∈ moveCols W ↔ i < W.length ∧ W[i]? ≠ W[(i + 1) % W.length]? := by
  simp [moveCols]

/-- The successor of a position modulo the length. -/
theorem osA_succ_mod {p m : ℕ} (hp : p < m) : (p + 1) % m = if p + 1 < m then p + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show p + 1 = m by omega, Nat.mod_self]

/-- A number below twice the modulus, reduced. -/
theorem osA_mod_two {a m : ℕ} (ha : a < 2 * m) : a % m = if a < m then a else a - m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The gap from `a` to `b` around a cycle of length `m`. -/
theorem osA_gap {a b m : ℕ} (ha : a < m) (hb : b < m) :
    (b + m - a) % m = if a ≤ b then b - a else b + m - a := by
  rw [osA_mod_two (by omega)]
  split_ifs <;> omega

/-- Along a run of positions with no move column, the letter of the word does not change. -/
theorem osA_const_run (W : List (Fin n)) (d₀ : Fin n) (a D : ℕ) (h : ∀ d < D, (a + d) % W.length ∉ moveCols W) :
    W.getD ((a + D) % W.length) d₀ = W.getD (a % W.length) d₀ := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [← ih (fun d hd => h d (by omega))]
    have hD := h D (by omega)
    rcases Nat.eq_zero_or_pos W.length with h0 | h0
    · rw [List.length_eq_zero_iff] at h0
      subst h0
      simp
    · have hlt : (a + D) % W.length < W.length := Nat.mod_lt _ h0
      rw [osA_mem_moveCols] at hD
      have e : W[(a + D) % W.length]? = W[((a + D) % W.length + 1) % W.length]? := by
        by_contra hne
        exact hD ⟨hlt, hne⟩
      rw [show a + (D + 1) = a + D + 1 by omega, ← Nat.mod_add_mod, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, e]

/-- A cyclic word has no single move column. -/
theorem osA_moveCols_ne_single (W : List (Fin n)) (i : ℕ) : moveCols W ≠ [i] := by
  intro h
  have hi : i ∈ moveCols W := by rw [h]; exact List.mem_singleton_self i
  obtain ⟨hlt, hne⟩ := osA_mem_moveCols.mp hi
  have hm : 0 < W.length := by omega
  have hrun : ∀ d < W.length - 1, (i + 1 + d) % W.length ∉ moveCols W := by
    intro d hd hmem
    rw [h, List.mem_singleton, osA_mod_two (by omega)] at hmem
    split_ifs at hmem <;> omega
  have key := osA_const_run W (W.head (List.ne_nil_of_length_pos hm)) (i + 1) (W.length - 1) hrun
  rw [show i + 1 + (W.length - 1) = i + W.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt] at key
  have hlt1 : (i + 1) % W.length < W.length := Nat.mod_lt _ hm
  apply hne
  rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt1]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt1,
    Option.getD_some] at key
  rw [key]

/-- A list filtered by a test and mapped equals the values of a partial map, mapped, when the test holds exactly
where the partial map has a value and the two maps agree there. -/
theorem osA_filter_map_eq {α β γ : Type*} (l : List α) (p : α → Bool) (τ : α → Option β) (F : α → γ)
    (H : β → γ) (hp : ∀ q ∈ l, p q = (τ q).isSome) (hF : ∀ q ∈ l, ∀ i, τ q = some i → F q = H i) :
    (l.filter p).map F = (l.filterMap τ).map H := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih (fun q hq => hp q (List.mem_cons_of_mem a hq))
      (fun q hq => hF q (List.mem_cons_of_mem a hq))
    have hpa := hp a (by simp)
    rcases ha : τ a with _ | i
    · rw [ha] at hpa
      simp [hpa, ha, ih']
    · rw [ha] at hpa
      simp [hpa, ha, ih', hF a (by simp) i ha]

/-- The transport of the row `selRow W G s` ends at the normal form of `W` and covers nothing, given a partial map
`τ` from the slots to the move columns such that: a slot with no value sees no move column in its gap, from its
column up to that of the next slot; a slot with value `i` sees `i` as the first move column of its gap; and the
values, in the order of the slots, are a rotation of the move columns. -/
theorem osA_sel_end (W : List (Fin n)) (G : List (Tri n)) (s : List ℕ) (τ : ℕ → Option ℕ)
    (hG : G.length = W.length) (hGn : G.Nodup) (hGf : ∀ g ∈ G, g ∈ N.faces) (hs : ∀ a ∈ s, a < W.length)
    (hτ : ∀ q < s.length,
      (τ q = none → ∀ d < (s.getD ((q + 1) % s.length) 0 + W.length - s.getD q 0) % W.length,
          (s.getD q 0 + d) % W.length ∉ moveCols W) ∧
      ∀ i, τ q = some i → ∃ δ < (s.getD ((q + 1) % s.length) 0 + W.length - s.getD q 0) % W.length,
          i = (s.getD q 0 + δ) % W.length ∧ i ∈ moveCols W ∧ ∀ d < δ, (s.getD q 0 + d) % W.length ∉ moveCols W)
    (hrot : ((List.range s.length).filterMap τ).IsRotated (moveCols W)) :
    (N.toNF (N.selRow W G s)).1.getLast?.getD (N.selRow W G s) = N.nfRow W G s.length ∧
      ∀ (i : ℕ) (hi : i + 1 < (N.selRow W G s :: (N.toNF (N.selRow W G s)).1).length),
        ∀ y ∈ N.stepTris (N.selRow W G s :: (N.toNF (N.selRow W G s)).1)[i].1
          (N.selRow W G s :: (N.toNF (N.selRow W G s)).1)[i + 1].1 ((N.toNF (N.selRow W G s)).2.getD i false),
          Degen y := by
  have hmvlt : ∀ i ∈ moveCols W, i < W.length := fun i hi => (osA_mem_moveCols.mp hi).1
  have hsD : ∀ q < s.length, s.getD q 0 < W.length := fun q hq => hs _ (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]; exact List.getElem_mem hq)
  have h1 : (N.selRow W G s).1.length = s.length := by simp [Net.selRow]
  have h2 : (N.selRow W G s).2.length = s.length := by simp [Net.selRow]
  have hr1 : ∀ q < s.length, (N.selRow W G s).1.getD q N.v0 = W.getD (s.getD q 0) N.v0 := fun q hq =>
    osA_getD_map_of_lt s _ hq N.v0 0
  have hr2 : ∀ q < s.length, (N.selRow W G s).2.getD q none = (τ q).bind fun i => G[i]? := by
    intro q hq
    obtain ⟨hn, hsome⟩ := hτ q hq
    simp only [Net.selRow]
    rw [osA_getD_map_of_lt _ _ (by simpa using hq) none 0, osA_range_getD hq]
    rcases hτq : τ q with _ | i
    · rw [List.find?_eq_none.mpr]
      intro x hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      simpa using hn hτq d (List.mem_range.mp hd)
    · obtain ⟨δ, hδ, rfl, hmem, hbefore⟩ := hsome _ hτq
      rw [List.find?_eq_some_iff_getElem.mpr ⟨by simpa using hmem, δ, by simpa using hδ, by simp,
        fun j hj => by simpa using hbefore j hj⟩]
      rfl
  have hnone : ∀ q < s.length, τ q = none →
      W.getD (s.getD q 0) N.v0 = W.getD (s.getD ((q + 1) % s.length) 0) N.v0 := by
    intro q hq hτq
    have hrun := osA_const_run W N.v0 (s.getD q 0) _ ((hτ q hq).1 hτq)
    have ha := hsD q hq
    have hb := hsD ((q + 1) % s.length) (Nat.mod_lt _ (by omega))
    rw [Nat.mod_eq_of_lt ha] at hrun
    rw [← hrun, osA_gap ha hb]
    split_ifs with hab
    · rw [show s.getD q 0 + (s.getD ((q + 1) % s.length) 0 - s.getD q 0) = s.getD ((q + 1) % s.length) 0 by omega,
        Nat.mod_eq_of_lt hb]
    · rw [show s.getD q 0 + (s.getD ((q + 1) % s.length) 0 + W.length - s.getD q 0) =
          s.getD ((q + 1) % s.length) 0 + W.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  have hinv : ∀ q < s.length, (N.selRow W G s).2.getD q none = none →
      (N.selRow W G s).1.getD q N.v0 = (N.selRow W G s).1.getD ((q + 1) % s.length) N.v0 := by
    intro q hq h0
    rw [hr2 q hq] at h0
    have hτq : τ q = none := by
      rcases hτq : τ q with _ | i
      · rfl
      · obtain ⟨δ, -, -, hmem, -⟩ := (hτ q hq).2 i hτq
        rw [hτq, Option.bind_some, List.getElem?_eq_getElem (by rw [hG]; exact hmvlt i hmem)] at h0
        exact absurd h0 (by simp)
    rw [hr1 q hq, hr1 _ (Nat.mod_lt _ (by omega))]
    exact hnone q hq hτq
  have hrow : ∀ q < s.length, ∃ i < W.length, (N.selRow W G s).1.getD q N.v0 = W.getD i N.v0 :=
    fun q hq => ⟨s.getD q 0, hsD q hq, hr1 q hq⟩
  have hpas : (((List.range s.length).filter fun q => ((N.selRow W G s).2.getD q none).isSome).map
      fun q => ((N.selRow W G s).1.getD q N.v0, (N.selRow W G s).2.getD q none)) =
      ((List.range s.length).filterMap τ).map fun i => (W.getD i N.v0, G[i]?) := by
    apply osA_filter_map_eq
    · intro q hq
      have hq' := List.mem_range.mp hq
      rw [hr2 q hq']
      rcases hτq : τ q with _ | i
      · rfl
      · obtain ⟨δ, -, -, hmem, -⟩ := (hτ q hq').2 i hτq
        simp [List.getElem?_eq_getElem (show i < G.length by rw [hG]; exact hmvlt i hmem)]
    · intro q hq i hτq
      have hq' := List.mem_range.mp hq
      obtain ⟨δ, -, rfl, hmem, hbefore⟩ := (hτ q hq').2 i hτq
      rw [hr1 q hq', hr2 q hq', hτq, Option.bind_some]
      have hrun := osA_const_run W N.v0 (s.getD q 0) δ hbefore
      rw [Nat.mod_eq_of_lt (hsD q hq')] at hrun
      rw [hrun]
  refine N.osA_toNF_end W G s.length (N.selRow W G s) hG hGn hGf h1 h2 hinv hrow ?_
  rw [hpas]
  exact hrot.map _

/-- A list read off index by index over its length is the list. -/
theorem osA_range_getD_self {α : Type*} (l : List α) (d : α) : (List.range l.length).map (fun i => l.getD i d) = l := by
  simpa using osA_map_range_getD l d id

/-- `osA_sel_end` for a selection that is a rotation of the move columns, with at least two slots. -/
theorem osA_sel_end_rot (W : List (Fin n)) (G : List (Tri n)) (s : List ℕ)
    (hG : G.length = W.length) (hGn : G.Nodup) (hGf : ∀ g ∈ G, g ∈ N.faces)
    (hrot : s.IsRotated (moveCols W)) (h2 : 2 ≤ s.length) :
    (N.toNF (N.selRow W G s)).1.getLast?.getD (N.selRow W G s) = N.nfRow W G s.length ∧
      ∀ (i : ℕ) (hi : i + 1 < (N.selRow W G s :: (N.toNF (N.selRow W G s)).1).length),
        ∀ y ∈ N.stepTris (N.selRow W G s :: (N.toNF (N.selRow W G s)).1)[i].1
          (N.selRow W G s :: (N.toNF (N.selRow W G s)).1)[i + 1].1 ((N.toNF (N.selRow W G s)).2.getD i false),
          Degen y := by
  have hnd : s.Nodup := hrot.nodup_iff.mpr (List.nodup_range.filter _)
  have hmem : ∀ a ∈ s, a ∈ moveCols W := fun a ha => hrot.mem_iff.mp ha
  have hs : ∀ a ∈ s, a < W.length := fun a ha => (osA_mem_moveCols.mp (hmem a ha)).1
  have hget : ∀ q (hq : q < s.length), s.getD q 0 = s[q] := fun q hq => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]
  apply N.osA_sel_end W G s (fun q => some (s.getD q 0)) hG hGn hGf hs
  · intro q hq
    refine ⟨fun h => absurd h (by simp), fun i hi => ?_⟩
    simp only [Option.some.injEq] at hi
    subst hi
    have hq1 : (q + 1) % s.length < s.length := Nat.mod_lt _ (by omega)
    have hsq : s.getD q 0 ∈ s := by rw [hget q hq]; exact List.getElem_mem hq
    have hsq1 : s.getD ((q + 1) % s.length) 0 ∈ s := by rw [hget _ hq1]; exact List.getElem_mem hq1
    have ha := hs _ hsq
    have hb := hs _ hsq1
    have hne : s.getD q 0 ≠ s.getD ((q + 1) % s.length) 0 := by
      rw [hget q hq, hget _ hq1, Ne, hnd.getElem_inj_iff, osA_succ_mod hq]
      split_ifs <;> omega
    refine ⟨0, ?_, by rw [Nat.add_zero, Nat.mod_eq_of_lt ha], hmem _ hsq, fun d hd => absurd hd (by omega)⟩
    rw [osA_gap ha hb]
    split_ifs <;> omega
  · rw [show (fun q => some (s.getD q 0)) = (some ∘ fun q => s.getD q 0) from rfl, List.filterMap_eq_map,
      osA_range_getD_self s 0]
    exact hrot

/-- In a strictly increasing list, entries compare as their positions. -/
theorem osA_sorted_lt_iff {K : List ℕ} (hK : K.Pairwise (· < ·)) {i t : ℕ} (hi : i < K.length)
    (ht : t < K.length) : K[i] < K[t] ↔ i < t := by
  rw [List.pairwise_iff_getElem] at hK
  constructor
  · intro h
    by_contra h'
    rcases Nat.lt_or_ge t i with h'' | h''
    · exact absurd (hK t i ht hi h'') (by omega)
    · obtain rfl : t = i := by omega
      omega
  · exact hK i t hi ht

/-- Keeping the entries of a list that lie in `M`, as a partial map or as a filter. -/
theorem osA_filterMap_ite (l M : List ℕ) :
    l.filterMap (fun a => if a ∈ M then some a else none) = l.filter (fun a => decide (a ∈ M)) := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : a ∈ M <;> simp [h, ih]

/-- A strictly increasing list `K` containing a strictly increasing list `M`, filtered by membership in `M`,
is `M`. -/
theorem osA_filter_mem_eq {K M : List ℕ} (hK : K.Pairwise (· < ·)) (hM : M.Pairwise (· < ·))
    (hMK : ∀ i ∈ M, i ∈ K) : K.filter (fun a => decide (a ∈ M)) = M := by
  have h1 : (K.filter fun a => decide (a ∈ M)).Pairwise (· < ·) := hK.sublist List.filter_sublist
  refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd hab (by omega)) h1 hM ?_
  rw [List.perm_ext_iff_of_nodup (h1.imp Nat.ne_of_lt) (hM.imp Nat.ne_of_lt)]
  intro a
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hMK a h, h⟩⟩

/-- The move columns are strictly increasing. -/
theorem osA_moveCols_sorted (W : List (Fin n)) : (moveCols W).Pairwise (· < ·) :=
  List.pairwise_lt_range.sublist List.filter_sublist

/-- `osA_sel_end` for the selection of `flipSel` when `|K| ≤ c`: a strictly increasing list `K` of at least two
columns, below the length of `W` and containing its move columns, with its first entry repeated to fill `D + |K|`
slots. -/
theorem osA_sel_end_pad (W : List (Fin n)) (G : List (Tri n)) (K : List ℕ) (D : ℕ) (s : List ℕ)
    (hG : G.length = W.length) (hGn : G.Nodup) (hGf : ∀ g ∈ G, g ∈ N.faces)
    (hK : K.Pairwise (· < ·)) (hKm : ∀ a ∈ K, a < W.length) (hmvK : ∀ i ∈ moveCols W, i ∈ K)
    (hL : 2 ≤ K.length) (hs : s = List.replicate (D + 1) (K.headD 0) ++ K.tail) :
    (N.toNF (N.selRow W G s)).1.getLast?.getD (N.selRow W G s) = N.nfRow W G (D + K.length) ∧
      ∀ (i : ℕ) (hi : i + 1 < (N.selRow W G s :: (N.toNF (N.selRow W G s)).1).length),
        ∀ y ∈ N.stepTris (N.selRow W G s :: (N.toNF (N.selRow W G s)).1)[i].1
          (N.selRow W G s :: (N.toNF (N.selRow W G s)).1)[i + 1].1 ((N.toNF (N.selRow W G s)).2.getD i false),
          Degen y := by
  have hslen : s.length = D + K.length := by rw [hs]; simp; omega
  have hK0 : 0 < K.length := by omega
  have hKget : ∀ i (hi : i < K.length), K.getD i 0 = K[i] := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hsget : ∀ q < D + K.length, s.getD q 0 = K.getD (q - D) 0 := by
    intro q hq
    rw [hs, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    by_cases h1 : q < D + 1
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate, if_pos h1,
        show q - D = 0 by omega, List.headD_eq_head?_getD, List.head?_eq_getElem?]
      rfl
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_tail, List.length_replicate]
      congr 2
      omega
  rw [← hslen]
  apply N.osA_sel_end W G s (fun q => if q < D then none else
    if K.getD (q - D) 0 ∈ moveCols W then some (K.getD (q - D) 0) else none) hG hGn hGf
  · intro a ha
    rw [hs] at ha
    rcases List.mem_append.mp ha with ha | ha
    · rw [(List.mem_replicate.mp ha).2, List.headD_eq_head?_getD, List.head?_eq_getElem?,
        List.getElem?_eq_getElem hK0, Option.getD_some]
      exact hKm _ (List.getElem_mem hK0)
    · exact hKm _ (List.mem_of_mem_tail ha)
  · intro q hq
    rw [hslen] at hq
    by_cases hqD : q < D
    · have e1 : s.getD q 0 = K.getD 0 0 := by rw [hsget q hq, show q - D = 0 by omega]
      have e2 : s.getD ((q + 1) % s.length) 0 = K.getD 0 0 := by
        rw [hslen, Nat.mod_eq_of_lt (by omega : q + 1 < D + K.length), hsget _ (by omega),
          show q + 1 - D = 0 by omega]
      rw [e1, e2, show K.getD 0 0 + W.length - K.getD 0 0 = W.length by omega, Nat.mod_self]
      refine ⟨fun _ d hd => absurd hd (by omega), fun i hi => ?_⟩
      simp [hqD] at hi
    · obtain ⟨i, rfl⟩ : ∃ i, q = D + i := ⟨q - D, by omega⟩
      have hiL : i < K.length := by omega
      have ha := hKm _ (List.getElem_mem hiL)
      have e1 : s.getD (D + i) 0 = K[i] := by rw [hsget _ hq, show D + i - D = i by omega, hKget i hiL]
      have eτ : (if D + i < D then none else if K.getD (D + i - D) 0 ∈ moveCols W then
          some (K.getD (D + i - D) 0) else none) = if K[i] ∈ moveCols W then some K[i] else none := by
        rw [if_neg (by omega), show D + i - D = i by omega, hKget i hiL]
      rw [eτ, e1]
      by_cases hi1 : i + 1 < K.length
      · have e2 : s.getD ((D + i + 1) % s.length) 0 = K[i + 1] := by
          rw [hslen, Nat.mod_eq_of_lt (by omega), hsget _ (by omega), show D + i + 1 - D = i + 1 by omega,
            hKget _ hi1]
        have hb := hKm _ (List.getElem_mem hi1)
        have hab : K[i] < K[i + 1] := (osA_sorted_lt_iff hK hiL hi1).mpr (by omega)
        rw [e2, osA_gap ha hb, if_pos hab.le]
        by_cases hmem : K[i] ∈ moveCols W
        · rw [if_pos hmem]
          refine ⟨fun h => absurd h (by simp), fun j hj => ?_⟩
          obtain rfl := Option.some.inj hj
          exact ⟨0, by omega, by rw [Nat.add_zero, Nat.mod_eq_of_lt ha], hmem, fun d hd => absurd hd (by omega)⟩
        · rw [if_neg hmem]
          refine ⟨fun _ d hd hd' => ?_, fun j hj => absurd hj (by simp)⟩
          rcases Nat.eq_zero_or_pos d with rfl | hd0
          · rw [Nat.add_zero, Nat.mod_eq_of_lt ha] at hd'
            exact hmem hd'
          · rw [Nat.mod_eq_of_lt (by omega)] at hd'
            obtain ⟨t, ht, hte⟩ := List.getElem_of_mem (hmvK _ hd')
            have h1 := (osA_sorted_lt_iff hK hiL ht).mp (by omega)
            have h2 := (osA_sorted_lt_iff hK ht hi1).mp (by omega)
            omega
      · have e2 : s.getD ((D + i + 1) % s.length) 0 = K[0] := by
          rw [hslen, show D + i + 1 = D + K.length by omega, Nat.mod_self, hsget 0 (by omega),
            Nat.zero_sub, hKget 0 hK0]
        have hb := hKm _ (List.getElem_mem hK0)
        have hab : K[0] < K[i] := (osA_sorted_lt_iff hK hK0 hiL).mpr (by omega)
        rw [e2, osA_gap ha hb, if_neg (show ¬ K[i] ≤ K[0] by omega)]
        by_cases hmem : K[i] ∈ moveCols W
        · rw [if_pos hmem]
          refine ⟨fun h => absurd h (by simp), fun j hj => ?_⟩
          obtain rfl := Option.some.inj hj
          exact ⟨0, by omega, by rw [Nat.add_zero, Nat.mod_eq_of_lt ha], hmem, fun d hd => absurd hd (by omega)⟩
        · rw [if_neg hmem]
          refine ⟨fun _ d hd hd' => ?_, fun j hj => absurd hj (by simp)⟩
          rcases Nat.eq_zero_or_pos d with rfl | hd0
          · rw [Nat.add_zero, Nat.mod_eq_of_lt ha] at hd'
            exact hmem hd'
          · obtain ⟨t, ht, hte⟩ := List.getElem_of_mem (hmvK _ hd')
            rw [osA_mod_two (by omega)] at hte
            split_ifs at hte with hlt
            · have := (osA_sorted_lt_iff hK hiL ht).mp (by omega)
              omega
            · have := (osA_sorted_lt_iff hK ht hK0).mp (by omega)
              omega
  · rw [hslen, List.range_add, List.filterMap_append,
      List.filterMap_eq_nil_iff.mpr (fun q hq => by simp [List.mem_range.mp hq]), List.nil_append,
      List.filterMap_map]
    have hcomp : ((fun q => if q < D then none else
        if K.getD (q - D) 0 ∈ moveCols W then some (K.getD (q - D) 0) else none) ∘ fun x => D + x) =
        (fun a => if a ∈ moveCols W then some a else none) ∘ fun i => K.getD i 0 := by
      funext i
      simp
    rw [hcomp, ← List.filterMap_map, osA_range_getD_self, osA_filterMap_ite,
      osA_filter_mem_eq hK (osA_moveCols_sorted W) hmvK]

/-- Relabelling the entries of a strictly increasing list by a map increasing on them gives the strictly
increasing list of the images. -/
theorem osA_map_sorted_eq {M₀ M₁ : List ℕ} (f : ℕ → ℕ) (h0 : M₀.Pairwise (· < ·)) (h1 : M₁.Pairwise (· < ·))
    (hmono : ∀ a ∈ M₀, ∀ b ∈ M₀, a < b → f a < f b) (hmem : ∀ x, x ∈ M₁ ↔ ∃ a ∈ M₀, f a = x) :
    M₀.map f = M₁ := by
  have h2 : (M₀.map f).Pairwise (· < ·) :=
    List.pairwise_map.mpr (h0.imp_of_mem fun ha hb hab => hmono _ ha _ hb hab)
  refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd hab (by omega)) h2 h1 ?_
  rw [List.perm_ext_iff_of_nodup (h2.imp Nat.ne_of_lt) (h1.imp Nat.ne_of_lt)]
  intro x
  rw [List.mem_map, hmem]

/-- Relabelling the entry `jm` of a strictly increasing list `M₀` of numbers below `m` by its cyclic successor `j`
(not in `M₀`) gives a rotation of the strictly increasing list `M₁` of the relabelled entries. -/
theorem osA_relabel_rotA {M₀ M₁ : List ℕ} {m j jm : ℕ} (hjm : jm = if j = 0 then m - 1 else j - 1)
    (h0 : M₀.Pairwise (· < ·)) (h1 : M₁.Pairwise (· < ·)) (hM₀ : ∀ a ∈ M₀, a < m)
    (hjmM₀ : jm ∈ M₀) (hjM₀ : j ∉ M₀) (hmem : ∀ x, x ∈ M₁ ↔ x = j ∨ (x ∈ M₀ ∧ x ≠ jm)) :
    (M₀.map fun i => if i = jm then j else i).IsRotated M₁ := by
  by_cases hj0 : j = 0
  · rw [if_pos hj0] at hjm
    subst hj0
    have hne : M₀ ≠ [] := List.ne_nil_of_mem hjmM₀
    have hsplit := List.dropLast_append_getLast hne
    have hpw := h0
    rw [← hsplit, List.pairwise_append] at hpw
    have hlast : M₀.getLast hne = jm := by
      have hlm := hM₀ _ (List.getLast_mem hne)
      have hj' : jm ∈ M₀.dropLast ++ [M₀.getLast hne] := by rw [hsplit]; exact hjmM₀
      rcases List.mem_append.mp hj' with h | h
      · have := hpw.2.2 _ h _ (List.mem_singleton_self _)
        omega
      · exact (List.mem_singleton.mp h).symm
    rw [hlast] at hsplit hpw
    have hDlt : ∀ a ∈ M₀.dropLast, a < jm := fun a ha => hpw.2.2 a ha jm (List.mem_singleton_self _)
    have hDM : ∀ a ∈ M₀.dropLast, a ∈ M₀ := fun a ha => by rw [← hsplit]; exact List.mem_append_left _ ha
    have hpw0 : (0 :: M₀.dropLast).Pairwise (· < ·) := by
      refine List.pairwise_cons.mpr ⟨fun a ha => ?_, hpw.1⟩
      rcases Nat.eq_zero_or_pos a with h | h
      · exact absurd (h ▸ hDM a ha) hjM₀
      · exact h
    have hM₁ : 0 :: M₀.dropLast = M₁ := by
      refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd hab (by omega)) hpw0 h1 ?_
      rw [List.perm_ext_iff_of_nodup (hpw0.imp Nat.ne_of_lt) (h1.imp Nat.ne_of_lt)]
      intro x
      rw [hmem, List.mem_cons]
      constructor
      · rintro (rfl | hx)
        · exact Or.inl rfl
        · exact Or.inr ⟨hDM x hx, Nat.ne_of_lt (hDlt x hx)⟩
      · rintro (rfl | ⟨hx, hx'⟩)
        · exact Or.inl rfl
        · right
          rw [← hsplit] at hx
          rcases List.mem_append.mp hx with h | h
          · exact h
          · exact absurd (List.mem_singleton.mp h) hx'
    have hs : M₀.map (fun i => if i = jm then 0 else i) = M₀.dropLast ++ [0] := by
      conv_lhs => rw [← hsplit]
      rw [List.map_append, List.map_singleton, if_pos rfl]
      congr 1
      conv_rhs => rw [← List.map_id M₀.dropLast]
      exact List.map_congr_left (fun a ha => if_neg (Nat.ne_of_lt (hDlt a ha)))
    rw [hs, ← hM₁]
    exact ⟨M₀.dropLast.length, List.rotate_append_length_eq _ _⟩
  · rw [if_neg hj0] at hjm
    subst hjm
    have e : M₀.map (fun i => if i = j - 1 then j else i) = M₁ := by
      apply osA_map_sorted_eq _ h0 h1
      · intro a ha b hb hab
        by_cases hA : a = j - 1 <;> by_cases hB : b = j - 1 <;> simp only [hA, hB, if_true, if_false]
        · omega
        · have : b ≠ j := fun h => hjM₀ (h ▸ hb)
          omega
        · omega
        · exact hab
      · intro x
        rw [hmem]
        constructor
        · rintro (hx | ⟨hx, hx'⟩)
          · exact ⟨j - 1, hjmM₀, by rw [if_pos rfl, hx]⟩
          · exact ⟨x, hx, if_neg hx'⟩
        · rintro ⟨a, ha, rfl⟩
          by_cases hA : a = j - 1
          · left
            simp [hA]
          · right
            rw [if_neg hA]
            exact ⟨ha, hA⟩
    rw [e]

/-- Relabelling the entry `j` of a strictly increasing list `M₀` of numbers below `m` by its cyclic predecessor
`jm` (not in `M₀`) gives a rotation of the strictly increasing list `M₁` of the relabelled entries. -/
theorem osA_relabel_rotB {M₀ M₁ : List ℕ} {m j jm : ℕ} (hjm : jm = if j = 0 then m - 1 else j - 1)
    (h0 : M₀.Pairwise (· < ·)) (h1 : M₁.Pairwise (· < ·)) (hM₀ : ∀ a ∈ M₀, a < m)
    (hjmM₀ : jm ∉ M₀) (hjM₀ : j ∈ M₀) (hmem : ∀ x, x ∈ M₁ ↔ x = jm ∨ (x ∈ M₀ ∧ x ≠ j)) :
    (M₀.map fun i => if i = j then jm else i).IsRotated M₁ := by
  by_cases hj0 : j = 0
  · rw [if_pos hj0] at hjm
    subst hj0
    obtain ⟨a, T, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hjM₀)
    have hpw := List.pairwise_cons.mp h0
    have ha0 : a = 0 := by
      rcases List.mem_cons.mp hjM₀ with h | h
      · exact h.symm
      · have := hpw.1 0 h
        omega
    subst ha0
    have hT : ∀ b ∈ T, 0 < b := hpw.1
    have hTlt : ∀ b ∈ T, b < jm := fun b hb => by
      have h1 := hM₀ b (List.mem_cons_of_mem _ hb)
      have h2 : b ≠ jm := fun h => hjmM₀ (h ▸ List.mem_cons_of_mem _ hb)
      omega
    have hpwT : (T ++ [jm]).Pairwise (· < ·) :=
      List.pairwise_append.mpr ⟨hpw.2, by simp, fun b hb c hc => (List.mem_singleton.mp hc) ▸ hTlt b hb⟩
    have hM₁ : T ++ [jm] = M₁ := by
      refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd hab (by omega)) hpwT h1 ?_
      rw [List.perm_ext_iff_of_nodup (hpwT.imp Nat.ne_of_lt) (h1.imp Nat.ne_of_lt)]
      intro x
      rw [hmem, List.mem_append, List.mem_singleton]
      constructor
      · rintro (hx | rfl)
        · exact Or.inr ⟨List.mem_cons_of_mem _ hx, by have := hT x hx; omega⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hx, hx'⟩)
        · exact Or.inr rfl
        · rcases List.mem_cons.mp hx with h | h
          · exact absurd h hx'
          · exact Or.inl h
    have hs : (0 :: T).map (fun i => if i = 0 then jm else i) = jm :: T := by
      rw [List.map_cons, if_pos rfl]
      congr 1
      conv_rhs => rw [← List.map_id T]
      exact List.map_congr_left (fun b hb => if_neg (by have := hT b hb; omega))
    rw [hs, ← hM₁]
    exact ⟨1, by rw [List.rotate_cons_succ, List.rotate_zero]⟩
  · rw [if_neg hj0] at hjm
    subst hjm
    have e : M₀.map (fun i => if i = j then j - 1 else i) = M₁ := by
      apply osA_map_sorted_eq _ h0 h1
      · intro a ha b hb hab
        by_cases hA : a = j <;> by_cases hB : b = j <;> simp only [hA, hB, if_true, if_false]
        · omega
        · omega
        · have : a ≠ j - 1 := fun h => hjmM₀ (h ▸ ha)
          omega
        · exact hab
      · intro x
        rw [hmem]
        constructor
        · rintro (rfl | ⟨hx, hx'⟩)
          · exact ⟨j, hjM₀, if_pos rfl⟩
          · exact ⟨x, hx, if_neg hx'⟩
        · rintro ⟨a, ha, rfl⟩
          by_cases hA : a = j
          · left
            simp [hA]
          · right
            rw [if_neg hA]
            exact ⟨ha, hA⟩
    rw [e]

/-- Two words of one length `m ≥ 2` that differ exactly at `j`: outside `j` and its cyclic predecessor `jm` they
move at the same columns, and at each of `jm` and `j` one of them moves. -/
theorem osA_flip_facts (W₀ W₁ : List (Fin n)) (j : ℕ) (hlen : W₁.length = W₀.length) (hm : 2 ≤ W₀.length)
    (hj : j < W₀.length) (hne : W₀[j]? ≠ W₁[j]?) (hsame : ∀ p, p ≠ j → W₀[p]? = W₁[p]?) :
    ((j + W₀.length - 1) % W₀.length = if j = 0 then W₀.length - 1 else j - 1) ∧
      (∀ p, p ≠ j → p ≠ (j + W₀.length - 1) % W₀.length → (p ∈ moveCols W₀ ↔ p ∈ moveCols W₁)) ∧
      ((j + W₀.length - 1) % W₀.length ∈ moveCols W₀ ∨ (j + W₀.length - 1) % W₀.length ∈ moveCols W₁) ∧
      (j ∈ moveCols W₀ ∨ j ∈ moveCols W₁) := by
  have hjm' : (j + W₀.length - 1) % W₀.length = if j = 0 then W₀.length - 1 else j - 1 := by
    split_ifs with h
    · subst h
      rw [show 0 + W₀.length - 1 = W₀.length - 1 by omega]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [show j + W₀.length - 1 = (j - 1) + W₀.length by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  set jm := (j + W₀.length - 1) % W₀.length with hjmdef
  have hjmlt : jm < W₀.length := by rw [hjm']; split_ifs <;> omega
  have hjmj : jm ≠ j := by rw [hjm']; split_ifs <;> omega
  have hsucc_jm : (jm + 1) % W₀.length = j := by
    rw [osA_succ_mod hjmlt, hjm']
    split_ifs <;> omega
  have hpred : ∀ p < W₀.length, (p + 1) % W₀.length = j → p = jm := by
    intro p hp h
    rw [osA_succ_mod hp] at h
    rw [hjm']
    split_ifs at h ⊢ <;> omega
  have hsucc_j : (j + 1) % W₀.length ≠ j := by
    rw [osA_succ_mod hj]
    split_ifs <;> omega
  refine ⟨hjm', fun p hpj hpjm => ?_, ?_, ?_⟩
  · rw [osA_mem_moveCols, osA_mem_moveCols, hlen]
    constructor
    · rintro ⟨hp, hne'⟩
      refine ⟨hp, ?_⟩
      rwa [← hsame p hpj, ← hsame _ (fun h => hpjm (hpred p hp h))]
    · rintro ⟨hp, hne'⟩
      refine ⟨hp, ?_⟩
      rwa [hsame p hpj, hsame _ (fun h => hpjm (hpred p hp h))]
  · by_contra hc
    push Not at hc
    rw [osA_mem_moveCols, osA_mem_moveCols, hlen, hsucc_jm] at hc
    apply hne
    have a1 : W₀[jm]? = W₀[j]? := by
      by_contra h
      exact hc.1 ⟨hjmlt, h⟩
    have a2 : W₁[jm]? = W₁[j]? := by
      by_contra h
      exact hc.2 ⟨hjmlt, h⟩
    rw [← a1, ← a2, hsame jm hjmj]
  · by_contra hc
    push Not at hc
    rw [osA_mem_moveCols, osA_mem_moveCols, hlen] at hc
    apply hne
    have a1 : W₀[j]? = W₀[(j + 1) % W₀.length]? := by
      by_contra h
      exact hc.1 ⟨hj, h⟩
    have a2 : W₁[j]? = W₁[(j + 1) % W₀.length]? := by
      by_contra h
      exact hc.2 ⟨hj, h⟩
    rw [a1, a2, hsame _ hsucc_j]

/-- A list with two different members has length at least 2. -/
theorem osA_two_le_length {l : List ℕ} {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : 2 ≤ l.length := by
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · simp at ha
  · simp only [List.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  · simp

/-- The relabel case of `flipSel`: two words of one length `m ≥ 2` that differ exactly at `j`, each with at most
`c` move columns, with more than `c` columns where one of them moves. Then the first word has exactly `c ≥ 2` move
columns, and relabelling them as `flipSel` does gives a rotation of the move columns of the second. -/
theorem osA_relabel (W₀ W₁ : List (Fin n)) (j c : ℕ) (hlen : W₁.length = W₀.length) (hm : 2 ≤ W₀.length)
    (hj : j < W₀.length) (hne : W₀[j]? ≠ W₁[j]?) (hsame : ∀ p, p ≠ j → W₀[p]? = W₁[p]?)
    (h0 : (moveCols W₀).length ≤ c) (h1 : (moveCols W₁).length ≤ c)
    (hK : c < ((List.range W₀.length).filter fun i => decide (i ∈ moveCols W₀ ∨ i ∈ moveCols W₁)).length) :
    (moveCols W₀).length = c ∧ 2 ≤ c ∧
      ((moveCols W₀).map fun i => if (j + W₀.length - 1) % W₀.length ∈ moveCols W₀ then
        (if i = (j + W₀.length - 1) % W₀.length then j else i) else
        (if i = j then (j + W₀.length - 1) % W₀.length else i)).IsRotated (moveCols W₁) := by
  obtain ⟨hjm, hagree, hjmor, hjor⟩ := osA_flip_facts W₀ W₁ j hlen hm hj hne hsame
  obtain ⟨jm, hjmdef⟩ : ∃ jm, jm = (j + W₀.length - 1) % W₀.length := ⟨_, rfl⟩
  rw [← hjmdef] at hjm hagree hjmor ⊢
  obtain ⟨K, hKdef⟩ : ∃ K, K = (List.range W₀.length).filter
      fun i => decide (i ∈ moveCols W₀ ∨ i ∈ moveCols W₁) := ⟨_, rfl⟩
  rw [← hKdef] at hK
  have hlt0 : ∀ a ∈ moveCols W₀, a < W₀.length := fun a ha => (osA_mem_moveCols.mp ha).1
  have hlt1 : ∀ a ∈ moveCols W₁, a < W₀.length := fun a ha => hlen ▸ (osA_mem_moveCols.mp ha).1
  have hKmem : ∀ x, x ∈ K ↔ x ∈ moveCols W₀ ∨ x ∈ moveCols W₁ := by
    intro x
    rw [hKdef, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨h.elim (hlt0 x) (hlt1 x), h⟩⟩
  have hKnd : K.Nodup := by
    rw [hKdef]
    exact List.nodup_range.filter _
  have hnd0 : (moveCols W₀).Nodup := (osA_moveCols_sorted W₀).imp Nat.ne_of_lt
  have hnd1 : (moveCols W₁).Nodup := (osA_moveCols_sorted W₁).imp Nat.ne_of_lt
  have hlenK : ∀ M : List ℕ, M.Nodup → (∀ x, x ∈ K ↔ x ∈ M) → K.length = M.length := fun M hM hKM =>
    ((List.perm_ext_iff_of_nodup hKnd hM).mpr hKM).length_eq
  have h2 : ∀ y ∈ moveCols W₀, 2 ≤ (moveCols W₀).length := by
    intro y hy
    have hpos := List.length_pos_of_mem hy
    by_contra hc
    have h1' : (moveCols W₀).length = 1 := by omega
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1'
    exact osA_moveCols_ne_single W₀ a ha
  have hnot0 : ¬ (jm ∈ moveCols W₀ ∧ j ∈ moveCols W₀) := by
    rintro ⟨ha, hb⟩
    have := hlenK _ hnd0 (fun x => by
      rw [hKmem]
      constructor
      · rintro (h | h)
        · exact h
        · by_cases hxj : x = j
          · rw [hxj]; exact hb
          · by_cases hxjm : x = jm
            · rw [hxjm]; exact ha
            · exact (hagree x hxj hxjm).mpr h
      · exact Or.inl)
    omega
  have hnot1 : ¬ (jm ∈ moveCols W₁ ∧ j ∈ moveCols W₁) := by
    rintro ⟨ha, hb⟩
    have := hlenK _ hnd1 (fun x => by
      rw [hKmem]
      constructor
      · rintro (h | h)
        · by_cases hxj : x = j
          · rw [hxj]; exact hb
          · by_cases hxjm : x = jm
            · rw [hxjm]; exact ha
            · exact (hagree x hxj hxjm).mp h
        · exact h
      · exact Or.inr)
    omega
  by_cases hA : jm ∈ moveCols W₀
  · have hj0 : j ∉ moveCols W₀ := fun h => hnot0 ⟨hA, h⟩
    have hj1 : j ∈ moveCols W₁ := hjor.resolve_left hj0
    have hjm1 : jm ∉ moveCols W₁ := fun h => hnot1 ⟨h, hj1⟩
    have hmem1 : ∀ x, x ∈ moveCols W₁ ↔ x = j ∨ (x ∈ moveCols W₀ ∧ x ≠ jm) := by
      intro x
      constructor
      · intro h
        by_cases hxj : x = j
        · exact Or.inl hxj
        · have hxjm : x ≠ jm := fun e => hjm1 (e ▸ h)
          exact Or.inr ⟨(hagree x hxj hxjm).mpr h, hxjm⟩
      · rintro (hx | ⟨h, hxjm⟩)
        · rw [hx]; exact hj1
        · by_cases hxj : x = j
          · exact (hj0 (hxj ▸ h)).elim
          · exact (hagree x hxj hxjm).mp h
    have hc : (moveCols W₀).length = c := by
      have := hlenK (j :: moveCols W₀) (List.nodup_cons.mpr ⟨hj0, hnd0⟩) (fun x => by
        rw [hKmem, List.mem_cons]
        constructor
        · rintro (h | h)
          · exact Or.inr h
          · rcases (hmem1 x).mp h with h' | ⟨h', _⟩
            · exact Or.inl h'
            · exact Or.inr h'
        · rintro (hx | h)
          · rw [hx]; exact Or.inr hj1
          · exact Or.inl h)
      rw [List.length_cons] at this
      omega
    refine ⟨hc, by rw [← hc]; exact h2 _ hA, ?_⟩
    simp only [hA, if_true]
    exact osA_relabel_rotA hjm (osA_moveCols_sorted W₀) (osA_moveCols_sorted W₁) hlt0 hA hj0 hmem1
  · have hjm1 : jm ∈ moveCols W₁ := hjmor.resolve_left hA
    have hj1 : j ∉ moveCols W₁ := fun h => hnot1 ⟨hjm1, h⟩
    have hj0 : j ∈ moveCols W₀ := hjor.resolve_right hj1
    have hmem1 : ∀ x, x ∈ moveCols W₁ ↔ x = jm ∨ (x ∈ moveCols W₀ ∧ x ≠ j) := by
      intro x
      constructor
      · intro h
        by_cases hxjm : x = jm
        · exact Or.inl hxjm
        · have hxj : x ≠ j := fun e => hj1 (e ▸ h)
          exact Or.inr ⟨(hagree x hxj hxjm).mpr h, hxj⟩
      · rintro (hx | ⟨h, hxj⟩)
        · rw [hx]; exact hjm1
        · by_cases hxjm : x = jm
          · exact (hA (hxjm ▸ h)).elim
          · exact (hagree x hxj hxjm).mp h
    have hc : (moveCols W₀).length = c := by
      have := hlenK (jm :: moveCols W₀) (List.nodup_cons.mpr ⟨hA, hnd0⟩) (fun x => by
        rw [hKmem, List.mem_cons]
        constructor
        · rintro (h | h)
          · exact Or.inr h
          · rcases (hmem1 x).mp h with h' | ⟨h', _⟩
            · exact Or.inl h'
            · exact Or.inr h'
        · rintro (hx | h)
          · rw [hx]; exact Or.inr hjm1
          · exact Or.inl h)
      rw [List.length_cons] at this
      omega
    refine ⟨hc, by rw [← hc]; exact h2 _ hj0, ?_⟩
    simp only [hA, if_false]
    exact osA_relabel_rotB hjm (osA_moveCols_sorted W₀) (osA_moveCols_sorted W₁) hlt0 hA hj0 hmem1

/-- The transport `toNF r` of the row `r` ends at `nfRow W G c` (an empty transport ends at `r`), and each of its
steps covers only degenerate triangles: for consecutive rows of `r` followed by the transport, every triangle of
`stepTris` with the step's diagonal (`false` when missing) is degenerate. -/
def osA_transportOK (r : TRow n) (W : List (Fin n)) (G : List (Tri n)) (c : ℕ) : Prop :=
  (N.toNF r).1.getLast?.getD r = N.nfRow W G c ∧
    ∀ (i : ℕ) (hi : i + 1 < (r :: (N.toNF r).1).length),
      ∀ y ∈ N.stepTris (r :: (N.toNF r).1)[i].1 (r :: (N.toNF r).1)[i + 1].1 ((N.toNF r).2.getD i false), Degen y

/-- The two strip rows of a flip at `j` between words of one length `m ≥ 2` that differ exactly at `j`, each with
at most `c` move columns: the transport of each ends at its normal form in `c` slots and covers nothing. -/
theorem osA_flip_rows (W₀ W₁ : List (Fin n)) (G : List (Tri n)) (j c : ℕ)
    (hG : G.length = W₀.length) (hGn : G.Nodup) (hGf : ∀ g ∈ G, g ∈ N.faces)
    (hlen : W₁.length = W₀.length) (hm : 2 ≤ W₀.length)
    (hj : j < W₀.length) (hne : W₀[j]? ≠ W₁[j]?) (hsame : ∀ p, p ≠ j → W₀[p]? = W₁[p]?)
    (h0 : (moveCols W₀).length ≤ c) (h1 : (moveCols W₁).length ≤ c) :
    N.osA_transportOK (N.selRow W₀ G (flipSel W₀ W₁ j c).1) W₀ G c ∧
      N.osA_transportOK (N.selRow W₁ G (flipSel W₀ W₁ j c).2) W₁ G c := by
  obtain ⟨hjm, -, hjmor, hjor⟩ := osA_flip_facts W₀ W₁ j hlen hm hj hne hsame
  obtain ⟨K, hKdef⟩ : ∃ K, K = (List.range W₀.length).filter
      fun i => decide (i ∈ moveCols W₀ ∨ i ∈ moveCols W₁) := ⟨_, rfl⟩
  have hjmj : (j + W₀.length - 1) % W₀.length ≠ j := by rw [hjm]; split_ifs <;> omega
  have hlt0 : ∀ a ∈ moveCols W₀, a < W₀.length := fun a ha => (osA_mem_moveCols.mp ha).1
  have hlt1 : ∀ a ∈ moveCols W₁, a < W₀.length := fun a ha => hlen ▸ (osA_mem_moveCols.mp ha).1
  have hKmem : ∀ x, x ∈ K ↔ x ∈ moveCols W₀ ∨ x ∈ moveCols W₁ := by
    intro x
    rw [hKdef, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨h.elim (hlt0 x) (hlt1 x), h⟩⟩
  have hKs : K.Pairwise (· < ·) := by
    rw [hKdef]
    exact List.pairwise_lt_range.sublist List.filter_sublist
  have hKm : ∀ a ∈ K, a < W₀.length := fun a ha => ((hKmem a).mp ha).elim (hlt0 a) (hlt1 a)
  by_cases hKc : K.length ≤ c
  · have hsel : flipSel W₀ W₁ j c = (List.replicate (c - K.length + 1) (K.headD 0) ++ K.tail,
        List.replicate (c - K.length + 1) (K.headD 0) ++ K.tail) := by
      simp only [flipSel, ← hKdef, if_pos hKc]
    have hL : 2 ≤ K.length := osA_two_le_length ((hKmem _).mpr hjmor) ((hKmem _).mpr hjor) hjmj
    have e : c - K.length + K.length = c := by omega
    rw [hsel]
    constructor
    · have := N.osA_sel_end_pad W₀ G K (c - K.length) _ hG hGn hGf hKs hKm
        (fun i hi => (hKmem i).mpr (Or.inl hi)) hL rfl
      rw [e] at this
      exact this
    · have := N.osA_sel_end_pad W₁ G K (c - K.length) _ (hG.trans hlen.symm) hGn hGf hKs
        (fun a ha => hlen ▸ hKm a ha) (fun i hi => (hKmem i).mpr (Or.inr hi)) hL rfl
      rw [e] at this
      exact this
  · have hsel : flipSel W₀ W₁ j c = (moveCols W₀, (moveCols W₀).map fun i =>
        if (j + W₀.length - 1) % W₀.length ∈ moveCols W₀ then
          (if i = (j + W₀.length - 1) % W₀.length then j else i) else
          (if i = j then (j + W₀.length - 1) % W₀.length else i)) := by
      simp only [flipSel, ← hKdef, if_neg hKc]
    obtain ⟨hc, h2c, hrot⟩ := osA_relabel W₀ W₁ j c hlen hm hj hne hsame h0 h1 (by rw [← hKdef]; omega)
    rw [hsel]
    constructor
    · have := N.osA_sel_end_rot W₀ G (moveCols W₀) hG hGn hGf (List.IsRotated.refl _) (by omega)
      rw [hc] at this
      exact this
    · have := N.osA_sel_end_rot W₁ G _ (hG.trans hlen.symm) hGn hGf hrot (by rw [List.length_map]; omega)
      rw [List.length_map, hc] at this
      exact this

/-- Equal unordered pairs have equal or swapped ends. -/
theorem osA_upair_eq {a b c d : Fin n} (h : upair a b = upair c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [upair, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
  · rw [min_eq_left hab, min_eq_left hcd] at h1
    rw [max_eq_right hab, max_eq_right hcd] at h2
    exact Or.inl ⟨h1, h2⟩
  · rw [min_eq_left hab, min_eq_right hcd] at h1
    rw [max_eq_right hab, max_eq_left hcd] at h2
    exact Or.inr ⟨h1, h2⟩
  · rw [min_eq_right hab, min_eq_left hcd] at h1
    rw [max_eq_left hab, max_eq_right hcd] at h2
    exact Or.inr ⟨h2, h1⟩
  · rw [min_eq_right hab, min_eq_right hcd] at h1
    rw [max_eq_left hab, max_eq_left hcd] at h2
    exact Or.inl ⟨h2, h1⟩

/-- The edge of ring position `t`, for `t` below the length of the ring. -/
theorem osA_ringU_eq {X : Finset (Fin n)} {t : ℕ} (ht : t < (N.ring X).length) :
    N.ringU X t = upair (N.ring X)[t].1 (N.ring X)[t].2 := by
  simp [Net.ringU, List.getElem?_eq_getElem ht]

/-- The edge of a ring position is a ring edge. -/
theorem osA_upair_mem_ringSet {X : Finset (Fin n)} {t : ℕ} (ht : t < (N.ring X).length) :
    upair (N.ring X)[t].1 (N.ring X)[t].2 ∈ N.ringSet X := by
  rw [Net.ringSet, List.mem_toFinset]
  exact List.mem_map.mpr ⟨_, List.getElem_mem ht, rfl⟩

/-- The edge of a ring position, as `ringU` gives it, is a ring edge. -/
theorem osA_ringU_mem {X : Finset (Fin n)} {t : ℕ} (ht : t < (N.ring X).length) : N.ringU X t ∈ N.ringSet X := by
  rw [N.osA_ringU_eq ht]
  exact N.osA_upair_mem_ringSet ht

/-- The letter of the word of a state at a ring position. -/
theorem osA_ringWord_get (X : Finset (Fin n)) (Z : Finset (Fin n × Fin n)) {t : ℕ} (ht : t < (N.ring X).length) :
    (N.ringWord X Z)[t]? =
      some (if upair (N.ring X)[t].1 (N.ring X)[t].2 ∈ Z then (N.ring X)[t].2 else (N.ring X)[t].1) := by
  simp [Net.ringWord, List.getElem?_eq_getElem ht]

/-- The positions of the ring of a good set carry different edges. -/
theorem osA_ring_upair_inj {X : Finset (Fin n)} (hX : N.Good X) {t p : ℕ} (ht : t < (N.ring X).length)
    (hp : p < (N.ring X).length)
    (h : upair (N.ring X)[t].1 (N.ring X)[t].2 = upair (N.ring X)[p].1 (N.ring X)[p].2) : t = p := by
  obtain ⟨hperm, -, -⟩ := N.ring_cycle hX
  have hnd : (N.ring X).Nodup := hperm.nodup_iff.mpr (N.cutList_nodup X)
  have mt := N.mem_cutList.mp (hperm.subset (List.getElem_mem ht))
  have mp := N.mem_cutList.mp (hperm.subset (List.getElem_mem hp))
  have heq : (N.ring X)[t] = (N.ring X)[p] := by
    rcases osA_upair_eq h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact (mp.2.1 (h1 ▸ mt.1)).elim
  exact hnd.getElem_inj_iff.mp heq

/-- Flipping the edge of ring position `j`, not in the state, changes the word at `j` only. -/
theorem osA_flip_words {X : Finset (Fin n)} (hX : N.Good X) {x : Finset (Fin n × Fin n)} {j : ℕ}
    (hj : j < (N.ring X).length) (hjx : N.ringU X j ∉ x) :
    (N.ringWord X (insert (N.ringU X j) x)).length = (N.ringWord X x).length ∧
      (N.ringWord X x)[j]? ≠ (N.ringWord X (insert (N.ringU X j) x))[j]? ∧
      ∀ p, p ≠ j → (N.ringWord X x)[p]? = (N.ringWord X (insert (N.ringU X j) x))[p]? := by
  have hU := N.osA_ringU_eq hj
  have mj := N.mem_cutList.mp ((N.ring_cycle hX).1.subset (List.getElem_mem hj))
  refine ⟨by simp [Net.ringWord], ?_, fun p hpj => ?_⟩
  · rw [N.osA_ringWord_get X x hj, N.osA_ringWord_get X _ hj, ← hU, if_neg hjx,
      if_pos (Finset.mem_insert_self _ _)]
    intro h
    exact mj.2.1 (Option.some.inj h ▸ mj.1)
  · by_cases hp : p < (N.ring X).length
    · rw [N.osA_ringWord_get X x hp, N.osA_ringWord_get X _ hp]
      have hne : upair (N.ring X)[p].1 (N.ring X)[p].2 ≠ N.ringU X j := by
        rw [hU]
        intro h
        exact hpj (N.osA_ring_upair_inj hX hp hj h)
      simp only [Finset.mem_insert, hne, false_or]
    · rw [List.getElem?_eq_none (by simp [Net.ringWord]; omega),
        List.getElem?_eq_none (by simp [Net.ringWord]; omega)]

/-- On a state with no ring edge, and on its union with the ring, the words are the inner and the outer ends of
the ring edges. -/
theorem osA_tube_words {X : Finset (Fin n)} {x : Finset (Fin n × Fin n)} (hd : Disjoint x (N.ringSet X)) {t : ℕ}
    (ht : t < (N.ring X).length) :
    (N.ringWord X x)[t]? = some (N.ring X)[t].1 ∧
      (N.ringWord X (x ∪ N.ringSet X))[t]? = some (N.ring X)[t].2 := by
  have hmem := N.osA_upair_mem_ringSet ht
  rw [N.osA_ringWord_get X x ht, N.osA_ringWord_get X _ ht, if_neg (Finset.disjoint_right.mp hd hmem),
    if_pos (Finset.mem_union_right _ hmem)]
  exact ⟨rfl, rfl⟩

/-- At a cut edge `e = (u, w)` of `X` with face `u → w → z`, the ring successor keeps `w` and moves `u` (to `z`,
when `z ∈ X`, the face then having two vertices in `X`), or keeps `u` and moves `w` (when `z ∉ X`, the face then
having one vertex in `X`). -/
theorem osA_succ_cases {X : Finset (Fin n)} {e : Fin n × Fin n} (he : e ∈ N.cutList X) :
    (e.1 ≠ (N.ringSucc X e).1 ∧ e.2 = (N.ringSucc X e).2 ∧
        ([(N.faceOf e.1 e.2).1, (N.faceOf e.1 e.2).2.1, (N.faceOf e.1 e.2).2.2].filter (· ∈ X)).length = 2) ∨
      (e.1 = (N.ringSucc X e).1 ∧ e.2 ≠ (N.ringSucc X e).2 ∧
        ([(N.faceOf e.1 e.2).1, (N.faceOf e.1 e.2).2.1, (N.faceOf e.1 e.2).2.2].filter (· ∈ X)).length = 1) := by
  obtain ⟨u, w⟩ := e
  obtain ⟨hx, hy, h⟩ : u ∈ X ∧ w ∉ X ∧ (u, w) ∈ dirEdges N.faces := N.mem_cutList.mp he
  obtain ⟨z, -, h2, h3, hs⟩ := N.ringSucc_spec hx hy h
  have hF := N.faceOf_spec h
  have hd := N.distinct _ hF.1
  have yz : w ≠ z := Tri.ne_of_mem_dirEdges hd h2
  have zx : z ≠ u := Tri.ne_of_mem_dirEdges hd h3
  have hcount : ([(N.faceOf u w).1, (N.faceOf u w).2.1, (N.faceOf u w).2.2].filter (· ∈ X)).length =
      if z ∈ X then 2 else 1 := by
    rcases Tri.eq_rot hd hF.2 h2 with e | e | e <;> rw [e] <;> by_cases hz : z ∈ X <;> simp [hx, hy, hz]
  dsimp only
  by_cases hz : z ∈ X
  · have e1 : N.ringSucc X (u, w) = (z, w) := by rw [hs, if_pos hz]
    rw [e1, hcount, if_pos hz]
    exact Or.inl ⟨zx.symm, rfl, rfl⟩
  · have e1 : N.ringSucc X (u, w) = (u, z) := by rw [hs, if_neg hz]
    rw [e1, hcount, if_neg hz]
    exact Or.inr ⟨rfl, yz, rfl⟩

/-- On a state with no ring edge of a good `X`, at each ring position exactly one of the inner and the outer words
moves, the outer one exactly when the face there has one vertex in `X`. -/
theorem osA_tube_dich {X : Finset (Fin n)} (hX : N.Good X) {x : Finset (Fin n × Fin n)}
    (hd : Disjoint x (N.ringSet X)) {p : ℕ} (hp : p < (N.ring X).length) :
    (p ∈ moveCols (N.ringWord X x) ↔ p ∉ moveCols (N.ringWord X (x ∪ N.ringSet X))) ∧
      (([(N.faceOf (N.ring X)[p].1 (N.ring X)[p].2).1, (N.faceOf (N.ring X)[p].1 (N.ring X)[p].2).2.1,
          (N.faceOf (N.ring X)[p].1 (N.ring X)[p].2).2.2].filter (· ∈ X)).length = 1 ↔
        p ∈ moveCols (N.ringWord X (x ∪ N.ringSet X))) := by
  obtain ⟨hperm, hm3, hsucc⟩ := N.ring_cycle hX
  have hp1 : (p + 1) % (N.ring X).length < (N.ring X).length := Nat.mod_lt _ (by omega)
  have hl0 : (N.ringWord X x).length = (N.ring X).length := List.length_map _
  have hl1 : (N.ringWord X (x ∪ N.ringSet X)).length = (N.ring X).length := List.length_map _
  obtain ⟨a0, a1⟩ := N.osA_tube_words hd hp
  obtain ⟨b0, b1⟩ := N.osA_tube_words hd hp1
  have hcases := N.osA_succ_cases (hperm.subset (List.getElem_mem hp))
  rw [hsucc p hp] at hcases
  have e0 : p ∈ moveCols (N.ringWord X x) ↔
      (N.ring X)[p].1 ≠ ((N.ring X)[(p + 1) % (N.ring X).length]'hp1).1 := by
    rw [osA_mem_moveCols, hl0, a0, b0]
    simp [hp]
  have e1 : p ∈ moveCols (N.ringWord X (x ∪ N.ringSet X)) ↔
      (N.ring X)[p].2 ≠ ((N.ring X)[(p + 1) % (N.ring X).length]'hp1).2 := by
    rw [osA_mem_moveCols, hl1, a1, b1]
    simp [hp]
  rw [e0, e1]
  rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [h3]
    exact ⟨⟨fun _ h => h h2, fun _ => h1⟩, ⟨fun h => absurd h (by norm_num), fun h => absurd h2 h⟩⟩
  · rw [h3]
    exact ⟨⟨fun h => absurd h1 h, fun h => absurd h2 h⟩, ⟨fun _ => h2, fun _ => rfl⟩⟩

/-- A chain step that flips takes a ring position. -/
theorem osA_chainStep_flip {σ : Order n} {X : Finset (Fin n)} {c : ℕ} {x z : Finset (Fin n × Fin n)} {j : ℕ}
    (h : N.chainStep σ X c x z = .flip j) : j < (N.ring X).length := by
  unfold chainStep at h
  cases hf : (List.range (N.ring X).length).find? (fun i =>
      decide (N.ringU X i ∈ z ∧ N.ringU X i ∉ x ∧ N.energy σ (insert (N.ringU X i) x) ≤ c)) with
  | none =>
    simp only [hf] at h
    all_goals exact absurd h (by simp)
  | some i =>
    simp only [hf, ChainStep.flip.injEq] at h
    subst h
    exact List.mem_range.mp (List.mem_of_find?_eq_some hf)

/-- When a chain step is the tube, no ring position offers a flip. -/
theorem osA_chainStep_tube {σ : Order n} {X : Finset (Fin n)} {c : ℕ} {x z : Finset (Fin n × Fin n)}
    (h : N.chainStep σ X c x z = .tube) {p : ℕ} (hp : p < (N.ring X).length) :
    ¬ (N.ringU X p ∈ z ∧ N.ringU X p ∉ x ∧ N.energy σ (insert (N.ringU X p) x) ≤ c) := by
  unfold chainStep at h
  cases hf : (List.range (N.ring X).length).find? (fun i =>
      decide (N.ringU X i ∈ z ∧ N.ringU X i ∉ x ∧ N.energy σ (insert (N.ringU X i) x) ≤ c)) with
  | none =>
    have := List.find?_eq_none.mp hf p (List.mem_range.mpr hp)
    exact fun hc => this (decide_eq_true hc)
  | some i =>
    simp only [hf] at h
    all_goals exact absurd h (by simp)

/-- A state between two states of chain `k` is a state of chain `k`. -/
theorem osA_between_sandwich {σ : Order n} {k : ℕ} {A B Z : Finset (Fin n × Fin n)} (hA : N.Between σ k A)
    (hB : N.Between σ k B) (h1 : A ⊆ Z) (h2 : Z ⊆ B) : N.Between σ k Z :=
  ⟨fun e he => hB.1 e (h2 he), fun e he hl => h1 (hA.2 e he hl)⟩

/-- Successors modulo `m` of different numbers below `m` are different. -/
theorem osA_succ_mod_inj {t p m : ℕ} (ht : t < m) (hp : p < m) (h : (t + 1) % m = (p + 1) % m) : t = p := by
  rw [osA_succ_mod ht, osA_succ_mod hp] at h
  split_ifs at h <;> omega

/-- On a state with no ring edge of a good `X`, whose inner word moves at `p` and at its successor `q`, flipping
the edge of `q` keeps the move columns. -/
theorem osA_flip_keeps {X : Finset (Fin n)} (hX : N.Good X) {x : Finset (Fin n × Fin n)}
    (hd : Disjoint x (N.ringSet X)) {p q : ℕ} (hp : p < (N.ring X).length)
    (hq : q = (p + 1) % (N.ring X).length)
    (h1 : p ∈ moveCols (N.ringWord X x)) (h2 : q ∈ moveCols (N.ringWord X x)) :
    moveCols (N.ringWord X (insert (N.ringU X q) x)) = moveCols (N.ringWord X x) := by
  obtain ⟨hperm, hm3, -⟩ := N.ring_cycle hX
  have hqm : q < (N.ring X).length := by rw [hq]; exact Nat.mod_lt _ (by omega)
  have hl0 : (N.ringWord X x).length = (N.ring X).length := List.length_map _
  have hl1 : (N.ringWord X (insert (N.ringU X q) x)).length = (N.ring X).length := List.length_map _
  have mem : ∀ t (ht : t < (N.ring X).length), (N.ring X)[t].1 ∈ X ∧ (N.ring X)[t].2 ∉ X := fun t ht => by
    have h := N.mem_cutList.mp (hperm.subset (List.getElem_mem ht))
    exact ⟨h.1, h.2.1⟩
  have hW0 : ∀ t (ht : t < (N.ring X).length), (N.ringWord X x)[t]? = some (N.ring X)[t].1 :=
    fun t ht => (N.osA_tube_words hd ht).1
  have hU : N.ringU X q = upair (N.ring X)[q].1 (N.ring X)[q].2 := N.osA_ringU_eq hqm
  have hW1 : ∀ t (ht : t < (N.ring X).length), (N.ringWord X (insert (N.ringU X q) x))[t]? =
      some (if t = q then (N.ring X)[t].2 else (N.ring X)[t].1) := by
    intro t ht
    rw [N.osA_ringWord_get X _ ht]
    have hnx : upair (N.ring X)[t].1 (N.ring X)[t].2 ∉ x := fun hin =>
      Finset.disjoint_left.mp hd hin (N.osA_upair_mem_ringSet ht)
    by_cases htq : t = q
    · subst htq
      rw [if_pos (by rw [hU]; exact Finset.mem_insert_self _ _), if_pos rfl]
    · rw [if_neg htq, if_neg]
      rw [Finset.mem_insert, hU]
      rintro (h | h)
      · exact htq (N.osA_ring_upair_inj hX ht hqm h)
      · exact hnx h
  have hmv0 : ∀ t (ht : t < (N.ring X).length), t ∈ moveCols (N.ringWord X x) ↔
      (N.ring X)[t].1 ≠ ((N.ring X)[(t + 1) % (N.ring X).length]'(Nat.mod_lt _ (by omega))).1 := by
    intro t ht
    rw [osA_mem_moveCols, hl0, hW0 t ht, hW0 _ (Nat.mod_lt _ (by omega))]
    simp [ht]
  unfold moveCols
  rw [hl0, hl1]
  apply List.filter_congr
  intro t ht
  have ht' := List.mem_range.mp ht
  have ht1 : (t + 1) % (N.ring X).length < (N.ring X).length := Nat.mod_lt _ (by omega)
  rw [hW0 t ht', hW0 _ ht1, hW1 t ht', hW1 _ ht1, decide_eq_decide]
  have hsuc_ne : (t + 1) % (N.ring X).length ≠ t := by rw [osA_succ_mod ht']; split_ifs <;> omega
  by_cases htq : t = q
  · rw [if_pos htq, if_neg (by rw [← htq]; exact hsuc_ne)]
    have hA : (N.ring X)[t].2 ≠ ((N.ring X)[(t + 1) % (N.ring X).length]'ht1).1 := fun h =>
      (mem t ht').2 (h ▸ (mem _ ht1).1)
    have hB := (hmv0 t ht').mp (htq ▸ h2)
    simp only [ne_eq, Option.some.injEq]
    exact ⟨fun _ => hB, fun _ => hA⟩
  · rw [if_neg htq]
    by_cases ht1q : (t + 1) % (N.ring X).length = q
    · rw [if_pos ht1q]
      have htp : t = p := osA_succ_mod_inj ht' hp (ht1q.trans hq)
      have hA : (N.ring X)[t].1 ≠ ((N.ring X)[(t + 1) % (N.ring X).length]'ht1).2 := fun h =>
        (mem _ ht1).2 (h ▸ (mem t ht').1)
      have hB := (hmv0 t ht').mp (htp ▸ h1)
      simp only [ne_eq, Option.some.injEq]
      exact ⟨fun _ => hB, fun _ => hA⟩
    · rw [if_neg ht1q]

/-- On a tube state `x` of chain `k` (no ring edge, energy `c`, the chain step the tube), the inner word has no two
cyclically adjacent move columns. -/
theorem osA_tube_noadj {σ : Order n} {k c : ℕ} (hX : N.Good (σ.X (k + 1))) {x z : Finset (Fin n × Fin n)}
    (hx : N.Between σ k x) (hx' : N.Between σ k (x ∪ N.ringSet (σ.X (k + 1))))
    (hd : Disjoint x (N.ringSet (σ.X (k + 1)))) (hz : x ∪ N.ringSet (σ.X (k + 1)) ⊆ z)
    (hst : N.chainStep σ (σ.X (k + 1)) c x z = .tube) (hE : N.energy σ x = c)
    {p : ℕ} (hp : p < (N.ring (σ.X (k + 1))).length) :
    ¬ (p ∈ moveCols (N.ringWord (σ.X (k + 1)) x) ∧
      (p + 1) % (N.ring (σ.X (k + 1))).length ∈ moveCols (N.ringWord (σ.X (k + 1)) x)) := by
  rintro ⟨h1, h2⟩
  have hq : (p + 1) % (N.ring (σ.X (k + 1))).length < (N.ring (σ.X (k + 1))).length :=
    Nat.mod_lt _ (by omega)
  have hUmem := N.osA_ringU_mem hq
  apply N.osA_chainStep_tube hst hq
  refine ⟨hz (Finset.mem_union_right _ hUmem), fun h => Finset.disjoint_left.mp hd h hUmem, ?_⟩
  have hB : N.Between σ k (insert (N.ringU (σ.X (k + 1)) ((p + 1) % (N.ring (σ.X (k + 1))).length)) x) :=
    N.osA_between_sandwich hx hx' (Finset.subset_insert _ _)
      (Finset.insert_subset (Finset.mem_union_right _ hUmem) Finset.subset_union_left)
  rw [← N.moves_eq_energy hX hB, N.osA_flip_keeps hX hd hp rfl h1 h2, N.moves_eq_energy hX hx, hE]

/-- A list of numbers each at most `1` has sum at most its length. -/
theorem osA_sum_le_length : ∀ (L : List ℕ), (∀ a ∈ L, a ≤ 1) → L.sum ≤ L.length
  | [], _ => by simp
  | b :: L, h => by
    have := osA_sum_le_length L (fun a ha => h a (List.mem_cons_of_mem b ha))
    have hb := h b List.mem_cons_self
    rw [List.sum_cons, List.length_cons]
    omega

/-- A list of numbers each at most `1`, with sum equal to its length, has all entries `1`. -/
theorem osA_all_one : ∀ (L : List ℕ), (∀ a ∈ L, a ≤ 1) → L.sum = L.length → ∀ a ∈ L, a = 1
  | [], _, _, a, ha => by simp at ha
  | b :: L, h, hs, a, ha => by
    have hle := osA_sum_le_length L (fun x hx => h x (List.mem_cons_of_mem b hx))
    have hb := h b List.mem_cons_self
    rw [List.sum_cons, List.length_cons] at hs
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · exact osA_all_one L (fun x hx => h x (List.mem_cons_of_mem b hx)) (by omega) a ha

/-- A cyclic word of length `2c` with exactly `c` move columns, no two of them cyclically adjacent, moves exactly at
the positions `p` with `r + p` odd, where `r` is `1` if it moves at `0` and `0` otherwise. -/
theorem osA_alternate (W₀ : List (Fin n)) (c : ℕ) (hm : W₀.length = 2 * c)
    (hnoadj : ∀ p < W₀.length, ¬ (p ∈ moveCols W₀ ∧ (p + 1) % W₀.length ∈ moveCols W₀))
    (hcnt : (moveCols W₀).length = c) :
    ∀ p < W₀.length, (p ∈ moveCols W₀ ↔ ((if 0 ∈ moveCols W₀ then 1 else 0) + p) % 2 = 1) := by
  have hrot : (List.range W₀.length).map (fun p => (p + 1) % W₀.length) = (List.range W₀.length).rotate 1 := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    rw [List.getElem_map, List.getElem_range, List.getElem_rotate, List.getElem_range, List.length_range]
  have hsum : ((List.range W₀.length).map fun p => if p ∈ moveCols W₀ then 1 else 0).sum = c := by
    rw [sum_map_ite_eq_length_filter, osA_filter_mem_eq List.pairwise_lt_range (osA_moveCols_sorted W₀)
      (fun i hi => List.mem_range.mpr (osA_mem_moveCols.mp hi).1), hcnt]
  have hsum2 : ((List.range W₀.length).map fun p =>
      if (p + 1) % W₀.length ∈ moveCols W₀ then 1 else 0).sum = c := by
    have e : ((List.range W₀.length).map fun p => if (p + 1) % W₀.length ∈ moveCols W₀ then 1 else 0) =
        ((List.range W₀.length).map fun p => if p ∈ moveCols W₀ then 1 else 0).rotate 1 := by
      rw [← List.map_rotate, ← hrot, List.map_map]
      rfl
    rw [e, (List.rotate_perm _ 1).sum_eq, hsum]
  have hle : ∀ a ∈ (List.range W₀.length).map (fun p => (if p ∈ moveCols W₀ then 1 else 0) +
      (if (p + 1) % W₀.length ∈ moveCols W₀ then 1 else 0)), a ≤ 1 := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    have hna := hnoadj p (List.mem_range.mp hp)
    show (if p ∈ moveCols W₀ then 1 else 0) + (if (p + 1) % W₀.length ∈ moveCols W₀ then 1 else 0) ≤ 1
    by_cases h1 : p ∈ moveCols W₀
    · have h2 : (p + 1) % W₀.length ∉ moveCols W₀ := fun h2 => hna ⟨h1, h2⟩
      have e1 : (if p ∈ moveCols W₀ then 1 else 0) = 1 := if_pos h1
      have e2 : (if (p + 1) % W₀.length ∈ moveCols W₀ then 1 else 0) = 0 := if_neg h2
      omega
    · have e1 : (if p ∈ moveCols W₀ then 1 else 0) = 0 := if_neg h1
      have e2 : (if (p + 1) % W₀.length ∈ moveCols W₀ then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega
  have htot : ((List.range W₀.length).map (fun p => (if p ∈ moveCols W₀ then 1 else 0) +
      (if (p + 1) % W₀.length ∈ moveCols W₀ then 1 else 0))).sum =
      ((List.range W₀.length).map (fun p => (if p ∈ moveCols W₀ then 1 else 0) +
      (if (p + 1) % W₀.length ∈ moveCols W₀ then 1 else 0))).length := by
    rw [List.sum_map_add, hsum, hsum2, List.length_map, List.length_range]
    omega
  have hall : ∀ p < W₀.length, (if p ∈ moveCols W₀ then 1 else 0) +
      (if (p + 1) % W₀.length ∈ moveCols W₀ then 1 else 0) = 1 :=
    fun p hp => osA_all_one _ hle htot _ (List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩)
  have hpar : ∀ p < W₀.length, (if p ∈ moveCols W₀ then 1 else 0) =
      ((if 0 ∈ moveCols W₀ then 1 else 0) + p) % 2 := by
    intro p
    induction p with
    | zero => intro _; split_ifs <;> omega
    | succ p ih =>
      intro hp
      have h1 := ih (by omega)
      have h2 := hall p (by omega)
      rw [Nat.mod_eq_of_lt hp] at h2
      have b1 : (if p ∈ moveCols W₀ then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have b2 : (if p + 1 ∈ moveCols W₀ then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega
  intro p hp
  have h := hpar p hp
  by_cases hmem : p ∈ moveCols W₀
  · rw [if_pos hmem] at h
    exact ⟨fun _ => h.symm, fun _ => hmem⟩
  · rw [if_neg hmem] at h
    exact ⟨fun h' => absurd h' hmem, fun h' => by exfalso; omega⟩

/-- The even numbers below `2(d + 1)`, each moved up by `2` around the cycle, are the even numbers rotated by one. -/
theorem osA_evens_rotate (d : ℕ) :
    (List.range (d + 1)).map (fun q => (2 * q + 2) % (2 * (d + 1))) =
      ((List.range (d + 1)).map fun k => 2 * k).rotate 1 := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < d + 1 := by simpa using h1
  rw [List.getElem_map, List.getElem_range, List.getElem_rotate, List.getElem_map, List.getElem_range,
    List.length_map, List.length_range, osA_succ_mod hi,
    osA_mod_two (a := 2 * i + 2) (m := 2 * (d + 1)) (by omega)]
  split_ifs <;> omega

/-- The two strip rows of the tube between an inner word `W₀` and an outer word `W₁` of length `2c ≥ 4` that move
at complementary positions, `W₀` at `c` positions no two cyclically adjacent, the first tag having one vertex in `X`
exactly when `W₁` moves at `0`: the transport of each ends at its normal form in `c` slots and covers nothing. -/
theorem osA_tube_rows (X : Finset (Fin n)) (W₀ W₁ : List (Fin n)) (G : List (Tri n)) (c : ℕ)
    (hG : G.length = W₀.length) (hGn : G.Nodup) (hGf : ∀ g ∈ G, g ∈ N.faces)
    (hlen : W₁.length = W₀.length) (hm : W₀.length = 2 * c) (hc : 2 ≤ c)
    (hdich : ∀ p < W₀.length, (p ∈ moveCols W₀ ↔ p ∉ moveCols W₁))
    (hnoadj : ∀ p < W₀.length, ¬ (p ∈ moveCols W₀ ∧ (p + 1) % W₀.length ∈ moveCols W₀))
    (hcnt : (moveCols W₀).length = c)
    (hhead : ∀ g G', G = g :: G' → (([g.1, g.2.1, g.2.2].filter (· ∈ X)).length = 1 ↔ 0 ∈ moveCols W₁)) :
    N.osA_transportOK (N.selRow W₀ G (tubeSel X G c)) W₀ G c ∧
      N.osA_transportOK (N.selRow W₁ G (tubeSel X G c)) W₁ G c := by
  have hr := osA_alternate W₀ c hm hnoadj hcnt
  obtain ⟨r, hrdef⟩ : ∃ r, r = (if 0 ∈ moveCols W₀ then 1 else 0) := ⟨_, rfl⟩
  rw [← hrdef] at hr
  have hr1 : r ≤ 1 := by rw [hrdef]; split_ifs <;> omega
  have hmem0 : ∀ p, p ∈ moveCols W₀ ↔ p < 2 * c ∧ (r + p) % 2 = 1 := by
    intro p
    constructor
    · intro h
      have hp := (osA_mem_moveCols.mp h).1
      exact ⟨by omega, (hr p hp).mp h⟩
    · rintro ⟨hp, h⟩
      exact (hr p (by omega)).mpr h
  have hmem1 : ∀ p, p ∈ moveCols W₁ ↔ p < 2 * c ∧ (r + p) % 2 = 0 := by
    intro p
    constructor
    · intro h
      have hp1 := (osA_mem_moveCols.mp h).1
      have hp : p < W₀.length := by omega
      refine ⟨by omega, ?_⟩
      by_contra hc'
      have h3 : (r + p) % 2 = 1 := by omega
      exact ((hdich p hp).mp ((hr p hp).mpr h3)) h
    · rintro ⟨hp, h⟩
      have hp' : p < W₀.length := by omega
      by_contra hn
      have h3 := (hr p hp').mp ((hdich p hp').mpr hn)
      omega
  have hL0 : (List.range c).map (fun k => 1 - r + 2 * k) = moveCols W₀ := by
    refine osA_map_sorted_eq (fun k => 1 - r + 2 * k) List.pairwise_lt_range (osA_moveCols_sorted W₀) ?_ ?_
    · intro a _ b _ hab
      show 1 - r + 2 * a < 1 - r + 2 * b
      omega
    · intro x
      rw [hmem0]
      constructor
      · rintro ⟨hx, hpar⟩
        exact ⟨(x - (1 - r)) / 2, List.mem_range.mpr (by omega),
          by show 1 - r + 2 * ((x - (1 - r)) / 2) = x; omega⟩
      · rintro ⟨a, ha, hax⟩
        have hax' : 1 - r + 2 * a = x := hax
        rw [List.mem_range] at ha
        exact ⟨by omega, by omega⟩
  have hL1 : (List.range c).map (fun k => r + 2 * k) = moveCols W₁ := by
    refine osA_map_sorted_eq (fun k => r + 2 * k) List.pairwise_lt_range (osA_moveCols_sorted W₁) ?_ ?_
    · intro a _ b _ hab
      show r + 2 * a < r + 2 * b
      omega
    · intro x
      rw [hmem1]
      constructor
      · rintro ⟨hx, hpar⟩
        exact ⟨(x - r) / 2, List.mem_range.mpr (by omega), by show r + 2 * ((x - r) / 2) = x; omega⟩
      · rintro ⟨a, ha, hax⟩
        have hax' : r + 2 * a = x := hax
        rw [List.mem_range] at ha
        exact ⟨by omega, by omega⟩
  have hsel : tubeSel X G c = (List.range c).map fun k => r + 2 * k := by
    obtain ⟨g, G', hGg⟩ : ∃ g G', G = g :: G' := by
      cases G with
      | nil => simp only [List.length_nil] at hG; omega
      | cons g G' => exact ⟨g, G', rfl⟩
    have h0 : 0 ∈ moveCols W₁ ↔ r = 0 := by
      rw [hmem1]
      constructor
      · rintro ⟨-, h⟩
        omega
      · intro h
        exact ⟨by omega, by omega⟩
    have hcount := hhead g G' hGg
    have hGl : (g :: G').length = 2 * c := by rw [← hGg, hG, hm]
    rw [hGg]
    show (List.range c).map (fun k => ((if ([g.1, g.2.1, g.2.2].filter (· ∈ X)).length = 1 then 0 else 1) +
      2 * k) % (g :: G').length) = _
    rw [hGl]
    by_cases hc1 : ([g.1, g.2.1, g.2.2].filter (· ∈ X)).length = 1
    · have hr0 : r = 0 := h0.mp (hcount.mp hc1)
      rw [if_pos hc1]
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      show (0 + 2 * k) % (2 * c) = r + 2 * k
      have e : (0 + 2 * k) % (2 * c) = 0 + 2 * k := Nat.mod_eq_of_lt (by omega)
      rw [e]
      omega
    · have hr0 : r = 1 := by
        by_contra hne
        exact hc1 (hcount.mpr (h0.mpr (by omega)))
      rw [if_neg hc1]
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      show (1 + 2 * k) % (2 * c) = r + 2 * k
      have e : (1 + 2 * k) % (2 * c) = 1 + 2 * k := Nat.mod_eq_of_lt (by omega)
      rw [e]
      omega
  refine ⟨?_, ?_⟩
  · rw [hsel]
    obtain ⟨s, hs⟩ : ∃ s, s = (List.range c).map fun k => r + 2 * k := ⟨_, rfl⟩
    rw [← hs]
    have hslen : s.length = c := by rw [hs, List.length_map, List.length_range]
    have hsget : ∀ q < c, s.getD q 0 = r + 2 * q := by
      intro q hq
      rw [hs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq, Option.map_some,
        Option.getD_some]
    have hsb : ∀ a ∈ s, a < W₀.length := by
      intro a ha
      rw [hs] at ha
      obtain ⟨k, hk, hka⟩ := List.mem_map.mp ha
      have hka' : r + 2 * k = a := hka
      rw [List.mem_range] at hk
      omega
    rw [← hslen]
    apply N.osA_sel_end W₀ G s (fun q => some ((s.getD q 0 + 1) % W₀.length)) hG hGn hGf hsb
    · intro q hq
      rw [hslen] at hq
      have hgap : (s.getD ((q + 1) % s.length) 0 + W₀.length - s.getD q 0) % W₀.length = 2 := by
        rw [hslen, hsget q hq, hm, osA_succ_mod hq]
        split_ifs with hq1
        · rw [hsget _ hq1, osA_mod_two (a := r + 2 * (q + 1) + 2 * c - (r + 2 * q)) (m := 2 * c) (by omega)]
          split_ifs <;> omega
        · rw [hsget 0 (by omega), osA_mod_two (a := r + 2 * 0 + 2 * c - (r + 2 * q)) (m := 2 * c) (by omega)]
          split_ifs <;> omega
      rw [hgap]
      refine ⟨fun h => absurd h (by simp), fun i hi => ?_⟩
      simp only [Option.some.injEq] at hi
      subst hi
      refine ⟨1, by omega, rfl, ?_, ?_⟩
      · rw [hmem0, hsget q hq, hm, osA_mod_two (a := r + 2 * q + 1) (m := 2 * c) (by omega)]
        split_ifs <;> exact ⟨by omega, by omega⟩
      · intro d hd hmem
        have hd0 : d = 0 := by omega
        have e : (r + 2 * q + 0) % (2 * c) = r + 2 * q := by
          rw [Nat.add_zero]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hd0, hsget q hq, hm, e, hmem0] at hmem
        omega
    · rw [hslen, show (fun q => some ((s.getD q 0 + 1) % W₀.length)) =
          (some ∘ fun q => (s.getD q 0 + 1) % W₀.length) from rfl, List.filterMap_eq_map]
      have e1 : (List.range c).map (fun q => (s.getD q 0 + 1) % W₀.length) =
          (List.range c).map (fun q => (r + 2 * q + 1) % (2 * c)) := by
        apply List.map_congr_left
        intro q hq
        rw [List.mem_range] at hq
        show (s.getD q 0 + 1) % W₀.length = (r + 2 * q + 1) % (2 * c)
        rw [hsget q hq, hm]
      rw [e1, ← hL0]
      rcases (show r = 0 ∨ r = 1 by omega) with hr0 | hr0
      · have e2 : (List.range c).map (fun q => (r + 2 * q + 1) % (2 * c)) =
            (List.range c).map (fun k => 1 - r + 2 * k) := by
          apply List.map_congr_left
          intro q hq
          rw [List.mem_range] at hq
          show (r + 2 * q + 1) % (2 * c) = 1 - r + 2 * q
          have e : (r + 2 * q + 1) % (2 * c) = r + 2 * q + 1 := Nat.mod_eq_of_lt (by omega)
          rw [e]
          omega
        rw [e2]
      · obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
        have e2 : (List.range (d + 1)).map (fun q => (r + 2 * q + 1) % (2 * (d + 1))) =
            (List.range (d + 1)).map (fun q => (2 * q + 2) % (2 * (d + 1))) := by
          apply List.map_congr_left
          intro q _
          show (r + 2 * q + 1) % (2 * (d + 1)) = (2 * q + 2) % (2 * (d + 1))
          rw [hr0, show 1 + 2 * q + 1 = 2 * q + 2 by omega]
        have e3 : (List.range (d + 1)).map (fun k => 1 - r + 2 * k) =
            (List.range (d + 1)).map (fun k => 2 * k) := by
          apply List.map_congr_left
          intro k _
          show 1 - r + 2 * k = 2 * k
          omega
        rw [e2, e3, osA_evens_rotate d]
        exact List.IsRotated.symm (⟨1, rfl⟩ : ((List.range (d + 1)).map fun k => 2 * k).IsRotated
          (((List.range (d + 1)).map fun k => 2 * k).rotate 1))
  · rw [hsel, hL1]
    have hl1 : (moveCols W₁).length = c := by rw [← hL1, List.length_map, List.length_range]
    have := N.osA_sel_end_rot W₁ G (moveCols W₁) (hG.trans hlen.symm) hGn hGf (List.IsRotated.refl _)
      (by omega)
    rw [hl1] at this
    exact this

/-- In a list of states each contained in the next, ending at `z`, every state is contained in `z`. -/
theorem osA_chain_mono (xs : List (Finset (Fin n × Fin n))) (z : Finset (Fin n × Fin n))
    (hlast : xs.getLast? = some z) (hstep : ∀ (i : ℕ) (hi : i + 1 < xs.length), xs[i] ⊆ xs[i + 1]) :
    ∀ (t : ℕ) (ht : t < xs.length), xs[t] ⊆ z := by
  intro t ht
  obtain ⟨d, hd⟩ : ∃ d, xs.length = t + 1 + d := ⟨xs.length - (t + 1), by omega⟩
  induction d generalizing t with
  | zero =>
    rw [List.getLast?_eq_getElem?, show xs.length - 1 = t by omega, List.getElem?_eq_getElem ht] at hlast
    have e := Option.some.inj hlast
    intro a ha
    rw [← e]
    exact ha
  | succ d ih =>
    exact (hstep t (by omega)).trans (ih (t + 1) (by omega) (by omega))

/-- A state `x` of a list of states other than the last, where each state steps to the next by a flip of a new
ring edge or by the tube and the last state is `z`: `x` and the next state `x'` are states of chain `k` of energy at
most `c`, `x'` lies in `z`, and `x` steps to `x'`. -/
theorem osA_chain_at_list {σ : Order n} {c k : ℕ} {z : Finset (Fin n × Fin n)}
    (xs : List (Finset (Fin n × Fin n))) (hlast : xs.getLast? = some z)
    (hall : ∀ y ∈ xs, N.Between σ k y ∧ N.energy σ y ≤ c)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < xs.length),
      (∃ j, N.chainStep σ (σ.X (k + 1)) c xs[i] z = .flip j ∧ N.ringU (σ.X (k + 1)) j ∉ xs[i] ∧
          xs[i + 1] = insert (N.ringU (σ.X (k + 1)) j) xs[i]) ∨
      (N.chainStep σ (σ.X (k + 1)) c xs[i] z = .tube ∧ Disjoint xs[i] (N.ringSet (σ.X (k + 1))) ∧
          xs[i + 1] = xs[i] ∪ N.ringSet (σ.X (k + 1)) ∧ N.energy σ xs[i] = c ∧
          (N.ring (σ.X (k + 1))).length = 2 * c))
    {x : Finset (Fin n × Fin n)} (hx : x ∈ xs.dropLast) :
    ∃ x', N.Between σ k x ∧ N.energy σ x ≤ c ∧ N.Between σ k x' ∧ N.energy σ x' ≤ c ∧ x' ⊆ z ∧
      ((∃ j, N.chainStep σ (σ.X (k + 1)) c x z = .flip j ∧
          N.ringU (σ.X (k + 1)) j ∉ x ∧ x' = insert (N.ringU (σ.X (k + 1)) j) x) ∨
        (N.chainStep σ (σ.X (k + 1)) c x z = .tube ∧ Disjoint x (N.ringSet (σ.X (k + 1))) ∧
          x' = x ∪ N.ringSet (σ.X (k + 1)) ∧ N.energy σ x = c ∧ (N.ring (σ.X (k + 1))).length = 2 * c)) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hdl : xs.dropLast.length = xs.length - 1 := by simp
  have hi' : i + 1 < xs.length := by omega
  rw [List.getElem_dropLast]
  have hsub : ∀ (t : ℕ) (ht : t + 1 < xs.length), xs[t] ⊆ xs[t + 1] := by
    intro t ht
    rcases hstep t ht with ⟨j, -, -, he⟩ | ⟨-, -, he, -, -⟩
    · rw [he]
      exact Finset.subset_insert _ _
    · rw [he]
      exact Finset.subset_union_left
  have hmono := osA_chain_mono xs _ hlast hsub
  exact ⟨xs[i + 1], (hall _ (List.getElem_mem _)).1, (hall _ (List.getElem_mem _)).2,
    (hall _ (List.getElem_mem _)).1, (hall _ (List.getElem_mem _)).2, hmono _ hi', hstep i hi'⟩

/-- A state `x` of chain `k` other than its last, with the chain's own step from it to the next state `x'`: both
are states of chain `k` of energy at most `c`, `x'` lies in the end of the chain, and the step is a flip of a new
ring edge or the tube. -/
theorem osA_chain_at {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {k : ℕ} (hk : k + 2 ≤ n)
    {x : Finset (Fin n × Fin n)}
    (hx : x ∈ (N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k)
      (N.boxMin σ (k + 1))).dropLast) :
    ∃ x', N.Between σ k x ∧ N.energy σ x ≤ c ∧ N.Between σ k x' ∧ N.energy σ x' ≤ c ∧
      x' ⊆ N.boxMin σ (k + 1) ∧
      ((∃ j, N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1)) = .flip j ∧
          N.ringU (σ.X (k + 1)) j ∉ x ∧ x' = insert (N.ringU (σ.X (k + 1)) j) x) ∨
        (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1)) = .tube ∧ Disjoint x (N.ringSet (σ.X (k + 1))) ∧
          x' = x ∪ N.ringSet (σ.X (k + 1)) ∧ N.energy σ x = c ∧ (N.ring (σ.X (k + 1))).length = 2 * c)) := by
  have hcs := N.chain_spec h hk
  dsimp only at hcs
  exact N.osA_chain_at_list _ hcs.2.1 hcs.2.2.1 hcs.2.2.2 hx

/-- The two strip rows of a chain step from a state `x` of chain `k` to `x'`: the transport of each ends at its
normal form and covers nothing. -/
theorem osA_step_rows {σ : Order n} {k c : ℕ} (hX : N.Good (σ.X (k + 1))) {x x' z : Finset (Fin n × Fin n)}
    (hx : N.Between σ k x) (hxE : N.energy σ x ≤ c) (hx' : N.Between σ k x') (hx'E : N.energy σ x' ≤ c)
    (hx'z : x' ⊆ z)
    (hcase : (∃ j, N.chainStep σ (σ.X (k + 1)) c x z = .flip j ∧
          N.ringU (σ.X (k + 1)) j ∉ x ∧ x' = insert (N.ringU (σ.X (k + 1)) j) x) ∨
        (N.chainStep σ (σ.X (k + 1)) c x z = .tube ∧ Disjoint x (N.ringSet (σ.X (k + 1))) ∧
          x' = x ∪ N.ringSet (σ.X (k + 1)) ∧ N.energy σ x = c ∧ (N.ring (σ.X (k + 1))).length = 2 * c)) :
    N.osA_transportOK (N.stripRows (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x z)).1
        (N.ringWord (σ.X (k + 1)) x) (N.ringFaces (σ.X (k + 1))) c ∧
      N.osA_transportOK (N.stripRows (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x z)).2
        (N.ringWord (σ.X (k + 1)) (N.applyStep (σ.X (k + 1)) x (N.chainStep σ (σ.X (k + 1)) c x z)))
        (N.ringFaces (σ.X (k + 1))) c := by
  obtain ⟨-, hm3, -⟩ := N.ring_cycle hX
  have hGlen : (N.ringFaces (σ.X (k + 1))).length = (N.ringWord (σ.X (k + 1)) x).length := by
    simp [Net.ringFaces, Net.ringWord]
  have hGn : (N.ringFaces (σ.X (k + 1))).Nodup :=
    (N.osA_ringFaces_perm hX).nodup_iff.mpr (N.nodup_faces.filter _)
  have hGf : ∀ g ∈ N.ringFaces (σ.X (k + 1)), g ∈ N.faces := fun g hg =>
    (List.mem_filter.mp ((N.osA_ringFaces_perm hX).subset hg)).1
  have hW0len : (N.ringWord (σ.X (k + 1)) x).length = (N.ring (σ.X (k + 1))).length := List.length_map _
  rcases hcase with ⟨j, hst, hjx, rfl⟩ | ⟨hst, hd, rfl, hE, hm⟩
  · rw [hst]
    have hj := N.osA_chainStep_flip hst
    obtain ⟨hl, hne, hsame⟩ := N.osA_flip_words hX hj hjx
    exact N.osA_flip_rows (N.ringWord (σ.X (k + 1)) x)
      (N.ringWord (σ.X (k + 1)) (insert (N.ringU (σ.X (k + 1)) j) x)) (N.ringFaces (σ.X (k + 1))) j c
      hGlen hGn hGf hl (by omega) (by omega) hne hsame
      ((N.moves_eq_energy hX hx).trans_le hxE) ((N.moves_eq_energy hX hx').trans_le hx'E)
  · rw [hst]
    have hdich : ∀ p < (N.ringWord (σ.X (k + 1)) x).length,
        (p ∈ moveCols (N.ringWord (σ.X (k + 1)) x) ↔
          p ∉ moveCols (N.ringWord (σ.X (k + 1)) (x ∪ N.ringSet (σ.X (k + 1))))) :=
      fun p hp => (N.osA_tube_dich hX hd (by omega)).1
    have hnoadj : ∀ p < (N.ringWord (σ.X (k + 1)) x).length,
        ¬ (p ∈ moveCols (N.ringWord (σ.X (k + 1)) x) ∧
          (p + 1) % (N.ringWord (σ.X (k + 1)) x).length ∈ moveCols (N.ringWord (σ.X (k + 1)) x)) := by
      intro p hp
      rw [hW0len] at hp ⊢
      exact N.osA_tube_noadj hX hx hx' hd hx'z hst hE hp
    have hcnt : (moveCols (N.ringWord (σ.X (k + 1)) x)).length = c := (N.moves_eq_energy hX hx).trans hE
    have hhead : ∀ g G', N.ringFaces (σ.X (k + 1)) = g :: G' →
        (([g.1, g.2.1, g.2.2].filter (· ∈ σ.X (k + 1))).length = 1 ↔
          0 ∈ moveCols (N.ringWord (σ.X (k + 1)) (x ∪ N.ringSet (σ.X (k + 1))))) := by
      intro g G' hGg
      have h0 : (N.ringFaces (σ.X (k + 1)))[0]? = some g := by rw [hGg, List.getElem?_cons_zero]
      have hr0 : 0 < (N.ring (σ.X (k + 1))).length := by omega
      rw [Net.ringFaces, List.getElem?_map, List.getElem?_eq_getElem hr0] at h0
      simp only [Option.map_some, Option.some.injEq] at h0
      rw [← h0]
      exact (N.osA_tube_dich hX hd hr0).2
    exact N.osA_tube_rows (σ.X (k + 1)) (N.ringWord (σ.X (k + 1)) x)
      (N.ringWord (σ.X (k + 1)) (x ∪ N.ringSet (σ.X (k + 1)))) (N.ringFaces (σ.X (k + 1))) c
      hGlen hGn hGf (by simp [Net.ringWord]) (by omega) (by omega) hdich hnoadj hcnt hhead

/-- C8: at a state `x` of chain `k` other than its last, with the chain's own step to `x'`, the transport of the first
strip row `R_x` ends at `NF x`, that of the second strip row `R_x'` ends at `NF x'`, and every transport step covers
nothing. -/
theorem toNF_spec {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) {k : ℕ} (hk : k + 2 ≤ n)
    {x : Finset (Fin n × Fin n)}
    (hx : x ∈ (N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k)
      (N.boxMin σ (k + 1))).dropLast) :
    let st := N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1))
    let rr := N.stripRows (σ.X (k + 1)) c x st
    (N.toNF rr.1).1.getLast?.getD rr.1 = N.nfRow (N.ringWord (σ.X (k + 1)) x) (N.ringFaces (σ.X (k + 1))) c ∧
      (N.toNF rr.2).1.getLast?.getD rr.2 =
        N.nfRow (N.ringWord (σ.X (k + 1)) (N.applyStep (σ.X (k + 1)) x st)) (N.ringFaces (σ.X (k + 1))) c ∧
      ∀ r ∈ [rr.1, rr.2], ∀ (i : ℕ) (hi : i + 1 < (r :: (N.toNF r).1).length),
        ∀ y ∈ N.stepTris (r :: (N.toNF r).1)[i].1 (r :: (N.toNF r).1)[i + 1].1 ((N.toNF r).2.getD i false),
          Degen y := by
  intro st rr
  have hX := h.1 (k + 1) (by omega) (by omega)
  obtain ⟨x', hxB, hxE, hx'B, hx'E, hx'z, hcase⟩ := N.osA_chain_at h hk hx
  obtain ⟨⟨k11, k12⟩, ⟨k21, k22⟩⟩ := N.osA_step_rows hX hxB hxE hx'B hx'E hx'z hcase
  refine ⟨k11, k21, ?_⟩
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact k12
  · obtain rfl := List.mem_singleton.mp hr
    exact k22

variable {N}

theorem osD_near_symm {u v : Fin n} (h : N.Near u v) : N.Near v u := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (N.dirEdges_symm _ h)

/-- Two vertices of one face are equal or adjacent. -/
theorem osD_near_face {f : Tri n} (hf : f ∈ N.faces) {u v : Fin n} (hu : u ∈ f.verts) (hv : v ∈ f.verts) :
    N.Near u v := by
  by_cases huv : u = v
  · exact Or.inl huv
  · rcases Tri.mem_dirEdges_or_swap hu hv huv with h | h
    · exact Or.inr (List.mem_flatMap.mpr ⟨f, hf, h⟩)
    · exact Or.inr (N.dirEdges_symm _ (List.mem_flatMap.mpr ⟨f, hf, h⟩))

/-- Three distinct vertices of a face, in any order, match it. -/
theorem osD_faceMatch_ne {f : Tri n} {x y z : Fin n} (hx : x ∈ f.verts) (hy : y ∈ f.verts) (hz : z ∈ f.verts)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) : faceMatch (x, y, z) f ≠ 0 := by
  obtain ⟨p, q, r⟩ := f
  have hyx := hxy.symm
  have hzy := hyz.symm
  have hxz := hzx.symm
  simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
    simp_all [faceMatch]

/-- A triangle whose corners lie in one face spans. -/
theorem osD_span_face {f : Tri n} (hf : f ∈ N.faces) {x y z : Fin n} (hx : x ∈ f.verts) (hy : y ∈ f.verts)
    (hz : z ∈ f.verts) : N.Spans x y z := by
  by_cases hxy : x = y
  · exact Or.inl ⟨hxy, osD_near_face hf hy hz⟩
  by_cases hyz : y = z
  · exact Or.inr (Or.inl ⟨hyz, osD_near_face hf hz hx⟩)
  by_cases hzx : z = x
  · exact Or.inr (Or.inr (Or.inl ⟨hzx, osD_near_face hf hx hy⟩))
  exact Or.inr (Or.inr (Or.inr ⟨f, hf, osD_faceMatch_ne hx hy hz hxy hyz hzx⟩))

/-- The degenerate triangles of a square whose sides join equal or adjacent vertices span. -/
theorem osD_sq_span {A B C D : Fin n} {d : Bool} (hAB : N.Near A B) (hBC : N.Near B C) (hDC : N.Near D C)
    (hAD : N.Near A D) (hdeg : ∀ t ∈ squareTriangles A B C D d, Degen t) :
    ∀ t ∈ squareTriangles A B C D d, N.Spans t.1 t.2.1 t.2.2 := by
  intro t ht
  have hd := hdeg t ht
  cases d <;> simp only [squareTriangles, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
    or_false] at ht <;> rcases ht with rfl | rfl
  · obtain h | h | h : A = B ∨ B = C ∨ C = A := hd
    · exact Or.inl ⟨h, hBC⟩
    · exact Or.inr (Or.inl ⟨h, by subst h; exact osD_near_symm hAB⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, hAB⟩))
  · obtain h | h | h : A = C ∨ C = D ∨ D = A := hd
    · exact Or.inl ⟨h, osD_near_symm hDC⟩
    · exact Or.inr (Or.inl ⟨h, osD_near_symm hAD⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, by subst h; exact hDC⟩))
  · obtain h | h | h : A = B ∨ B = D ∨ D = A := hd
    · exact Or.inl ⟨h, by subst h; exact hAD⟩
    · exact Or.inr (Or.inl ⟨h, osD_near_symm hAD⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, hAB⟩))
  · obtain h | h | h : B = C ∨ C = D ∨ D = B := hd
    · exact Or.inl ⟨h, osD_near_symm hDC⟩
    · exact Or.inr (Or.inl ⟨h, by subst h; exact osD_near_symm hBC⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, hBC⟩))

/-- In a square of degenerate triangles, the top side joins equal or adjacent vertices when the bottom and the two
vertical sides do. -/
theorem osD_sq_prop {A B C D : Fin n} {d : Bool} (hAB : N.Near A B) (hBC : N.Near B C) (hAD : N.Near A D)
    (hdeg : ∀ t ∈ squareTriangles A B C D d, Degen t) : N.Near D C := by
  cases d
  · have h1 : Degen (A, B, C) := hdeg _ (by simp [squareTriangles])
    have h2 : Degen (A, C, D) := hdeg _ (by simp [squareTriangles])
    have hAC : N.Near A C := by
      obtain h | h | h : A = B ∨ B = C ∨ C = A := h1
      · subst h; exact hBC
      · subst h; exact hAB
      · subst h; exact Or.inl rfl
    obtain h | h | h : A = C ∨ C = D ∨ D = A := h2
    · subst h; exact osD_near_symm hAD
    · subst h; exact Or.inl rfl
    · subst h; exact hAC
  · have h1 : Degen (A, B, D) := hdeg _ (by simp [squareTriangles])
    have h2 : Degen (B, C, D) := hdeg _ (by simp [squareTriangles])
    have hBD : N.Near B D := by
      obtain h | h | h : A = B ∨ B = D ∨ D = A := h1
      · subst h; exact hAD
      · subst h; exact Or.inl rfl
      · subst h; exact osD_near_symm hAB
    obtain h | h | h : B = C ∨ C = D ∨ D = B := h2
    · subst h; exact osD_near_symm hBD
    · subst h; exact Or.inl rfl
    · subst h; exact hBC

/-- A row of `c` slots: length `c`, and for each `i < c` the vertices of slots `i` and `(i + 1) % c` equal or
adjacent (read with default `N.v0`, not reached given the length). For `c = 0` only `[]`. -/
def osD_Row (c : ℕ) (r : List (Fin n)) : Prop :=
  r.length = c ∧ ∀ i < c, N.Near (r.getD i N.v0) (r.getD ((i + 1) % c) N.v0)

/-- A step from `r` to `r'` with diagonal `d`: `r'` satisfies `osD_Row c`; for each `i < c` the vertices of slot `i`
of `r` and of `r'` are equal or adjacent (read with default `N.v0`); and every triangle of `stepTris r r' d`, one
square for each slot of `r`, spans. Nothing is asserted of `r` itself. -/
def osD_Step (c : ℕ) (r r' : List (Fin n)) (d : Bool) : Prop :=
  N.osD_Row c r' ∧ (∀ i < c, N.Near (r.getD i N.v0) (r'.getD i N.v0)) ∧
    ∀ t ∈ N.stepTris r r' d, N.Spans t.1 t.2.1 t.2.2

/-- Steps through the rows of `L` from `a`: each entry `(b, d)` is an `osD_Step c` with diagonal `d` from the
previous row (`a` for the first) to `b`. The empty list satisfies it; `osD_Row c a` is not asserted. -/
def osD_Path (c : ℕ) : List (Fin n) → List (List (Fin n) × Bool) → Prop
  | _, [] => True
  | a, (b, d) :: L => N.osD_Step c a b d ∧ osD_Path c b L

/-- The row of the last entry of `L`, or `a` when `L` is empty; diagonals are ignored. -/
def osD_end (a : List (Fin n)) (L : List (List (Fin n) × Bool)) : List (Fin n) := (L.getLast?.map Prod.fst).getD a

theorem osD_end_cons (a b : List (Fin n)) (d : Bool) (L : List (List (Fin n) × Bool)) :
    osD_end a ((b, d) :: L) = osD_end b L := by
  simp only [osD_end, List.getLast?_cons]
  cases L.getLast? <;> rfl

theorem osD_end_append (a : List (Fin n)) (L₁ L₂ : List (List (Fin n) × Bool)) :
    osD_end a (L₁ ++ L₂) = osD_end (osD_end a L₁) L₂ := by
  induction L₁ generalizing a with
  | nil => rfl
  | cons p L₁ ih =>
    obtain ⟨b, d⟩ := p
    rw [List.cons_append, osD_end_cons, osD_end_cons, ih]

theorem osD_end_getD (a : List (Fin n)) (L : List (List (Fin n) × Bool)) :
    osD_end a L = (a :: L.map Prod.fst).getD L.length [] := by
  induction L generalizing a with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨b, d⟩ := p
    rw [osD_end_cons, ih]
    rfl

theorem osD_path_append {c : ℕ} (a : List (Fin n)) (L₁ L₂ : List (List (Fin n) × Bool)) :
    N.osD_Path c a (L₁ ++ L₂) ↔ N.osD_Path c a L₁ ∧ N.osD_Path c (osD_end a L₁) L₂ := by
  induction L₁ generalizing a with
  | nil => simp [osD_Path, osD_end]
  | cons p L₁ ih =>
    obtain ⟨b, d⟩ := p
    simp only [List.cons_append, osD_Path, ih, osD_end_cons, and_assoc]

theorem osD_path_idx {c : ℕ} {a : List (Fin n)} {L : List (List (Fin n) × Bool)} (h : N.osD_Path c a L) :
    ∀ t (ht : t < L.length), N.osD_Step c ((a :: L.map Prod.fst).getD t []) L[t].1 L[t].2 := by
  induction L generalizing a with
  | nil => intro t ht; simp at ht
  | cons p L ih =>
    obtain ⟨b, d⟩ := p
    intro t ht
    rcases t with _ | t
    · simpa [osD_Path] using h.1
    · simpa using ih h.2 t (by simpa using ht)

/-- Paths along consecutive states, each from the row of a state to the row of the next, join into one path. -/
theorem osD_path_chain {c : ℕ} {α : Type*} (F : α → List (Fin n)) (g : α → List (List (Fin n) × Bool)) :
    ∀ (x : α) (xs : List α), (∀ i (hi : i + 1 < (x :: xs).length),
      N.osD_Path c (F (x :: xs)[i]) (g (x :: xs)[i]) ∧ osD_end (F (x :: xs)[i]) (g (x :: xs)[i]) = F (x :: xs)[i + 1]) →
    N.osD_Path c (F x) ((x :: xs).dropLast.flatMap g) ∧
      osD_end (F x) ((x :: xs).dropLast.flatMap g) = F ((x :: xs).getLast (List.cons_ne_nil x xs))
  | x, [], _ => by simp [osD_Path, osD_end]
  | x, y :: ys, h => by
    have h0 := h 0 (by simp)
    have ih := osD_path_chain F g y ys (fun i hi => h (i + 1) (by simp at hi ⊢; omega))
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
    rw [List.dropLast_cons₂, List.flatMap_cons, osD_path_append, osD_end_append, h0.2,
      List.getLast_cons (List.cons_ne_nil y ys)]
    exact ⟨⟨h0.1, ih.1⟩, ih.2⟩

/-- Paths of blocks `k < K`, each ending where the next begins, join into one path. -/
theorem osD_path_range {c : ℕ} (F G : ℕ → List (Fin n)) (g : ℕ → List (List (Fin n) × Bool)) (K : ℕ)
    (hblock : ∀ k < K, N.osD_Path c (F k) (g k) ∧ osD_end (F k) (g k) = G k)
    (hjoin : ∀ k, k + 1 < K → G k = F (k + 1)) :
    N.osD_Path c (F 0) ((List.range K).flatMap g) ∧
      osD_end (F 0) ((List.range K).flatMap g) = if K = 0 then F 0 else G (K - 1) := by
  induction K with
  | zero => simp [osD_Path, osD_end]
  | succ K ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun k hk => hblock k (by omega)) (fun k hk => hjoin k (by omega))
    have hF : osD_end (F 0) ((List.range K).flatMap g) = F K := by
      rw [ih2]
      split_ifs with hK
      · subst hK; rfl
      · rw [hjoin (K - 1) (by omega)]
        congr 1
        omega
    rw [List.range_succ, List.flatMap_append, osD_path_append, osD_end_append, hF, List.flatMap_singleton]
    obtain ⟨h1, h2⟩ := hblock K (by omega)
    refine ⟨⟨ih1, h1⟩, ?_⟩
    rw [h2, if_neg (by omega), Nat.add_sub_cancel]

theorem osD_mem_stepTris {r r' : List (Fin n)} {d : Bool} {t : Tri n} :
    t ∈ N.stepTris r r' d ↔ ∃ i < r.length, t ∈ squareTriangles (r.getD i N.v0) (r.getD ((i + 1) % r.length) N.v0)
      (r'.getD ((i + 1) % r.length) N.v0) (r'.getD i N.v0) d := by
  simp only [stepTris, List.mem_flatMap, List.mem_range]

/-- A step of degenerate triangles between two rows, every slot moving to a neighbour, is a step. -/
theorem osD_step_degen {c : ℕ} {r r' : List (Fin n)} {d : Bool} (hr : N.osD_Row c r) (hr' : N.osD_Row c r')
    (hv : ∀ i < c, N.Near (r.getD i N.v0) (r'.getD i N.v0)) (hdeg : ∀ t ∈ N.stepTris r r' d, Degen t) :
    N.osD_Step c r r' d := by
  refine ⟨hr', hv, fun t ht => ?_⟩
  obtain ⟨i, hi, hts⟩ := osD_mem_stepTris.mp ht
  rw [hr.1] at hi hts
  have hi1 : (i + 1) % c < c := Nat.mod_lt _ (by omega)
  refine osD_sq_span (hr.2 i hi) (hv _ hi1) (hr'.2 i hi) (hv i hi) (fun t' ht' => hdeg t' ?_) t hts
  exact osD_mem_stepTris.mpr ⟨i, by rw [hr.1]; exact hi, by rw [hr.1]; exact ht'⟩

/-- Along a step of degenerate triangles, every slot moving to a neighbour, a row stays a row. -/
theorem osD_row_prop {c : ℕ} {r r' : List (Fin n)} {d : Bool} (hr : N.osD_Row c r) (hl : r'.length = c)
    (hv : ∀ i < c, N.Near (r.getD i N.v0) (r'.getD i N.v0)) (hdeg : ∀ t ∈ N.stepTris r r' d, Degen t) :
    N.osD_Row c r' := by
  refine ⟨hl, fun i hi => ?_⟩
  have hi1 : (i + 1) % c < c := Nat.mod_lt _ (by omega)
  refine osD_sq_prop (hr.2 i hi) (hv _ hi1) (hv i hi) (d := d) (fun t ht => hdeg t ?_)
  exact osD_mem_stepTris.mpr ⟨i, by rw [hr.1]; exact hi, by rw [hr.1]; exact ht⟩

theorem osD_degen_rev {x y z : Fin n} (h : Degen (x, y, z)) : Degen (z, y, x) := by
  obtain h | h | h : x = y ∨ y = z ∨ z = x := h
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h.symm)

theorem osD_degen_swap {x y z : Fin n} (h : Degen (x, y, z)) : Degen (x, z, y) := by
  obtain h | h | h : x = y ∨ y = z ∨ z = x := h
  · exact Or.inr (Or.inr h.symm)
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inl h.symm

/-- Run backwards with diagonal `A–C`, a step whose `B–D'` triangles are degenerate has degenerate triangles. -/
theorem osD_rev_true {r r' : List (Fin n)} (hl : r'.length = r.length) (h : ∀ t ∈ N.stepTris r r' true, Degen t) :
    ∀ t ∈ N.stepTris r' r false, Degen t := by
  intro t ht
  obtain ⟨i, hi, hts⟩ := osD_mem_stepTris.mp ht
  rw [hl] at hi hts
  have hf := fun t' (ht' : t' ∈ squareTriangles (r.getD i N.v0) (r.getD ((i + 1) % r.length) N.v0)
      (r'.getD ((i + 1) % r.length) N.v0) (r'.getD i N.v0) true) => h t' (osD_mem_stepTris.mpr ⟨i, hi, ht'⟩)
  simp only [squareTriangles, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
    at hts hf
  rcases hts with rfl | rfl
  · exact osD_degen_rev (hf _ (Or.inr rfl))
  · exact osD_degen_rev (hf _ (Or.inl rfl))

/-- Run backwards with diagonal `A–C`, a step of degenerate `A–C` triangles in which every square keeps a corner of
each row has degenerate triangles. -/
theorem osD_rev_false {r r' : List (Fin n)} (hl : r'.length = r.length)
    (hone : ∀ i < r.length, r'.getD i N.v0 = r.getD i N.v0 ∨
      r'.getD ((i + 1) % r.length) N.v0 = r.getD ((i + 1) % r.length) N.v0)
    (h : ∀ t ∈ N.stepTris r r' false, Degen t) : ∀ t ∈ N.stepTris r' r false, Degen t := by
  intro t ht
  obtain ⟨i, hi, hts⟩ := osD_mem_stepTris.mp ht
  rw [hl] at hi hts
  have hf := fun t' (ht' : t' ∈ squareTriangles (r.getD i N.v0) (r.getD ((i + 1) % r.length) N.v0)
      (r'.getD ((i + 1) % r.length) N.v0) (r'.getD i N.v0) false) => h t' (osD_mem_stepTris.mpr ⟨i, hi, ht'⟩)
  simp only [squareTriangles, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
    at hts hf
  rcases hone i hi with e | e
  · rcases hts with rfl | rfl
    · rw [e]
      exact osD_degen_swap (hf _ (Or.inl rfl))
    · rw [e]
      exact Or.inr (Or.inr rfl)
  · rcases hts with rfl | rfl
    · rw [e]
      exact Or.inr (Or.inl rfl)
    · have := hf _ (Or.inr rfl)
      rw [e] at this
      exact osD_degen_rev this

theorem osD_getD_set {α : Type*} {a : List α} {p i : ℕ} {v d : α} (hi : i < a.length) :
    (a.set p v).getD i d = if p = i then v else a.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rfl
  · omega
  · rfl

/-- A rotation by one slot (diagonal `B–D'`) or a pause move (diagonal `A–C`) of degenerate triangles from a row is a
step, and so is its reverse with diagonal `A–C`. -/
theorem osD_transport {c : ℕ} {a b : List (Fin n)} {d : Bool} (ha : N.osD_Row c a)
    (hst : (d = true ∧ b = a.rotate 1) ∨ (d = false ∧ ∃ p, b = a.set p (a.getD ((p + 1) % a.length) N.v0)))
    (hdeg : ∀ t ∈ N.stepTris a b d, Degen t) : N.osD_Step c a b d ∧ N.osD_Step c b a false := by
  have hla : a.length = c := ha.1
  have hlb : b.length = c := by
    rcases hst with ⟨-, rfl⟩ | ⟨-, p, rfl⟩
    · rw [List.length_rotate, hla]
    · rw [List.length_set, hla]
  have hv : ∀ i < c, N.Near (a.getD i N.v0) (b.getD i N.v0) := by
    intro i hi
    rcases hst with ⟨-, rfl⟩ | ⟨-, p, rfl⟩
    · have e : (a.rotate 1).getD i N.v0 = a.getD ((i + 1) % c) N.v0 := by
        rw [← hla, osD_getD (l := a.rotate 1) (i := i) (by rw [List.length_rotate]; omega), List.getElem_rotate,
          osD_getD (Nat.mod_lt _ (by omega))]
      rw [e]
      exact ha.2 i hi
    · rw [osD_getD_set (by omega)]
      split_ifs with h1
      · subst h1
        rw [hla]
        exact ha.2 _ hi
      · exact Or.inl rfl
  have hb : N.osD_Row c b := osD_row_prop ha hlb hv hdeg
  refine ⟨osD_step_degen ha hb hv hdeg, osD_step_degen hb ha (fun i hi => osD_near_symm (hv i hi)) ?_⟩
  rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, p, rfl⟩
  · exact osD_rev_true (by rw [List.length_rotate]) hdeg
  · refine osD_rev_false (by rw [List.length_set]) (fun i hi => ?_) hdeg
    have hi1 : (i + 1) % a.length < a.length := Nat.mod_lt _ (by omega)
    rw [osD_getD_set hi, osD_getD_set hi1]
    by_cases h1 : p = i
    · by_cases h2 : p = (i + 1) % a.length
      · left
        rw [if_pos h1]
        subst h1
        rw [← h2]
      · right
        rw [if_neg h2]
    · left
      rw [if_neg h1]

/-- The two shapes of `toNF`: no frames for a row without tags, else the rotations and then the pause moves. -/
theorem osD_toNF_cases (r : TRow n) : N.toNF r = ([], []) ∨ ∃ q₀ : ℕ,
    N.toNF r = ((List.range q₀).map (fun k => (r.1.rotate (k + 1), r.2.rotate (k + 1))) ++
        ((packMoves (r.2.rotate q₀)).scanl N.pauseMove (r.1.rotate q₀, r.2.rotate q₀)).tail,
      List.replicate q₀ true ++ List.replicate (packMoves (r.2.rotate q₀)).length false) := by
  simp only [toNF]
  split
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩

/-- Each step of `toNF` is a rotation by one slot (diagonal `B–D'`) or a pause move (diagonal `A–C`), and there is a
diagonal for every step. -/
theorem osD_toNF_struct (r : TRow n) {F : List (TRow n)} {D : List Bool} (hF : F = r :: (N.toNF r).1)
    (hD : D = (N.toNF r).2) :
    D.length + 1 = F.length ∧
    ∀ i (hi : i + 1 < F.length),
      (D.getD i false = true ∧ F[i + 1].1 = F[i].1.rotate 1) ∨
      (D.getD i false = false ∧ ∃ p, F[i + 1].1 = F[i].1.set p (F[i].1.getD ((p + 1) % F[i].1.length) N.v0)) := by
  rcases osD_toNF_cases (N := N) r with h | ⟨q₀, h⟩
  · rw [h] at hF hD
    subst hF hD
    refine ⟨rfl, fun i hi => ?_⟩
    simp at hi
  · rw [h] at hF hD
    subst hF hD
    dsimp only
    generalize packMoves (r.2.rotate q₀) = pm
    set sc := pm.scanl N.pauseMove (r.1.rotate q₀, r.2.rotate q₀) with hsc
    set R := (List.range q₀).map (fun k => (r.1.rotate (k + 1), r.2.rotate (k + 1))) with hR
    have hRl : R.length = q₀ := by simp [hR]
    have hscl : sc.length = pm.length + 1 := by simp [hsc]
    have hA : ∀ i ≤ q₀, (r :: (R ++ sc.tail))[i]? = some (r.1.rotate i, r.2.rotate i) := by
      intro i hi
      rcases i with _ | k
      · simp [List.rotate_zero]
      · rw [List.getElem?_cons_succ, List.getElem?_append_left (by omega), hR, List.getElem?_map,
          List.getElem?_range (by omega)]
        rfl
    have hB : ∀ j ≤ pm.length, (r :: (R ++ sc.tail))[q₀ + j]? = sc[j]? := by
      intro j hj
      rcases j with _ | j
      · rw [Nat.add_zero, hA q₀ le_rfl, hsc, List.getElem?_scanl_zero]
      · rw [← Nat.add_assoc, List.getElem?_cons_succ, List.getElem?_append_right (by omega), hRl,
          Nat.add_sub_cancel_left, List.getElem?_tail]
    have hlenD : (List.replicate q₀ true ++ List.replicate pm.length false).length + 1 =
        (r :: (R ++ sc.tail)).length := by
      simp only [List.length_append, List.length_replicate, List.length_cons, hRl, List.length_tail, hscl]
      omega
    refine ⟨hlenD, fun i hi => ?_⟩
    have hi' : i < q₀ + pm.length := by
      have := hi
      simp only [List.length_cons, List.length_append, hRl, List.length_tail, hscl] at this
      omega
    by_cases hiq : i < q₀
    · left
      obtain ⟨_, e1⟩ := List.getElem?_eq_some_iff.mp (hA i (by omega))
      obtain ⟨_, e2⟩ := List.getElem?_eq_some_iff.mp (hA (i + 1) (by omega))
      refine ⟨?_, ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hiq), List.getElem?_replicate,
          if_pos hiq]
        rfl
      · rw [e1, e2, List.rotate_rotate]
    · right
      obtain ⟨j, rfl⟩ : ∃ j, i = q₀ + j := ⟨i - q₀, by omega⟩
      have hj : j < pm.length := by omega
      have b1 := hB j (by omega)
      have b2 := hB (j + 1) (by omega)
      rw [← Nat.add_assoc] at b2
      rw [List.getElem?_eq_getElem (l := sc) (i := j) (by rw [hscl]; omega)] at b1
      rw [List.getElem?_eq_getElem (l := sc) (i := j + 1) (by rw [hscl]; omega)] at b2
      obtain ⟨_, e1⟩ := List.getElem?_eq_some_iff.mp b1
      obtain ⟨_, e2⟩ := List.getElem?_eq_some_iff.mp b2
      refine ⟨?_, pm[j], ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.length_replicate,
          Nat.add_sub_cancel_left, List.getElem?_replicate, if_pos hj]
        rfl
      · rw [e1, e2]
        simp only [hsc, List.getElem_succ_scanl, pauseMove]

/-- Along frames whose steps are rotations by one slot or pause moves of degenerate triangles, starting at a row,
every frame is a row, and every step is a step both forwards and backwards (backwards with diagonal `A–C`). -/
theorem osD_nf_steps {c : ℕ} (F : List (TRow n)) (D : List Bool)
    (hstruct : ∀ i (hi : i + 1 < F.length),
      (D.getD i false = true ∧ F[i + 1].1 = F[i].1.rotate 1) ∨
      (D.getD i false = false ∧ ∃ p, F[i + 1].1 = F[i].1.set p (F[i].1.getD ((p + 1) % F[i].1.length) N.v0)))
    (hdeg : ∀ i (hi : i + 1 < F.length), ∀ y ∈ N.stepTris F[i].1 F[i + 1].1 (D.getD i false), Degen y)
    (h0 : ∀ (h : 0 < F.length), N.osD_Row c F[0].1) :
    ∀ i (hi : i < F.length), N.osD_Row c F[i].1 ∧ (∀ (hi' : i + 1 < F.length),
      N.osD_Step c F[i].1 F[i + 1].1 (D.getD i false) ∧ N.osD_Step c F[i + 1].1 F[i].1 false) := by
  intro i
  induction i with
  | zero => intro hi; exact ⟨h0 hi, fun hi' => osD_transport (h0 hi) (hstruct 0 hi') (hdeg 0 hi')⟩
  | succ i ih =>
    intro hi
    have hrow : N.osD_Row c F[i + 1].1 := ((ih (by omega)).2 hi).1.1
    exact ⟨hrow, fun hi' => osD_transport hrow (hstruct (i + 1) hi') (hdeg (i + 1) hi')⟩

/-- Steps read backwards along a list of frames, all with diagonal `A–C`, form a path from its last frame to its
first. -/
theorem osD_rev_path {c : ℕ} : ∀ (a : TRow n) (G : List (TRow n)),
    (∀ i (hi : i + 1 < (a :: G).length), N.osD_Step c (a :: G)[i + 1].1 (a :: G)[i].1 false) →
    N.osD_Path c ((a :: G).getLast (List.cons_ne_nil a G)).1 ((a :: G).reverse.tail.map fun q => (q.1, false)) ∧
      osD_end ((a :: G).getLast (List.cons_ne_nil a G)).1 ((a :: G).reverse.tail.map fun q => (q.1, false)) = a.1
  | a, [], _ => by simp [osD_Path, osD_end]
  | a, b :: G, h => by
    have ih := osD_rev_path b G (fun i hi => h (i + 1) (by simp at hi ⊢; omega))
    have h0 := h 0 (by simp)
    have hrev : (a :: b :: G).reverse.tail = (b :: G).reverse.tail ++ [a] := by
      rw [List.reverse_cons, List.tail_append_of_ne_nil (by simp)]
    rw [hrev, List.map_append, osD_path_append, osD_end_append, List.getLast_cons (List.cons_ne_nil b G), ih.2]
    exact ⟨⟨ih.1, by simpa [osD_Path] using h0⟩, rfl⟩

/-- Steps along a list of frames, with their diagonals, form a path from its first frame to its last. -/
theorem osD_fwd_path {c : ℕ} : ∀ (a : TRow n) (G : List (TRow n)) (D : List Bool),
    D.length = G.length →
    (∀ i (hi : i + 1 < (a :: G).length), N.osD_Step c (a :: G)[i].1 (a :: G)[i + 1].1 (D.getD i false)) →
    N.osD_Path c a.1 ((G.zip D).map fun rd => (rd.1.1, rd.2)) ∧
      osD_end a.1 ((G.zip D).map fun rd => (rd.1.1, rd.2)) = ((a :: G).getLast (List.cons_ne_nil a G)).1
  | a, [], D, _, _ => by simp [osD_Path, osD_end]
  | a, b :: G, [], hD, _ => by simp at hD
  | a, b :: G, d :: D, hD, h => by
    have ih := osD_fwd_path b G D (by simpa using hD)
      (fun i hi => by simpa using h (i + 1) (by simp at hi ⊢; omega))
    have h0 := h 0 (by simp)
    simp only [List.zip_cons_cons, List.map_cons, osD_Path, osD_end_cons,
      List.getLast_cons (List.cons_ne_nil b G)]
    exact ⟨⟨by simpa using h0, ih.1⟩, ih.2⟩

theorem osD_getLast_cons (r : TRow n) (l : List (TRow n)) :
    (r :: l).getLast (List.cons_ne_nil r l) = l.getLast?.getD r := by
  have h1 := List.getLast?_eq_some_getLast (List.cons_ne_nil r l)
  rw [List.getLast?_cons] at h1
  exact (Option.some.inj h1).symm

/-- The transport of a row `r` by `toNF`, run forwards, is a path from `r` to the last frame. -/
theorem osD_toNF_fwd {c : ℕ} (r : TRow n) (hr : N.osD_Row c r.1)
    (hdeg : ∀ (i : ℕ) (hi : i + 1 < (r :: (N.toNF r).1).length),
      ∀ y ∈ N.stepTris (r :: (N.toNF r).1)[i].1 (r :: (N.toNF r).1)[i + 1].1 ((N.toNF r).2.getD i false), Degen y) :
    N.osD_Path c r.1 (((N.toNF r).1.zip (N.toNF r).2).map fun rd => (rd.1.1, rd.2)) ∧
      osD_end r.1 (((N.toNF r).1.zip (N.toNF r).2).map fun rd => (rd.1.1, rd.2)) =
        ((N.toNF r).1.getLast?.getD r).1 := by
  obtain ⟨hlen, hstruct⟩ := osD_toNF_struct (N := N) r rfl rfl
  have hsteps := osD_nf_steps (c := c) _ _ hstruct hdeg (fun _ => hr)
  rw [← osD_getLast_cons]
  exact osD_fwd_path r _ _ (by simp only [List.length_cons] at hlen; omega)
    (fun i hi => ((hsteps i (by omega)).2 hi).1)

/-- The transport of a row `r` by `toNF`, run backwards with diagonals `A–C`, is a path from the last frame to `r`. -/
theorem osD_toNF_back {c : ℕ} (r : TRow n) (hr : N.osD_Row c r.1)
    (hdeg : ∀ (i : ℕ) (hi : i + 1 < (r :: (N.toNF r).1).length),
      ∀ y ∈ N.stepTris (r :: (N.toNF r).1)[i].1 (r :: (N.toNF r).1)[i + 1].1 ((N.toNF r).2.getD i false), Degen y) :
    N.osD_Path c ((N.toNF r).1.getLast?.getD r).1
      ((if (N.toNF r).1.isEmpty then [] else (N.toNF r).1.dropLast.reverse ++ [r]).map fun q => (q.1, false)) ∧
      osD_end ((N.toNF r).1.getLast?.getD r).1
        ((if (N.toNF r).1.isEmpty then [] else (N.toNF r).1.dropLast.reverse ++ [r]).map fun q => (q.1, false)) =
        r.1 := by
  obtain ⟨-, hstruct⟩ := osD_toNF_struct (N := N) r rfl rfl
  have hsteps := osD_nf_steps (c := c) _ _ hstruct hdeg (fun _ => hr)
  have hback : (if (N.toNF r).1.isEmpty then [] else (N.toNF r).1.dropLast.reverse ++ [r]) =
      (r :: (N.toNF r).1).reverse.tail := by
    split_ifs with he
    · rw [List.isEmpty_iff.mp he]
      rfl
    · have hne : (N.toNF r).1 ≠ [] := fun h => he (List.isEmpty_iff.mpr h)
      conv_rhs => rw [List.reverse_cons, ← List.dropLast_concat_getLast hne, List.reverse_append]
      rfl
  rw [hback, ← osD_getLast_cons]
  exact osD_rev_path r _ (fun i hi => ((hsteps i (by omega)).2 hi).2)

/-- Two lists of `c` slots whose square at each slot has its corners `A, B, C` in one face and `A, C, D` in one face:
the first is a row, and the step to the second with diagonal `A–C` is a step. -/
theorem osD_step_faces {c : ℕ} {r r' : List (Fin n)} (hl : r.length = c) (hl' : r'.length = c)
    (hface : ∀ q < c, (∃ f ∈ N.faces, r.getD q N.v0 ∈ f.verts ∧ r.getD ((q + 1) % c) N.v0 ∈ f.verts ∧
        r'.getD ((q + 1) % c) N.v0 ∈ f.verts) ∧
      ∃ f ∈ N.faces, r.getD q N.v0 ∈ f.verts ∧ r'.getD ((q + 1) % c) N.v0 ∈ f.verts ∧ r'.getD q N.v0 ∈ f.verts) :
    N.osD_Row c r ∧ N.osD_Step c r r' false := by
  refine ⟨⟨hl, fun q hq => ?_⟩, ⟨hl', fun q hq => ?_⟩, fun q hq => ?_, fun t ht => ?_⟩
  · obtain ⟨⟨f, hf, hA, hB, -⟩, -⟩ := hface q hq
    exact osD_near_face hf hA hB
  · obtain ⟨-, ⟨f, hf, -, hC, hD⟩⟩ := hface q hq
    exact osD_near_face hf hD hC
  · obtain ⟨-, ⟨f, hf, hA, -, hD⟩⟩ := hface q hq
    exact osD_near_face hf hA hD
  · obtain ⟨q, hq, ht⟩ := osD_mem_stepTris.mp ht
    rw [hl] at hq ht
    obtain ⟨⟨f₁, hf₁, hA, hB, hC⟩, ⟨f₂, hf₂, hA', hC', hD⟩⟩ := hface q hq
    simp only [squareTriangles, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact osD_span_face hf₁ hA hB hC
    · exact osD_span_face hf₂ hA' hC' hD

/-- The letters of any word on a good ring at a position and at the next lie in the ring face of that position. -/
theorem osD_letters_face {X : Finset (Fin n)} (hX : N.Good X) {i : ℕ} (hi : i < (N.ring X).length) :
    ∃ f ∈ N.faces, ∀ Z : Finset (Fin n × Fin n), (N.ringWord X Z).getD i N.v0 ∈ f.verts ∧
      (N.ringWord X Z).getD ((i + 1) % (N.ring X).length) N.v0 ∈ f.verts := by
  obtain ⟨u, w, z, hR, -, -, hF, h1, h2, -, hR'⟩ := N.osD_pos hX hi
  have hv := osD_verts_rot (Tri.eq_rot (N.distinct _ hF) h1 h2)
  refine ⟨N.faceOf u w, hF, fun Z => ⟨?_, ?_⟩⟩
  · rw [N.osD_word Z hR, hv]
    split_ifs <;> simp
  · by_cases hz : z ∈ X
    · rw [if_pos hz] at hR'
      rw [N.osD_word Z hR', hv]
      split_ifs <;> simp
    · rw [if_neg hz] at hR'
      rw [N.osD_word Z hR', hv]
      split_ifs <;> simp

/-- Selected columns of a good ring, each next one equal to the current one or reading in both words as the column
after the current one: the selected letters of the first word form a row, and the step to those of the second word
is a step. -/
theorem osD_sel_faces {X : Finset (Fin n)} (hX : N.Good X) {Z Z' : Finset (Fin n × Fin n)} {c : ℕ} {s : List ℕ}
    (hs : s.length = c) (hsm : ∀ q < c, s.getD q 0 < (N.ring X).length)
    (hnext : ∀ q < c, s.getD ((q + 1) % c) 0 = s.getD q 0 ∨
      ((N.ringWord X Z).getD (s.getD ((q + 1) % c) 0) N.v0 =
          (N.ringWord X Z).getD ((s.getD q 0 + 1) % (N.ring X).length) N.v0 ∧
        (N.ringWord X Z').getD (s.getD ((q + 1) % c) 0) N.v0 =
          (N.ringWord X Z').getD ((s.getD q 0 + 1) % (N.ring X).length) N.v0)) :
    N.osD_Row c (s.map fun i => (N.ringWord X Z).getD i N.v0) ∧
      N.osD_Step c (s.map fun i => (N.ringWord X Z).getD i N.v0) (s.map fun i => (N.ringWord X Z').getD i N.v0)
        false := by
  refine osD_step_faces (by rw [List.length_map, hs]) (by rw [List.length_map, hs]) fun q hq => ?_
  have hq1 : (q + 1) % c < c := Nat.mod_lt _ (by omega)
  have hq' : q < s.length := by rw [hs]; exact hq
  have hq1' : (q + 1) % c < s.length := by rw [hs]; exact hq1
  rw [osD_getD_map hq' N.v0, osD_getD_map hq' N.v0, osD_getD_map hq1' N.v0, osD_getD_map hq1' N.v0]
  obtain ⟨f, hf, hfv⟩ := osD_letters_face hX (hsm q hq)
  have hB : (N.ringWord X Z).getD (s.getD ((q + 1) % c) 0) N.v0 ∈ f.verts ∧
      (N.ringWord X Z').getD (s.getD ((q + 1) % c) 0) N.v0 ∈ f.verts := by
    rcases hnext q hq with h | ⟨h1, h2⟩
    · rw [h]
      exact ⟨(hfv Z).1, (hfv Z').1⟩
    · rw [h1, h2]
      exact ⟨(hfv Z).2, (hfv Z').2⟩
  exact ⟨⟨f, hf, (hfv Z).1, hB.1, hB.2⟩, ⟨f, hf, (hfv Z).1, hB.2, (hfv Z').1⟩⟩

/-- When the columns `K` where either word moves number at most `c`, the letters on `K` (its first column repeated to
fill `c` slots) of the first word form a row, and the step to those of the second word is a step. -/
theorem osD_K_rows {X : Finset (Fin n)} (hX : N.Good X) {Z Z' : Finset (Fin n × Fin n)} {c : ℕ} {K : List ℕ}
    (hKdef : K = (List.range (N.ringWord X Z).length).filter fun i =>
      decide (i ∈ moveCols (N.ringWord X Z) ∨ i ∈ moveCols (N.ringWord X Z')))
    (hp1 : 1 ≤ K.length) (hpc : K.length ≤ c) :
    N.osD_Row c ((List.replicate (c - K.length + 1) (K.headD 0) ++ K.tail).map
        fun i => (N.ringWord X Z).getD i N.v0) ∧
      N.osD_Step c ((List.replicate (c - K.length + 1) (K.headD 0) ++ K.tail).map
          fun i => (N.ringWord X Z).getD i N.v0)
        ((List.replicate (c - K.length + 1) (K.headD 0) ++ K.tail).map fun i => (N.ringWord X Z').getD i N.v0)
        false := by
  have hl : (N.ringWord X Z').length = (N.ringWord X Z).length := by rw [N.osD_word_len, N.osD_word_len]
  have hmL : (N.ringWord X Z).length = (N.ring X).length := N.osD_word_len X Z
  set s := List.replicate (c - K.length + 1) (K.headD 0) ++ K.tail with hs
  have hslen : s.length = c := by
    simp only [hs, List.length_append, List.length_replicate, List.length_tail]
    omega
  have hsget : ∀ q < c, s.getD q 0 = K.getD (q + K.length - c) 0 := by
    intro q hq
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hs]
    by_cases hq' : q < c - K.length + 1
    · rw [List.getElem?_append_left (by simpa using hq'), List.getElem?_replicate, if_pos hq',
        show q + K.length - c = 0 by omega, Option.getD_some, List.headD_eq_head?_getD, List.head?_eq_getElem?]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_tail]
      simp only [List.length_replicate]
      congr 2
      omega
  have hKsorted : K.Pairwise (· < ·) := hKdef ▸ List.pairwise_lt_range.filter _
  have hKmem : ∀ i, i ∈ K ↔ i < (N.ringWord X Z).length ∧
      (i ∈ moveCols (N.ringWord X Z) ∨ i ∈ moveCols (N.ringWord X Z')) := by
    intro i
    rw [hKdef]
    simp
  have hKm : ∀ i ∈ K, i < (N.ringWord X Z).length := fun i hi => ((hKmem i).mp hi).1
  have hstab₀ : ∀ i < (N.ringWord X Z).length, i ∉ K →
      (N.ringWord X Z).getD i N.v0 = (N.ringWord X Z).getD ((i + 1) % (N.ringWord X Z).length) N.v0 := by
    intro i hi hK
    by_contra hne
    exact hK ((hKmem i).mpr ⟨hi, Or.inl (osD_mem_moveCols.mpr ⟨hi, hne⟩)⟩)
  have hstab₁ : ∀ i < (N.ringWord X Z').length, i ∉ K →
      (N.ringWord X Z').getD i N.v0 = (N.ringWord X Z').getD ((i + 1) % (N.ringWord X Z').length) N.v0 := by
    intro i hi hK
    by_contra hne
    exact hK ((hKmem i).mpr ⟨by omega, Or.inr (osD_mem_moveCols.mpr ⟨hi, hne⟩)⟩)
  have harc₀ := fun t (ht : t < K.length) => osD_arc hKsorted hKm hstab₀ ht
  have harc₁ := fun t (ht : t < K.length) => osD_arc hKsorted (by rw [hl]; exact hKm) hstab₁ ht
  refine osD_sel_faces hX hslen (fun q hq => ?_) (fun q hq => ?_)
  · rw [hsget q hq, ← hmL, osD_getD (show q + K.length - c < K.length by omega) 0]
    exact hKm _ (List.getElem_mem _)
  · by_cases hqc : q + 1 < c - K.length + 1
    · left
      rw [Nat.mod_eq_of_lt (show q + 1 < c by omega), hsget (q + 1) (by omega), hsget q hq,
        show q + 1 + K.length - c = 0 by omega, show q + K.length - c = 0 by omega]
    · right
      obtain ⟨t, rfl⟩ : ∃ t, q = c - K.length + t := ⟨q - (c - K.length), by omega⟩
      have ht : t < K.length := by omega
      have hnx : s.getD ((c - K.length + t + 1) % c) 0 = K.getD ((t + 1) % K.length) 0 := by
        rcases Nat.lt_or_ge (t + 1) K.length with h1 | h1
        · rw [Nat.mod_eq_of_lt (by omega), hsget _ (by omega), Nat.mod_eq_of_lt h1]
          congr 1
          omega
        · rw [show c - K.length + t + 1 = c by omega, Nat.mod_self, show t + 1 = K.length by omega, Nat.mod_self,
            hsget 0 (by omega), show 0 + K.length - c = 0 by omega]
      rw [hnx, hsget _ hq, show c - K.length + t + K.length - c = t by omega, ← hmL]
      exact ⟨harc₀ t ht, by rw [harc₁ t ht, hl]⟩

/-- When a word moves at exactly `c` columns, its letters at its move columns form a row, and the step from them to
the same row is a step. -/
theorem osD_mc_rows {X : Finset (Fin n)} (hX : N.Good X) {Z : Finset (Fin n × Fin n)} {c : ℕ}
    (hlen : (moveCols (N.ringWord X Z)).length = c) {r' : List (Fin n)}
    (hr' : (moveCols (N.ringWord X Z)).map (fun i => (N.ringWord X Z).getD i N.v0) = r') :
    N.osD_Row c ((moveCols (N.ringWord X Z)).map fun i => (N.ringWord X Z).getD i N.v0) ∧
      N.osD_Step c ((moveCols (N.ringWord X Z)).map fun i => (N.ringWord X Z).getD i N.v0) r' false := by
  subst hr'
  have hmL : (N.ringWord X Z).length = (N.ring X).length := N.osD_word_len X Z
  have hsorted : (moveCols (N.ringWord X Z)).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hKm : ∀ i ∈ moveCols (N.ringWord X Z), i < (N.ringWord X Z).length :=
    fun i hi => ((osD_mem_moveCols (d := N.v0)).mp hi).1
  have hstab : ∀ i < (N.ringWord X Z).length, i ∉ moveCols (N.ringWord X Z) →
      (N.ringWord X Z).getD i N.v0 = (N.ringWord X Z).getD ((i + 1) % (N.ringWord X Z).length) N.v0 := by
    intro i hi hK
    by_contra hne
    exact hK (osD_mem_moveCols.mpr ⟨hi, hne⟩)
  refine osD_sel_faces (Z' := Z) hX hlen (fun q hq => ?_) (fun q hq => Or.inr ?_)
  · rw [← hmL, osD_getD (show q < (moveCols (N.ringWord X Z)).length by omega) 0]
    exact hKm _ (List.getElem_mem _)
  · have harc := osD_arc hsorted hKm hstab (show q < (moveCols (N.ringWord X Z)).length by omega)
    rw [hlen, hmL] at harc
    exact ⟨harc, harc⟩

/-- In the relabel case of a flip at `j`, the columns where either word moves are the move columns of the first word
and at most one more. -/
theorem osD_relabel_len {W₀ W₁ : List (Fin n)} (hl : W₁.length = W₀.length) (hm : 2 ≤ W₀.length) {j : ℕ}
    (hj : j < W₀.length) (hagree : ∀ i < W₀.length, i ≠ j → W₁.getD i N.v0 = W₀.getD i N.v0)
    (hdiff : W₀.getD j N.v0 ≠ W₁.getD j N.v0)
    (hcase : (W₀.getD ((j + W₀.length - 1) % W₀.length) N.v0 = W₀.getD j N.v0 ∧
        W₀.getD ((j + 1) % W₀.length) N.v0 = W₁.getD j N.v0) ∨
      (W₀.getD ((j + W₀.length - 1) % W₀.length) N.v0 = W₁.getD j N.v0 ∧
        W₀.getD ((j + 1) % W₀.length) N.v0 = W₀.getD j N.v0)) :
    ((List.range W₀.length).filter fun i => decide (i ∈ moveCols W₀ ∨ i ∈ moveCols W₁)).length ≤
      (moveCols W₀).length + 1 := by
  obtain ⟨hjm, hjmj, hjmn⟩ := osD_jm hm hj
  have hloc : ∀ i < W₀.length, i ≠ (j + W₀.length - 1) % W₀.length → i ≠ j →
      (i ∈ moveCols W₁ ↔ i ∈ moveCols W₀) := by
    intro i hi h1 h2
    exact osD_move_local hl hagree hi h2 fun h => h1 (osD_succ_inj hi hjm (h.trans hjmn.symm))
  obtain ⟨e, he⟩ : ∃ e, ∀ i < W₀.length, i ∈ moveCols W₀ ∨ i ∈ moveCols W₁ → i = e ∨ i ∈ moveCols W₀ := by
    rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine ⟨(j + W₀.length - 1) % W₀.length, fun i hi hK => ?_⟩
      by_cases e1 : i = (j + W₀.length - 1) % W₀.length
      · exact Or.inl e1
      right
      by_cases e2 : i = j
      · rw [e2]
        exact (osD_mem_moveCols (d := N.v0)).mpr ⟨hj, by rw [hb]; exact hdiff⟩
      rcases hK with h | h
      · exact h
      · exact (hloc i hi e1 e2).mp h
    · refine ⟨j, fun i hi hK => ?_⟩
      by_cases e2 : i = j
      · exact Or.inl e2
      right
      by_cases e1 : i = (j + W₀.length - 1) % W₀.length
      · rw [e1]
        exact (osD_mem_moveCols (d := N.v0)).mpr ⟨hjm, by rw [hjmn, ha]; exact fun h => hdiff h.symm⟩
      rcases hK with h | h
      · exact h
      · exact (hloc i hi e1 e2).mp h
  have hnd : ((List.range W₀.length).filter fun i => decide (i ∈ moveCols W₀ ∨ i ∈ moveCols W₁)).Nodup :=
    List.nodup_range.filter _
  have hsub : ((List.range W₀.length).filter fun i => decide (i ∈ moveCols W₀ ∨ i ∈ moveCols W₁)) ⊆
      e :: moveCols W₀ := by
    intro i hi
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
    rcases he i hi.1 hi.2 with h | h
    · rw [h]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ h
  have := (List.subperm_of_subset hnd hsub).length_le
  simpa using this

/-- The strip rows of a flip at `j` on a good ring, between words each moving at most `c` times: the first is a row,
and the step to the second is a step. -/
theorem osD_flip_rows {X : Finset (Fin n)} (hX : N.Good X) {Z Z' : Finset (Fin n × Fin n)} {j c : ℕ}
    (hj : j < (N.ring X).length)
    (hagree : ∀ i < (N.ringWord X Z).length, i ≠ j → (N.ringWord X Z').getD i N.v0 = (N.ringWord X Z).getD i N.v0)
    (hdiff : (N.ringWord X Z).getD j N.v0 ≠ (N.ringWord X Z').getD j N.v0)
    (hc₀ : (moveCols (N.ringWord X Z)).length ≤ c) (hc₁ : (moveCols (N.ringWord X Z')).length ≤ c) :
    N.osD_Row c (N.selRow (N.ringWord X Z) (N.ringFaces X) (flipSel (N.ringWord X Z) (N.ringWord X Z') j c).1).1 ∧
      N.osD_Step c (N.selRow (N.ringWord X Z) (N.ringFaces X) (flipSel (N.ringWord X Z) (N.ringWord X Z') j c).1).1
        (N.selRow (N.ringWord X Z') (N.ringFaces X) (flipSel (N.ringWord X Z) (N.ringWord X Z') j c).2).1 false := by
  have hl : (N.ringWord X Z').length = (N.ringWord X Z).length := by rw [N.osD_word_len, N.osD_word_len]
  have hm : 2 ≤ (N.ringWord X Z).length := by
    rw [N.osD_word_len]
    exact N.osD_two_le hX hj
  have hj' : j < (N.ringWord X Z).length := by
    rw [N.osD_word_len]
    exact hj
  simp only [selRow]
  by_cases hK : ((List.range (N.ringWord X Z).length).filter fun i =>
      decide (i ∈ moveCols (N.ringWord X Z) ∨ i ∈ moveCols (N.ringWord X Z'))).length ≤ c
  · simp only [flipSel, hK, ↓reduceIte]
    refine osD_K_rows hX rfl ?_ hK
    apply List.length_pos_of_mem (a := j)
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hj', osD_flip_j hl hm hj' hagree hdiff⟩
  · simp only [flipSel, hK, ↓reduceIte]
    rw [not_le] at hK
    have hcase := osD_relabel_cases hl hm hj' hagree hdiff hc₀ hc₁ hK
    have hlen : (moveCols (N.ringWord X Z)).length = c := by
      have := osD_relabel_len hl hm hj' hagree hdiff hcase
      omega
    exact osD_mc_rows hX hlen (osD_relabel_rows hm hj' hagree hdiff hcase)

/-- On the tube, from a column `a` whose face has one vertex inside to the column after next, the corners `A, B, C`
of the square lie in one face, and so do `A, C, D`. -/
theorem osD_tube_corners {X : Finset (Fin n)} (hX : N.Good X) {x : Finset (Fin n × Fin n)}
    (hdis : Disjoint x (N.ringSet X)) {a : ℕ} (ha : a < (N.ring X).length)
    (hI : a ∉ moveCols (N.ringWord X x)) (hO : (a + 1) % (N.ring X).length ∈ moveCols (N.ringWord X x)) :
    (∃ f ∈ N.faces, (N.ringWord X x).getD a N.v0 ∈ f.verts ∧
      (N.ringWord X x).getD (((a + 1) % (N.ring X).length + 1) % (N.ring X).length) N.v0 ∈ f.verts ∧
      (N.ringWord X (x ∪ N.ringSet X)).getD (((a + 1) % (N.ring X).length + 1) % (N.ring X).length) N.v0 ∈
        f.verts) ∧
    ∃ f ∈ N.faces, (N.ringWord X x).getD a N.v0 ∈ f.verts ∧
      (N.ringWord X (x ∪ N.ringSet X)).getD (((a + 1) % (N.ring X).length + 1) % (N.ring X).length) N.v0 ∈
        f.verts ∧
      (N.ringWord X (x ∪ N.ringSet X)).getD a N.v0 ∈ f.verts := by
  have ha1 : (a + 1) % (N.ring X).length < (N.ring X).length := Nat.mod_lt _ (by omega)
  obtain ⟨xa, ya, za, hR, -, -, hF, h1, h2, h3, hR'⟩ := N.osD_pos hX ha
  obtain ⟨x1, y1, z1, hR1, -, -, hF1, h1', h2', -, hR1'⟩ := N.osD_pos hX ha1
  have hza : za ∉ X := by
    intro hz
    rw [if_pos hz] at hR'
    apply hI
    rw [osD_mem_moveCols (d := N.v0), N.osD_word_len, N.osD_out_word hdis hR, N.osD_out_word hdis hR']
    exact ⟨ha, (Tri.ne_of_mem_dirEdges (N.distinct _ hF) h3).symm⟩
  rw [if_neg hza, hR1] at hR'
  obtain ⟨rfl, rfl⟩ : x1 = xa ∧ y1 = za := by
    have e := Option.some.inj hR'
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  have hz1 : z1 ∈ X := by
    by_contra hz
    rw [if_neg hz] at hR1'
    rw [osD_mem_moveCols (d := N.v0), N.osD_word_len, N.osD_out_word hdis hR1, N.osD_out_word hdis hR1'] at hO
    exact hO.2 rfl
  rw [if_pos hz1] at hR1'
  have hv := osD_verts_rot (Tri.eq_rot (N.distinct _ hF) h1 h2)
  have hv1 := osD_verts_rot (Tri.eq_rot (N.distinct _ hF1) h1' h2')
  rw [N.osD_out_word hdis hR, N.osD_out_word hdis hR1', N.osD_in_word hR1', N.osD_in_word hR]
  exact ⟨⟨_, hF1, by simp [hv1], by simp [hv1], by simp [hv1]⟩, ⟨_, hF, by simp [hv], by simp [hv], by simp [hv]⟩⟩

/-- On an alternating ring of `2c` edges, the tube's columns are `i₀ + 2q`, each with its face one vertex inside and
the next face two. -/
theorem osD_tube_sel {X : Finset (Fin n)} (hX : N.Good X) {x : Finset (Fin n × Fin n)}
    (hdis : Disjoint x (N.ringSet X)) {c : ℕ} (hcpos : 0 < c) (hm : (N.ring X).length = 2 * c)
    (halt : ∀ i < (N.ring X).length,
      (i ∈ moveCols (N.ringWord X x) ↔ (i + 1) % (N.ring X).length ∉ moveCols (N.ringWord X x))) :
    ∃ i₀, tubeSel X (N.ringFaces X) c = (List.range c).map (fun q => (i₀ + 2 * q) % (N.ring X).length) ∧
      (∀ q, (i₀ + 2 * q) % (N.ring X).length ∉ moveCols (N.ringWord X x)) ∧
      ∀ q, ((i₀ + 2 * q) % (N.ring X).length + 1) % (N.ring X).length ∈ moveCols (N.ringWord X x) := by
  have hm2 : 2 ≤ (N.ring X).length := by omega
  obtain ⟨x0, y0, z0, hR0, hx0, hy0, hF0, h10, h20, h30, hR0'⟩ := N.osD_pos hX (i := 0) (by omega)
  have hne : N.ringFaces X ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [ringFaces, List.length_map, List.length_nil] at this
    omega
  obtain ⟨g, G', hG⟩ := List.exists_cons_of_ne_nil hne
  have hg : g = N.faceOf x0 y0 := by
    have h0 := N.osD_face hR0
    rw [hG] at h0
    exact h0
  have hlen : G'.length + 1 = (N.ring X).length := by
    have := congrArg List.length hG
    simp only [ringFaces, List.length_map, List.length_cons] at this
    omega
  obtain ⟨i₀, hi₀def⟩ : ∃ i₀, i₀ = if ([g.1, g.2.1, g.2.2].filter (· ∈ X)).length = 1 then 0 else 1 := ⟨_, rfl⟩
  have hsel : tubeSel X (N.ringFaces X) c = (List.range c).map fun q => (i₀ + 2 * q) % (N.ring X).length := by
    rw [hG, osD_tubeSel_cons, hlen, hi₀def]
  have hcount : ([g.1, g.2.1, g.2.2].filter (· ∈ X)).length = if z0 ∈ X then 2 else 1 := by
    rw [hg]
    rcases Tri.eq_rot (N.distinct _ hF0) h10 h20 with h | h | h <;> rw [h] <;> by_cases hz : z0 ∈ X <;>
      simp [hx0, hy0, hz]
  have hmv0 : 0 ∈ moveCols (N.ringWord X x) ↔ z0 ∈ X := by
    rw [osD_mem_moveCols (d := N.v0), N.osD_word_len, N.osD_out_word hdis hR0]
    by_cases hz : z0 ∈ X
    · rw [if_pos hz] at hR0'
      rw [N.osD_out_word hdis hR0']
      exact ⟨fun _ => hz, fun _ => ⟨by omega, (Tri.ne_of_mem_dirEdges (N.distinct _ hF0) h30).symm⟩⟩
    · rw [if_neg hz] at hR0'
      rw [N.osD_out_word hdis hR0']
      exact ⟨fun h => absurd rfl h.2, fun h => absurd h hz⟩
  have hi₀I : i₀ ∉ moveCols (N.ringWord X x) := by
    rw [hi₀def, hcount]
    by_cases hz : z0 ∈ X
    · rw [if_pos hz, if_neg (show ¬((2 : ℕ) = 1) by decide)]
      have := (halt 0 (by omega)).mp (hmv0.mpr hz)
      rwa [Nat.zero_add, Nat.mod_eq_of_lt (show 1 < (N.ring X).length by omega)] at this
    · rw [if_neg hz, if_pos rfl]
      exact fun h => hz (hmv0.mp h)
  have hi₀2 : i₀ < 2 := by
    rw [hi₀def]
    split_ifs <;> omega
  have hI : ∀ q, (i₀ + 2 * q) % (N.ring X).length ∉ moveCols (N.ringWord X x) := by
    intro q
    induction q with
    | zero => rwa [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt (show i₀ < (N.ring X).length by omega)]
    | succ q ih =>
      have ha : (i₀ + 2 * q) % (N.ring X).length < (N.ring X).length := Nat.mod_lt _ (by omega)
      have h1 : ((i₀ + 2 * q) % (N.ring X).length + 1) % (N.ring X).length ∈ moveCols (N.ringWord X x) := by
        by_contra h
        exact ih ((halt _ ha).mpr h)
      have h2 := (halt _ (Nat.mod_lt _ (by omega))).mp h1
      rwa [osD_mod2] at h2
  have hO : ∀ q, ((i₀ + 2 * q) % (N.ring X).length + 1) % (N.ring X).length ∈ moveCols (N.ringWord X x) := by
    intro q
    by_contra h
    exact hI q ((halt _ (Nat.mod_lt _ (by omega))).mpr h)
  exact ⟨i₀, hsel, hI, hO⟩

/-- The strip rows of the tube on an alternating ring of `2c` edges: the first is a row, and the step to the second
is a step. -/
theorem osD_tube_rows {X : Finset (Fin n)} (hX : N.Good X) {x : Finset (Fin n × Fin n)}
    (hdis : Disjoint x (N.ringSet X)) {c : ℕ} (hcpos : 0 < c) (hm : (N.ring X).length = 2 * c)
    (halt : ∀ i < (N.ring X).length,
      (i ∈ moveCols (N.ringWord X x) ↔ (i + 1) % (N.ring X).length ∉ moveCols (N.ringWord X x))) :
    N.osD_Row c ((tubeSel X (N.ringFaces X) c).map fun i => (N.ringWord X x).getD i N.v0) ∧
      N.osD_Step c ((tubeSel X (N.ringFaces X) c).map fun i => (N.ringWord X x).getD i N.v0)
        ((tubeSel X (N.ringFaces X) c).map fun i => (N.ringWord X (x ∪ N.ringSet X)).getD i N.v0) false := by
  obtain ⟨i₀, hsel, hI, hO⟩ := osD_tube_sel hX hdis hcpos hm halt
  rw [hsel]
  refine osD_step_faces (by simp) (by simp) fun q hq => ?_
  have ha : (i₀ + 2 * q) % (N.ring X).length < (N.ring X).length := Nat.mod_lt _ (by omega)
  have hq' : q < ((List.range c).map fun q => (i₀ + 2 * q) % (N.ring X).length).length := by simpa using hq
  have hq1 : (q + 1) % c < ((List.range c).map fun q => (i₀ + 2 * q) % (N.ring X).length).length := by
    simpa using Nat.mod_lt (q + 1) hcpos
  rw [osD_getD_map hq', osD_getD_map hq', osD_getD_map hq1, osD_getD_map hq1, osD_getD_range_map _ hq,
    osD_getD_range_map _ (Nat.mod_lt _ hcpos), hm, osD_tube_idx hq, ← hm]
  exact osD_tube_corners hX hdis ha (hI q) (hO q)

/-- Along any list of states with the properties of a chain, the strip rows of the step at a state other than the
last: the first is a row, and the step to the second is a step. -/
theorem osD_strip_rows {σ : Order n} {c k : ℕ} (hcpos : 0 < c) (hX : N.Good (σ.X (k + 1)))
    {z : Finset (Fin n × Fin n)} {xs : List (Finset (Fin n × Fin n))}
    (hlast : xs.getLast? = some z) (hall : ∀ y ∈ xs, N.Between σ k y ∧ N.energy σ y ≤ c)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < xs.length),
      (∃ j, N.chainStep σ (σ.X (k + 1)) c xs[i] z = .flip j ∧ N.ringU (σ.X (k + 1)) j ∉ xs[i] ∧
          xs[i + 1] = insert (N.ringU (σ.X (k + 1)) j) xs[i]) ∨
      (N.chainStep σ (σ.X (k + 1)) c xs[i] z = .tube ∧ Disjoint xs[i] (N.ringSet (σ.X (k + 1))) ∧
          xs[i + 1] = xs[i] ∪ N.ringSet (σ.X (k + 1)) ∧ N.energy σ xs[i] = c ∧
          (N.ring (σ.X (k + 1))).length = 2 * c))
    {x : Finset (Fin n × Fin n)} (hx : x ∈ xs.dropLast) :
    N.osD_Row c (N.stripRows (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x z)).1.1 ∧
      N.osD_Step c (N.stripRows (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x z)).1.1
        (N.stripRows (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x z)).2.1 false := by
  obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
  rw [List.getElem_dropLast] at hxi
  rw [List.length_dropLast] at hi
  have hi1 : i + 1 < xs.length := by omega
  have hmono : ∀ (j : ℕ) (hj : j + 1 < xs.length), xs[j] ⊆ xs[j + 1] := by
    intro j hj
    rcases hstep j hj with ⟨u, -, -, he⟩ | ⟨-, -, he, -⟩
    · rw [he]
      exact Finset.subset_insert _ _
    · rw [he]
      exact Finset.subset_union_left
  have hsubz := osD_chain_sub hmono hlast hi1
  have hxmem : xs[i] ∈ xs := List.getElem_mem _
  have hx1mem : xs[i + 1] ∈ xs := List.getElem_mem _
  have hcases := hstep i hi1
  rw [hxi] at hxmem hcases
  have hBx := (hall x hxmem).1
  rcases hcases with ⟨j, hst, hu, hnext⟩ | ⟨hst, hdis, hnext, hcE, hm⟩
  · rw [hst]
    rw [hnext] at hx1mem
    have hBx' := (hall _ hx1mem).1
    have hj := N.osD_flip_lt hst
    obtain ⟨hagree, hdiff⟩ := N.osD_flip_word hX hj hu
    have hc₀ : (moveCols (N.ringWord (σ.X (k + 1)) x)).length ≤ c := by
      rw [moves_eq_energy N hX hBx]
      exact (hall x hxmem).2
    have hc₁ : (moveCols (N.ringWord (σ.X (k + 1)) (insert (N.ringU (σ.X (k + 1)) j) x))).length ≤ c := by
      rw [moves_eq_energy N hX hBx']
      exact (hall _ hx1mem).2
    exact osD_flip_rows hX hj hagree hdiff hc₀ hc₁
  · rw [hst]
    rw [hnext] at hx1mem hsubz
    have hBx' := (hall _ hx1mem).1
    have hbig : ∀ l < (N.ring (σ.X (k + 1))).length,
        c < N.energy σ (insert (N.ringU (σ.X (k + 1)) l) x) := by
      intro l hl
      refine N.osD_tube_big hst hl (hsubz (Finset.mem_union_right _ (N.osD_ringU_mem hl))) ?_
      exact fun h' => Finset.disjoint_left.mp hdis h' (N.osD_ringU_mem hl)
    have halt := fun l (hl : l < (N.ring (σ.X (k + 1))).length) =>
      N.osD_tube_alt hX hBx hBx' hdis hcE hm hbig hl
    exact osD_tube_rows hX hdis hcpos hm halt

theorem osD_end_nil (a : List (Fin n)) : osD_end a [] = a := rfl

theorem osD_getD_rep {α : Type*} {x y : α} {i m : ℕ} (h : i < m) : (List.replicate m x).getD i y = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt h]
  rfl

/-- The block of frames of one chain step runs from the normal form of the state to that of the next state, when
the strip rows form a step and their transports end at the normal forms through degenerate steps. -/
theorem osD_block {c : ℕ} (X : Finset (Fin n)) (x : Finset (Fin n × Fin n)) (st : ChainStep)
    (hR : N.osD_Row c (N.stripRows X c x st).1.1 ∧
      N.osD_Step c (N.stripRows X c x st).1.1 (N.stripRows X c x st).2.1 false)
    (h1 : (N.toNF (N.stripRows X c x st).1).1.getLast?.getD (N.stripRows X c x st).1 =
      N.nfRow (N.ringWord X x) (N.ringFaces X) c)
    (h2 : (N.toNF (N.stripRows X c x st).2).1.getLast?.getD (N.stripRows X c x st).2 =
      N.nfRow (N.ringWord X (N.applyStep X x st)) (N.ringFaces X) c)
    (h3 : ∀ r ∈ [(N.stripRows X c x st).1, (N.stripRows X c x st).2],
      ∀ (i : ℕ) (hi : i + 1 < (r :: (N.toNF r).1).length),
        ∀ y ∈ N.stepTris (r :: (N.toNF r).1)[i].1 (r :: (N.toNF r).1)[i + 1].1 ((N.toNF r).2.getD i false),
          Degen y) :
    N.osD_Path c (N.nfRow (N.ringWord X x) (N.ringFaces X) c).1
        ((N.stepFrames X c x st).map fun fb => (fb.1.row, fb.2)) ∧
      osD_end (N.nfRow (N.ringWord X x) (N.ringFaces X) c).1
          ((N.stepFrames X c x st).map fun fb => (fb.1.row, fb.2)) =
        (N.nfRow (N.ringWord X (N.applyStep X x st)) (N.ringFaces X) c).1 := by
  have hmap : (N.stepFrames X c x st).map (fun fb => (fb.1.row, fb.2)) =
      ((if (N.toNF (N.stripRows X c x st).1).1.isEmpty then []
          else (N.toNF (N.stripRows X c x st).1).1.dropLast.reverse ++ [(N.stripRows X c x st).1]).map
          fun q => (q.1, false)) ++ [((N.stripRows X c x st).2.1, false)] ++
        (((N.toNF (N.stripRows X c x st).2).1.zip (N.toNF (N.stripRows X c x st).2).2).map
          fun rd => (rd.1.1, rd.2)) := by
    simp only [stepFrames, List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def]
  rw [hmap, ← h1, ← h2]
  obtain ⟨pb, eb⟩ := osD_toNF_back _ hR.1 (h3 _ List.mem_cons_self)
  obtain ⟨pf, ef⟩ := osD_toNF_fwd _ hR.2.1 (h3 _ (by simp))
  simp only [osD_path_append, osD_end_append, eb, osD_end_cons, osD_end_nil, osD_Path, and_true]
  exact ⟨⟨⟨pb, hR.2⟩, pf⟩, ef⟩

/-- The blocks of frames along any list of states with the properties of a chain run from the normal form of its
first state to that of its last, when the transports of each step end at the normal forms through degenerate
steps. -/
theorem osD_chain_gen {σ : Order n} {c k : ℕ} (hcpos : 0 < c) (hX : N.Good (σ.X (k + 1)))
    {a z : Finset (Fin n × Fin n)} {xs : List (Finset (Fin n × Fin n))} (hhead : xs.head? = some a)
    (hlast : xs.getLast? = some z) (hall : ∀ y ∈ xs, N.Between σ k y ∧ N.energy σ y ≤ c)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < xs.length),
      (∃ j, N.chainStep σ (σ.X (k + 1)) c xs[i] z = .flip j ∧ N.ringU (σ.X (k + 1)) j ∉ xs[i] ∧
          xs[i + 1] = insert (N.ringU (σ.X (k + 1)) j) xs[i]) ∨
      (N.chainStep σ (σ.X (k + 1)) c xs[i] z = .tube ∧ Disjoint xs[i] (N.ringSet (σ.X (k + 1))) ∧
          xs[i + 1] = xs[i] ∪ N.ringSet (σ.X (k + 1)) ∧ N.energy σ xs[i] = c ∧
          (N.ring (σ.X (k + 1))).length = 2 * c))
    (hnf : ∀ x ∈ xs.dropLast,
      let st := N.chainStep σ (σ.X (k + 1)) c x z
      let rr := N.stripRows (σ.X (k + 1)) c x st
      (N.toNF rr.1).1.getLast?.getD rr.1 = N.nfRow (N.ringWord (σ.X (k + 1)) x) (N.ringFaces (σ.X (k + 1))) c ∧
        (N.toNF rr.2).1.getLast?.getD rr.2 =
          N.nfRow (N.ringWord (σ.X (k + 1)) (N.applyStep (σ.X (k + 1)) x st)) (N.ringFaces (σ.X (k + 1))) c ∧
        ∀ r ∈ [rr.1, rr.2], ∀ (i : ℕ) (hi : i + 1 < (r :: (N.toNF r).1).length),
          ∀ y ∈ N.stepTris (r :: (N.toNF r).1)[i].1 (r :: (N.toNF r).1)[i + 1].1 ((N.toNF r).2.getD i false),
            Degen y) :
    N.osD_Path c (N.nfRow (N.ringWord (σ.X (k + 1)) a) (N.ringFaces (σ.X (k + 1))) c).1
        (xs.dropLast.flatMap fun x =>
          (N.stepFrames (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x z)).map fun fb => (fb.1.row, fb.2)) ∧
      osD_end (N.nfRow (N.ringWord (σ.X (k + 1)) a) (N.ringFaces (σ.X (k + 1))) c).1
          (xs.dropLast.flatMap fun x =>
            (N.stepFrames (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x z)).map fun fb => (fb.1.row, fb.2)) =
        (N.nfRow (N.ringWord (σ.X (k + 1)) z) (N.ringFaces (σ.X (k + 1))) c).1 := by
  obtain ⟨rest, rfl⟩ := List.head?_eq_some_iff.mp hhead
  have hgl : (a :: rest).getLast (List.cons_ne_nil a rest) = z := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a rest)] at hlast
    exact Option.some.inj hlast
  have key := osD_path_chain (N := N) (c := c)
    (fun x => (N.nfRow (N.ringWord (σ.X (k + 1)) x) (N.ringFaces (σ.X (k + 1))) c).1)
    (fun x => (N.stepFrames (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x z)).map fun fb => (fb.1.row, fb.2))
    a rest
  rw [hgl] at key
  apply key
  intro i hi
  have hi' : i < (a :: rest).dropLast.length := by
    rw [List.length_dropLast]
    exact Nat.lt_sub_of_add_lt hi
  have hx : (a :: rest)[i] ∈ (a :: rest).dropLast := by
    rw [← List.getElem_dropLast hi']
    exact List.getElem_mem _
  obtain ⟨n1, n2, n3⟩ := hnf _ hx
  have hb := osD_block _ _ _ (osD_strip_rows hcpos hX hlast hall hstep hx) n1 n2 n3
  have happ : N.applyStep (σ.X (k + 1)) (a :: rest)[i] (N.chainStep σ (σ.X (k + 1)) c (a :: rest)[i] z) =
      (a :: rest)[i + 1] := by
    rcases hstep i hi with ⟨j, hst, -, hnx⟩ | ⟨hst, -, hnx, -, -⟩ <;> rw [hst, hnx] <;> rfl
  rw [happ] at hb
  exact hb

/-- The frames of chain `k` run from the normal form of `A_k` to that of `A_{k+1}`, on the ring of `σ.X (k + 1)`. -/
theorem osD_chain_path {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) (hcpos : 0 < c) {k : ℕ} (hk : k + 2 ≤ n) :
    N.osD_Path c (N.nfRow (N.ringWord (σ.X (k + 1)) (N.boxMin σ k)) (N.ringFaces (σ.X (k + 1))) c).1
        (((N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k)
          (N.boxMin σ (k + 1))).dropLast.flatMap fun x =>
          N.stepFrames (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1)))).map
          fun fb => (fb.1.row, fb.2)) ∧
      osD_end (N.nfRow (N.ringWord (σ.X (k + 1)) (N.boxMin σ k)) (N.ringFaces (σ.X (k + 1))) c).1
          (((N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k)
            (N.boxMin σ (k + 1))).dropLast.flatMap fun x =>
            N.stepFrames (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1)))).map
            fun fb => (fb.1.row, fb.2)) =
        (N.nfRow (N.ringWord (σ.X (k + 1)) (N.boxMin σ (k + 1))) (N.ringFaces (σ.X (k + 1))) c).1 := by
  have hX : N.Good (σ.X (k + 1)) := h.1 (k + 1) (by omega) (by omega)
  obtain ⟨hhead, hlast, hall, hstep⟩ := N.chain_spec h hk
  rw [List.map_flatMap]
  exact osD_chain_gen hcpos hX hhead hlast hall hstep fun x hx => N.toNF_spec h hk hx

/-- The frames of the movie run from its first frame to the normal form of `A_{n-1}` on the ring of
`σ.X (n - 1)`. -/
theorem osD_movie_path {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) (hcpos : 0 < c) (hn : 2 ≤ n) :
    N.osD_Path c (N.movieFrames σ c).1.row ((N.movieFrames σ c).2.map fun fb => (fb.1.row, fb.2)) ∧
      osD_end (N.movieFrames σ c).1.row ((N.movieFrames σ c).2.map fun fb => (fb.1.row, fb.2)) =
        (N.nfRow (N.ringWord (σ.X (n - 1)) (N.boxMin σ (n - 1))) (N.ringFaces (σ.X (n - 1))) c).1 := by
  have key := osD_path_range (N := N) (c := c)
    (fun k => (N.nfRow (N.ringWord (σ.X (k + 1)) (N.boxMin σ k)) (N.ringFaces (σ.X (k + 1))) c).1)
    (fun k => (N.nfRow (N.ringWord (σ.X (k + 1)) (N.boxMin σ (k + 1))) (N.ringFaces (σ.X (k + 1))) c).1)
    (fun k => ((N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k)
          (N.boxMin σ (k + 1))).dropLast.flatMap fun x =>
          N.stepFrames (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1)))).map
          fun fb => (fb.1.row, fb.2))
    (n - 1) (fun k hk => osD_chain_path h hcpos (k := k) (by omega))
    (fun k hk => congrArg Prod.fst (N.passage_common h (k := k + 1) (by omega) (by omega)))
  have hmov : (N.movieFrames σ c).2.map (fun fb => (fb.1.row, fb.2)) =
      (List.range (n - 1)).flatMap fun k =>
        ((N.chainStates σ (σ.X (k + 1)) c (N.ring (σ.X (k + 1))).length (N.boxMin σ k)
          (N.boxMin σ (k + 1))).dropLast.flatMap fun x =>
          N.stepFrames (σ.X (k + 1)) c x (N.chainStep σ (σ.X (k + 1)) c x (N.boxMin σ (k + 1)))).map
          fun fb => (fb.1.row, fb.2) := by
    simp only [movieFrames, List.map_flatMap]
  have hstart : (N.movieFrames σ c).1.row =
      (N.nfRow (N.ringWord (σ.X (0 + 1)) (N.boxMin σ 0)) (N.ringFaces (σ.X (0 + 1))) c).1 := by
    rw [N.boxMin_zero]
    rfl
  rw [hmov, hstart]
  refine ⟨key.1, ?_⟩
  rw [key.2, if_neg (by omega)]
  exact congrArg (fun m => (N.nfRow (N.ringWord (σ.X m) (N.boxMin σ m)) (N.ringFaces (σ.X m)) c).1)
    (show n - 1 - 1 + 1 = n - 1 by omega)

/-- The normal form of a word without moves holds its first letter in every slot. -/
theorem osD_nf_rep {W : List (Fin n)} (G : List (Tri n)) (c : ℕ)
    (hW : ∀ i < W.length, ∀ i' < W.length, W.getD i N.v0 = W.getD i' N.v0) :
    (N.nfRow W G c).1 = List.replicate c (W.headD N.v0) := by
  have hmv : moveCols W = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro i hi
    obtain ⟨hil, hne⟩ := (osD_mem_moveCols (d := N.v0)).mp hi
    exact hne (hW i hil _ (Nat.mod_lt _ (by omega)))
  simp only [nfRow, hmv, List.argmin_nil]

/-- On the ring of the first vertex, every letter of the word of the empty state is the first vertex. -/
theorem osD_word_first {σ : Order n} (hX : N.Good (σ.X 1)) :
    ∀ i < (N.ringWord (σ.X 1) ∅).length, ∀ i' < (N.ringWord (σ.X 1) ∅).length,
      (N.ringWord (σ.X 1) ∅).getD i N.v0 = (N.ringWord (σ.X 1) ∅).getD i' N.v0 := by
  have key : ∀ i < (N.ringWord (σ.X 1) ∅).length, σ.rk ((N.ringWord (σ.X 1) ∅).getD i N.v0) = 0 := by
    intro i hi
    rw [N.osD_word_len] at hi
    obtain ⟨u, w, z, hR, hu, -⟩ := N.osD_pos hX hi
    rw [N.osD_word ∅ hR, if_neg (Finset.notMem_empty _)]
    have := σ.mem_X.mp hu
    omega
  intro i hi i' hi'
  exact σ.rk_inj.mp ((key i hi).trans (key i' hi').symm)

/-- On the ring of all vertices but the last, every letter of the word of the state of all edges is the last
vertex. -/
theorem osD_word_last {σ : Order n} (hX : N.Good (σ.X (n - 1))) :
    ∀ i < (N.ringWord (σ.X (n - 1)) N.uedges.toFinset).length,
      ∀ i' < (N.ringWord (σ.X (n - 1)) N.uedges.toFinset).length,
        (N.ringWord (σ.X (n - 1)) N.uedges.toFinset).getD i N.v0 =
          (N.ringWord (σ.X (n - 1)) N.uedges.toFinset).getD i' N.v0 := by
  have key : ∀ i < (N.ringWord (σ.X (n - 1)) N.uedges.toFinset).length,
      σ.rk ((N.ringWord (σ.X (n - 1)) N.uedges.toFinset).getD i N.v0) = n - 1 := by
    intro i hi
    rw [N.osD_word_len] at hi
    obtain ⟨u, w, z, hR, -, hw, hF, h1, -⟩ := N.osD_pos hX hi
    rw [N.osD_word _ hR,
      if_pos (List.mem_toFinset.mpr (N.upair_mem_uedges (List.mem_flatMap.mpr ⟨_, hF, h1⟩)))]
    have h1' := σ.rk_lt w
    have h2' : ¬ σ.rk w < n - 1 := fun h => hw (σ.mem_X.mpr h)
    omega
  intro i hi i' hi'
  exact σ.rk_inj.mp ((key i hi).trans (key i' hi').symm)

theorem osD_row_rep (c : ℕ) (v : Fin n) : N.osD_Row c (List.replicate c v) := by
  refine ⟨by simp, fun i hi => ?_⟩
  rw [osD_getD_rep hi, osD_getD_rep (Nat.mod_lt _ (by omega))]
  exact Or.inl rfl

theorem osD_getD_row (l : List (Frame n)) (t : ℕ) :
    (l.getD t ⟨[], [], ∅, ∅⟩).row = (l.map Frame.row).getD t [] := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[t]? <;> rfl

/-- The rows of the edge sweep of the movie are the rows of its frames. -/
theorem osD_sweep_row (σ : Order n) (c : ℕ) (t : Fin ((N.orderSweep σ c).T + 1)) (i : Fin c) :
    (N.orderSweep σ c).row t i =
      (((N.movieFrames σ c).1.row :: ((N.movieFrames σ c).2.map fun fb => (fb.1.row, fb.2)).map Prod.fst).getD t
        []).getD i N.v0 := by
  have e : ((N.movieFrames σ c).1.row :: ((N.movieFrames σ c).2.map fun fb => (fb.1.row, fb.2)).map Prod.fst) =
      (N.frameList σ c).map Frame.row := by
    simp only [frameList, List.map_cons, List.map_map, Function.comp_def]
  rw [e, ← osD_getD_row]
  rfl

/-- The diagonals of the edge sweep of the movie are those of its steps. -/
theorem osD_sweep_diag (σ : Order n) (c : ℕ) (t : Fin (N.orderSweep σ c).T) (i : Fin c) :
    (N.orderSweep σ c).diag t i = (((N.movieFrames σ c).2.map fun fb => (fb.1.row, fb.2)).getD t ([], false)).2 := by
  show ((N.movieFrames σ c).2.getD t (⟨[], [], ∅, ∅⟩, false)).2 = _
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (N.movieFrames σ c).2[(t : ℕ)]? <;> rfl

/-- An edge sweep whose rows are those of a path from a constant row to a constant row, with the diagonals of its
steps, is a valid family. -/
theorem osD_valid_of_path {c : ℕ} (S : EdgeSweep N c) (a : List (Fin n)) (L : List (List (Fin n) × Bool))
    (hT : S.T = L.length)
    (hrow : ∀ t i, S.row t i = ((a :: L.map Prod.fst).getD t []).getD i N.v0)
    (hdiag : ∀ t i, S.diag t i = (L.getD t ([], false)).2)
    (ha : N.osD_Row c a) (hp : N.osD_Path c a L)
    (h0 : ∀ i j : Fin c, a.getD i N.v0 = a.getD j N.v0)
    (hl : ∀ i j : Fin c, (osD_end a L).getD i N.v0 = (osD_end a L).getD j N.v0) :
    S.ValidFamily := by
  have hstep := osD_path_idx hp
  have hR1 : ∀ t (ht : t < L.length), (a :: L.map Prod.fst).getD (t + 1) [] = L[t].1 := by
    intro t ht
    rw [List.getD_cons_succ, osD_getD (by simpa using ht), List.getElem_map]
  have hrowR : ∀ t ≤ L.length, N.osD_Row c ((a :: L.map Prod.fst).getD t []) := by
    intro t ht
    rcases t with _ | t
    · exact ha
    · rw [hR1 t (by omega)]
      exact (hstep t (by omega)).1
  refine ⟨fun t i => ?_, fun i j => ?_, fun i j => ?_, fun t i => ?_, fun x hx => ?_⟩
  · rw [hrow, hrow]
    have ht := t.isLt
    exact (hrowR t (by omega)).2 i i.isLt
  · rw [hrow, hrow]
    exact h0 i j
  · rw [hrow, hrow]
    have e : (a :: L.map Prod.fst).getD (Fin.last S.T) [] = osD_end a L := by
      rw [osD_end_getD, Fin.val_last, hT]
    rw [e]
    exact hl i j
  · rw [hrow, hrow]
    have ht := t.isLt
    rw [Fin.val_castSucc, Fin.val_succ, hR1 t (by omega)]
    exact (hstep t (by omega)).2.1 i i.isLt
  · simp only [EdgeSweep.triangles, List.mem_flatMap, List.mem_finRange, true_and] at hx
    obtain ⟨t, i, hx⟩ := hx
    have ht : (t : ℕ) < L.length := by
      have := t.isLt
      omega
    simp only [EdgeSweep.square, hrow, hdiag, Fin.val_castSucc, Fin.val_succ] at hx
    rw [hR1 t ht, osD_getD ht] at hx
    have hlen : ((a :: L.map Prod.fst).getD t []).length = c := (hrowR t (by omega)).1
    apply (hstep t ht).2.2
    rw [osD_mem_stepTris]
    refine ⟨i, by rw [hlen]; exact i.isLt, ?_⟩
    rw [hlen]
    exact hx

/-- C11: the movie is a valid family: rows are rows, the ends are constant, slots move along edges, triangles
span. -/
theorem orderSweep_validFamily {σ : Order n} {c : ℕ} (h : N.GoodAt σ c) : (N.orderSweep σ c).ValidFamily := by
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · subst hc0
    refine ⟨fun t i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun t i => i.elim0, ?_⟩
    intro x hx
    simp [EdgeSweep.triangles] at hx
  have hn : 2 ≤ n := by
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ N.faces_ne_nil
    have hd := (N.distinct f hf).1
    have h1 := f.1.isLt
    have h2 := f.2.1.isLt
    have hne : f.1.val ≠ f.2.1.val := fun e => hd (Fin.ext e)
    omega
  have hX1 : N.Good (σ.X 1) := h.1 1 le_rfl (by omega)
  have hXl : N.Good (σ.X (n - 1)) := h.1 (n - 1) (by omega) (by omega)
  obtain ⟨hp, hend⟩ := osD_movie_path h hcpos hn
  have hstart : (N.movieFrames σ c).1.row = List.replicate c ((N.ringWord (σ.X 1) ∅).headD N.v0) :=
    osD_nf_rep (N.ringFaces (σ.X 1)) c (osD_word_first hX1)
  have hlast : (N.nfRow (N.ringWord (σ.X (n - 1)) (N.boxMin σ (n - 1))) (N.ringFaces (σ.X (n - 1))) c).1 =
      List.replicate c ((N.ringWord (σ.X (n - 1)) (N.boxMin σ (n - 1))).headD N.v0) := by
    rw [N.boxMin_last]
    exact osD_nf_rep _ c (osD_word_last hXl)
  have ha : N.osD_Row c (N.movieFrames σ c).1.row := by
    rw [hstart]
    exact osD_row_rep c _
  have hT : (N.orderSweep σ c).T = ((N.movieFrames σ c).2.map fun fb => (fb.1.row, fb.2)).length := by
    simp [orderSweep]
  refine osD_valid_of_path (N.orderSweep σ c) _ _ hT (osD_sweep_row σ c) (osD_sweep_diag σ c) ha hp
    (fun i j => ?_) (fun i j => ?_)
  · rw [hstart, osD_getD_rep i.isLt, osD_getD_rep j.isLt]
  · rw [hend, hlast, osD_getD_rep i.isLt, osD_getD_rep j.isLt]

end Net

end Chambers
