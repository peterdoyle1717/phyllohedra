import Chambers.Seq.PC.Peak

/-!
# Peak compression, part 6: from a face-once sequential sweepout to a fold-free sweepout by edge loops
(§b.11 of the written proof)
-/

namespace Chambers.PC

variable {n : ℕ} {N : Net n} {c : ℕ}

variable (N) in
/-- `SP N L w w' xs`: elementary moves (`SeqStep`) from `w` to `w'`, every walk of it (both ends included) a closed
walk (`IsWalk`) of list length at most `L`, recording the triangles `xs` in order. `refl` is one walk and no move;
`cons` puts one move in front. -/
inductive SP (L : ℕ) : List (Fin n) → List (Fin n) → List (Tri n) → Prop
  | refl (w : List (Fin n)) (hw : N.IsWalk w) (hl : w.length ≤ L) : SP L w w []
  | cons (w w' w'' : List (Fin n)) (xs ys : List (Tri n)) (hw : N.IsWalk w) (hl : w.length ≤ L)
      (h : SeqStep N w w' xs) (p : SP L w' w'' ys) : SP L w w'' (xs ++ ys)

theorem SP.head_spec {L : ℕ} {w w' : List (Fin n)} {xs : List (Tri n)} (h : SP N L w w' xs) :
    N.IsWalk w ∧ w.length ≤ L := by
  cases h with
  | refl _ hw hl => exact ⟨hw, hl⟩
  | cons _ _ _ _ _ hw hl _ _ => exact ⟨hw, hl⟩

theorem SP.last_spec {L : ℕ} {w w' : List (Fin n)} {xs : List (Tri n)} (h : SP N L w w' xs) :
    N.IsWalk w' ∧ w'.length ≤ L := by
  induction h with
  | refl _ hw hl => exact ⟨hw, hl⟩
  | cons _ _ _ _ _ _ _ _ _ ih => exact ih

/-- The moves of a movie, as an `SP`. -/
theorem sp_of_movie {L : ℕ} (m : ℕ) : ∀ (walk : Fin (m + 1) → List (Fin n)) (occ : Fin m → List (Tri n)),
    (∀ t, N.IsWalk (walk t) ∧ (walk t).length ≤ L) →
    (∀ t : Fin m, SeqStep N (walk t.castSucc) (walk t.succ) (occ t)) →
    SP N L (walk 0) (walk (Fin.last m)) ((List.finRange m).flatMap occ) := by
  induction m with
  | zero =>
    intro walk occ hw _
    exact .refl _ (hw 0).1 (hw 0).2
  | succ m ih =>
    intro walk occ hw hs
    have h := ih (fun t => walk t.succ) (fun t => occ t.succ) (fun t => hw t.succ) (fun t => by
      have := hs t.succ
      rwa [← Fin.succ_castSucc] at this)
    have e : (List.finRange (m + 1)).flatMap occ = occ 0 ++ (List.finRange m).flatMap fun t => occ t.succ := by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    rw [e]
    refine .cons _ _ _ _ _ (hw 0).1 (hw 0).2 (hs 0) ?_
    simpa [Fin.succ_last] using h

/-- Rotation by `k` of a lazy closed walk of length `2` to `c`: grid steps with degenerate triangles only. -/
theorem rot_pathN {l : List (Fin n)} (hl : CycNear N l) (h2 : 2 ≤ l.length) (hc : l.length ≤ c) (k : ℕ) :
    ∃ xs, GPath N (padRow N c l) (padRow N c (l.rotate k)) xs ∧ Equiv N xs [] := by
  induction k with
  | zero => exact ⟨[], by rw [List.rotate_zero]; exact .refl _ (isRow_padRow hl (by omega) hc), Equiv.refl _⟩
  | succ k ih =>
    obtain ⟨xs, hp, he⟩ := ih
    obtain ⟨h, he'⟩ := rot_pad (c := c) (cycNear_rotate hl k) (by simpa using h2) (by simpa using hc)
    rw [List.rotate_rotate] at h he'
    exact ⟨_, hp.trans (GPath.single h), by simpa using he.append he'⟩

theorem Agree.of_equiv_right {xs ys ys' : List (Tri n)} (h : Agree N xs ys) (h' : Equiv N ys ys') : Agree N xs ys' :=
  h.trans h'.agree

theorem equiv_degen_cons {x : Tri n} (hx : x.1 = x.2.1 ∨ x.2.1 = x.2.2 ∨ x.2.2 = x.1) (ys : List (Tri n)) :
    Equiv N (x :: ys) ys := by
  have := (equiv_nil_of_degen (N := N) (xs := [x]) (by simpa using hx)).append (Equiv.refl ys)
  simpa using this

theorem spans_face {u w v : Fin n} (hf : ∃ f ∈ N.faces, faceMatch (u, w, v) f ≠ 0) : N.Spans u w v :=
  Or.inr (Or.inr (Or.inr hf))

theorem near01 {u v : Fin n} {p : List (Fin n)} (h : CycNear N (u :: v :: p)) : N.Near u v := by
  have := h 0; rwa [ix_cons_zero, zero_add, ix_one] at this

/-- The main induction. Part 1: between two walks of length at most `c`, grid steps of `c` slots with the counts of
the moves. Part 2: from a walk of length `c + 1`, a rotation of `a₀ x a₁ …` reached by inserting `x`, the same from
`a₀ a₁ …`, counting the insertion too. -/
theorem sp_grid (hc : 2 ≤ c) {w w'' : List (Fin n)} {ys : List (Tri n)} (h : SP N (c + 1) w w'' ys) :
    (w.length ≤ c → w''.length ≤ c → ∃ xs, GPath N (padRow N c w) (padRow N c w'') xs ∧ Agree N xs ys) ∧
    (∀ (a0 x a1 : Fin n) (r0 : List (Fin n)) (k : ℕ), (a0 :: x :: a1 :: r0).length = c + 1 →
      CycNear N (a0 :: x :: a1 :: r0) → N.Spans a0 a1 x → w = (a0 :: x :: a1 :: r0).rotate k →
      w''.length ≤ c →
      ∃ xs, GPath N (padRow N c (a0 :: a1 :: r0)) (padRow N c w'') xs ∧ Agree N xs ((a0, a1, x) :: ys)) := by
  induction h with
  | refl w hw hl =>
    refine ⟨fun h1 _ => ⟨[], .refl _ (isRow_padRow (cycNear_of_isWalk hw) ?_ h1), Agree.refl _⟩, ?_⟩
    · rcases hw with h | ⟨h, -⟩ <;> omega
    · intro a0 x a1 r0 k hlen _ _ hk h1
      rw [hk, List.length_rotate, hlen] at h1
      omega
  | cons w w' w'' xs ys hw hl hs p ih =>
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨hw', hl'⟩ := p.head_spec
    have cw := cycNear_of_isWalk hw
    have cw' := cycNear_of_isWalk hw'
    refine ⟨fun h1 h2 => ?_, fun a0 x a1 r0 k hlen hM hins hk h2 => ?_⟩
    · -- Part 1
      cases hs with
      | rotate w w' k hk =>
        subst hk
        obtain ⟨zs, hz, hza⟩ := ih1 (by simpa using h1) h2
        by_cases hw1 : w.length = 1
        · obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hw1
          simp only [List.rotate_singleton] at hz
          exact ⟨zs, hz, by simpa using hza⟩
        · have h2' : 2 ≤ w.length := by rcases hw with h | ⟨h, -⟩ <;> omega
          obtain ⟨xs, hp, he⟩ := rot_pathN (c := c) cw h2' h1 k
          exact ⟨_, hp.trans hz, by simpa using he.agree.append hza⟩
      | spikePt u v =>
        obtain ⟨zs, hz, hza⟩ := ih1 (by simp; omega) h2
        obtain ⟨h, he⟩ := spikePt_pad hc (near01 cw') (fun _ => false)
        exact ⟨_, (GPath.single h).trans hz, by simpa using he.agree.append hza⟩
      | unspikePt u v =>
        obtain ⟨zs, hz, hza⟩ := ih1 (by simp; omega) h2
        obtain ⟨h, he⟩ := unspikePt_pad hc (near01 cw) (fun _ => false)
        exact ⟨_, (GPath.single h).trans hz, by simpa using he.agree.append hza⟩
      | spike u v q hq =>
        obtain ⟨p0, q', rfl⟩ := List.exists_cons_of_ne_nil hq
        have hup : N.Near u p0 := near01 cw
        have huv : N.Near u v := near01 cw'
        -- first step: `u p₀ …` to `u u p₀ …`
        have hs1 : N.Spans u p0 u := Or.inr (Or.inr (Or.inl ⟨rfl, hup⟩))
        have hs2 : N.Spans u u v := Or.inl ⟨rfl, huv⟩
        have cmid := cycNear_ins cw hs1
        by_cases hlen : (u :: v :: u :: p0 :: q').length ≤ c
        · obtain ⟨g1, e1⟩ := ins_pad (c := c) cw (by simp at hlen ⊢; omega) hs1
          obtain ⟨g2, e2⟩ := ins_pad (c := c) cmid (by simp at hlen ⊢; omega) hs2
          obtain ⟨zs, hz, hza⟩ := ih1 hlen h2
          refine ⟨_, (GPath.single g1).trans ((GPath.single g2).trans hz), ?_⟩
          have := e1.agree.append (e2.agree.append hza)
          refine this.of_equiv_right ?_
          refine ((equiv_degen_cons (by simp) _).trans (equiv_degen_cons (by simp) _)).trans ?_
          simpa using Equiv.refl (N := N) ys
        · have hlen' : (u :: v :: u :: p0 :: q').length = c + 1 := by omega
          obtain ⟨g1, e1⟩ := ins_pad (c := c) cw (by simp at hlen' ⊢; omega) hs1
          obtain ⟨zs, hz, hza⟩ := ih2 u v u (p0 :: q') 0 hlen' cw' hs2 (by simp) h2
          refine ⟨_, (GPath.single g1).trans hz, ?_⟩
          have := e1.agree.append hza
          refine this.of_equiv_right ?_
          refine ((equiv_degen_cons (by simp) _).trans (equiv_degen_cons (by simp) _)).trans ?_
          simpa using Equiv.refl (N := N) ys
      | unspike u v q hq =>
        obtain ⟨p0, q', rfl⟩ := List.exists_cons_of_ne_nil hq
        have huv : N.Near u v := near01 cw
        have hs1 : N.Spans u v u := Or.inr (Or.inr (Or.inl ⟨rfl, huv⟩))
        have cmid : CycNear N (u :: u :: p0 :: q') := cycNear_del cw (near_refl _)
        have hup : N.Near u p0 := near01 cw'
        have hs2 : N.Spans u u p0 := Or.inl ⟨rfl, hup⟩
        obtain ⟨g1, e1⟩ := del_pad (c := c) cw h1 hs1
        obtain ⟨g2, e2⟩ := del_pad (c := c) cmid (by simp at h1 ⊢; omega) hs2
        obtain ⟨zs, hz, hza⟩ := ih1 (by simp at h1 ⊢; omega) h2
        refine ⟨_, (GPath.single g1).trans ((GPath.single g2).trans hz), ?_⟩
        have := e1.agree.append (e2.agree.append hza)
        refine this.of_equiv_right ?_
        refine ((equiv_degen_cons (by simp) _).trans (equiv_degen_cons (by simp) _)).trans ?_
        simpa using Equiv.refl (N := N) ys
      | ins u v w0 q hf =>
        by_cases hlen : (u :: v :: w0 :: q).length ≤ c
        · obtain ⟨g1, e1⟩ := ins_pad (c := c) cw (by simp at hlen ⊢; omega) (spans_face hf)
          obtain ⟨zs, hz, hza⟩ := ih1 hlen h2
          exact ⟨_, (GPath.single g1).trans hz, e1.agree.append hza⟩
        · have hlen' : (u :: v :: w0 :: q).length = c + 1 := by omega
          obtain ⟨zs, hz, hza⟩ := ih2 u v w0 q 0 hlen' cw' (spans_face hf) (by simp) h2
          exact ⟨zs, hz, by simpa using hza⟩
      | del u v w0 q hf =>
        obtain ⟨g1, e1⟩ := del_pad (c := c) cw h1 (spans_face hf)
        obtain ⟨zs, hz, hza⟩ := ih1 (by simp at h1 ⊢; omega) h2
        exact ⟨_, (GPath.single g1).trans hz, e1.agree.append hza⟩
    · -- Part 2
      have hwl : w.length = c + 1 := by rw [hk, List.length_rotate, hlen]
      cases hs with
      | rotate w w' k2 hk2 =>
        subst hk2
        obtain ⟨zs, hz, hza⟩ := ih2 a0 x a1 r0 (k + k2) hlen hM hins (by rw [hk, List.rotate_rotate]) h2
        exact ⟨zs, hz, by simpa using hza⟩
      | spikePt u v => simp at hwl; omega
      | unspikePt u v => simp at hwl; omega
      | spike u v q hq => simp at hwl hl'; omega
      | ins u v w0 q hf => simp at hwl hl'; omega
      | del u v w0 q hf =>
        obtain ⟨gs, g, ge⟩ := peak_join hc hlen hM hins k hk.symm (spans_face hf)
        obtain ⟨zs, hz, hza⟩ := ih1 (by simp at hwl ⊢; omega) h2
        refine ⟨_, g.trans hz, ?_⟩
        have := ge.append hza
        simpa using this
      | unspike u v q hq =>
        obtain ⟨p0, q', rfl⟩ := List.exists_cons_of_ne_nil hq
        have huv : N.Near u v := near01 cw
        have hs1 : N.Spans u v u := Or.inr (Or.inr (Or.inl ⟨rfl, huv⟩))
        obtain ⟨gs, g, ge⟩ := peak_join hc hlen hM hins k hk.symm hs1
        have cmid : CycNear N (u :: u :: p0 :: q') := cycNear_del cw (near_refl _)
        have hs2 : N.Spans u u p0 := Or.inl ⟨rfl, near01 cw'⟩
        obtain ⟨g2, e2⟩ := del_pad (c := c) cmid (by simp at hwl ⊢; omega) hs2
        obtain ⟨zs, hz, hza⟩ := ih1 (by simp at hwl ⊢; omega) h2
        refine ⟨_, g.trans ((GPath.single g2).trans hz), ?_⟩
        have := ge.append (e2.agree.append hza)
        refine this.of_equiv_right ?_
        have e3 : Equiv N ([(a0, a1, x), (u, v, u)] ++ ([(u, u, p0)] ++ ys)) ([(a0, a1, x)] ++ ys) := by
          have := (Equiv.refl (N := N) [(a0, a1, x)]).append
            ((equiv_degen_cons (N := N) (x := (u, v, u)) (by simp) _).trans
              (equiv_degen_cons (N := N) (x := (u, u, p0)) (by simp) ys))
          simpa using this
        simpa using e3

/-- A list of triangles covering a face of the net zero times counts zero on it. -/
theorem sgn_eq_zero_of_cov {f : Tri n} {xs : List (Tri n)} (h : cov f xs = 0) : sgn f xs = 0 := by
  rw [cov, List.length_eq_zero_iff, List.filter_eq_nil_iff] at h
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  simpa using h x hx

theorem padRow_single (u : Fin n) (i : Fin c) : padRow N c [u] i = u := by
  simp [padRow, ix]

end Chambers.PC

namespace Chambers

variable {n : ℕ}

open PC in
/-- Peak compression (§b.11): a face-once sequential sweepout of width `L` gives a fold-free sweepout by edge loops of
length `L - 1`. -/
theorem peakCompression (N : Net n) : PeakCompression N := by
  intro Q hQ
  have h3 := SeqMovie.three_le_width Q hQ.1
  set c := Q.width - 1 with hcdef
  have hc : 2 ≤ c := by omega
  have hlen : ∀ t, N.IsWalk (Q.walk t) ∧ (Q.walk t).length ≤ c + 1 := by
    intro t
    refine ⟨hQ.1.1.1 t, ?_⟩
    have := Q.walkLen_le_width t
    unfold walkLen at this
    split_ifs at this with h1 <;> omega
  have hsp : SP N (c + 1) (Q.walk 0) (Q.walk (Fin.last Q.m)) Q.triangles :=
    sp_of_movie Q.m Q.walk Q.occ hlen hQ.1.1.2.2.2
  have h0 := hQ.1.1.2.1
  have hl := hQ.1.1.2.2.1
  obtain ⟨xs, hg, ha⟩ := (sp_grid hc hsp).1 (by omega) (by omega)
  obtain ⟨S, hS0, hSl, hrow, hnear, hspan, htri⟩ := hg.exists_sweep
  obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp h0
  obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp hl
  have hV : S.ValidFamily := by
    refine ⟨hrow, fun i j => ?_, fun i j => ?_, hnear, hspan⟩
    · rw [hS0, hu, padRow_single, padRow_single]
    · rw [hSl, hv, padRow_single, padRow_single]
  have hsgn : ∀ f ∈ N.faces, S.signedCount f = Q.signedCount f := fun f hf => by
    have := (ha f hf).1
    simp only [sgn] at this
    rw [EdgeSweep.signedCount, htri, this]
    rfl
  have hD : S.DegreeOne := by
    rcases hQ.1.2 with h | h
    · exact Or.inl fun f hf => (hsgn f hf).trans (h f hf)
    · exact Or.inr fun f hf => (hsgn f hf).trans (h f hf)
  refine ⟨S, ⟨hV, hD⟩, fun f hf => ?_⟩
  have hle : S.coverCount f ≤ 1 := by
    have := (ha f hf).2
    simp only [cov] at this
    rw [EdgeSweep.coverCount, htri]
    exact this.trans (hQ.2 f hf).le
  have hne : S.coverCount f ≠ 0 := by
    intro h0'
    have hz : sgn f xs = 0 := sgn_eq_zero_of_cov (by rw [cov, ← htri]; exact h0')
    have hs := hsgn f hf
    rw [EdgeSweep.signedCount, htri] at hs
    rcases hD with h | h
    · have := h f hf; rw [EdgeSweep.signedCount, htri] at this; simp only [sgn] at hz; rw [hz] at this
      exact absurd this (by decide)
    · have := h f hf; rw [EdgeSweep.signedCount, htri] at this; simp only [sgn] at hz; rw [hz] at this
      exact absurd this (by decide)
  omega

end Chambers
