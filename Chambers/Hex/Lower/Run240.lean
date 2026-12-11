import Chambers.Hex.Lower.LMovie240

/-!
# Runs of labelled steps; rotations; the winding at a move (round 240, Opus seat)

* `exists_lmovie_of_run`: a run of `LStep`s through good states, from a start state to a stop state, is an `LMovie`
  whose states are all good (so any length bound carried by "good" holds along it).
* `ok_rot`, `lenP_rot`: rotation keeps `LState.Ok` and `lenP`.
* `walkChain_labRow`: the walk chain of a label row is the cyclic sum of `edgeVec` along its labels.
* `winding_move`: replacing a stretch `B` at the head of the list by `B'` with the same first and last labels, and
  adding to `Q` a 2-chain whose boundary is the change of the label path, keeps `Q` a winding.
-/

namespace Chambers.Lat

variable {n : ℕ}

open Chambers.Net

/-! ## Movies from runs -/

/-- A step to a good state. -/
def GStep (N : Net n) (k ρ : ℕ) (Good : LState n → Prop) (a b : LState n) : Prop :=
  ∃ κ, LStep N k ρ κ a b ∧ Good b

theorem exists_frames_of_run {N : Net n} {k ρ : ℕ} {Good : LState n → Prop} {a b : LState n}
    (ha : Good a) (h : Relation.ReflTransGen (GStep N k ρ Good) a b) :
    ∃ (T : ℕ) (w : ℕ → LState n) (kind : ℕ → Option (Fin n)), w 0 = a ∧ w T = b ∧ (∀ t ≤ T, Good (w t)) ∧
      ∀ t < T, LStep N k ρ (kind t) (w t) (w (t + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => a, fun _ => none, rfl, rfl, fun _ _ => ha, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | tail _ hbc ih =>
    rename_i b c _
    obtain ⟨κ, hs, hc⟩ := hbc
    obtain ⟨T, w, kind, h0, hT, hg, hst⟩ := ih
    refine ⟨T + 1, fun t => if t ≤ T then w t else c, fun t => if t < T then kind t else κ, by simp [h0],
      by simp, fun t ht => ?_, fun t ht => ?_⟩
    · by_cases h : t ≤ T
      · simp only [h, if_true]; exact hg t h
      · simp only [h, if_false]; exact hc
    · by_cases h : t < T
      · simp only [h, if_true, show t ≤ T by omega, show t + 1 ≤ T by omega]; exact hst t h
      · have : t = T := by omega
        subst this
        simp only [lt_irrefl, if_false, le_refl, if_true, show ¬ t + 1 ≤ t by omega]
        rw [hT]; exact hs

/-- **An LMovie from a run.** -/
theorem exists_lmovie_of_run {N : Net n} {k ρ : ℕ} {Good : LState n → Prop} (hok : ∀ a, Good a → a.Ok N k)
    {a b : LState n} (ha : Good a) (h : Relation.ReflTransGen (GStep N k ρ Good) a b)
    (h0w : wordP N.faces k a.1 (a.2.1.map Prod.fst) = []) (h0l : ConstLab a.2.1) (h0q : ∀ f ∈ N.faces, a.2.2 f = 0)
    (s : ℤ) (hs : s = 1 ∨ s = -1)
    (h1w : wordP N.faces k b.1 (b.2.1.map Prod.fst) = []) (h1l : ConstLab b.2.1) (h1q : ∀ f ∈ N.faces, b.2.2 f = s) :
    ∃ M : LMovie N k ρ, ∀ t ≤ M.T, Good (M.w t) := by
  obtain ⟨T, w, kind, h0, hT, hg, hst⟩ := exists_frames_of_run ha h
  exact ⟨LMovie.mk T w kind (fun t ht => hok _ (hg t ht)) hst (by rw [h0]; exact h0w) (by rw [h0]; exact h0l)
    (by rw [h0]; exact h0q) s hs (by rw [hT]; exact h1w) (by rw [hT]; exact h1l) (by rw [hT]; exact h1q), hg⟩

/-! ## Label rows -/

theorem walkChain_labRow' (P : List (LEnt n)) (e : Fin n × Fin n) :
    Net.walkChain (labRow P) e = cycSum (fun x y : LEnt n => edgeVec x.2 y.2 e) P := by
  unfold Net.walkChain cycSum
  rw [cyc_eq_ofFn, List.map_ofFn, List.sum_ofFn]
  rfl

theorem walkChain_labRow (P : List (LEnt n)) (e : Fin n × Fin n) :
    Net.walkChain (labRow P) e = cycSum (fun a b => edgeVec a b e) (P.map Prod.snd) := by
  rw [walkChain_labRow', cycSum_map]; rfl

theorem walkChain_labRow_rot (e0 : LEnt n) (P : List (LEnt n)) (e : Fin n × Fin n) :
    Net.walkChain (labRow (P ++ [e0])) e = Net.walkChain (labRow (e0 :: P)) e := by
  rw [walkChain_labRow, walkChain_labRow]
  have : (P ++ [e0]).map Prod.snd = ((e0 :: P).map Prod.snd).rotate 1 := by simp
  rw [this, cycSum_rotate]

theorem lenP_rot (e0 : PEnt n) (P : List (PEnt n)) : lenP (P ++ [e0]) = lenP (e0 :: P) := by
  unfold lenP
  have : (P ++ [e0]).map Prod.fst = ((e0 :: P).map Prod.fst).rotate 1 := by simp
  rw [this, cycSum_rotate]

theorem ok_rot {N : Net n} {k : ℕ} {F : Tri n} {e0 : LEnt n} {P : List (LEnt n)} {Q : Tri n → ℤ}
    (h : LState.Ok N k (F, e0 :: P, Q)) : LState.Ok N k (e0.1.2, P ++ [e0], Q) := by
  obtain ⟨⟨hF, hfits, hcl⟩, hlab, hw⟩ := h
  simp only [List.map_cons, Fits] at hfits hcl
  obtain ⟨he, hs, hsupp, hP⟩ := hfits
  simp only [lastF] at hcl
  refine ⟨⟨he, ?_, ?_⟩, fun e hm => hlab e (by simp at hm ⊢; tauto), fun e => ?_⟩
  · simp only [List.map_append, List.map_cons, List.map_nil]
    rw [fits_append]
    refine ⟨hP, ?_⟩
    rw [hcl]
    exact ⟨he, hs, hsupp, trivial⟩
  · simp [lastF_append, lastF]
  · rw [hw e]
    exact (walkChain_labRow_rot e0 P e).symm

/-! ## The winding at a move -/

/-- The sum of `d` along consecutive pairs (no wrap). -/
def psum {α : Type*} (d : α → α → ℤ) : List α → ℤ
  | a :: b :: l => d a b + psum d (b :: l)
  | _ => 0

theorem cycSum_eq_psum {α : Type*} (d : α → α → ℤ) (a : α) (l : List α) :
    cycSum d (a :: l) = psum d (a :: l) + d ((a :: l).getLast (List.cons_ne_nil _ _)) a := by
  induction l generalizing a with
  | nil => simp [cycSum, cyc, psum]
  | cons b l ih =>
    have h1 : cycSum d (a :: b :: l) = d a b + ps d b l a := by
      rw [cycSum_cons]; rfl
    have h2 : cycSum d (b :: l) = ps d b l b := cycSum_cons d b l
    -- ps d b l t = psum d (b :: l) + d (last) t
    have key : ∀ (b : α) (l : List α) (t : α), ps d b l t = psum d (b :: l) + d ((b :: l).getLast (List.cons_ne_nil _ _)) t := by
      intro b l
      induction l generalizing b with
      | nil => intro t; simp [ps, psum]
      | cons c l ih2 => intro t; simp only [ps, psum, ih2 c t, List.getLast_cons_cons]; ring
    rw [h1, key b l a]
    simp only [psum, List.getLast_cons_cons]; ring

theorem psum_append {α : Type*} (d : α → α → ℤ) (B C : List α) (b c : α) :
    psum d ((B ++ [b]) ++ c :: C) = psum d (B ++ [b]) + d b c + psum d (c :: C) := by
  induction B with
  | nil => simp [psum]
  | cons x B ih =>
    cases B with
    | nil => simp [psum]; ring
    | cons y B => simp only [List.cons_append, psum] at ih ⊢; rw [ih]; ring

/-- The change of the cyclic sum when the head stretch `a :: B ++ [b]` is replaced by `a :: B' ++ [b]`. -/
theorem cycSum_replace {α : Type*} (d : α → α → ℤ) (a b : α) (B B' C : List α) :
    cycSum d ((a :: B ++ [b]) ++ C) - cycSum d ((a :: B' ++ [b]) ++ C) =
      psum d (a :: B ++ [b]) - psum d (a :: B' ++ [b]) := by
  cases C with
  | nil =>
    rw [List.append_nil, List.append_nil, List.cons_append, List.cons_append, cycSum_eq_psum, cycSum_eq_psum]
    simp
  | cons c C =>
    have e1 : ∀ X : List α, (a :: X ++ [b]) ++ c :: C = a :: (X ++ [b] ++ c :: C) := fun X => by simp
    have e2 : ∀ X : List α, psum d (a :: (X ++ [b] ++ c :: C)) = psum d (a :: X ++ [b]) + d b c + psum d (c :: C) :=
      fun X => by have := psum_append d (a :: X) C b c; simpa using this
    have e3 : ∀ X : List α, (a :: (X ++ [b] ++ c :: C)).getLast (List.cons_ne_nil _ _) =
        (c :: C).getLast (List.cons_ne_nil _ _) := fun X => by
      rw [List.getLast_cons (by simp)]; simp
    rw [e1, e1, cycSum_eq_psum, cycSum_eq_psum, e2, e2, e3, e3]
    ring

/-- **The winding at a move.** -/
theorem winding_move {N : Net n} {a b : LEnt n} {B B' C : List (LEnt n)} {Q D : Tri n → ℤ}
    (hw : N.IsWinding (labRow ((a :: B ++ [b]) ++ C)) Q) {a' b' : LEnt n} (ha : a'.2 = a.2) (hb : b'.2 = b.2)
    (hD : ∀ e : Fin n × Fin n, psum (fun x y => edgeVec x y e) ((a' :: B' ++ [b']).map Prod.snd) -
      psum (fun x y => edgeVec x y e) ((a :: B ++ [b]).map Prod.snd) = ∑ f ∈ N.faces.toFinset, D f * f.bdry e) :
    N.IsWinding (labRow ((a' :: B' ++ [b']) ++ C)) (fun f => Q f + D f) := by
  intro e
  have h1 := hw e
  rw [walkChain_labRow] at h1 ⊢
  have h2 := cycSum_replace (fun x y => edgeVec x y e) a.2 b.2 (B.map Prod.snd) (B'.map Prod.snd) (C.map Prod.snd)
  have hm : ∀ (x y : LEnt n) (X : List (LEnt n)), ((x :: X ++ [y]) ++ C).map Prod.snd =
      (x.2 :: X.map Prod.snd ++ [y.2]) ++ C.map Prod.snd := by intros; simp
  have hm' : ∀ (x y : LEnt n) (X : List (LEnt n)), (x :: X ++ [y]).map Prod.snd = x.2 :: X.map Prod.snd ++ [y.2] := by
    intros; simp
  rw [hm] at h1 ⊢
  rw [hm', hm', ha, hb] at hD
  rw [ha, hb]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [h1, ← hD e]
  linarith

end Chambers.Lat
