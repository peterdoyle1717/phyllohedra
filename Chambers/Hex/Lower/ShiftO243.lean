import Chambers.Hex.Lower.LemmaBR242
import Chambers.Hex.Lower.LenR242

/-!
# Loops as functions on `Fin m`: rotation and the one-entry change as `JStep`s (round 243, Opus seat)
-/

namespace Chambers.R243O

open Lat R242O

variable {n : ℕ}

/-- The shift of a function on `Fin m`. -/
def sh {α : Type*} {m : ℕ} (k : ℕ) (f : Fin m → α) : Fin m → α :=
  fun j => f ⟨(j.val + k) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

theorem rotate_ofFn {α : Type*} {m : ℕ} (f : Fin m → α) (k : ℕ) :
    (List.ofFn f).rotate k = List.ofFn (sh k f) := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_rotate, List.getElem_ofFn, List.length_ofFn, sh]

theorem sh_sh {α : Type*} {m : ℕ} (k k' : ℕ) (f : Fin m → α) : sh k' (sh k f) = sh (k + k') f := by
  funext j; simp only [sh]; congr 1; apply Fin.ext; simp only
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm k' k]

theorem sh_back {α : Type*} {m : ℕ} (k : ℕ) (f : Fin m → α) : sh (m - k % m) (sh k f) = f := by
  rw [sh_sh]; funext j; simp only [sh]; congr 1; apply Fin.ext; simp only
  rcases Nat.eq_zero_or_pos m with h | h
  · exact absurd j.isLt (by omega)
  have : j.val + (k + (m - k % m)) = j.val + m * (k / m + 1) := by
    have := Nat.div_add_mod k m; have := Nat.mod_lt k h; rw [Nat.mul_add]; omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

theorem loopLen_ofFn {α : Type*} [DecidableEq α] {m : ℕ} (f : Fin m → α) :
    (loopLen (List.ofFn f) : ℤ) = ∑ i, ind (f i) (f (next i)) := by
  rw [loopLen_eq, List.ofFn_eq_map, show cycSum ind ((List.finRange m).map f) =
    cycSum (fun i j => ind (f i) (f j)) (List.finRange m) by unfold cycSum; rw [cyc_map, List.map_map]; rfl,
    cycSum_finRange]

/-! ## Bounded steps -/

theorem _root_.Chambers.R242O.JStep.len_le {N : Net n} {c : ℕ} {r r' : List (Fin n)} (h : JStep N c r r') (hl : loopLen r ≤ c) :
    loopLen r' ≤ c := by
  cases h with
  | rot E k => rwa [loopLen_rotate']
  | unpause A C a => rwa [← loopLen_unpause]
  | pause A C a => rwa [loopLen_unpause]
  | change p a a' q C h1 h2 hl' => exact hl'

theorem rtc_len_le {N : Net n} {c : ℕ} {r r' : List (Fin n)} (h : Relation.ReflTransGen (JStep N c) r r')
    (hl : loopLen r ≤ c) : loopLen r' ≤ c := by
  induction h with
  | refl => exact hl
  | tail _ hs ih => exact hs.len_le ih

theorem rotate_back {α : Type*} (E : List α) (k : ℕ) : (E.rotate k).rotate (E.length - k % E.length) = E := by
  rw [List.rotate_rotate]
  rcases Nat.eq_zero_or_pos E.length with h | h
  · rw [List.length_eq_zero_iff.1 h]; simp
  have : k + (E.length - k % E.length) = E.length * (k / E.length + 1) := by
    have := Nat.div_add_mod k E.length; have := Nat.mod_lt k h; rw [Nat.mul_add]; omega
  rw [this, List.rotate_length_mul]

/-- A step backwards, for loops of length at most `c`. -/
theorem _root_.Chambers.R242O.JStep.symm {N : Net n} {c : ℕ} {r r' : List (Fin n)} (h : JStep N c r r') (hl : loopLen r ≤ c) :
    JStep N c r' r := by
  match h with
  | .rot E k =>
    have := JStep.rot (N := N) (c := c) (E.rotate k) (E.length - k % E.length)
    rwa [rotate_back] at this
  | .unpause A C a => exact JStep.pause A C a
  | .pause A C a => exact JStep.unpause A C a
  | .change p a a' q C h1 h2 _ =>
    obtain ⟨f, hf, x, y, z⟩ := h1
    obtain ⟨g, hg, u, v, w⟩ := h2
    exact JStep.change p a' a q C ⟨f, hf, x, z, y⟩ ⟨g, hg, w, v, u⟩ hl

/-- The bounded steps: a step between loops of length at most `c`. A symmetric relation. -/
def JB (N : Net n) (c : ℕ) (r r' : List (Fin n)) : Prop := JStep N c r r' ∧ loopLen r ≤ c ∧ loopLen r' ≤ c

theorem JB.symm {N : Net n} {c : ℕ} {r r' : List (Fin n)} (h : JB N c r r') : JB N c r' r :=
  ⟨h.1.symm h.2.1, h.2.2, h.2.1⟩

theorem jb_of_rtc {N : Net n} {c : ℕ} {r r' : List (Fin n)} (h : Relation.ReflTransGen (JStep N c) r r')
    (hl : loopLen r ≤ c) : Relation.ReflTransGen (JB N c) r r' := by
  induction h with
  | refl => exact .refl
  | tail h1 hs ih => exact ih.tail ⟨hs, rtc_len_le h1 hl, hs.len_le (rtc_len_le h1 hl)⟩

theorem jb_symm {N : Net n} {c : ℕ} {r r' : List (Fin n)} (h : Relation.ReflTransGen (JB N c) r r') :
    Relation.ReflTransGen (JB N c) r' r := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .head hs.symm ih

/-! ## The one-entry change at any index -/

theorem sh_update {α : Type*} {m : ℕ} (k : ℕ) (f : Fin m → α) (i : Fin m) (a : α) (i' : Fin m)
    (hi : (i'.val + k) % m = i.val) : sh k (Function.update f i a) = Function.update (sh k f) i' a := by
  funext j; simp only [sh, Function.update_apply]
  by_cases hj : j = i'
  · subst hj; simp [Fin.ext_iff, hi]
  · have : ¬ (⟨(j.val + k) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ : Fin m) = i := by
      intro h; apply hj; apply Fin.ext
      have h' := congrArg Fin.val h; simp only at h'
      have hj' := j.isLt; have hi' := i'.isLt
      rw [← hi] at h'
      have := Nat.ModEq.add_right_cancel' k h'
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hj', Nat.mod_eq_of_lt hi'] at this
    simp [hj, this]

theorem prevIx_val {m : ℕ} (i : Fin m) : (prevIx i).val = (i.val + m - 1) % m := rfl

/-- **The change of one entry, at any index**, for a loop with at least two entries: `p, a, q` to `p, a', q`,
with `p, a, a'` in one face and `a, q, a'` in one face. -/
theorem change_at (N : Net n) (c : ℕ) {m : ℕ} (hm : 2 ≤ m) (f : Fin m → Fin n) (i : Fin m) (a' : Fin n)
    (h1 : R242O.InFace N (f (prevIx i)) (f i) a') (h2 : R242O.InFace N (f i) (f (next i)) a')
    (hl : loopLen (List.ofFn (Function.update f i a')) ≤ c) :
    Relation.ReflTransGen (JStep N c) (List.ofFn f) (List.ofFn (Function.update f i a')) := by
  set k := (prevIx i).val with hk
  have hi1 : ((1 : ℕ) + k) % m = i.val := by
    rw [hk, prevIx_val]
    have := i.isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show 1 + (i.val + m - 1) = i.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt this]
  set g := sh k f with hg
  have hk' : k < m := (prevIx i).isLt
  -- the entries of the shifted loop
  have g0 : g ⟨0, by omega⟩ = f (prevIx i) := by
    simp only [hg, sh, Nat.zero_add]; congr 1; apply Fin.ext; simp only [hk]; exact Nat.mod_eq_of_lt (prevIx i).isLt
  have g1 : g ⟨1, by omega⟩ = f i := by
    simp only [hg, sh]; congr 1; exact Fin.ext hi1
  have e1 : (List.ofFn f).rotate k = List.ofFn g := rotate_ofFn f k
  have e2 : (List.ofFn (Function.update f i a')).rotate k = List.ofFn (Function.update g ⟨1, by omega⟩ a') := by
    rw [rotate_ofFn, hg, sh_update k f i a' ⟨1, by omega⟩ hi1]
  have hL : loopLen (List.ofFn (Function.update g ⟨1, by omega⟩ a')) ≤ c := by
    rw [← e2, loopLen_rotate']; exact hl
  have back : Relation.ReflTransGen (JStep N c) (List.ofFn (Function.update g ⟨1, by omega⟩ a'))
      (List.ofFn (Function.update f i a')) := by
    have := JStep.rot (N := N) (c := c) ((List.ofFn (Function.update f i a')).rotate k)
      ((List.ofFn (Function.update f i a')).length - k % (List.ofFn (Function.update f i a')).length)
    rw [rotate_back, e2] at this
    exact .single this
  refine .head (JStep.rot _ k) ?_
  rw [e1]
  refine Relation.ReflTransGen.trans ?_ back
  rcases Nat.lt_or_ge 2 m with h3 | h3
  · -- at least three entries
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
    have g2 : g ⟨2, by omega⟩ = f (next i) := by
      simp only [hg, sh]; congr 1; apply Fin.ext
      simp only [next_val]
      rw [show 2 + k = (1 + k) + 1 by omega, Nat.add_mod, hi1]; simp
    have eg : List.ofFn g = g ⟨0, by omega⟩ :: g ⟨1, by omega⟩ :: g ⟨2, by omega⟩ ::
        List.ofFn (fun j : Fin m' => g ⟨j.val + 3, by omega⟩) := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]; rfl
    have eg' : List.ofFn (Function.update g ⟨1, by omega⟩ a') = g ⟨0, by omega⟩ :: a' :: g ⟨2, by omega⟩ ::
        List.ofFn (fun j : Fin m' => g ⟨j.val + 3, by omega⟩) := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
      have u0 : Function.update g ⟨1, by omega⟩ a' 0 = g ⟨0, by omega⟩ :=
        Function.update_of_ne (by simp [Fin.ext_iff]) _ _
      have u1 : Function.update g ⟨1, by omega⟩ a' (Fin.succ 0) = a' := by
        rw [show (Fin.succ 0 : Fin (m' + 3)) = ⟨1, by omega⟩ from rfl]; simp
      have u2 : Function.update g ⟨1, by omega⟩ a' (Fin.succ (Fin.succ 0)) = g ⟨2, by omega⟩ :=
        Function.update_of_ne (by simp only [ne_eq, Fin.ext_iff, Fin.val_succ, Fin.val_zero]; omega) _ _
      have u3 : (fun j : Fin m' => Function.update g ⟨1, by omega⟩ a' j.succ.succ.succ) =
          fun j : Fin m' => g ⟨j.val + 3, by omega⟩ := by
        funext j; exact Function.update_of_ne (by simp [Fin.ext_iff]) _ _
      rw [u0, u1, u2, u3]
    rw [eg, eg']
    rw [eg'] at hL
    refine .single (JStep.change _ _ _ _ _ ?_ ?_ hL)
    · rw [g0, g1]; exact h1
    · rw [g1, g2]; exact h2
  · -- two entries: pad with a pause
    obtain rfl : m = 2 := by omega
    have hn : next i = prevIx i := by
      apply Fin.ext; simp only [next_val, prevIx_val]; have := i.isLt; omega
    have eg : List.ofFn g = [f (prevIx i), f i] := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, ← g0, ← g1]; rfl
    have eg' : List.ofFn (Function.update g ⟨1, by omega⟩ a') = [f (prevIx i), a'] := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, ← g0]; simp [Function.update_apply, Fin.ext_iff]
    rw [eg, eg']
    rw [eg'] at hL
    set p := f (prevIx i)
    have hL3 : loopLen [p, a', p] ≤ c := by
      have e1 : loopLen [p, a', p] = loopLen [p, p, a'] := loopLen_rotate' [p, p, a'] 1
      have e2 := loopLen_unpause ([] : List (Fin n)) [a'] p
      simp only [List.nil_append] at e2
      omega
    refine .head (JStep.pause [] [f i] p) ?_
    refine .head (JStep.rot _ 1) ?_
    refine .head (JStep.change p (f i) a' p [] ?_ ?_ hL3) ?_
    · exact h1
    · rw [hn] at h2; exact h2
    refine .head (JStep.rot _ 2) ?_
    exact .single (JStep.unpause [] [a'] p)

end Chambers.R243O
