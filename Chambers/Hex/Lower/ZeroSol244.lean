import Chambers.Hex.Lower.WindingSol244
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R244Sol
open Lat R237 R238 R239 R242O R243O R243Sol
variable {n : ℕ} {N : Net n}

/-- Elementary row moves with their count zero on a specified face. -/
inductive ZStep (N : Net n) (c : ℕ) (F : Tri n) : List (Fin n) → List (Fin n) → Prop
  | rot (E : List (Fin n)) (k : ℕ) : ZStep N c F E (E.rotate k)
  | unpause (A C : List (Fin n)) (a : Fin n) : ZStep N c F (A ++ a :: a :: C) (A ++ a :: C)
  | pause (A C : List (Fin n)) (a : Fin n) : ZStep N c F (A ++ a :: C) (A ++ a :: a :: C)
  | change (p a b q : Fin n) (C : List (Fin n))
      (hp : R242O.InFace N p a b) (hq : R242O.InFace N a q b) (hl : loopLen (p::b::q::C) ≤ c)
      (hz : faceMatch (p,a,b) F + faceMatch (a,q,b) F = 0) :
      ZStep N c F (p::a::q::C) (p::b::q::C)

theorem ZStep.count {c : ℕ} {F : Tri n} {E E' : List (Fin n)} (h : ZStep N c F E E') :
    ∃ D, CountedJ N c E E' D ∧ D F=0 := by
  cases h with
  | rot E k => exact ⟨_,.rot E k,rfl⟩
  | unpause A C a => exact ⟨_,.unpause A C a,rfl⟩
  | pause A C a => exact ⟨_,.pause A C a,rfl⟩
  | change p a b q C hp hq hl hz => exact ⟨_,.change p a b q C hp hq hl,hz⟩

theorem ZStep.toJ {c : ℕ} {F : Tri n} {E E' : List (Fin n)} (h : ZStep N c F E E') : JStep N c E E' :=
  (h.count.choose_spec.1).toJStep

theorem zero_path {c : ℕ} {F : Tri n} {E E' : List (Fin n)}
    (h : Relation.ReflTransGen (ZStep N c F) E E') (hl : loopLen E ≤ c) :
    ∃ D, LoopPath N c E E' D ∧ D F=0 ∧ loopLen E'≤c := by
  induction h with
  | refl => exact ⟨_,.nil _,rfl,hl⟩
  | tail _ hs ih =>
    obtain ⟨D,hD,hz,hL⟩ := ih
    obtain ⟨D',hD',hz'⟩ := hs.count
    exact ⟨_,hD.trans (.cons (.elementary hD' hL) (.nil _)),by simp [hz,hz'],hs.toJ.len_le hL⟩

theorem zero_slots {c : ℕ} {F : Tri n} {E E' : List (Fin n)}
    (h : Relation.ReflTransGen (ZStep N c F) E E') (hl : loopLen E ≤ c) (hF : F∈N.faces)
    (r : Fin c → Fin n) (hr : N.IsRow r) (hc : Carries E r) :
    ∃ P : Strip N c, P.sweep.row 0=r ∧ Carries E' (P.sweep.row (Fin.last P.sweep.T)) ∧
      P.sweep.signedCount F=0 := by
  obtain ⟨D,hD,hz,_⟩ := zero_path h hl
  obtain ⟨P,h0,hT,hcount⟩ := slots_path hD r hr hc
  refine ⟨P,h0,hT,?_⟩
  exact (hcount F hF).trans hz

theorem change_at_zero (N : Net n) (c : ℕ) (F : Tri n) {m : ℕ} (hm : 2 ≤ m) (f : Fin m → Fin n) (i : Fin m) (a' : Fin n)
    (h1 : R242O.InFace N (f (prevIx i)) (f i) a') (h2 : R242O.InFace N (f i) (f (next i)) a')
    (hl : loopLen (List.ofFn (Function.update f i a')) ≤ c)
    (hzero : faceMatch (f (prevIx i),f i,a') F + faceMatch (f i,f (next i),a') F = 0) :
    Relation.ReflTransGen (ZStep N c F) (List.ofFn f) (List.ofFn (Function.update f i a')) := by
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
  have back : Relation.ReflTransGen (ZStep N c F) (List.ofFn (Function.update g ⟨1, by omega⟩ a'))
      (List.ofFn (Function.update f i a')) := by
    have := ZStep.rot (N := N) (c := c) (F := F) ((List.ofFn (Function.update f i a')).rotate k)
      ((List.ofFn (Function.update f i a')).length - k % (List.ofFn (Function.update f i a')).length)
    rw [rotate_back, e2] at this
    exact .single this
  refine .head (ZStep.rot _ k) ?_
  rw [e1]
  refine Relation.ReflTransGen.trans ?_ back
  rcases Nat.lt_or_ge 2 m with h3 | h3
  · -- at least three entries
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
    have g2 : g ⟨2, by omega⟩ = f (next i) := by
      simp only [hg, sh]; congr 1; apply Fin.ext
      simp only [R242O.next_val]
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
    refine .single (ZStep.change _ _ _ _ _ ?_ ?_ hL ?_)
    · rw [g0, g1]; exact h1
    · rw [g1, g2]; exact h2
    · rw [g0,g1,g2]; exact hzero
  · -- two entries: pad with a pause
    obtain rfl : m = 2 := by omega
    have hn : next i = prevIx i := by
      apply Fin.ext; simp only [R242O.next_val, prevIx_val]; have := i.isLt; omega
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
    refine .head (ZStep.pause [] [f i] p) ?_
    refine .head (ZStep.rot _ 1) ?_
    refine .head (ZStep.change p (f i) a' p [] ?_ ?_ hL3 ?_) ?_
    · exact h1
    · rw [hn] at h2; exact h2
    · rw [hn] at hzero; exact hzero
    refine .head (ZStep.rot _ 2) ?_
    exact .single (ZStep.unpause [] [a'] p)

end Chambers.R244Sol
