import Chambers.Hex.Lower.ReturnSol244
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R244Sol
open Lat R237 R238 R239 R240Sol R242O R243O R243Sol
variable {n : ℕ} {N : Net n}

theorem ZStep.symm {c : ℕ} {F : Tri n} (hF : F∈N.faces) {E E' : List (Fin n)}
    (h : ZStep N c F E E') (hl : loopLen E≤c) : ZStep N c F E' E := by
  cases h with
  | rot E k =>
    have hh := ZStep.rot (N:=N) (c:=c) (F:=F) (E.rotate k) (E.length-k%E.length)
    rwa [rotate_back] at hh
  | pause A C a => exact .unpause A C a
  | unpause A C a => exact .pause A C a
  | change p a b q C hp hq hnew hz =>
    obtain ⟨G,hG,hp,ha,hb⟩ := hp
    obtain ⟨G',hG',ha',hq,hb'⟩ := hq
    refine .change p b a q C ⟨G,hG,hp,hb,ha⟩ ⟨G',hG',hb',hq,ha'⟩ hl ?_
    rw [area_swap hF p b a,area_swap hF b q a,Q241.faceMatch_rot b a q F]
    omega

theorem zero_symm {c : ℕ} {F : Tri n} (hF : F∈N.faces) {E E' : List (Fin n)}
    (h : Relation.ReflTransGen (ZStep N c F) E E') (hl : loopLen E≤c) :
    Relation.ReflTransGen (ZStep N c F) E' E := by
  induction h with
  | refl => exact .refl
  | tail h hs ih =>
    obtain ⟨_,_,_,hL⟩ := zero_path h hl
    exact .head (hs.symm hF hL) ih

theorem unpause_rep_zero (N : Net n) (c : ℕ) (f : Tri n) (A : List (Fin n)) (z : Fin n) :
    ∀ p, Relation.ReflTransGen (ZStep N c f) (A ++ List.replicate (p + 1) z) (A ++ [z])
  | 0 => .refl
  | p + 1 => by
    have := ZStep.unpause (N := N) (c := c) (F := f) A (List.replicate p z) z
    rw [show A ++ z :: z :: List.replicate p z = A ++ List.replicate (p + 1 + 1) z by simp [List.replicate_succ],
      show A ++ z :: List.replicate p z = A ++ List.replicate (p + 1) z by simp [List.replicate_succ]] at this
    exact .head this (unpause_rep_zero N c f A z p)

theorem drop_z_zero (N : Net n) (c : ℕ) {A : List (Fin n)} (hA : A ≠ []) {z : Fin n} {G : Tri n} (hG : G ∈ N.faces)
    (h1 : IsCorner G (A.head hA)) (h2 : IsCorner G (A.getLast hA)) (hz : IsCorner G z)
    (hl : loopLen (A ++ [z]) ≤ c) {f : Tri n} (hf : f∈N.faces) (hoff : z∉f.verts) :
    Relation.ReflTransGen (ZStep N c f) (A++[z]) A := by
  have hGf : G≠f := by
    intro he
    apply hoff
    rw [← he]
    simpa [IsCorner,Tri.verts] using hz
  obtain ⟨A', rR, rfl⟩ : ∃ A' rR, A = A' ++ [rR] := by
    rcases List.eq_nil_or_concat A with h | ⟨A', rR, h⟩
    · exact absurd h hA
    · exact ⟨A', rR, by simpa using h⟩
  have hR : IsCorner G rR := by simpa using h2
  rcases A' with _ | ⟨r1, A''⟩
  · simp only [List.nil_append, List.cons_append] at h1 hl ⊢
    have l0 : loopLen [rR, rR, rR] ≤ c := by rw [show [rR, rR, rR] = List.replicate 3 rR from rfl, loopLen_replicate]; omega
    refine .head (ZStep.pause [] [z] rR) ?_
    refine .head (ZStep.rot _ 1) ?_
    refine .head (ZStep.changeFace rR z rR rR [] hG hf hGf hR hz hR hR l0) ?_
    refine .head (ZStep.unpause [] [rR] rR) ?_
    exact .single (ZStep.unpause [] [] rR)
  · have h1' : IsCorner G r1 := by simpa using h1
    have e1 : ((r1 :: A'') ++ [rR] ++ [z]).rotate (A''.length + 1) = rR :: z :: r1 :: A'' := by
      rw [List.append_assoc, show A''.length + 1 = (r1 :: A'').length from rfl, List.rotate_append_length_eq]; rfl
    have l1 : loopLen (rR :: rR :: r1 :: A'') ≤ c := by
      have := loopLen_change_prev rR z r1 A''
      have e := loopLen_rotate' ((r1 :: A'') ++ [rR] ++ [z]) (A''.length + 1)
      rw [e1] at e; omega
    have e2 : (rR :: rR :: r1 :: A'').rotate 2 = (r1 :: A'') ++ rR :: rR :: [] := by
      rw [show rR :: rR :: r1 :: A'' = [rR, rR] ++ (r1 :: A'') from rfl, show 2 = [rR, rR].length from rfl,
        List.rotate_append_length_eq]
    refine .head (ZStep.rot _ (A''.length + 1)) ?_
    rw [e1]
    refine .head (ZStep.changeFace rR z rR r1 A'' hG hf hGf hR hz hR h1' l1) ?_
    refine .head (ZStep.rot _ 2) ?_
    rw [e2]
    exact .single (ZStep.unpause (r1 :: A'') [] rR)

end Chambers.R244Sol
