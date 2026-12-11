import Chambers.Hex.Lower.LocalHSol244
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R244Sol
open Lat R237 R238 R239 R240Sol R242O R243O R243Sol
variable {n : ℕ} {N : Net n}

theorem ZStep.changeFace {c : ℕ} {F G : Tri n} (p a b q : Fin n) (C : List (Fin n))
    (hF : F∈N.faces) (hG : G∈N.faces) (hne : F≠G)
    (hp : Corner F p) (ha : Corner F a) (hb : Corner F b) (hq : Corner F q)
    (hl : loopLen (p::b::q::C)≤c) : ZStep N c G (p::a::q::C) (p::b::q::C) := by
  refine .change p a b q C ⟨F,hF,hp,ha,hb⟩ ⟨F,hF,ha,hq,hb⟩ hl ?_
  rw [match_off_face hF hG hne hp ha hb,match_off_face hF hG hne ha hq hb]
  rfl

theorem return_zero (N : Net n) (c : ℕ) {x x' : Cross n} {B : List (Cross n)} (hr : IsRet x x')
    (hB : B ≠ []) (hA : CycAdj N (x :: x' :: B)) {r : List (Fin n)} (hc : Carried (x :: x' :: B) r)
    (hl : loopLen r ≤ c) {G : Tri n} (hG : G∈N.faces) (hoff : x.e.1∉G.verts) :
    ∃ r', r'=r.drop 2 ∧ Carried B r' ∧ Relation.ReflTransGen (ZStep N c G) r r' ∧ loopLen r' ≤ loopLen r := by
  obtain ⟨ra, rb, rB, rfl, hra, hrb, hcB⟩ : ∃ ra rb rB, r = ra :: rb :: rB ∧ (ra = x.e.1 ∨ ra = x.e.2) ∧
      (rb = x'.e.1 ∨ rb = x'.e.2) ∧ Carried B rB := by
    cases hc with
    | cons h1 h2 => cases h2 with
      | cons h3 h4 => exact ⟨_, _, _, rfl, h1, h3, h4⟩
  obtain ⟨d1, Bt, rfl⟩ := List.exists_cons_of_ne_nil hB
  obtain ⟨q, C', rfl, hq, -⟩ : ∃ q C', rB = q :: C' ∧ (q = d1.e.1 ∨ q = d1.e.2) ∧ Carried Bt C' := by
    cases hcB with
    | cons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
  -- the last crossing and its end
  obtain ⟨B', d0, hB'⟩ : ∃ B' d0, d1 :: Bt = B' ++ [d0] := by
    rcases List.eq_nil_or_concat (d1 :: Bt) with h | ⟨B', d0, h⟩
    · simp at h
    · exact ⟨B', d0, by simpa using h⟩
  obtain ⟨rB', r0, hrB', -, hr0⟩ := forall₂_concat (hB' ▸ hcB : Carried (B' ++ [d0]) (q :: C'))
  -- the face of `x.e`
  have hAd0 : Adj N d0 x := by
    refine hA (d0, x) ?_
    have : (x :: x' :: (d1 :: Bt)).rotate (B'.length + 2) = d0 :: x :: x' :: B' := by
      rw [hB', show x :: x' :: (B' ++ [d0]) = (x :: x' :: B') ++ [d0] by simp,
        show B'.length + 2 = (x :: x' :: B').length by simp, List.rotate_append_length_eq]; rfl
    exact mem_cyc_rotate.1 (this ▸ mem_cyc_front d0 x _)
  have hAd1 : Adj N x' d1 := by
    refine hA (x', d1) ?_
    have : (x :: x' :: d1 :: Bt).rotate 1 = x' :: d1 :: (Bt ++ [x]) := by simp
    exact mem_cyc_rotate.1 (this ▸ mem_cyc_front x' d1 _)
  obtain ⟨f, hf, hf1, hf2⟩ := hAd0
  obtain ⟨g, hg, hg1, hg2⟩ := hAd1
  rw [hr, Prod.swap_swap] at hg1
  have hfg : f = g := N.face_unique hf hg hf2 hg1
  subst hfg
  have cx := corner_of_mem_dirEdges hf2
  have c0 := corner_of_mem_dirEdges hf1
  have c1 := corner_of_mem_dirEdges hg2
  have hx'1 : x'.e.1 = x.e.2 := by rw [hr]; rfl
  have hx'2 : x'.e.2 = x.e.1 := by rw [hr]; rfl
  have kra : IsCorner f ra := by rcases hra with rfl | rfl; exacts [cx.1, cx.2]
  have krb : IsCorner f rb := by rcases hrb with rfl | rfl; exacts [hx'1 ▸ cx.2, hx'2 ▸ cx.1]
  have kr0 : IsCorner f r0 := by rcases hr0 with rfl | rfl; exacts [c0.2, c0.1]
  have kq : IsCorner f q := by rcases hq with rfl | rfl; exacts [c1.1, c1.2]
  have hfG : f≠G := by
    intro he
    apply hoff
    rw [← he]
    simpa [IsCorner,Tri.verts] using cx.1
  -- the lengths
  have e1 : (ra :: rb :: q :: C').rotate (rB'.length + 2) = r0 :: ra :: rb :: rB' := by
    rw [show ra :: rb :: q :: C' = (ra :: rb :: rB') ++ [r0] by rw [hrB']; simp,
      show rB'.length + 2 = (ra :: rb :: rB').length by simp, List.rotate_append_length_eq]; rfl
  have L1 : loopLen (r0 :: ra :: rb :: rB') = loopLen (ra :: rb :: q :: C') := by
    rw [← e1, loopLen_rotate']
  have L2 := loopLen_change_prev r0 ra rb rB'
  have e2 : (r0 :: r0 :: rb :: rB').rotate 1 = r0 :: rb :: q :: C' := by
    rw [List.rotate_cons_succ, List.rotate_zero]; simp [hrB']
  have L3 : loopLen (r0 :: rb :: q :: C') = loopLen (r0 :: r0 :: rb :: rB') := by
    rw [← e2, loopLen_rotate']
  have L4 := loopLen_change_prev r0 rb q C'
  have e3 : (r0 :: r0 :: q :: C').rotate 2 = rB' ++ r0 :: r0 :: [r0] := by
    rw [show r0 :: r0 :: q :: C' = [r0, r0] ++ (q :: C') from rfl, show 2 = [r0, r0].length from rfl,
      List.rotate_append_length_eq, hrB']; simp
  have L5 : loopLen (rB' ++ r0 :: r0 :: [r0]) = loopLen (r0 :: r0 :: q :: C') := by
    rw [← e3, loopLen_rotate']
  have L6 := loopLen_unpause rB' [r0] r0
  have L7 := loopLen_unpause rB' [] r0
  refine ⟨q :: C', rfl, hcB, ?_, ?_⟩
  · refine .head (ZStep.rot _ (rB'.length + 2)) ?_
    rw [e1]
    refine .head (ZStep.changeFace r0 ra r0 rb rB' hf hG hfG kr0 kra kr0 krb (by omega)) ?_
    refine .head (ZStep.rot _ 1) ?_
    rw [e2]
    refine .head (ZStep.changeFace r0 rb r0 q C' hf hG hfG kr0 krb kr0 kq (by omega)) ?_
    refine .head (ZStep.rot _ 2) ?_
    rw [e3]
    refine .head (ZStep.unpause rB' [r0] r0) ?_
    refine .head (ZStep.unpause rB' [] r0) ?_
    rw [hrB']
  · have : loopLen (q :: C') = loopLen (rB' ++ [r0]) := by rw [hrB']
    omega

end Chambers.R244Sol
