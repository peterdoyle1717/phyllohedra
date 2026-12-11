import Chambers.SixNet.Upper.Slots232o

/-! Round 232, Opus seat: the tour invariant of 386(b)(5) and its same-sign step. A tour of a set `I` of items runs
every dart of `I` once (dart sums), visits exactly the vertices of `I` on the row, has property (R) (each face at a
visited vertex in no piece of `I` lies in some right sector there), and turns at least `D(Cl I) - 6`. Splicing a tour
of one more item at a common vertex whose first left face lies in a right sector of the old tour keeps all four. -/

namespace Chambers.R232o
open Classical Chambers.R229o Chambers.R230o Chambers.R231o
variable {n c : ℕ} {N : Net n}

/-- The sum of `G` over the darts of a cyclic row. -/
def dSum {d : ℕ} (w : Fin d → Fin n) (G : Fin n → Fin n → ℤ) : ℤ := ∑ k, G (w k) (w (next k))

/-- The sum of `G` over the darts of an item. -/
noncomputable def iSum (N : Net n) (r : Fin c → Fin n) (it : R229s.Item n) (G : Fin n → Fin n → ℤ) : ℤ :=
  ∑ e ∈ R229s.itemDarts r N it, G e.1 e.2

/-- `f` lies in a piece of `I`. -/
def InPieces (I : Finset (R229s.Item n)) (f : Tri n) : Prop := ∃ P, (Sum.inl P : R229s.Item n) ∈ I ∧ f ∈ P

theorem InPieces.mono {I J : Finset (R229s.Item n)} (h : I ⊆ J) {f : Tri n} (hf : InPieces I f) : InPieces J f :=
  let ⟨P, hP, hfP⟩ := hf; ⟨P, h hP, hfP⟩

/-- The tour invariant. -/
structure TourInv (N : Net n) (r : Fin c → Fin n) (I : Finset (R229s.Item n)) {d : ℕ} (u : Fin d → Fin n) :
    Prop where
  pos : 0 < d
  row : N.IsRow u
  mov : ∀ k, u k ≠ u (next k)
  darts : ∀ G : Fin n → Fin n → ℤ, dSum u G = ∑ it ∈ I, iSum N r it G
  verts : ∀ v, (∃ k, u k = v) ↔ ∃ it ∈ I, v ∈ R229s.itemBoundary r it
  cover : ∀ p f, f ∈ N.faces → u p ∈ f.verts → ¬ InPieces I f → ∃ p', u p' = u p ∧ InRS N u p' f
  turn : ∑ v ∈ R229s.closedItems I, N.deficit v - 6 ≤ turning N u

theorem TourInv.dart_mem {r : Fin c → Fin n} {I : Finset (R229s.Item n)} {d : ℕ} {u : Fin d → Fin n}
    (T : TourInv N r I u) (k : Fin d) :
    ∃ it ∈ I, (u k, u (next k)) ∈ R229s.itemDarts r N it := by
  by_contra hc
  let G : Fin n → Fin n → ℤ := fun a b => if ∃ it ∈ I, (a, b) ∈ R229s.itemDarts r N it then 0 else 1
  have h0 : ∑ it ∈ I, iSum N r it G = 0 := by
    refine Finset.sum_eq_zero fun it hit => Finset.sum_eq_zero fun e he => ?_
    simp only [G]; rw [if_pos ⟨it, hit, by simpa using he⟩]
  have h1 := T.darts G
  rw [h0] at h1
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ G (u k) (u (next k)) := fun k _ => by simp only [G]; split_ifs <;> norm_num
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h1 k (Finset.mem_univ _)
  simp only [G] at this; rw [if_neg hc] at this; norm_num at this

theorem visits_splice {a b : ℕ} (s : Fin a → Fin n) (t : Fin b → Fin n) (i : Fin a) (j : Fin b) (h : s i = t j)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (v : Fin n) :
    (∃ m, splice s t i j m = v) ↔ (∃ k, s k = v) ∨ (∃ k, t k = v) := by
  constructor
  · rintro ⟨m, rfl⟩
    rcases splice_tri_cases s t i j h ha hb m with ⟨p, -, e⟩ | ⟨p, -, e⟩ | e | e
    · exact Or.inl ⟨p, (congrArg (fun x => x.2.1) e).symm⟩
    · exact Or.inr ⟨p, (congrArg (fun x => x.2.1) e).symm⟩
    · exact Or.inl ⟨i, (congrArg (fun x => x.2.1) e).symm⟩
    · exact Or.inr ⟨j, (congrArg (fun x => x.2.1) e).symm⟩
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · by_cases hk : k = i
      · subst hk; obtain ⟨m, e⟩ := splice_tri_si s t k j h ha hb
        exact ⟨m, congrArg (fun x => x.2.1) e⟩
      · obtain ⟨m, e⟩ := splice_tri_s s t i j h ha hb k hk
        exact ⟨m, congrArg (fun x => x.2.1) e⟩
    · by_cases hk : k = j
      · subst hk; obtain ⟨m, e⟩ := splice_tri_tj s t i k h ha hb
        exact ⟨m, congrArg (fun x => x.2.1) e⟩
      · obtain ⟨m, e⟩ := splice_tri_t s t i j h ha hb k hk
        exact ⟨m, congrArg (fun x => x.2.1) e⟩

theorem faceOf_inj {x a b : Fin n} (ha : (x, a) ∈ dirEdges N.faces) (hb : (x, b) ∈ dirEdges N.faces)
    (h : N.faceOf x a = N.faceOf x b) : a = b := R222.face_spoke_injective x a b ha hb h

/-- A position whose triple is `(p, x, q)` with `p ≠ q` has right sector `sec x p z < sec x p q`. -/
theorem inRS_of_tri {d : ℕ} {w : Fin d → Fin n} {m : Fin d} {x p q z : Fin n} (e : tri w m = (p, x, q))
    (hp : (x, p) ∈ dirEdges N.faces) (hz : (x, z) ∈ dirEdges N.faces) (hpq : p ≠ q)
    (hlt : sec N x p z < sec N x p q) : InRS N w m (N.faceOf x z) := by
  simp only [tri, Prod.mk.injEq] at e
  refine ⟨sec N x p z, ?_, ?_⟩
  · simp only [cornerAt, rcorner, e.1, e.2.1, e.2.2, if_neg hpq]; exact hlt
  · rw [e.1, e.2.1, iter_sec hp hz]

theorem deg_eq (v : Fin n) : ((linkOf N.faces v).length : ℤ) = 6 - N.deficit v := by
  unfold Net.deficit; ring

/-- PROVED: the same-sign step of 386(b)(5). -/
theorem step (h6 : N.SixNet) {r : Fin c → Fin n} {I : Finset (R229s.Item n)} {t : R229s.Item n} (htI : t ∉ I)
    {a b : ℕ} {u : Fin a → Fin n} {tt : Fin b → Fin n} (hu : TourInv N r I u) (ht : TourInv N r {t} tt)
    (i : Fin a) (j : Fin b) (hij : u i = tt j)
    (S1 : InRS N u i (N.faceOf (u i) (tt (next j))))
    (S2 : ∀ z, (u i, z) ∈ dirEdges N.faces →
      sec N (u i) (tt (next j)) z ≤ sec N (u i) (tt (next j)) (tt (R223.prev j)) →
      z ≠ u (R223.prev i) ∧ z ≠ u (next i))
    (S3 : ∀ z, (u i, z) ∈ dirEdges N.faces →
      sec N (u i) (tt (next j)) z < sec N (u i) (tt (next j)) (tt (R223.prev j)) →
      InPieces {t} (N.faceOf (u i) z)) :
    TourInv N r (insert t I) (splice u tt i j) := by
  have ha := two_le_of_pausefree hu.mov i
  have hb := two_le_of_pausefree ht.mov j
  have hST := spliceTurn (N := N) u tt i j hu.row ht.row hu.mov ht.mov hij
  set x := u i with hx
  have hp := nbr_prev hu.row hu.mov i
  have hq := nbr_next hu.row hu.mov i
  have hq' : (x, tt (next j)) ∈ dirEdges N.faces := by rw [hij]; exact nbr_next ht.row ht.mov j
  have hp' : (x, tt (R223.prev j)) ∈ dirEdges N.faces := by rw [hij]; exact nbr_prev ht.row ht.mov j
  set p := u (R223.prev i)
  set q := u (next i)
  set q' := tt (next j)
  set p' := tt (R223.prev j)
  set D := (linkOf N.faces x).length
  -- the first left face of `t` lies in the right sector at `i`
  obtain ⟨z0, hz0, hfz, hlt⟩ := (inRS_iff hu.row hu.mov i _).mp S1
  have hz0q : z0 = q' := faceOf_inj hz0 hq' hfz
  rw [hz0q] at hlt
  have hcorner : cornerAt N u i = rcorner N x p q := rfl
  have hR : (N.nbrPos x p = N.nbrPos x q ∧ cornerAt N u i = D) ∨
      (N.nbrPos x p ≠ N.nbrPos x q ∧ cornerAt N u i = secN D (N.nbrPos x p) (N.nbrPos x q)) := by
    rw [hcorner, rcorner_eq hp hq]; split_ifs with h
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨h, rfl⟩
  have hA : sec N x q' p' = secN D (N.nbrPos x q') (N.nbrPos x p') := sec_eq_secN hq' hp'
  have h0 : secN D (N.nbrPos x p) (N.nbrPos x q') < cornerAt N u i := by rw [← sec_eq_secN hp hq']; exact hlt
  have hpA : sec N x q' p' < secN D (N.nbrPos x q') (N.nbrPos x p) := by
    by_contra hc; rw [← sec_eq_secN hq' hp] at hc
    exact (S2 p hp (by omega)).1 rfl
  have hqA : sec N x q' p' < secN D (N.nbrPos x q') (N.nbrPos x q) := by
    by_contra hc; rw [← sec_eq_secN hq' hq] at hc
    exact (S2 q hq (by omega)).2 rfl
  obtain ⟨hPQ', hP'Q, hsum, hcov⟩ := arith_same (N.nbrPos_lt hp) (N.nbrPos_lt hq) (N.nbrPos_lt hq')
    (N.nbrPos_lt hp') hR hA h0 hpA hqA
  have hpq' : p ≠ q' := fun e => hPQ' (by rw [e])
  have hp'q : p' ≠ q := fun e => hP'Q (by rw [e])
  have hord : sec N x p q' + sec N x q' p' + sec N x p' q = rcorner N x p q := by
    rw [sec_eq_secN hp hq', sec_eq_secN hp' hq, ← hcorner, ← hsum, hA]
  have hTurn := splice_same u tt i j hu.row ht.row hu.mov ht.mov hij hpq' hp'q hord
  have hvis := visits_splice u tt i j hij ha hb
  refine ⟨by omega, hST.1, hST.2.1, ?_, ?_, ?_, ?_⟩
  · -- darts
    intro G
    unfold dSum
    rw [splice_dsum u tt i j hij ha hb, Finset.sum_insert htI]
    have e1 := hu.darts G; have e2 := ht.darts G
    unfold dSum at e1 e2
    rw [e1, e2, Finset.sum_singleton]; ring
  · -- vertices
    intro v
    rw [hvis, hu.verts, ht.verts]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨it, hit, hv⟩ | ⟨it, rfl, hv⟩)
      · exact ⟨it, Or.inr hit, hv⟩
      · exact ⟨it, Or.inl rfl, hv⟩
    · rintro ⟨it, rfl | hit, hv⟩
      · exact Or.inr ⟨it, rfl, hv⟩
      · exact Or.inl ⟨it, hit, hv⟩
  · -- property (R)
    intro m f hf hvf hnot
    have hnotI : ¬ InPieces I f := fun h => hnot (h.mono (Finset.subset_insert _ _))
    have hnott : ¬ InPieces {t} f := fun h => hnot (h.mono (by simp))
    obtain hu' | ht' := (hvis _).mp ⟨m, rfl⟩
    · obtain ⟨k, hk⟩ := hu'
      obtain ⟨p1, hp1, hrs⟩ := hu.cover k f hf (hk ▸ hvf) hnotI
      by_cases hp1i : p1 = i
      · subst hp1i
        obtain ⟨z, hz, hfz', hzlt⟩ := (inRS_iff hu.row hu.mov _ f).mp hrs
        have hxv : x = splice u tt p1 j m := by rw [hx, hp1, hk]
        rw [← hx] at hz hfz' hzlt
        rcases hcov (N.nbrPos x z) (N.nbrPos_lt hz) (by rw [← sec_eq_secN hp hz]; exact hzlt) with c1 | c2 | c3
        · rw [← sec_eq_secN hq' hz] at c1
          exact absurd (hfz' ▸ S3 z hz c1) hnott
        · obtain ⟨m1, e⟩ := splice_tri_si u tt p1 j hij ha hb
          refine ⟨m1, (congrArg (fun y => y.2.1) e).trans hxv, hfz' ▸ inRS_of_tri e hp hz hpq' ?_⟩
          rw [sec_eq_secN hp hz, sec_eq_secN hp hq']; exact c2
        · obtain ⟨m1, e⟩ := splice_tri_tj u tt p1 j hij ha hb
          rw [← hij] at e
          refine ⟨m1, (congrArg (fun y => y.2.1) e).trans hxv, hfz' ▸ inRS_of_tri e hp' hz hp'q ?_⟩
          rw [sec_eq_secN hp' hz, sec_eq_secN hp' hq]; exact c3
      · obtain ⟨m1, e⟩ := splice_tri_s u tt i j hij ha hb p1 hp1i
        exact ⟨m1, (congrArg (fun y => y.2.1) e).trans (hp1.trans hk), (inRS_tri e f).mpr hrs⟩
    · by_cases hu' : ∃ k, u k = splice u tt i j m
      · obtain ⟨k, hk⟩ := hu'
        obtain ⟨p1, hp1, hrs⟩ := hu.cover k f hf (hk ▸ hvf) hnotI
        by_cases hp1i : p1 = i
        · subst hp1i
          obtain ⟨z, hz, hfz', hzlt⟩ := (inRS_iff hu.row hu.mov _ f).mp hrs
          have hxv : x = splice u tt p1 j m := by rw [hx, hp1, hk]
          rw [← hx] at hz hfz' hzlt
          rcases hcov (N.nbrPos x z) (N.nbrPos_lt hz) (by rw [← sec_eq_secN hp hz]; exact hzlt) with c1 | c2 | c3
          · rw [← sec_eq_secN hq' hz] at c1
            exact absurd (hfz' ▸ S3 z hz c1) hnott
          · obtain ⟨m1, e⟩ := splice_tri_si u tt p1 j hij ha hb
            refine ⟨m1, (congrArg (fun y => y.2.1) e).trans hxv, hfz' ▸ inRS_of_tri e hp hz hpq' ?_⟩
            rw [sec_eq_secN hp hz, sec_eq_secN hp hq']; exact c2
          · obtain ⟨m1, e⟩ := splice_tri_tj u tt p1 j hij ha hb
            rw [← hij] at e
            refine ⟨m1, (congrArg (fun y => y.2.1) e).trans hxv, hfz' ▸ inRS_of_tri e hp' hz hp'q ?_⟩
            rw [sec_eq_secN hp' hz, sec_eq_secN hp' hq]; exact c3
        · obtain ⟨m1, e⟩ := splice_tri_s u tt i j hij ha hb p1 hp1i
          exact ⟨m1, (congrArg (fun y => y.2.1) e).trans (hp1.trans hk), (inRS_tri e f).mpr hrs⟩
      · obtain ⟨k, hk⟩ := ht'
        obtain ⟨p1, hp1, hrs⟩ := ht.cover k f hf (hk ▸ hvf) hnott
        have hp1j : p1 ≠ j := by
          rintro rfl; exact hu' ⟨i, hij.trans (hp1.trans hk)⟩
        obtain ⟨m1, e⟩ := splice_tri_t u tt i j hij ha hb p1 hp1j
        exact ⟨m1, (congrArg (fun y => y.2.1) e).trans (hp1.trans hk), (inRS_tri e f).mpr hrs⟩
  · -- turning
    rw [hTurn]
    have hnn := Net.deficit_nonneg (N := N) h6
    have hxI : x ∈ R229s.closedItems I := by
      obtain ⟨it, hit, hv⟩ := (hu.verts x).mp ⟨i, rfl⟩
      exact mem_closedItems hit (Finset.mem_inter.mp hv).1
    have hxt : x ∈ R229s.itemVerts t := by
      obtain ⟨it, hit, hv⟩ := (ht.verts x).mp ⟨j, hij.symm⟩
      rw [Finset.mem_singleton.mp hit] at hv
      exact (Finset.mem_inter.mp hv).1
    have hcl : R229s.closedItems (insert t I) = R229s.itemVerts t ∪ R229s.closedItems I := by
      unfold R229s.closedItems; rw [Finset.biUnion_insert]
    have hcl1 : R229s.closedItems ({t} : Finset (R229s.Item n)) = R229s.itemVerts t := by
      unfold R229s.closedItems; rw [Finset.singleton_biUnion]
    have hU := Finset.sum_union_inter (s₁ := R229s.itemVerts t) (s₂ := R229s.closedItems I) (f := N.deficit)
    have hX : N.deficit x ≤ ∑ v ∈ R229s.itemVerts t ∩ R229s.closedItems I, N.deficit v :=
      Finset.single_le_sum (fun v _ => hnn v) (Finset.mem_inter.mpr ⟨hxt, hxI⟩)
    have h1 := hu.turn
    have h2 := ht.turn
    rw [hcl1] at h2
    rw [hcl]
    have hd := deg_eq (N := N) x
    linarith

end Chambers.R232o
