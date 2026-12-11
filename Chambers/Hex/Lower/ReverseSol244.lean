import Chambers.Hex.Lower.StripBaseSol244
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R244Sol
open Lat R237 R238 R239 R240Sol R242Sol R242O R243O R243Sol
variable {n : ℕ} {N : Net n}

def reverseSweep {c : ℕ} (S : EdgeSweep N c) : EdgeSweep N c where
  T := S.T
  row t := S.row t.rev
  diag t i := !(S.diag t.rev i)

@[simp] theorem reverseSweep_start {c : ℕ} (S : EdgeSweep N c) :
    (reverseSweep S).row 0=S.row (Fin.last S.T) := by
  change S.row (Fin.rev 0)=_
  congr 1
@[simp] theorem reverseSweep_stop {c : ℕ} (S : EdgeSweep N c) :
    (reverseSweep S).row (Fin.last S.T)=S.row 0 := by simp [reverseSweep]

theorem spans_reverse {a b c : Fin n} (h : N.Spans a b c) : N.Spans c b a := by
  rcases h with ⟨hab,hbc⟩|⟨hbc,hca⟩|⟨hca,hab⟩|⟨f,hf,hfm⟩
  · exact Or.inr (Or.inl ⟨hab.symm,by simpa only [hab] using hbc⟩)
  · exact Or.inl ⟨hbc.symm,by simpa only [hbc] using hca⟩
  · exact Or.inr (Or.inr (Or.inl ⟨hca.symm,by simpa only [hca] using hab⟩))
  · right; right; right
    refine ⟨f,hf,?_⟩
    rw [← PC.faceMatch_rot c b a f,area_swap hf b a c,PC.faceMatch_rot a b c f]
    omega

theorem square_spans_reverse (a b c d : Fin n) (di : Bool)
    (h : ∀ z∈squareTriangles a b c d di, N.Spans z.1 z.2.1 z.2.2)
    (z : Tri n) (hz : z∈squareTriangles d c b a (!di)) : N.Spans z.1 z.2.1 z.2.2 := by
  cases di <;> simp only [Bool.not_false,Bool.not_true,squareTriangles,Bool.false_eq_true,
    ↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hz h
  all_goals rcases hz with rfl|rfl
  all_goals apply spans_reverse
  all_goals first | exact h _ (Or.inl rfl) | exact h _ (Or.inr rfl)

def reverseStrip {c : ℕ} (P : Strip N c) : Strip N c where
  sweep := reverseSweep P.sweep
  rows t := P.rows t.rev
  vertical t i := by
    change N.Near (P.sweep.row t.castSucc.rev i) (P.sweep.row t.succ.rev i)
    rw [Fin.rev_castSucc,Fin.rev_succ]
    exact Net.near_symm (P.vertical t.rev i)
  spans := by
    intro x hx
    simp only [EdgeSweep.triangles,List.mem_flatMap,List.mem_finRange,true_and] at hx
    obtain ⟨t,i,hx⟩ := hx
    have hold : ∀ z∈P.sweep.square t.rev i, N.Spans z.1 z.2.1 z.2.2 :=
      fun z hz=>P.spans z (P.sweep.mem_triangles hz)
    simp only [EdgeSweep.square,reverseSweep,Fin.rev_castSucc,Fin.rev_succ] at hx
    unfold EdgeSweep.square at hold
    exact square_spans_reverse _ _ _ _ _ hold x hx

theorem squareCount_reverse {f : Tri n} (hf : f∈N.faces) (a b c d : Fin n) (di : Bool) :
    squareCount d c b a (!di) f = -squareCount a b c d di f := by
  cases di <;> simp only [squareCount,squareTriangles,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,↓reduceIte,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  all_goals
    have h1 := area_swap hf a b c
    have h2 := area_swap hf a c d
    have h3 := area_swap hf a b d
    have h4 := area_swap hf b c d
    simp only [PC.faceMatch_rot] at *
    omega

theorem reverseStrip_count {c : ℕ} (P : Strip N c) {f : Tri n} (hf : f∈N.faces) :
    (reverseStrip P).sweep.signedCount f= -P.sweep.signedCount f := by
  have hs (t : Fin P.sweep.T) (i : Fin c) :
      ((reverseStrip P).sweep.square t i |>.map (faceMatch · f)).sum =
        -((P.sweep.square t.rev i).map (faceMatch · f)).sum := by
    simp only [EdgeSweep.square,reverseStrip,reverseSweep,Fin.rev_castSucc,Fin.rev_succ]
    exact squareCount_reverse hf _ _ _ _ _
  simp only [EdgeSweep.signedCount_eq_sum,sum_map_flatMap,← Fin.sum_univ_def,hs,Finset.sum_neg_distrib]
  exact congrArg Neg.neg (Equiv.sum_comp Fin.revPerm
    (fun t : Fin P.sweep.T => ∑ i : Fin c, ((P.sweep.square t i).map (faceMatch · f)).sum))

end Chambers.R244Sol
