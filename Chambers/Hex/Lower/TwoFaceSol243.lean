import Chambers.Hex.Lower.SlotsSol242
import Chambers.Hex.Lower.LemmaBR242
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R243Sol
open Lat R237 R238 R239 R240Sol R241Sol R242Sol
variable {n : ℕ} {N : Net n}

theorem inFace_corners {p a b : Fin n} (h : R242O.InFace N p a b) :
    ∃ F ∈ N.faces, Corner F p ∧ Corner F a ∧ Corner F b := by
  simpa [R242O.InFace, IsCorner, Corner] using h

def twoFaceStrip {c : ℕ} (r : Fin c → Fin n) (hr : N.IsRow r) (j : Fin c) (b : Fin n)
    (hp : R242O.InFace N (r (previous j)) (r j) b)
    (hq : R242O.InFace N (r j) (r (next j)) b) : Strip N c where
  sweep := twoRows N r (replaceSlot r j b) (fun _ => false)
  rows := by
    obtain ⟨F,hF,hp,ha,hb⟩ := inFace_corners hp
    obtain ⟨G,hG,ha',hq,hb'⟩ := inFace_corners hq
    intro t
    change N.IsRow (if t.val=0 then r else replaceSlot r j b)
    split
    · exact hr
    · intro i
      by_cases hi : i=j <;> by_cases hn : next i=j
      · subst i; simp only [replaceSlot,hn,↓reduceIte]; exact Or.inl rfl
      · subst i; simp only [replaceSlot,hn,↓reduceIte]
        exact near_corners242 hG hb' hq
      · have hip : i=previous j := by simpa using congrArg previous hn
        simp only [replaceSlot,hi,hn,↓reduceIte]; rw [hip]
        exact near_corners242 hF hp hb
      · simpa only [replaceSlot,hi,hn,↓reduceIte] using hr i
  vertical := by
    obtain ⟨F,hF,_,ha,hb⟩ := inFace_corners hp
    intro t i
    change Fin 1 at t
    have ht : t=0 := Subsingleton.elim _ _
    subst t
    change N.Near (r i) (replaceSlot r j b i)
    by_cases hi : i=j
    · subst i; simp only [replaceSlot,↓reduceIte]; exact near_corners242 hF ha hb
    · exact Or.inl (by simp [replaceSlot,hi])
  spans := by
    obtain ⟨F,hF,hp,ha,hb⟩ := inFace_corners hp
    obtain ⟨G,hG,ha',hq,hb'⟩ := inFace_corners hq
    intro z hz
    simp only [EdgeSweep.triangles,List.mem_flatMap,List.mem_finRange,true_and] at hz
    obtain ⟨t,i,hz⟩ := hz
    rw [twoRows_square] at hz
    by_cases hi : i=j
    · subst i
      by_cases hn : next j=j
      · simp only [replaceSlot,hn,↓reduceIte,squareTriangles,Bool.false_eq_true,
          List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl | rfl
        · exact Or.inl ⟨rfl,near_corners242 hG ha' hb'⟩
        · exact Or.inr (Or.inl ⟨rfl,near_corners242 hG hb' ha'⟩)
      · simp only [replaceSlot,hn,↓reduceIte,squareTriangles,Bool.false_eq_true,
          List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl | rfl
        · exact Or.inr (Or.inl ⟨rfl,Net.near_symm (hr j)⟩)
        · exact Track.spans_corners hG ha' hq hb'
    · by_cases hn : next i=j
      · have hip : i=previous j := by simpa using congrArg previous hn
        simp only [replaceSlot,hi,hn,↓reduceIte,squareTriangles,Bool.false_eq_true,
          List.mem_cons,List.not_mem_nil,or_false] at hz
        rw [hip] at hz
        rcases hz with rfl | rfl
        · exact Track.spans_corners hF hp ha hb
        · exact Or.inr (Or.inr (Or.inl ⟨rfl,near_corners242 hF hp hb⟩))
      · simp only [replaceSlot,hi,hn,↓reduceIte] at hz
        exact stationary_spans242 (hr i) false z hz

theorem twoFaceStrip_count {c : ℕ} (r : Fin c → Fin n) (hr : N.IsRow r) (j : Fin c) (b : Fin n)
    (hp : R242O.InFace N (r (previous j)) (r j) b)
    (hq : R242O.InFace N (r j) (r (next j)) b) {g : Tri n} (hg : g ∈ N.faces) :
    (twoFaceStrip r hr j b hp hq).sweep.signedCount g =
      faceMatch (r (previous j),r j,b) g + faceMatch (r j,r (next j),b) g :=
  replaceSlot_count r j b hg

end Chambers.R243Sol
