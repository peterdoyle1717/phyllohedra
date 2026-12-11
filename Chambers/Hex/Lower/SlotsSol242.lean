import Chambers.Hex.Lower.MeshSol242
import Chambers.Hex.Lower.Track239
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R242Sol
open Lat R237 R238 R239 R240Sol R241Sol
variable {n : ℕ} {N : Net n}

def previous {c : ℕ} : Fin c → Fin c :=
  (Equiv.ofBijective next (Finite.injective_iff_bijective.mp SixNetLower.next_injective)).symm
@[simp] theorem next_previous {c : ℕ} (j : Fin c) : next (previous j) = j :=
  (Equiv.ofBijective (next : Fin c → Fin c) (Finite.injective_iff_bijective.mp SixNetLower.next_injective)).apply_symm_apply j
@[simp] theorem previous_next {c : ℕ} (j : Fin c) : previous (next j) = j :=
  Equiv.symm_apply_apply _ j

theorem near_corners242 {F : Tri n} (hF : F ∈ N.faces) {a b : Fin n}
    (ha : Corner F a) (hb : Corner F b) : N.Near a b := by
  by_cases h : a=b
  · exact Or.inl h
  rcases CW.corner_pair ha hb h with h | h
  · exact Or.inr (N.mem_dirEdges_of_mem_face hF h)
  · exact Or.inr (N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hF h))

theorem stationary_spans242 {a b : Fin n} (h : N.Near a b) (d : Bool) :
    ∀ z ∈ squareTriangles a b b a d, N.Spans z.1 z.2.1 z.2.2 := by
  cases d <;> simp only [squareTriangles,Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false]
  all_goals rintro z (rfl | rfl)
  all_goals first
    | exact Or.inl ⟨rfl,h⟩
    | exact Or.inl ⟨rfl,Net.near_symm h⟩
    | exact Or.inr (Or.inl ⟨rfl,Net.near_symm h⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))

def rotateStrip {c : ℕ} (r : Fin c → Fin n) (hr : N.IsRow r) : Strip N c where
  sweep := twoRows N r (fun i => r (next i)) (fun _ => true)
  rows := by
    intro t
    change N.IsRow (if t.val=0 then r else fun i => r (next i))
    split
    · exact hr
    · exact fun i => hr (next i)
  vertical := by
    intro t i
    change Fin 1 at t
    have ht : t=0 := Subsingleton.elim _ _
    subst t
    exact hr i
  spans := by
    intro z hz
    simp only [EdgeSweep.triangles,List.mem_flatMap,List.mem_finRange,true_and] at hz
    obtain ⟨t,i,hz⟩ := hz
    rw [twoRows_square] at hz
    simp only [squareTriangles,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact Or.inr (Or.inl ⟨rfl,Net.near_symm (hr i)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,hr (next i)⟩))

theorem rotateStrip_count {c : ℕ} (r : Fin c → Fin n) (hr : N.IsRow r)
    {g : Tri n} (hg : g ∈ N.faces) : (rotateStrip r hr).sweep.signedCount g = 0 := by
  rw [show (rotateStrip r hr).sweep = twoRows N r (fun i => r (next i)) (fun _ => true) from rfl,twoRows_count]
  apply Finset.sum_eq_zero
  intro i _
  simp [squareCount,squareTriangles,(fm_zero hg (r i) (r (next i))).2.1,
    (fm_zero hg (r (next i)) (r (next (next i)))).2.2]

theorem rotateStrip_carried {c : ℕ} (r : Fin c → Fin n) :
    ∃ k, red (List.ofFn (fun i => r (next i))) = (red (List.ofFn r)).rotate k := by
  rw [ofFn_next]
  exact red_rotate_one _

def replaceSlot {c : ℕ} (r : Fin c → Fin n) (j : Fin c) (b : Fin n) : Fin c → Fin n :=
  fun i => if i=j then b else r i

theorem replaceSlot_cell {c : ℕ} (r : Fin c → Fin n) (j i : Fin c) (b : Fin n)
    {g : Tri n} (hg : g ∈ N.faces) :
    squareCount (r i) (r (next i)) (replaceSlot r j b (next i)) (replaceSlot r j b i) false g =
      (if next i=j then faceMatch (r i,r j,b) g else 0) +
      (if i=j then faceMatch (r j,r (next i),b) g else 0) := by
  by_cases hi : i=j <;> by_cases hn : next i=j
  · subst i
    simp [replaceSlot,hn,squareCount,squareTriangles,(fm_zero hg (r j) b).1,(fm_zero hg (r j) b).2.1]
  · subst i
    simp [replaceSlot,hn,squareCount,squareTriangles,(fm_zero hg (r j) (r (next j))).2.1]
  · simp only [replaceSlot,hi,hn,if_false,if_true,zero_add,add_zero]
    rw [← hn]
    simp [squareCount,squareTriangles,(fm_zero hg (r i) b).2.2]
  · simp only [replaceSlot,hi,hn,if_false,zero_add]
    exact stationary_count hg false

theorem replaceSlot_count {c : ℕ} (r : Fin c → Fin n) (j : Fin c) (b : Fin n)
    {g : Tri n} (hg : g ∈ N.faces) :
    (twoRows N r (replaceSlot r j b) (fun _ => false)).signedCount g =
      faceMatch (r (previous j),r j,b) g + faceMatch (r j,r (next j),b) g := by
  rw [twoRows_count]
  simp_rw [replaceSlot_cell r j _ b hg]
  rw [Finset.sum_add_distrib]
  have hx : (∑ i : Fin c, if next i=j then faceMatch (r i,r j,b) g else 0) =
      faceMatch (r (previous j),r j,b) g := by
    have he : ∀ i : Fin c, next i=j ↔ i=previous j := by
      intro i
      constructor
      · intro h; simpa using congrArg previous h
      · rintro rfl; simp
    simp_rw [he]
    simp
  rw [hx]
  simp

def replaceSlotStrip {c : ℕ} (r : Fin c → Fin n) (hr : N.IsRow r) (j : Fin c) (b : Fin n)
    {F : Tri n} (hF : F ∈ N.faces) (hprev : Corner F (r (previous j)))
    (hold : Corner F (r j)) (hnew : Corner F b) (hnext : Corner F (r (next j))) : Strip N c where
  sweep := twoRows N r (replaceSlot r j b) (fun _ => false)
  rows := by
    intro t
    change N.IsRow (if t.val=0 then r else replaceSlot r j b)
    split
    · exact hr
    · intro i
      by_cases hi : i=j <;> by_cases hn : next i=j
      · subst i
        simp only [replaceSlot,hn,↓reduceIte]
        exact Or.inl rfl
      · subst i
        simp only [replaceSlot,hn,↓reduceIte]
        exact near_corners242 hF hnew hnext
      · have hip : i=previous j := by simpa using congrArg previous hn
        simp only [replaceSlot,hi,hn,↓reduceIte]
        rw [hip]
        exact near_corners242 hF hprev hnew
      · simpa only [replaceSlot,hi,hn,↓reduceIte] using hr i
  vertical := by
    intro t i
    change Fin 1 at t
    have ht : t=0 := Subsingleton.elim _ _
    subst t
    change N.Near (r i) (replaceSlot r j b i)
    by_cases hi : i=j
    · subst i
      simp only [replaceSlot,↓reduceIte]
      exact near_corners242 hF hold hnew
    · exact Or.inl (by simp [replaceSlot,hi])
  spans := by
    intro z hz
    simp only [EdgeSweep.triangles,List.mem_flatMap,List.mem_finRange,true_and] at hz
    obtain ⟨t,i,hz⟩ := hz
    rw [twoRows_square] at hz
    by_cases hi : i=j
    · subst i
      have hc : Corner F (replaceSlot r j b (next j)) := by
        unfold replaceSlot
        split
        · exact hnew
        · exact hnext
      have hd : Corner F (replaceSlot r j b j) := by simpa [replaceSlot] using hnew
      simp only [squareTriangles,Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl
      all_goals apply Track.spans_corners hF <;> assumption
    · by_cases hn : next i=j
      · have hip : i=previous j := by simpa using congrArg previous hn
        have ha : Corner F (r i) := hip ▸ hprev
        have hb : Corner F (r (next i)) := hn ▸ hold
        have hc : Corner F (replaceSlot r j b (next i)) := by simpa [replaceSlot,hn] using hnew
        have hd : Corner F (replaceSlot r j b i) := by simpa [replaceSlot,hi] using ha
        simp only [squareTriangles,Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl | rfl
        all_goals apply Track.spans_corners hF <;> assumption
      · simp only [replaceSlot,hi,hn,↓reduceIte] at hz
        exact stationary_spans242 (hr i) false z hz

theorem pauseSlide_count {c : ℕ} (r : Fin c → Fin n) (j : Fin c)
    (h : r (previous j) = r j) {g : Tri n} (hg : g ∈ N.faces) :
    (twoRows N r (replaceSlot r j (r (next j))) (fun _ => false)).signedCount g = 0 := by
  rw [replaceSlot_count r j _ hg,h]
  simp only [(fm_zero hg (r j) (r (next j))).1,(fm_zero hg (r j) (r (next j))).2.1,add_zero]

theorem pause_slide {c : ℕ} (r : Fin c → Fin n) (hr : N.IsRow r) (j : Fin c)
    (h : r (previous j) = r j) :
    ∃ P : Strip N c, P.sweep.row 0 = r ∧
      P.sweep.row (Fin.last P.sweep.T) = replaceSlot r j (r (next j)) ∧
      ∀ g ∈ N.faces, P.sweep.signedCount g = 0 := by
  obtain ⟨F,hF,ha,hb⟩ := N.exists_face_of_near (hr j)
  have ha' : Corner F (r j) := by
    simpa only [Corner,Tri.verts,Finset.mem_insert,Finset.mem_singleton] using ha
  have hb' : Corner F (r (next j)) := by
    simpa only [Corner,Tri.verts,Finset.mem_insert,Finset.mem_singleton] using hb
  refine ⟨replaceSlotStrip r hr j (r (next j)) hF (h ▸ ha') ha' hb' hb',rfl,rfl,?_⟩
  exact fun g hg => pauseSlide_count r j h hg

def constantStrip {c : ℕ} (a b : Fin n) (hab : N.Near a b) : Strip N c where
  sweep := twoRows N (fun _ => a) (fun _ => b) (fun _ => false)
  rows := by
    intro t
    change N.IsRow (if t.val=0 then (fun _ : Fin c => a) else fun _ => b)
    split <;> intro i <;> exact Or.inl rfl
  vertical := by
    intro t i
    change Fin 1 at t
    have ht : t=0 := Subsingleton.elim _ _
    subst t
    exact hab
  spans := by
    intro z hz
    simp only [EdgeSweep.triangles,List.mem_flatMap,List.mem_finRange,true_and] at hz
    obtain ⟨t,i,hz⟩ := hz
    rw [twoRows_square] at hz
    simp only [squareTriangles,Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact Or.inl ⟨rfl,hab⟩
    · exact Or.inr (Or.inl ⟨rfl,Net.near_symm hab⟩)

theorem constantStrip_count {c : ℕ} (a b : Fin n) (hab : N.Near a b)
    {g : Tri n} (hg : g ∈ N.faces) : (constantStrip (c := c) a b hab).sweep.signedCount g = 0 := by
  change (twoRows N (fun _ : Fin c => a) (fun _ => b) (fun _ => false)).signedCount g = 0
  rw [twoRows_count]
  simp [squareCount,squareTriangles,(fm_zero hg a b).1,(fm_zero hg a b).2.1]
end Chambers.R242Sol
