import Chambers.SixNet.Upper.Peel180
import Chambers.SixNet.Upper.Region181

/-! Actual strips computed from cyclic vertex links. A sector length is the
number of link steps from the outgoing boundary neighbour to the incoming one.
No residual-disc existence or face-uniqueness property is a field here. -/
namespace Chambers.R182
open PC
variable {n c : ℕ} {N : Net n}

/-- An oriented link pair rotates with its actual supplied face. -/
theorem link_rotate {v a b : Fin n} (h : (a,b) ∈ linkOf N.faces v) :
    (b,v) ∈ linkOf N.faces a := by
  obtain ⟨f,hf,hl⟩ := mem_linkOf.mp h
  apply mem_linkOf.mpr
  refine ⟨f,hf,?_⟩
  obtain ⟨x,y,z⟩ := f
  have hd := N.distinct _ hf
  simp only [Tri.linkAt] at hl ⊢
  split_ifs at hl with h1 h2 h3
  · obtain ⟨rfl,rfl⟩ := Option.some.inj hl
    subst h1
    split_ifs <;> simp_all
  · obtain ⟨rfl,rfl⟩ := Option.some.inj hl
    subst h2
    split_ifs <;> simp_all
  · obtain ⟨rfl,rfl⟩ := Option.some.inj hl
    subst h3
    split_ifs <;> simp_all

/-- A link pair supplies the face triangle, with signed match plus one. -/
theorem link_match {v a b : Fin n} (h : (a,b) ∈ linkOf N.faces v) :
    ∃ f ∈ N.faces, faceMatch (v,a,b) f = 1 := by
  obtain ⟨f,hf,hl⟩ := mem_linkOf.mp h
  refine ⟨f,hf,?_⟩
  obtain ⟨x,y,z⟩ := f
  simp only [Tri.linkAt] at hl
  split_ifs at hl with h1 h2 h3
  · obtain ⟨rfl,rfl⟩ := Option.some.inj hl
    subst h1
    simp [faceMatch]
  · obtain ⟨rfl,rfl⟩ := Option.some.inj hl
    subst h2
    simp [faceMatch]
  · obtain ⟨rfl,rfl⟩ := Option.some.inj hl
    subst h3
    simp [faceMatch]

/-- A link pair spans its genuine triangle, as opposed to just three edges. -/
theorem link_spans {v a b : Fin n} (h : (a,b) ∈ linkOf N.faces v) : N.Spans v a b := by
  obtain ⟨f,hf,hm⟩ := link_match h
  exact Or.inr (Or.inr (Or.inr ⟨f,hf,by omega⟩))

/-- Every iterated link successor from a supplied neighbour is a neighbour. -/
theorem iterate_neighbour {v a : Fin n} (ha : (v,a) ∈ dirEdges N.faces) (k : ℕ) :
    (v,(N.succAt v)^[k] a) ∈ dirEdges N.faces := by
  induction k with
  | zero => exact ha
  | succ k ih => rw [Function.iterate_succ_apply']; exact N.succAt_mem ih

/-- The next row of an all-three-fan screw: slot `i` is the second successor
of the outgoing neighbour `R (next i)` in the supplied link at `R i`. -/
def screwRow (N : Net n) (R : Fin c → Fin n) (i : Fin c) : Fin n :=
  (N.succAt (R i))^[2] (R (next i))

/-- The third link step at the next corner reaches the current corner. This
is an equality of computed link iterates, not a hypothesis about a strip. -/
def ThreeSector (N : Net n) (R : Fin c → Fin n) : Prop :=
  ∀ i, (N.succAt (R (next i)))^[3] (R (next (next i))) = R i

/-- The first successor at one corner equals the second at the next corner.
This compatibility follows from rotating the common supplied face. -/
theorem screw_compat (R : Fin c → Fin n)
    (he : ∀ i, (R i,R (next i)) ∈ dirEdges N.faces) (hs : ThreeSector N R) (i : Fin c) :
    N.succAt (R i) (R (next i)) = screwRow N R (next i) := by
  have hn := iterate_neighbour (he (next i)) 2
  have h := N.mem_linkOf_succAt (N.mem_linkSupport_iff.mpr hn)
  have heq := hs i
  rw [Function.iterate_succ_apply'] at heq
  rw [heq] at h
  have hr := link_rotate (link_rotate h)
  exact N.succAt_eq_of_mem hr

/-- An all-three-fan contour has the actual simultaneous screw strip with no
extra slot. Both spanning triangles are derived from links and their common
face; neither triangle table is an input. This also permits repeated labels. -/
theorem screw_from_links (R : Fin c → Fin n)
    (he : ∀ i, (R i,R (next i)) ∈ dirEdges N.faces) (hs : ThreeSector N R) :
    GStep N R (screwRow N R) (fun _ => false) := by
  apply R180.screw_step
  · intro i
    rw [← screw_compat R he hs i]
    exact link_spans (N.mem_linkOf_succAt (N.mem_linkSupport_iff.mpr (he i)))
  · intro i
    rw [← screw_compat R he hs i]
    exact link_spans (N.mem_linkOf_succAt
      (N.mem_linkSupport_iff.mpr (N.succAt_mem (he i))))

/-- Updating the corner after `i` to `w` is an actual fixed-slot strip when
its incoming and outgoing two-face triangles span. The other squares are
stationary. This statement permits an apex already occurring in the row. -/
theorem corner_strip (R : Fin c → Fin n) (i : Fin c) (w : Fin n)
    (hr : N.IsRow R) (hne : next (next i) ≠ next i)
    (h1 : N.Spans (R i) (R (next i)) w)
    (h2 : N.Spans (R (next i)) (R (next (next i))) w) :
    GStep N R (Function.update R (next i) w)
      (fun j => if next j = next i then false else true) := by
  have hi : i ≠ next i := by intro h; exact hne (congrArg next h).symm
  have hout : Function.update R (next i) w (next (next i)) = R (next (next i)) :=
    Function.update_of_ne hne w R
  have ha : Function.update R (next i) w i = R i := Function.update_of_ne hi w R
  have hv : Function.update R (next i) w (next i) = w := by simp
  apply gstep_of hr
  · intro j
    by_cases hj : j = next i
    · subst j
      rw [hv,hout]
      exact near_symm (spans_near h2).2.1
    · rw [Function.update_of_ne hj]
      by_cases hk : next j = next i
      · have hh := EdgeSweep.scJ_next_inj hk
        subst j
        rw [hv]
        exact near_symm (spans_near h1).2.2
      · rw [Function.update_of_ne hk]
        exact hr j
  · intro j
    by_cases hj : j = next i
    · subst j
      rw [hv]
      exact (spans_near h2).2.2 |> near_symm
    · rw [Function.update_of_ne hj]
      exact near_refl _
  · intro j x hx
    by_cases hk : next j = next i
    · have hh := EdgeSweep.scJ_next_inj hk
      subst j
      simp only [hv,ha] at hx
      exact (R180.diamond_squares _ _ _ _ h1 h2).1 x (List.mem_append_left _ hx)
    · by_cases hj : j = next i
      · subst j
        simp only [if_neg hk,hv,hout] at hx
        exact (R180.diamond_squares _ _ _ _ h1 h2).1 x (List.mem_append_right _ hx)
      · rw [Function.update_of_ne hk,Function.update_of_ne hj,if_neg hk] at hx
        simp only [squareTriangles,if_true,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨rfl,hr j⟩))
        · exact Or.inl ⟨rfl,near_symm (hr j)⟩

/-- A fan-two sector computes its diamond apex as the first link successor.
Both active triangles, and hence the whole strip, follow from the links. -/
theorem diamond_from_link (R : Fin c → Fin n) (i : Fin c)
    (hr : N.IsRow R) (hne : next (next i) ≠ next i)
    (he : (R (next i),R (next (next i))) ∈ dirEdges N.faces)
    (hs : (N.succAt (R (next i)))^[2] (R (next (next i))) = R i) :
    GStep N R (Function.update R (next i)
      (N.succAt (R (next i)) (R (next (next i)))))
      (fun j => if next j = next i then false else true) := by
  have h2 := link_spans (N.mem_linkOf_succAt (N.mem_linkSupport_iff.mpr he))
  have h1 := link_spans (N.mem_linkOf_succAt
    (N.mem_linkSupport_iff.mpr (N.succAt_mem he)))
  change N.succAt (R (next i)) (N.succAt (R (next i)) (R (next (next i)))) = R i at hs
  rw [hs] at h1
  exact corner_strip R i _ hr hne (spans_rot (spans_rot h1)) h2

/-- A cycle with at least two slots never has its successor equal itself. -/
theorem next_ne_of_two (hc : 2 ≤ c) (i : Fin c) : next i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  change (i.val+1)%c=i.val at he
  rcases Nat.lt_or_ge (i.val+1) c with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at he; omega
  · have hh : i.val+1=c := by have := i.isLt; omega
    rw [hh,Nat.mod_self] at he; have := i.isLt; omega

/-- The link triangle starting at neighbour `a` matches the actual supplied
face `faceOf v a` with sign plus one. -/
theorem link_face_match {v a : Fin n} (he : (v,a) ∈ dirEdges N.faces) :
    faceMatch (v,a,N.succAt v a) (N.faceOf v a)=1 := by
  obtain ⟨f,hf,hm⟩ := link_match (N.mem_linkOf_succAt (N.mem_linkSupport_iff.mpr he))
  have hdir : (v,a) ∈ f.dirEdges :=
    (EdgeSweep.scJ_dirEdges_of_faceMatch (by simp [Tri.dirEdges])).1 hm
  rw [N.faceOf_eq_of_mem hf hdir]
  exact hm

/-- If the computed three-face sectors lie in `F`, every triangle recorded
by the computed screw is a supplied face in `F`, with sign plus one.
Distinctness of those faces is not asserted. -/
theorem screw_faces_in_region (F : Finset (Tri n)) (R : Fin c → Fin n)
    (he : ∀ i, (R i,R (next i)) ∈ dirEdges N.faces) (hs : ThreeSector N R)
    (hF : ∀ i k, k<3 → N.faceOf (R i) ((N.succAt (R i))^[k] (R (next i))) ∈ F) :
    ∀ x ∈ stepTris R (screwRow N R) (fun _ => false),
      ∃ f ∈ F, faceMatch x f=1 := by
  intro x hx
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hx
  simp only [squareTriangles,Bool.false_eq_true,if_false,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl
  · refine ⟨N.faceOf (R i) (R (next i)),?_,?_⟩
    · exact hF i 0 (by omega)
    · rw [← screw_compat R he hs i]
      exact link_face_match (he i)
  · refine ⟨N.faceOf (R i) (N.succAt (R i) (R (next i))),?_,?_⟩
    · exact hF i 1 (by omega)
    · rw [← screw_compat R he hs i]
      exact link_face_match (N.succAt_mem (he i))

end Chambers.R182
