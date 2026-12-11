import Chambers.Hex.Lower.Flux238
import Chambers.Hex.Lower.Bridge238
import Chambers.SixNet.Upper.Audit180

/-!
For `X : List (Lat.Cross n)` with `CycAdj`, any choice of crossing ends,
and a vertex potential with λ(u)-λ(v) equal to the signed `Cross.e` count:
`q = λ + passageSum` is corner independent, `-q` is an `IsWinding`
of the forward row of ends, and every off-row u has winding level `-λ(u)`.
Thus the plus sign in item 394 gives the negative winding convention.
The list-level statement `levels_of_list` below uses exactly that interface.
-/
set_option maxHeartbeats 4000000
namespace Chambers.R239
open R237 R238
variable {n : ℕ} {N : Net n}

theorem passage_edge {f : Tri n} (hf : f ∈ N.faces)
    {a b c d u v r r' : Fin n}
    (he : (a,b) ∈ f.dirEdges) (he' : (d,c) ∈ f.dirEdges)
    (huv : (u,v) ∈ f.dirEdges)
    (hr : r = a ∨ r = b) (hr' : r' = c ∨ r' = d) :
    passage a b c d r r' u = -edgeVec r r' (u,v) +
      (if (a,b) = (u,v) ∧ r = u then 1 else 0) -
      (if (d,c) = (u,v) ∧ r' = u then 1 else 0) := by
  have hd := N.distinct f hf
  rcases f with ⟨p,q,t⟩
  obtain ⟨hpq,hqt,htp⟩ := hd
  have hqp := Ne.symm hpq
  have htq := Ne.symm hqt
  have hpt := Ne.symm htp
  simp only [Tri.dirEdges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he he' huv
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases he' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases huv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl <;>
    simp_all [passage,edgeVec,Prod.mk.injEq]

theorem passage_off {f : Tri n} (hf : f ∈ N.faces)
    {a b c d r r' u : Fin n}
    (he : (a,b) ∈ f.dirEdges) (he' : (d,c) ∈ f.dirEdges)
    (hr : r = a ∨ r = b) (hr' : r' = c ∨ r' = d)
    (hu : Corner f u) (hne : r ≠ u) (hne' : r' ≠ u) :
    passage a b c d r r' u = 0 := by
  have hd := N.distinct f hf
  rcases f with ⟨p,q,t⟩
  obtain ⟨hpq,hqt,htp⟩ := hd
  have hqp := Ne.symm hpq
  have htq := Ne.symm hqt
  have hpt := Ne.symm htp
  simp only [Tri.dirEdges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he he'
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases he' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl <;>
    rcases hu with rfl | rfl | rfl <;> simp_all [passage]

theorem edge_reverse (a b u v : Fin n) : edgeVec a b (v,u) = -edgeVec a b (u,v) := by
  simp only [edgeVec,Prod.mk.injEq,and_comm]
  ring

theorem edge_indicator (a b r u v : Fin n) :
    edgeVec a b (u,v) * (if r = u then 1 else 0) =
      (if (a,b) = (u,v) ∧ r = u then 1 else 0) -
      (if (b,a) = (u,v) ∧ r = u then 1 else 0) := by
  by_cases hr : r = u <;> simp [edgeVec,hr,Prod.mk.injEq,eq_comm]

theorem edge_weight (a b r u v : Fin n) (hr : r = a ∨ r = b) :
    edgeVec a b (u,v) * (if r = u then 1 else 0) +
      edgeVec a b (u,v) * (if r = v then 1 else 0) = -edgeVec b a (u,v) := by
  rcases hr with rfl | rfl <;> simp only [edgeVec,Prod.mk.injEq]
  all_goals split_ifs <;> grind

namespace CW
variable {m : ℕ} (R : CrossingWord N m)

def net (u v : Fin n) : ℤ := ∑ i : Fin m, edgeVec (R.right i) (R.left i) (u,v)

def Potential (lam : Fin n → ℤ) : Prop :=
  ∀ u v, (u,v) ∈ dirEdges N.faces → lam u - lam v = net R u v

def q (lam : Fin n → ℤ) (x : Fin m → Bool) (f : Tri n) : ℤ :=
  lam f.1 + R238.CrossingWord.passageSum R x f f.1

theorem flux_net {f : Tri n} (hf : f ∈ N.faces) {u v : Fin n}
    (huv : (u,v) ∈ f.dirEdges) : R238.CrossingWord.edgeFlux R f u v = net R u v := by
  unfold R238.CrossingWord.edgeFlux net edgeVec
  have ent (i : Fin m) : (R.left i,R.right i) = (u,v) → R.face i = f := by
    intro h
    exact N.face_unique (R.face_mem i) hf (h ▸ R.enter i) huv
  have ext (i : Fin m) : (R.right (next i),R.left (next i)) = (u,v) → R.face i = f := by
    intro h
    exact N.face_unique (R.face_mem i) hf (h ▸ R.leave i) huv
  calc
    _ = ∑ i : Fin m, ((if (R.right (next i),R.left (next i)) = (u,v) then (1:ℤ) else 0) -
        (if (R.left i,R.right i) = (u,v) then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : R.face i = f
      · simp [hi]
      · simp [hi, show (R.left i,R.right i) ≠ (u,v) from fun h => hi (ent i h),
          show (R.right (next i),R.left (next i)) ≠ (u,v) from fun h => hi (ext i h)]
    _ = _ := by
      rw [Finset.sum_sub_distrib, SixNetLower.sum_next (fun i => if (R.right i,R.left i) = (u,v) then (1:ℤ) else 0), ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Prod.mk.injEq]
      simp only [eq_comm, and_comm]

theorem corner_edge (lam : Fin n → ℤ) (hl : Potential R lam) (x : Fin m → Bool)
    {f : Tri n} (hf : f ∈ N.faces) {u v : Fin n} (huv : (u,v) ∈ f.dirEdges) :
    lam u + R238.CrossingWord.passageSum R x f u =
      lam v + R238.CrossingWord.passageSum R x f v := by
  have h := R238.CrossingWord.passageSum_flux R x hf huv
  rw [flux_net R hf huv] at h
  have h' := hl u v (N.mem_dirEdges_of_mem_face hf huv)
  omega

theorem q_corner (lam : Fin n → ℤ) (hl : Potential R lam) (x : Fin m → Bool)
    {f : Tri n} (hf : f ∈ N.faces) {u : Fin n} (hu : Corner f u) :
    q R lam x f = lam u + R238.CrossingWord.passageSum R x f u := by
  rcases f with ⟨a,b,c⟩
  rcases hu with rfl | rfl | rfl
  · rfl
  · exact corner_edge R lam hl x hf (by simp [Tri.dirEdges])
  · exact (corner_edge R lam hl x hf (u := u) (v := a) (by simp [Tri.dirEdges])).symm

def faceChain (x : Fin m → Bool) (f : Tri n) (u v : Fin n) : ℤ :=
  ∑ i : Fin m, if R.face i = f then edgeVec (R.row x i) (R.row x (next i)) (u,v) else 0

def endFlux (x : Fin m → Bool) (u v z : Fin n) : ℤ :=
  ∑ i : Fin m, edgeVec (R.left i) (R.right i) (u,v) * (if R.row x i = z then 1 else 0)

theorem sum_edge (x : Fin m → Bool) {f : Tri n} (hf : f ∈ N.faces)
    {u v : Fin n} (huv : (u,v) ∈ f.dirEdges) :
    R238.CrossingWord.passageSum R x f u = -faceChain R x f u v + endFlux R x u v u := by
  have ent (i : Fin m) : (R.left i,R.right i) = (u,v) → R.face i = f := by
    intro h
    exact N.face_unique (R.face_mem i) hf (h ▸ R.enter i) huv
  have ext (i : Fin m) : (R.right (next i),R.left (next i)) = (u,v) → R.face i = f := by
    intro h
    exact N.face_unique (R.face_mem i) hf (h ▸ R.leave i) huv
  have local_id (i : Fin m) :
      (if R.face i = f then R238.CrossingWord.passageAt R x i u else 0) =
      -(if R.face i = f then edgeVec (R.row x i) (R.row x (next i)) (u,v) else 0) +
      (if (R.left i,R.right i) = (u,v) ∧ R.row x i = u then 1 else 0) -
      (if (R.right (next i),R.left (next i)) = (u,v) ∧ R.row x (next i) = u then 1 else 0) := by
    by_cases hi : R.face i = f
    · simp only [hi,if_true,R238.CrossingWord.passageAt]
      exact passage_edge hf (hi ▸ R.enter i) (hi ▸ R.leave i) huv
        (R.row_end x i) (R.row_end x (next i))
    · have h1 := mt (ent i) hi
      have h2 := mt (ext i) hi
      simp [hi,h1,h2]
  unfold R238.CrossingWord.passageSum
  simp_rw [local_id]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    SixNetLower.sum_next (fun i => if (R.right i,R.left i) = (u,v) ∧ R.row x i = u then (1:ℤ) else 0)]
  unfold faceChain endFlux
  rw [show ∑ i : Fin m, edgeVec (R.left i) (R.right i) (u,v) *
      (if R.row x i = u then 1 else 0) =
      (∑ i : Fin m, if (R.left i,R.right i) = (u,v) ∧ R.row x i = u then (1:ℤ) else 0) -
      ∑ i : Fin m, if (R.right i,R.left i) = (u,v) ∧ R.row x i = u then (1:ℤ) else 0 from by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact edge_indicator _ _ _ _ _]
  ring

theorem corner_pair {f : Tri n} {a b : Fin n} (ha : Corner f a) (hb : Corner f b) (hne : a ≠ b) :
    (a,b) ∈ f.dirEdges ∨ (b,a) ∈ f.dirEdges := by
  rcases f with ⟨p,q,r⟩
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp_all [Tri.dirEdges]

theorem faceChain_pair (x : Fin m → Bool) {u v : Fin n} (huv : (u,v) ∈ dirEdges N.faces) :
    faceChain R x (N.faceOf u v) u v + faceChain R x (N.faceOf v u) u v =
      Net.walkChain (R.row x) (u,v) := by
  have hfu := N.faceOf_spec huv
  have hgv := N.faceOf_spec (N.dirEdges_symm _ huv)
  have hfg := N.faceOf_ne_swap huv
  unfold faceChain Net.walkChain
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hif : R.face i = N.faceOf u v
  · simp [hif,hfg]
  by_cases hig : R.face i = N.faceOf v u
  · simp [hig,hfg.symm]
  have hstep : edgeVec (R.row x i) (R.row x (next i)) (u,v) = 0 := by
    have hc := R.row_corner x i
    have hno : ¬ (R.row x i = u ∧ R.row x (next i) = v) ∧
        ¬ (R.row x i = v ∧ R.row x (next i) = u) := by
      constructor <;> rintro ⟨h1,h2⟩
      all_goals rw [h1,h2] at hc
      all_goals have hne : u ≠ v := fun h =>
        Tri.not_mem_swap (N.distinct _ hfu.1) hfu.2 (by simpa [h] using hfu.2)
      · rcases corner_pair hc.1 hc.2 hne with h | h
        · exact hif (N.faceOf_eq_of_mem (R.face_mem i) h).symm
        · exact hig (N.faceOf_eq_of_mem (R.face_mem i) h).symm
      · rcases corner_pair hc.2 hc.1 hne with h | h
        · exact hif (N.faceOf_eq_of_mem (R.face_mem i) h).symm
        · exact hig (N.faceOf_eq_of_mem (R.face_mem i) h).symm
    simp only [edgeVec,Prod.mk.injEq]
    simp [show ¬(u = R.row x i ∧ v = R.row x (next i)) from fun h => hno.1 ⟨h.1.symm,h.2.symm⟩,
      show ¬(u = R.row x (next i) ∧ v = R.row x i) from fun h => hno.2 ⟨h.2.symm,h.1.symm⟩]
  simp [hif,hig,hstep]

theorem endFlux_pair (x : Fin m → Bool) (u v : Fin n) :
    endFlux R x u v u + endFlux R x u v v = -net R u v := by
  unfold endFlux net
  rw [← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact edge_weight _ _ _ _ _ (R.row_end x i)

theorem q_difference (lam : Fin n → ℤ) (hl : Potential R lam) (x : Fin m → Bool)
    {u v : Fin n} (huv : (u,v) ∈ dirEdges N.faces) :
    q R lam x (N.faceOf u v) - q R lam x (N.faceOf v u) = -Net.walkChain (R.row x) (u,v) := by
  have hf := N.faceOf_spec huv
  have hg := N.faceOf_spec (N.dirEdges_symm _ huv)
  have hu : Corner (N.faceOf u v) u := by
    simpa [Corner,Tri.verts] using (Tri.mem_verts_of_mem_dirEdges hf.2).1
  have hv : Corner (N.faceOf v u) v := by
    simpa [Corner,Tri.verts] using (Tri.mem_verts_of_mem_dirEdges hg.2).1
  rw [q_corner R lam hl x hf.1 hu,q_corner R lam hl x hg.1 hv,
    sum_edge R x hf.1 hf.2,sum_edge R x hg.1 hg.2]
  have hs : faceChain R x (N.faceOf v u) v u = -faceChain R x (N.faceOf v u) u v := by
    unfold faceChain
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs
    · rw [edge_reverse]
    · simp
  have he : endFlux R x v u v = -endFlux R x u v v := by
    unfold endFlux
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [edge_reverse]
    ring
  rw [hs,he]
  have h1 := faceChain_pair R x huv
  have h2 := endFlux_pair R x u v
  have h3 := hl u v huv
  omega

theorem neg_q_winding (lam : Fin n → ℤ) (hl : Potential R lam) (x : Fin m → Bool) :
    N.IsWinding (R.row x) (fun f => -q R lam x f) := by
  apply R180.winding_of_differences (R.row_valid x)
  intro u v huv
  have h := q_difference R lam hl x huv
  omega

theorem off_level (lam : Fin n → ℤ) (hl : Potential R lam) (x : Fin m → Bool)
    {u : Fin n} (hoff : ∀ i, R.row x i ≠ u) :
    u ∈ N.levelSet (R.row x) (fun f => -q R lam x f) (-lam u) := by
  simp only [Net.levelSet,Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨hoff,fun f hf hu => ?_⟩
  have hc : Corner f u := by simpa [Corner,Tri.verts] using hu
  rw [q_corner R lam hl x hf hc]
  have hz : R238.CrossingWord.passageSum R x f u = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : R.face i = f
    · simp only [hi,if_true,R238.CrossingWord.passageAt]
      exact passage_off hf (hi ▸ R.enter i) (hi ▸ R.leave i)
        (R.row_end x i) (R.row_end x (next i)) hc (hoff i) (hoff (next i))
    · simp [hi]
  rw [hz,add_zero]

end CW

/-- Signed crossing count in the original list representation. -/
def netOf (X : List (Lat.Cross n)) (u v : Fin n) : ℤ :=
  (X.map fun c => edgeVec c.e.1 c.e.2 (u,v)).sum

theorem netOf_bridge (X : List (Lat.Cross n)) (ha : Lat.CycAdj N X) (u v : Fin n) :
    CW.net (crossingWordOf X ha) u v = netOf X u v := by
  change (∑ i : Fin X.length, edgeVec (X.get i).e.1 (X.get i).e.2 (u,v)) = _
  unfold netOf
  rw [← List.sum_ofFn]
  calc
    _ = (List.map (fun c : Lat.Cross n => edgeVec c.e.1 c.e.2 (u,v)) (List.ofFn X.get)).sum := by
      rw [List.map_ofFn]
      rfl
    _ = _ := by rw [List.ofFn_get]

/-- An arbitrary endpoint selection, including selections at returns. -/
def endChoice (X : List (Lat.Cross n)) (r : Fin X.length → Fin n) (i : Fin X.length) : Bool :=
  decide (r i = (X.get i).e.1)

theorem endChoice_row (X : List (Lat.Cross n)) (ha : Lat.CycAdj N X)
    (r : Fin X.length → Fin n) (hr : ∀ i, r i = (X.get i).e.1 ∨ r i = (X.get i).e.2) :
    (crossingWordOf X ha).row (endChoice X r) = r := by
  funext i
  change (if endChoice X r i then (X.get i).e.1 else (X.get i).e.2) = r i
  simp only [endChoice,decide_eq_true_eq]
  split_ifs with hi
  · exact hi.symm
  · exact ((hr i).resolve_left hi).symm

/-- Part 3 for List Cross, with the existing plus-passage convention.
The output winding and its levels carry a minus sign. -/
theorem levels_of_list (X : List (Lat.Cross n)) (ha : Lat.CycAdj N X)
    (r : Fin X.length → Fin n) (hr : ∀ i, r i = (X.get i).e.1 ∨ r i = (X.get i).e.2)
    (lam : Fin n → ℤ)
    (hl : ∀ u v, (u,v) ∈ dirEdges N.faces → lam u - lam v = netOf X u v) :
    let R := crossingWordOf X ha
    let x := endChoice X r
    (∀ f ∈ N.faces, ∀ u ∈ f.verts,
      CW.q R lam x f = lam u + R238.CrossingWord.passageSum R x f u) ∧
    N.IsWinding r (fun f => -CW.q R lam x f) ∧
    (∀ u, (∀ i, r i ≠ u) → u ∈ N.levelSet r (fun f => -CW.q R lam x f) (-lam u)) := by
  dsimp only
  have hp : CW.Potential (crossingWordOf X ha) lam := by
    intro u v huv
    rw [netOf_bridge]
    exact hl u v huv
  have he := endChoice_row X ha r hr
  refine ⟨?_,?_,?_⟩
  · intro f hf u hu
    exact CW.q_corner _ lam hp _ hf (by simpa [Corner,Tri.verts] using hu)
  · simpa only [he] using CW.neg_q_winding (crossingWordOf X ha) lam hp (endChoice X r)
  · intro u hoff
    have h := CW.off_level (crossingWordOf X ha) lam hp (endChoice X r) (u := u)
    simpa only [he] using h (by simpa only [he] using hoff)

/-- Equivalently: reverse the sign of the vertex potential and subtract passages.
This form gives exactly the level `lam u`, for use in Theorem P. -/
theorem levels_of_list_positive (X : List (Lat.Cross n)) (ha : Lat.CycAdj N X)
    (r : Fin X.length → Fin n) (hr : ∀ i, r i = (X.get i).e.1 ∨ r i = (X.get i).e.2)
    (lam : Fin n → ℤ)
    (hl : ∀ u v, (u,v) ∈ dirEdges N.faces → lam u - lam v = -netOf X u v) :
    let R := crossingWordOf X ha
    let x := endChoice X r
    let Q := fun f => -CW.q R (fun u => -lam u) x f
    (∀ f ∈ N.faces, ∀ u ∈ f.verts,
      Q f = lam u - R238.CrossingWord.passageSum R x f u) ∧
    N.IsWinding r Q ∧
    (∀ u, (∀ i, r i ≠ u) → u ∈ N.levelSet r Q (lam u)) := by
  have hp : ∀ u v, (u,v) ∈ dirEdges N.faces → -lam u - -lam v = netOf X u v := by
    intro u v huv
    have h := hl u v huv
    omega
  obtain ⟨h1,h2,h3⟩ := levels_of_list X ha r hr (fun u => -lam u) hp
  refine ⟨?_,h2,?_⟩
  · intro f hf u hu
    dsimp only
    rw [h1 f hf u hu]
    ring
  · simpa only [neg_neg] using h3

end Chambers.R239
