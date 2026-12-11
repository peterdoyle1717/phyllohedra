import Chambers.Hex.Lower.MLinkSol244
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R244Sol
open Lat R237 R238 R239 R240Sol R242O R243Sol
variable {n : ℕ} {N : Net n}

abbrev Letter (n : ℕ) := (Fin n × Fin n) × Fin n

def decorated (X : List (Cross n)) (E : List (Fin n)) : List (Letter n) := (X.map Cross.e).zip E

noncomputable def pairH (N : Net n) (f : Tri n) (u : Fin n) (a b : Letter n) : ℤ :=
  if N.faceOf a.1.2 a.1.1 = f then
    passage a.1.2 a.1.1 b.1.2 b.1.1 a.2 b.2 u else 0

noncomputable def H (N : Net n) (X : List (Cross n)) (E : List (Fin n)) (f : Tri n) (u : Fin n) : ℤ :=
  cycSum (pairH N f u) (decorated X E)

noncomputable def q {c : ℕ} (L : CarriedLoop N c) (lam : Fin n → ℤ) (f : Tri n) : ℤ :=
  H N L.X L.E f f.1 - lam f.1

theorem zip_ofFn244 {α β : Type*} {m : ℕ} (a : Fin m → α) (b : Fin m → β) :
    (List.ofFn a).zip (List.ofFn b) = List.ofFn (fun i => (a i,b i)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem decorated_ofFn {m : ℕ} (X : Fin m → Cross n) (r : Fin m → Fin n) :
    decorated (List.ofFn X) (List.ofFn r) = List.ofFn (fun i => ((X i).e,r i)) := by
  simp only [decorated,List.map_ofFn,Function.comp_def,zip_ofFn244]

theorem cycSum_ofFn244 {α : Type*} {m : ℕ} (h : α → α → ℤ) (r : Fin m → α) :
    cycSum h (List.ofFn r) = ∑ i, h (r i) (r (next i)) := by
  unfold cycSum
  rw [cyc_eq_zip,← R238.ofFn_next r,zip_ofFn244,List.map_ofFn,List.sum_ofFn]
  rfl

/-- The list functional is exactly the stack's passage sum; crossing positions disappear. -/
theorem H_passage {X : List (Cross n)} (ha : CycAdj N X)
    (r : Fin X.length → Fin n) (hr : ∀ i, r i = (X.get i).e.1 ∨ r i = (X.get i).e.2)
    (f : Tri n) (u : Fin n) :
    H N X (List.ofFn r) f u =
      CrossingWord.passageSum (crossingWordOf X ha) (endChoice X r) f u := by
  let R := crossingWordOf X ha
  have he := endChoice_row X ha r hr
  unfold H
  have hd := decorated_ofFn X.get r
  rw [List.ofFn_get] at hd
  rw [hd,cycSum_ofFn244]
  unfold CrossingWord.passageSum
  apply Finset.sum_congr rfl
  intro i _
  have hface : R.face i = N.faceOf (X.get i).e.2 (X.get i).e.1 := by
    exact (N.faceOf_eq_of_mem (R.face_mem i) (R.enter i)).symm
  change pairH N f u ((X.get i).e,r i) ((X.get (next i)).e,r (next i)) = _
  simp only [pairH,← hface]
  split_ifs
  · simp only [CrossingWord.passageAt,he]
    rfl
  · rfl

theorem pot_to_CW {X : List (Cross n)} (ha : CycAdj N X) {lam : Fin n → ℤ}
    (hp : IsPot N X lam) : CW.Potential (crossingWordOf X ha) (fun u => -lam u) := by
  intro u v huv
  rw [netOf_bridge]
  have hh := hp (u,v) huv
  have he : netOf X u v = netX X (u,v) := by
    unfold netOf netX xsgn edgeVec
    simp only [Prod.mk.injEq]
    congr 2
    funext c
    rcases c with ⟨⟨a,b⟩,x⟩
    simp [Prod.mk.injEq,eq_comm,and_comm]
  rw [he]
  change -lam u - -lam v = _
  dsimp only at hh
  omega

/-- q = passageSum - lambda is the negative winding used by the strip count. -/
theorem q_winding {c : ℕ} (L : CarriedLoop N c) {lam : Fin n → ℤ}
    (hp : IsPot N L.X lam) : Track.NegativeWinding (N := N) L.E (q L lam) := by
  obtain ⟨r,hr,hends⟩ := R243O.carried_iff.mp L.ends
  have hh := CW.neg_q_winding (crossingWordOf L.X L.adj) (fun u => -lam u)
    (pot_to_CW L.adj hp) (endChoice L.X r)
  rw [endChoice_row L.X L.adj r hends] at hh
  have he : q L lam = CW.q (crossingWordOf L.X L.adj) (fun u => -lam u) (endChoice L.X r) := by
    funext f
    simp only [q,hr,H_passage L.adj r hends,CW.q]
    ring
  rw [he,hr]
  exact (Track.negativeWinding_iff r _).mpr hh

theorem q_corner {c : ℕ} (L : CarriedLoop N c) {lam : Fin n → ℤ}
    (hp : IsPot N L.X lam) {f : Tri n} (hf : f ∈ N.faces) {u : Fin n} (hu : Corner f u) :
    q L lam f = H N L.X L.E f u - lam u := by
  obtain ⟨r,hr,hends⟩ := R243O.carried_iff.mp L.ends
  have hh := CW.q_corner (crossingWordOf L.X L.adj) (fun u => -lam u)
    (pot_to_CW L.adj hp) (endChoice L.X r) hf hu
  simp only [q,hr,H_passage L.adj r hends,CW.q] at hh ⊢
  omega

theorem H_nil (f : Tri n) (u : Fin n) : H N [] [] f u = 0 := rfl

theorem q_empty {c : ℕ} (L : CarriedLoop N c) (hX : L.X = []) (lam : Fin n → ℤ) (f : Tri n) :
    q L lam f = -lam f.1 := by
  rw [q,hX,L.empty_ends hX,H_nil,zero_sub]

theorem H_letters {X X' : List (Cross n)} {E : List (Fin n)}
    (h : X'.map Cross.e = X.map Cross.e) (f : Tri n) (u : Fin n) :
    H N X' E f u = H N X E f u := by
  simp only [H,decorated,h]

end Chambers.R244Sol
