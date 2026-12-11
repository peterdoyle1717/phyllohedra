import Chambers.Hex.Lower.TwoFaceSol243
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R243Sol
open Lat R237 R238 R239 R240Sol R241Sol R242Sol
variable {n : ℕ} {N : Net n}

/-- The explicit integer count attached to each constructor of JStep. -/
inductive CountedJ (N : Net n) (c : ℕ) :
    List (Fin n) → List (Fin n) → (Tri n → ℤ) → Prop
  | rot (E : List (Fin n)) (k : ℕ) : CountedJ N c E (E.rotate k) (fun _ => 0)
  | unpause (A C : List (Fin n)) (a : Fin n) :
      CountedJ N c (A ++ a :: a :: C) (A ++ a :: C) (fun _ => 0)
  | pause (A C : List (Fin n)) (a : Fin n) :
      CountedJ N c (A ++ a :: C) (A ++ a :: a :: C) (fun _ => 0)
  | change (p a b q : Fin n) (C : List (Fin n))
      (hp : R242O.InFace N p a b) (hq : R242O.InFace N a q b)
      (hl : loopLen (p :: b :: q :: C) ≤ c) :
      CountedJ N c (p :: a :: q :: C) (p :: b :: q :: C)
        (fun f => faceMatch (p,a,b) f + faceMatch (a,q,b) f)

theorem CountedJ.toJStep {c : ℕ} {E E' : List (Fin n)} {D : Tri n → ℤ}
    (h : CountedJ N c E E' D) : R242O.JStep N c E E' := by
  cases h with
  | rot E k => exact .rot E k
  | unpause A C a => exact .unpause A C a
  | pause A C a => exact .pause A C a
  | change p a b q C hp hq hl => exact .change p a b q C hp hq hl

theorem JStep.hasCount {c : ℕ} {E E' : List (Fin n)} (h : R242O.JStep N c E E') :
    ∃ D, CountedJ N c E E' D := by
  cases h with
  | rot E k => exact ⟨_,.rot E k⟩
  | unpause A C a => exact ⟨_,.unpause A C a⟩
  | pause A C a => exact ⟨_,.pause A C a⟩
  | change p a b q C hp hq hl => exact ⟨_,.change p a b q C hp hq hl⟩

theorem listChain_unpause (A C : List (Fin n)) (a : Fin n) (e : Fin n × Fin n) :
    Track.listChain (A ++ a :: a :: C) e = Track.listChain (A ++ a :: C) e := by
  unfold Track.listChain
  rw [← cycSum_rotate _ (A ++ a :: a :: C) A.length,
    ← cycSum_rotate _ (A ++ a :: C) A.length,
    List.rotate_append_length_eq,List.rotate_append_length_eq]
  simp only [List.cons_append]
  rw [cycSum_cons,cycSum_cons,ps]
  simp [SixNetLower.edgeVec_self]

theorem listChain_change (p a b q : Fin n) (C : List (Fin n)) (e : Fin n × Fin n) :
    Track.listChain (p :: a :: q :: C) e - Track.listChain (p :: b :: q :: C) e =
      Tri.bdry (p,a,b) e + Tri.bdry (a,q,b) e := by
  simp only [Track.listChain,cycSum_cons,ps,SixNetLower.bdry_mk]
  linarith [SixNetLower.edgeVec_swap p b e, SixNetLower.edgeVec_swap a b e,
    SixNetLower.edgeVec_swap q b e]

theorem CountedJ.boundary {c : ℕ} {E E' : List (Fin n)} {D : Tri n → ℤ}
    (h : CountedJ N c E E' D) (e : Fin n × Fin n) :
    (∑ f ∈ N.faces.toFinset, D f * f.bdry e) =
      Track.listChain E e - Track.listChain E' e := by
  cases h with
  | rot E k => simp [Track.listChain,cycSum_rotate]
  | unpause A C a => simp [listChain_unpause]
  | pause A C a => simp [listChain_unpause]
  | change p a b q C hp hq hl =>
    obtain ⟨F,hF,hp,ha,hb⟩ := inFace_corners hp
    obtain ⟨G,hG,ha',hq,hb'⟩ := inFace_corners hq
    simp only [add_mul,Finset.sum_add_distrib]
    rw [← SixNetLower.bdry_eq_sum N (Track.spans_corners hF hp ha hb),
      ← SixNetLower.bdry_eq_sum N (Track.spans_corners hG ha' hq hb')]
    exact (listChain_change p a b q C e).symm

/-- Counts update a negative winding with the same sign as the sweep triangles. -/
theorem CountedJ.transport {c : ℕ} {E E' : List (Fin n)} {D W : Tri n → ℤ}
    (h : CountedJ N c E E' D) (hw : Track.NegativeWinding (N := N) E W) :
    Track.NegativeWinding (N := N) E' (fun f => W f + D f) := by
  intro e
  simp only [add_mul,Finset.sum_add_distrib]
  rw [hw e,h.boundary e]
  ring

/-- The exact one-face condition needed to identify an updated count with lambda-H. -/
theorem CountedJ.identify {c d : ℕ} {E E' : List (Fin n)} {D W W' : Tri n → ℤ}
    (h : CountedJ N c E E' D)
    (hw : Track.NegativeWinding (N := N) E W)
    (hw' : Track.NegativeWinding (N := N) E' W')
    (r : Fin d → Fin n) (hr : List.ofFn r = E')
    {f : Tri n} (hf : f ∈ N.faces) (heq : W f + D f = W' f) :
    ∀ g ∈ N.faces, W g + D g = W' g := by
  have h1 := h.transport hw
  rw [← hr] at h1 hw'
  exact Track.equality_from_one_face ((Track.negativeWinding_iff r _).mp h1)
    ((Track.negativeWinding_iff r _).mp hw') hf heq

/-- Outside the two witnessing faces, the elementary change has zero count. -/
theorem change_off_faces {p a b q : Fin n} {F G f : Tri n}
    (hF : F ∈ N.faces) (hG : G ∈ N.faces) (hf : f ∈ N.faces)
    (hp : Corner F p) (ha : Corner F a) (hb : Corner F b)
    (ha' : Corner G a) (hq : Corner G q) (hb' : Corner G b)
    (hneF : F ≠ f) (hneG : G ≠ f) :
    faceMatch (p,a,b) f + faceMatch (a,q,b) f = 0 := by
  rw [match_off_face hF hf hneF hp ha hb,match_off_face hG hf hneG ha' hq hb']
  rfl

/-- Local return contraction: its count is exactly the change of passage sum. -/
theorem return_count {f : Tri n} (hf : f ∈ N.faces)
    {a₁ b₁ a b a₂ b₂ r₁ ra rb r₂ u : Fin n}
    (h₁ : (a₁,b₁) ∈ f.dirEdges) (h : (a,b) ∈ f.dirEdges)
    (h₂ : (a₂,b₂) ∈ f.dirEdges)
    (hr₁ : r₁ = a₁ ∨ r₁ = b₁) (hra : ra = a ∨ ra = b)
    (hrb : rb = a ∨ rb = b) (hr₂ : r₂ = a₂ ∨ r₂ = b₂)
    (hu : Corner f u) :
    faceMatch (r₁,ra,rb) f + faceMatch (r₁,rb,r₂) f =
      passage a₁ b₁ b₂ a₂ r₁ r₂ u -
      passage a₁ b₁ b a r₁ ra u - passage a b b₂ a₂ rb r₂ u :=
  passage_return hf h₁ h h₂ hr₁ hra hrb hr₂ hu

/-- On the screw one uses its passage count, with no untouched-face premise. -/
theorem screw_count {d : ℕ} (R : CrossingWord N (2*d)) (x y : Fin (2*d) → Bool)
    (hx : ∀ i : Fin d, R.row x (evenIx i) = R.row x (oddIx i))
    (hy : ∀ i : Fin d, R.row y (oddIx i) = R.row y (evenIx (next i)))
    {f : Tri n} (hf : f ∈ N.faces) (u : Fin n) :
    (Screw.strip R x y hx hy).sweep.signedCount f =
      CrossingWord.passageSum R y f u - CrossingWord.passageSum R x f u :=
  Screw.passage_count R x y hx hy hf u

end Chambers.R243Sol
