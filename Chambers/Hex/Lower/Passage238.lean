import Chambers.Hex.Lower.Joining237
import Chambers.Hex.Lower.Cross237

set_option maxHeartbeats 4000000

namespace Chambers.R238
open R237
variable {n : ℕ} {N : Net n}

/-- Incoming ordered edge is `(a,b)`; the outgoing ordered edge is `(d,c)`.
The rounding ends are `r,r'`. Returns have zero passage contribution. -/
def passage (a b c d r r' u : Fin n) : ℤ :=
  if a = d ∧ b = c then 0
  else if a = c then
    (if u = a then 1 else 0) - (if r ≠ a ∧ r' ≠ a then 1 else 0)
  else
    (if r ≠ b ∧ r' ≠ b then 1 else 0) - (if u = b then 1 else 0)

/-- This is the square identity for the actual oriented coarse face. -/
theorem passage_square {f : Tri n} (hf : f ∈ N.faces)
    {a b c d r s r' s' : Fin n}
    (he : (a,b) ∈ f.dirEdges) (he' : (d,c) ∈ f.dirEdges)
    (hr : r = a ∨ r = b) (hs : s = a ∨ s = b)
    (hr' : r' = c ∨ r' = d) (hs' : s' = c ∨ s' = d)
    (u : Fin n) (diag : Bool) :
    squareCount r r' s' s diag f =
      passage a b c d s s' u - passage a b c d r r' u := by
  have hd := N.distinct f hf
  rcases f with ⟨p,q,t⟩
  obtain ⟨hpq,hqt,htp⟩ := hd
  have hqp := Ne.symm hpq
  have htq := Ne.symm hqt
  have hpt := Ne.symm htp
  simp only [Tri.dirEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he he'
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases he' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
    rcases hr' with rfl | rfl <;> rcases hs' with rfl | rfl <;>
    cases diag <;> simp_all [passage, squareCount, squareTriangles, faceMatch]
  all_goals omega

/-- Cancelling an excursion and contracting its rounded four-corner path.
No reducedness assumption on either junction is needed. -/
theorem passage_return {f : Tri n} (hf : f ∈ N.faces)
    {a₁ b₁ a b a₂ b₂ r₁ ra rb r₂ u : Fin n}
    (h₁ : (a₁,b₁) ∈ f.dirEdges) (h : (a,b) ∈ f.dirEdges)
    (h₂ : (a₂,b₂) ∈ f.dirEdges)
    (hr₁ : r₁ = a₁ ∨ r₁ = b₁) (hra : ra = a ∨ ra = b)
    (hrb : rb = a ∨ rb = b) (hr₂ : r₂ = a₂ ∨ r₂ = b₂)
    (hu : Corner f u) :
    faceMatch (r₁,ra,rb) f + faceMatch (r₁,rb,r₂) f =
      passage a₁ b₁ b₂ a₂ r₁ r₂ u -
      passage a₁ b₁ b a r₁ ra u - passage a b b₂ a₂ rb r₂ u := by
  have hd := N.distinct f hf
  rcases f with ⟨p,q,t⟩
  obtain ⟨hpq,hqt,htp⟩ := hd
  have hqp := Ne.symm hpq
  have htq := Ne.symm hqt
  have hpt := Ne.symm htp
  simp only [Tri.dirEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h₁ h h₂
  rcases h₁ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases h₂ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hr₁ with rfl | rfl <;> rcases hra with rfl | rfl <;>
    rcases hrb with rfl | rfl <;> rcases hr₂ with rfl | rfl <;>
    rcases hu with rfl | rfl | rfl <;> simp_all [passage, faceMatch]

namespace CrossingWord
variable {m : ℕ} (R : R237.CrossingWord N m)

def passageAt (x : Fin m → Bool) (i : Fin m) (u : Fin n) : ℤ :=
  passage (R.left i) (R.right i) (R.left (next i)) (R.right (next i))
    (R.row x i) (R.row x (next i)) u

/-- Multiplicities are indexed, including repeated visits to the same face. -/
def passageSum (x : Fin m → Bool) (f : Tri n) (u : Fin n) : ℤ :=
  ∑ i : Fin m, if R.face i = f then passageAt R x i u else 0

theorem direct_passage (x y : Fin m → Bool) (diag : Fin m → Bool)
    {f : Tri n} (hf : f ∈ N.faces) (u : Fin n) :
    (R.direct x y diag).signedCount f =
      passageSum R y f u - passageSum R x f u := by
  rw [R.direct_count]
  unfold passageSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : R.face i = f
  · simp only [hi, if_true]
    exact passage_square hf (hi ▸ R.enter i) (hi ▸ R.leave i)
      (R.row_end x i) (R.row_end y i) (R.row_end x (next i)) (R.row_end y (next i)) u (diag i)
  · simp only [hi, if_false, sub_self]
    exact square_off_face (R.face_mem i) hf hi (R.row_corner x i).1
      (R.row_corner x i).2 (R.row_corner y i).2 (R.row_corner y i).1 (diag i)
end CrossingWord
end Chambers.R238
