import Chambers.SixNet.Upper.PieceState231o
import Chambers.SixNet.Upper.SpliceSame231o

/-! Round 232, Opus seat: positions in a link. Every sector size `sec` is a difference of link positions modulo
the degree; the two containments of 386(b)(5) (a same-sign splice, the reversed piece) are then arithmetic. -/

set_option linter.unusedVariables false

namespace Chambers.R232o
open Classical Chambers.R229o Chambers.R230o Chambers.R231o
variable {n : ℕ} {N : Net n}

/-- The cyclic difference `b - a` modulo `D`, for `a, b < D`. -/
def secN (D a b : ℕ) : ℕ := if a ≤ b then b - a else b + D - a

theorem sec_eq_secN {x a b : Fin n} (ha : (x, a) ∈ dirEdges N.faces) (hb : (x, b) ∈ dirEdges N.faces) :
    sec N x a b = secN (linkOf N.faces x).length (N.nbrPos x a) (N.nbrPos x b) := by
  have la := N.nbrPos_lt ha
  have lb := N.nbrPos_lt hb
  unfold sec secN
  generalize N.nbrPos x a = p at *
  generalize N.nbrPos x b = q at *
  generalize (linkOf N.faces x).length = d at *
  split_ifs with h
  · rw [show q + d - p = (q - p) + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem rcorner_eq {x a b : Fin n} (ha : (x, a) ∈ dirEdges N.faces) (hb : (x, b) ∈ dirEdges N.faces) :
    rcorner N x a b = if N.nbrPos x a = N.nbrPos x b then (linkOf N.faces x).length
      else secN (linkOf N.faces x).length (N.nbrPos x a) (N.nbrPos x b) := by
  unfold rcorner
  rw [← sec_eq_secN ha hb]
  by_cases h : a = b
  · rw [if_pos h, if_pos (by rw [h])]
  · rw [if_neg h, if_neg (fun e => h (N.nbrPos_inj ha hb e))]

theorem rcorner_le {x a b : Fin n} : rcorner N x a b ≤ (linkOf N.faces x).length := by
  unfold rcorner; split_ifs
  · exact le_rfl
  · exact (sec_lt _ _ _).le

/-- A face at `x` is the face of a spoke out of `x`. -/
theorem face_spoke {x : Fin n} {f : Tri n} (hf : f ∈ N.faces) (hx : x ∈ f.verts) :
    ∃ z, (x, z) ∈ dirEdges N.faces ∧ N.faceOf x z = f := by
  obtain ⟨a, b, c⟩ := f
  simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton] at hx
  have hd : ∀ u w, (u, w) ∈ Tri.dirEdges (a, b, c) → (u, w) ∈ dirEdges N.faces ∧ N.faceOf u w = (a, b, c) :=
    fun u w h => ⟨N.mem_dirEdges_of_mem_face hf h, N.faceOf_eq_of_mem hf h⟩
  rcases hx with rfl | rfl | rfl
  · exact ⟨b, hd _ _ (by simp [Tri.dirEdges])⟩
  · exact ⟨c, hd _ _ (by simp [Tri.dirEdges])⟩
  · exact ⟨a, hd _ _ (by simp [Tri.dirEdges])⟩

/-- The right sector at position `p` of a row (as `cornerAt`): the faces `faceOf (w p) z` with `z` less than the
corner from the in-neighbour. -/
def InRS (N : Net n) {d : ℕ} (w : Fin d → Fin n) (p : Fin d) (f : Tri n) : Prop :=
  ∃ m < cornerAt N w p, N.faceOf (w p) ((N.succAt (w p))^[m] (w (R223.prev p))) = f

theorem inRS_iff {d : ℕ} {w : Fin d → Fin n} (hw : N.IsRow w) (hm : ∀ k, w k ≠ w (next k)) (p : Fin d)
    (f : Tri n) : InRS N w p f ↔ ∃ z, (w p, z) ∈ dirEdges N.faces ∧ N.faceOf (w p) z = f ∧
      sec N (w p) (w (R223.prev p)) z < cornerAt N w p := by
  have hp := nbr_prev hw hm p
  constructor
  · rintro ⟨m, hm', rfl⟩
    have hmD : m < (linkOf N.faces (w p)).length := lt_of_lt_of_le hm' rcorner_le
    exact ⟨_, iter_edge hp m, rfl, by rw [sec_iter hp hmD]; exact hm'⟩
  · rintro ⟨z, hz, rfl, hlt⟩
    exact ⟨_, hlt, by rw [iter_sec hp hz]⟩

/-! ## The arithmetic of the two containments -/

theorem secN_spec (D a b : ℕ) : (a ≤ b ∧ secN D a b = b - a) ∨ (b < a ∧ secN D a b = b + D - a) := by
  unfold secN; split_ifs with h
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

/-- Same sign: `t`'s closed left arc from `q'` to `p'` (size `A`) misses `p` and `q` and its first face lies in the
right sector `R` from `p` to `q`; then the order is `p, q', p', q`, and `R` less the arc's faces is covered by the two
new sectors. -/
theorem arith_same {D P Q Q' P' A R : ℕ} (hP : P < D) (hQ : Q < D) (hQ' : Q' < D) (hP' : P' < D)
    (hR : (P = Q ∧ R = D) ∨ (P ≠ Q ∧ R = secN D P Q)) (hA : A = secN D Q' P')
    (h0 : secN D P Q' < R) (hp : A < secN D Q' P) (hq : A < secN D Q' Q) :
    P ≠ Q' ∧ P' ≠ Q ∧ secN D P Q' + A + secN D P' Q = R ∧
      ∀ Z < D, secN D P Z < R → secN D Q' Z < A ∨ secN D P Z < secN D P Q' ∨ secN D P' Z < secN D P' Q := by
  have s1 := secN_spec D P Q; have s2 := secN_spec D Q' P'; have s3 := secN_spec D P Q'
  have s4 := secN_spec D Q' P; have s5 := secN_spec D Q' Q; have s6 := secN_spec D P' Q
  refine ⟨by omega, by omega, by omega, fun Z hZ hz => ?_⟩
  have s7 := secN_spec D P Z; have s8 := secN_spec D Q' Z; have s9 := secN_spec D P' Z
  omega

/-- The reversed piece: its right sector (size `A`, from `p'` to `q'`, `0 < A`) has no spoke of `p`, `q` strictly
inside and a face in the right sector `R` from `p` to `q`; then the two new sectors make `R + A`. -/
theorem arith_rev {D P Q Q' P' A R Z0 : ℕ} (hP : P < D) (hQ : Q < D) (hQ' : Q' < D) (hP' : P' < D) (hZ0 : Z0 < D)
    (hR : (P = Q ∧ R = D) ∨ (P ≠ Q ∧ R = secN D P Q)) (hA : A = secN D P' Q') (hA0 : 0 < A)
    (hz1 : secN D P' Z0 < A) (hz2 : secN D P Z0 < R)
    (hp : ¬ (0 < secN D P' P ∧ secN D P' P < A)) (hq : ¬ (0 < secN D P' Q ∧ secN D P' Q < A)) :
    (if P = Q' then D else secN D P Q') + (if P' = Q then D else secN D P' Q) = R + A := by
  have s1 := secN_spec D P Q; have s2 := secN_spec D P' Q'; have s3 := secN_spec D P' Z0
  have s4 := secN_spec D P Z0; have s5 := secN_spec D P' P; have s6 := secN_spec D P' Q
  have s7 := secN_spec D P Q'
  split_ifs <;> omega

end Chambers.R232o
