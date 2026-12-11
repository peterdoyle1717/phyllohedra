import Chambers.SixNet.Upper.Pos232o

/-! Round 232, Opus seat: the slots of a splice. Every position of `splice s t i j` carries the triple (in-neighbour,
vertex, out-neighbour) of a position of `s` other than `i`, of `t` other than `j`, or one of the two new triples at
the splice vertex; and every such triple occurs. Dart sums add. -/

namespace Chambers.R232o
open Classical Chambers.R229o Chambers.R230o Chambers.R231o
variable {n : ℕ} {N : Net n}

/-- The triple at position `m`: in-neighbour, vertex, out-neighbour. -/
def tri {d : ℕ} (w : Fin d → Fin n) (m : Fin d) : Fin n × Fin n × Fin n := (w (R223.prev m), w m, w (next m))

theorem rot_surj {a : ℕ} (i : Fin a) (p : Fin a) : ∃ k, rot i k = p :=
  (Finite.injective_iff_surjective.mp (rot_injective i)) p

section
variable {a b : ℕ} (s : Fin a → Fin n) (t : Fin b → Fin n) (i : Fin a) (j : Fin b) (h : s i = t j)
  (ha : 2 ≤ a) (hb : 2 ≤ b)
include h ha hb

theorem splice_tri_s (p : Fin a) (hp : p ≠ i) : ∃ m, tri (splice s t i j) m = tri s p := by
  obtain ⟨k, rfl⟩ := rot_surj i p
  have hk : k.val + 1 < a := by
    by_contra hc
    exact hp (rot_last _ _ (by have := k.isLt; omega))
  obtain ⟨e1, e2, e3⟩ := splice_cast_triple s t i j h ha hb k
  refine ⟨Fin.castAdd b k, ?_⟩
  simp only [tri, e1, e2, e3, if_pos hk]

theorem splice_tri_si : ∃ m, tri (splice s t i j) m = (s (R223.prev i), s i, t (next j)) := by
  obtain ⟨e1, e2, e3⟩ := splice_cast_triple s t i j h ha hb ⟨a - 1, by omega⟩
  have hk : rot i ⟨a - 1, by omega⟩ = i := rot_last _ _ (by simp; omega)
  refine ⟨Fin.castAdd b ⟨a - 1, by omega⟩, ?_⟩
  simp only [tri, e1, e2, e3, hk, show ¬ (a - 1 + 1 < a) by omega, if_false]

theorem splice_tri_t (p : Fin b) (hp : p ≠ j) : ∃ m, tri (splice s t i j) m = tri t p := by
  obtain ⟨k, rfl⟩ := rot_surj j p
  have hk : k.val + 1 < b := by
    by_contra hc
    exact hp (rot_last _ _ (by have := k.isLt; omega))
  obtain ⟨e1, e2, e3⟩ := splice_nat_triple s t i j h ha hb k
  refine ⟨Fin.natAdd a k, ?_⟩
  simp only [tri, e1, e2, e3, if_pos hk]

theorem splice_tri_tj : ∃ m, tri (splice s t i j) m = (t (R223.prev j), t j, s (next i)) := by
  obtain ⟨e1, e2, e3⟩ := splice_nat_triple s t i j h ha hb ⟨b - 1, by omega⟩
  have hk : rot j ⟨b - 1, by omega⟩ = j := rot_last _ _ (by simp; omega)
  refine ⟨Fin.natAdd a ⟨b - 1, by omega⟩, ?_⟩
  simp only [tri, e1, e2, e3, hk, show ¬ (b - 1 + 1 < b) by omega, if_false]

theorem splice_tri_cases (m : Fin (a + b)) :
    (∃ p, p ≠ i ∧ tri (splice s t i j) m = tri s p) ∨ (∃ p, p ≠ j ∧ tri (splice s t i j) m = tri t p) ∨
      tri (splice s t i j) m = (s (R223.prev i), s i, t (next j)) ∨
      tri (splice s t i j) m = (t (R223.prev j), t j, s (next i)) := by
  induction m using Fin.addCases with
  | left k =>
    obtain ⟨e1, e2, e3⟩ := splice_cast_triple s t i j h ha hb k
    by_cases hk : k.val + 1 < a
    · refine Or.inl ⟨rot i k, fun e => ?_, by simp only [tri, e1, e2, e3, if_pos hk]⟩
      have := rot_injective i (e.trans (rot_last i ⟨a - 1, by omega⟩ (by simp; omega)).symm)
      have := congrArg Fin.val this; simp at this; omega
    · have hr : rot i k = i := rot_last _ _ (by have := k.isLt; omega)
      refine Or.inr (Or.inr (Or.inl ?_))
      simp only [tri, e1, e2, e3, if_neg hk, hr]
  | right k =>
    obtain ⟨e1, e2, e3⟩ := splice_nat_triple s t i j h ha hb k
    by_cases hk : k.val + 1 < b
    · refine Or.inr (Or.inl ⟨rot j k, fun e => ?_, by simp only [tri, e1, e2, e3, if_pos hk]⟩)
      have := rot_injective j (e.trans (rot_last j ⟨b - 1, by omega⟩ (by simp; omega)).symm)
      have := congrArg Fin.val this; simp at this; omega
    · have hr : rot j k = j := rot_last _ _ (by have := k.isLt; omega)
      refine Or.inr (Or.inr (Or.inr ?_))
      simp only [tri, e1, e2, e3, if_neg hk, hr]

theorem splice_dsum {M : Type*} [AddCommGroup M] (G : Fin n → Fin n → M) :
    ∑ m, G (splice s t i j m) (splice s t i j (next m)) =
      ∑ k, G (s k) (s (next k)) + ∑ k, G (t k) (t (next k)) := by
  have cT := splice_cast_triple s t i j h ha hb
  have nT := splice_nat_triple s t i j h ha hb
  let ia : Fin a := ⟨a - 1, by omega⟩
  let jb : Fin b := ⟨b - 1, by omega⟩
  have hia : rot i ia = i := rot_last _ _ (by simp [ia]; omega)
  have hjb : rot j jb = j := rot_last _ _ (by simp [jb]; omega)
  rw [Fin.sum_univ_add]
  have e1 : ∑ k : Fin a, G (splice s t i j (Fin.castAdd b k)) (splice s t i j (next (Fin.castAdd b k))) =
      ∑ k, G (s k) (s (next k)) + (G (s i) (t (next j)) - G (s i) (s (next i))) := by
    rw [Finset.sum_congr rfl (fun k _ => by rw [(cT k).2.1, (cT k).2.2]),
      sum_except _ (fun k => G (s (rot i k)) (s (next (rot i k)))) ia, sum_rot i
        (fun k => G (s k) (s (next k)))]
    · simp only [ia, hia, show ¬ (a - 1 + 1 < a) by omega, if_false]
    · intro k hk
      have : k.val + 1 < a := by
        have := k.isLt; have : k.val ≠ a - 1 := fun e => hk (Fin.ext e); omega
      simp only [this, if_true]
  have e2 : ∑ k : Fin b, G (splice s t i j (Fin.natAdd a k)) (splice s t i j (next (Fin.natAdd a k))) =
      ∑ k, G (t k) (t (next k)) + (G (t j) (s (next i)) - G (t j) (t (next j))) := by
    rw [Finset.sum_congr rfl (fun k _ => by rw [(nT k).2.1, (nT k).2.2]),
      sum_except _ (fun k => G (t (rot j k)) (t (next (rot j k)))) jb, sum_rot j
        (fun k => G (t k) (t (next k)))]
    · simp only [jb, hjb, show ¬ (b - 1 + 1 < b) by omega, if_false]
    · intro k hk
      have : k.val + 1 < b := by
        have := k.isLt; have : k.val ≠ b - 1 := fun e => hk (Fin.ext e); omega
      simp only [this, if_true]
  rw [e1, e2, h]; abel

end

theorem cornerAt_tri {d d' : ℕ} {w : Fin d → Fin n} {w' : Fin d' → Fin n} {m : Fin d} {m' : Fin d'}
    (e : tri w m = tri w' m') : cornerAt N w m = cornerAt N w' m' := by
  simp only [tri, Prod.mk.injEq] at e
  simp only [cornerAt, e.1, e.2.1, e.2.2]

theorem inRS_tri {d d' : ℕ} {w : Fin d → Fin n} {w' : Fin d' → Fin n} {m : Fin d} {m' : Fin d'}
    (e : tri w m = tri w' m') (f : Tri n) : InRS N w m f ↔ InRS N w' m' f := by
  have hc := cornerAt_tri (N := N) e
  simp only [tri, Prod.mk.injEq] at e
  simp only [InRS, hc, e.1, e.2.1]

end Chambers.R232o
