import Chambers.SameChain.Target
import Chambers.PartyLine

/-!
# Sweepouts one elementary move at a time (round 158, Opus seat)

A closed walk is a point `[v]` or a cyclic list of at least two vertices, each joined to the next by a directed
edge (no lazy step). A sequential movie is data: walks at the times `0, …, m` and the triangles recorded by each
step. `Valid` asks that every walk be a walk, the first and last be points, and each walk be obtained from the one
before by one elementary move: a rotation of the list, a spike or unspike, or a flip across a face. A flip records
one triangle, oriented as the grid model `squareTriangles` records it (inserting `v` between `u` and `w` records
`(u, w, v)`; deleting `v` from `u v w` records `(u, v, w)`); the other moves record nothing. Signed and cover counts
are those of `EdgeSweep`, over the recorded triangles.
-/

open scoped ENNReal

namespace Chambers

variable {n : ℕ}

/-- A closed walk with no lazy step: a point `[v]`, or at least two vertices, each joined to the next (the last to
the first) by a directed edge of the net. -/
def Net.IsWalk (N : Net n) (w : List (Fin n)) : Prop :=
  w.length = 1 ∨ (2 ≤ w.length ∧ ∀ i : Fin w.length,
    (w.get i, w.get ⟨(i.val + 1) % w.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) ∈ dirEdges N.faces)

instance (N : Net n) (w : List (Fin n)) : Decidable (N.IsWalk w) := inferInstanceAs (Decidable (_ ∨ _))

/-- The length of a walk: `0` for a point, the number of its vertices otherwise. -/
def walkLen (w : List (Fin n)) : ℕ := if w.length = 1 then 0 else w.length

/-- One elementary move from `w` to `w'`, recording the triangles `x`, when `w` and `w'` are walks (`Net.IsWalk`,
imposed by `SeqMovie.Valid`, not here). -/
inductive SeqStep (N : Net n) : List (Fin n) → List (Fin n) → List (Tri n) → Prop
  | rotate (w w' : List (Fin n)) (k : ℕ) (h : w' = w.rotate k) : SeqStep N w w' []
  | spikePt (u v : Fin n) : SeqStep N [u] [u, v] []
  | unspikePt (u v : Fin n) : SeqStep N [u, v] [u] []
  | spike (u v : Fin n) (p : List (Fin n)) (hp : p ≠ []) : SeqStep N (u :: p) (u :: v :: u :: p) []
  | unspike (u v : Fin n) (p : List (Fin n)) (hp : p ≠ []) : SeqStep N (u :: v :: u :: p) (u :: p) []
  | ins (u v w : Fin n) (p : List (Fin n)) (hf : ∃ f ∈ N.faces, faceMatch (u, w, v) f ≠ 0) :
      SeqStep N (u :: w :: p) (u :: v :: w :: p) [(u, w, v)]
  | del (u v w : Fin n) (p : List (Fin n)) (hf : ∃ f ∈ N.faces, faceMatch (u, v, w) f ≠ 0) :
      SeqStep N (u :: v :: w :: p) (u :: w :: p) [(u, v, w)]

/-- A sequential movie: walks at the times `0, …, m`, and the triangles recorded by each move. -/
structure SeqMovie (N : Net n) where
  m : ℕ
  walk : Fin (m + 1) → List (Fin n)
  occ : Fin m → List (Tri n)

namespace SeqMovie

variable {N : Net n} (Q : SeqMovie N)

/-- Every walk is a walk, the first and last are points, and each step is one elementary move. -/
def Valid : Prop :=
  (∀ t, N.IsWalk (Q.walk t)) ∧ (Q.walk 0).length = 1 ∧ (Q.walk (Fin.last Q.m)).length = 1 ∧
    ∀ t : Fin Q.m, SeqStep N (Q.walk t.castSucc) (Q.walk t.succ) (Q.occ t)

/-- All recorded triangles, in order. -/
def triangles : List (Tri n) := (List.finRange Q.m).flatMap Q.occ

def signedCount (f : Tri n) : ℤ := (Q.triangles.map (faceMatch · f)).sum

def coverCount (f : Tri n) : ℕ := (Q.triangles.filter fun x => faceMatch x f ≠ 0).length

def DegreeOne : Prop := (∀ f ∈ N.faces, Q.signedCount f = 1) ∨ (∀ f ∈ N.faces, Q.signedCount f = -1)

/-- A degree-one sequential sweepout. -/
def IsSweep : Prop := Q.Valid ∧ Q.DegreeOne

/-- Face-once: a sequential sweepout covering every face exactly once (with the one sign of `DegreeOne`). -/
def FaceOnce : Prop := Q.IsSweep ∧ ∀ f ∈ N.faces, Q.coverCount f = 1

/-- The width: the greatest length of a walk. -/
def width : ℕ := Finset.univ.sup fun t => walkLen (Q.walk t)

theorem walkLen_le_width (t : Fin (Q.m + 1)) : walkLen (Q.walk t) ≤ Q.width :=
  Finset.le_sup (f := fun t => walkLen (Q.walk t)) (Finset.mem_univ t)

end SeqMovie

/-- At each step at most one slot changes. -/
def EdgeSweep.OneSlot {N : Net n} {c : ℕ} (S : EdgeSweep N c) : Prop :=
  ∀ (t : Fin S.T) (i j : Fin c), S.row t.castSucc i ≠ S.row t.succ i → S.row t.castSucc j ≠ S.row t.succ j → i = j

/-! ## The four statements, as named propositions

No global assumptions: each is an explicit hypothesis where it is used. -/

/-- Serialization: a sweepout by edge loops of length `c` gives a sequential sweepout of width at most `c + 2`.
FINITE; proved by hand (round 157, Opus §b.2, Sol step 2); not proved in Lean. -/
def Serialization (N : Net n) : Prop :=
  ∀ (c : ℕ) (S : EdgeSweep N c), S.IsSweep → ∃ Q : SeqMovie N, Q.IsSweep ∧ Q.width ≤ c + 2

/-- One-slot serialization: a sweepout of length `c` changing at most one slot per step gives a sequential sweepout
of width at most `c + 1`. FINITE; not proved in Lean. -/
def OneSlotSerialization (N : Net n) : Prop :=
  ∀ (c : ℕ) (S : EdgeSweep N c), S.IsSweep → S.OneSlot → ∃ Q : SeqMovie N, Q.IsSweep ∧ Q.width ≤ c + 1

/-- Peak compression: a face-once sequential sweepout of width `L` gives a fold-free sweepout by edge loops of length
`L - 1`. FINITE; proved by hand (round 157, Opus §b.11, Sol step 8); not proved in Lean. -/
def PeakCompression (N : Net n) : Prop :=
  ∀ Q : SeqMovie N, Q.FaceOnce → ∃ S : EdgeSweep N (Q.width - 1), S.FoldFree

/-- Sequential sphere normalization: a sequential sweepout of width `L` gives a face-once one of width at most `L`.
Its only known proof is cross-metric ([1], [2]; round 157, Opus §§b.3–b.10, Sol steps 3–7). -/
def SequentialSphereNormalization (N : Net n) : Prop :=
  ∀ Q : SeqMovie N, Q.IsSweep → ∃ Q' : SeqMovie N, Q'.FaceOnce ∧ Q'.width ≤ Q.width

/-! ## The composition -/

/-- With the three named propositions, `cNR N ≤ cDisc N + 1`. -/
theorem cNR_le_cDisc_add_one (N : Net n) (hser : Serialization N) (hssn : SequentialSphereNormalization N)
    (hpc : PeakCompression N) : cNR N ≤ cDisc N + 1 := by
  rw [cNR_eq_cFF, ← tsub_le_iff_right]
  refine le_iInf₂ fun c ⟨S, hS⟩ => ?_
  obtain ⟨Q, hQ, hQw⟩ := hser c S hS
  obtain ⟨Q', hQ', hQ'w⟩ := hssn Q hQ
  obtain ⟨S', hS'⟩ := hpc Q' hQ'
  have h1 : cFF N ≤ ((Q'.width - 1 : ℕ) : ℕ∞) := iInf₂_le _ ⟨S', hS'⟩
  have h2 : ((Q'.width - 1 : ℕ) : ℕ∞) ≤ (c : ℕ∞) + 1 := by exact_mod_cast (by omega : Q'.width - 1 ≤ c + 1)
  rw [tsub_le_iff_right]
  exact h1.trans h2

/-- The one-slot corollary: with one-slot serialization, normalization and compression, a one-slot sweepout of
length `c` gives `cNR N ≤ c`. -/
theorem cNR_le_of_oneSlot (N : Net n) (hser : OneSlotSerialization N) (hssn : SequentialSphereNormalization N)
    (hpc : PeakCompression N) {c : ℕ} (S : EdgeSweep N c) (hS : S.IsSweep) (hO : S.OneSlot) : cNR N ≤ c := by
  rw [cNR_eq_cFF]
  obtain ⟨Q, hQ, hQw⟩ := hser c S hS hO
  obtain ⟨Q', hQ', hQ'w⟩ := hssn Q hQ
  obtain ⟨S', hS'⟩ := hpc Q' hQ'
  have h1 : cFF N ≤ ((Q'.width - 1 : ℕ) : ℕ∞) := iInf₂_le _ ⟨S', hS'⟩
  exact h1.trans (by exact_mod_cast (by omega : Q'.width - 1 ≤ c))

/-- With the edge-loop theorem, a finite discrete circumference and the three named propositions, some sweepout with
no retreat is at most one step longer than the hex circumference. -/
theorem withinOneStep_of (N : Net n) (hE : EdgeLoopTheorem N) (hfin : cDisc N ≠ ⊤) (hser : Serialization N)
    (hssn : SequentialSphereNormalization N) (hpc : PeakCompression N) : WithinOneStep N := by
  have hle := cNR_le_cDisc_add_one N hser hssn hpc
  have hlt : cNR N < ⊤ := lt_of_le_of_lt hle (by
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hfin
    rw [← hd]; exact WithTop.coe_lt_top (d + 1))
  classical
  have hex : ∃ c : ℕ, ∃ S : EdgeSweep N c, S.NoRetreat := by
    by_contra hcon
    push Not at hcon
    apply (ne_of_lt hlt)
    unfold cNR
    refine le_antisymm le_top (le_iInf₂ fun c ⟨S, hS⟩ => (hcon c S hS).elim)
  let c0 := Nat.find hex
  have hc0 : cNR N = (c0 : ℕ∞) := by
    apply le_antisymm
    · exact iInf₂_le c0 (Nat.find_spec hex)
    · exact le_iInf₂ fun c hc => by exact_mod_cast Nat.find_min' hex hc
  refine ⟨c0, ?_, Nat.find_spec hex⟩
  have h1 : ((c0 : ℕ∞) : ℝ≥0∞) ≤ ((cDisc N + 1 : ℕ∞) : ℝ≥0∞) := by
    exact_mod_cast (hc0 ▸ hle)
  unfold EdgeLoopTheorem at hE
  rw [hE]
  simpa [ENat.toENNReal_add] using h1

end Chambers
