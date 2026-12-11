import Chambers.Hex.Filled
import Chambers.Hex.Lower.Lat236

/-!
CrossingWord is a cyclic word of crossed net edges. Face i follows crossing i
and precedes crossing next i: enter is forward, leave backward in that face.
Repeated faces and edges remain indexed. Ring adds the no-return condition.
A Bool choice at each crossing selects left (false) or right (true).
-/
namespace Chambers.R237
variable {n : ℕ} {N : Net n}

/-- A sweep strip without constant-end-row conditions. -/
structure Strip (N : Net n) (c : ℕ) where
  sweep : EdgeSweep N c
  rows : ∀ t, N.IsRow (sweep.row t)
  vertical : ∀ (t : Fin sweep.T) i, N.Near (sweep.row t.castSucc i) (sweep.row t.succ i)
  spans : ∀ x ∈ sweep.triangles, N.Spans x.1 x.2.1 x.2.2

structure CrossingWord (N : Net n) (m : ℕ) where
  left : Fin m → Fin n
  right : Fin m → Fin n
  face : Fin m → Tri n
  face_mem : ∀ i, face i ∈ N.faces
  enter : ∀ i, (left i, right i) ∈ (face i).dirEdges
  leave : ∀ i, (right (next i), left (next i)) ∈ (face i).dirEdges

structure Ring (N : Net n) (m : ℕ) extends CrossingWord N m where
  nonempty : 0 < m
  noReturn : ∀ i, (left i, right i) ≠ (right (next i), left (next i))

def Corner (f : Tri n) (v : Fin n) : Prop := v = f.1 ∨ v = f.2.1 ∨ v = f.2.2

private theorem ends_corner {f : Tri n} {a b : Fin n} (h : (a,b) ∈ f.dirEdges) :
    Corner f a ∧ Corner f b := by
  rcases f with ⟨p,q,r⟩
  simp only [Tri.dirEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [Corner]

private theorem near_corner {f : Tri n} (hf : f ∈ N.faces) {a b : Fin n}
    (ha : Corner f a) (hb : Corner f b) : N.Near a b := by
  have h : a = b ∨ (a,b) ∈ f.dirEdges ∨ (b,a) ∈ f.dirEdges := by
    rcases f with ⟨p,q,r⟩
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp [Tri.dirEdges]
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (N.mem_dirEdges_of_mem_face hf h)
  · exact Or.inr (N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hf h))

private theorem match_corner {f : Tri n} {a b c : Fin n}
    (ha : Corner f a) (hb : Corner f b) (hc : Corner f c)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : faceMatch (a,b,c) f ≠ 0 := by
  rcases f with ⟨p,q,r⟩
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> simp_all [faceMatch]

private theorem spans_corner {f : Tri n} (hf : f ∈ N.faces) {a b c : Fin n}
    (ha : Corner f a) (hb : Corner f b) (hc : Corner f c) : N.Spans a b c := by
  by_cases hab : a = b
  · exact Or.inl ⟨hab, near_corner hf hb hc⟩
  by_cases hbc : b = c
  · exact Or.inr (Or.inl ⟨hbc, near_corner hf hc ha⟩)
  by_cases hca : c = a
  · exact Or.inr (Or.inr (Or.inl ⟨hca, near_corner hf ha hb⟩))
  exact Or.inr (Or.inr (Or.inr ⟨f,hf,match_corner ha hb hc hab hbc hca⟩))

namespace CrossingWord
variable {m : ℕ} (R : CrossingWord N m)

def row (x : Fin m → Bool) (i : Fin m) : Fin n := if x i then R.right i else R.left i

theorem row_corner (x : Fin m → Bool) (i : Fin m) :
    Corner (R.face i) (R.row x i) ∧ Corner (R.face i) (R.row x (next i)) := by
  have h := ends_corner (R.enter i)
  have h' := ends_corner (R.leave i)
  constructor
  · simp only [row]; split
    · exact h.2
    · exact h.1
  · simp only [row]; split
    · exact h'.1
    · exact h'.2

theorem row_valid (x : Fin m → Bool) : N.IsRow (R.row x) := by
  intro i
  exact near_corner (R.face_mem i) (R.row_corner x i).1 (R.row_corner x i).2

theorem vertical_near (x y : Fin m → Bool) (i : Fin m) : N.Near (R.row x i) (R.row y i) := by
  have h := ends_corner (R.enter i)
  apply near_corner (R.face_mem i)
  · simp only [row]; split
    · exact h.2
    · exact h.1
  · simp only [row]; split
    · exact h.2
    · exact h.1

def direct (x y : Fin m → Bool) (d : Fin m → Bool) : EdgeSweep N m where
  T := 1
  row t := if t.val = 0 then R.row x else R.row y
  diag _ := d

theorem direct_square (x y : Fin m → Bool) (d : Fin m → Bool) (t : Fin 1) (i : Fin m) :
    (R.direct x y d).square t i =
      squareTriangles (R.row x i) (R.row x (next i)) (R.row y (next i)) (R.row y i) (d i) := by
  have ht : t = 0 := Subsingleton.elim _ _
  subst t
  rfl

theorem direct_spans (x y : Fin m → Bool) (d : Fin m → Bool) :
    ∀ z ∈ (R.direct x y d).triangles, N.Spans z.1 z.2.1 z.2.2 := by
  intro z hz
  simp only [EdgeSweep.triangles, List.mem_flatMap, List.mem_finRange, true_and] at hz
  obtain ⟨t,i,hz⟩ := hz
  rw [direct_square] at hz
  have h := R.row_corner x i
  have h' := R.row_corner y i
  cases hd : d i <;> simp only [squareTriangles, hd, Bool.false_eq_true, ↓reduceIte,
    List.mem_cons, List.not_mem_nil, or_false] at hz <;> rcases hz with rfl | rfl
  all_goals apply spans_corner (R.face_mem i) <;> first | exact h.1 | exact h.2 | exact h'.1 | exact h'.2

def directStrip (x y : Fin m → Bool) (d : Fin m → Bool) : Strip N m where
  sweep := R.direct x y d
  rows := by
    intro t
    change N.IsRow (if t.val = 0 then R.row x else R.row y)
    split <;> apply R.row_valid
  vertical := by
    intro t i
    change Fin 1 at t
    have ht : t = 0 := Subsingleton.elim _ _
    subst t
    exact R.vertical_near x y i
  spans := R.direct_spans x y d

/-- Sum over indexed visits, including repeated coarse faces. -/
theorem direct_count (x y : Fin m → Bool) (d : Fin m → Bool) (f : Tri n) :
    (R.direct x y d).signedCount f =
    ∑ i : Fin m, ((squareTriangles (R.row x i) (R.row x (next i))
      (R.row y (next i)) (R.row y i) (d i)).map (faceMatch · f)).sum := by
  change (((List.finRange 1).flatMap fun t : Fin 1 => (List.finRange m).flatMap
    fun i => (R.direct x y d).square t i).map (faceMatch · f)).sum = _
  simp only [direct_square]
  rw [show List.finRange 1 = [0] from rfl]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change (((List.finRange m).flatMap fun i => squareTriangles (R.row x i) (R.row x (next i))
    (R.row y (next i)) (R.row y i) (d i)).map (faceMatch · f)).sum = _
  have hflat (l : List (Fin m)) :
      ((l.flatMap fun i => squareTriangles (R.row x i) (R.row x (next i))
        (R.row y (next i)) (R.row y i) (d i)).map (faceMatch · f)).sum =
      (l.map fun i => ((squareTriangles (R.row x i) (R.row x (next i))
        (R.row y (next i)) (R.row y i) (d i)).map (faceMatch · f)).sum).sum := by
    induction l with
    | nil => simp
    | cons i l ih => simp [List.flatMap_cons, ih]
  rw [hflat, ← List.sum_toFinset _ (List.nodup_finRange m)]
  congr 1
  ext i
  simp

end CrossingWord

section Chains
variable {α : Type*} [DecidableEq α]

def arc (a b : α) (e : α × α) : ℤ :=
  (if e = (a,b) then 1 else 0) - (if e = (b,a) then 1 else 0)

def boundary (t : Lat.GTri α) (e : α × α) : ℤ :=
  arc t.1 t.2.1 e + arc t.2.1 t.2.2 e + arc t.2.2 t.1 e

theorem arc_self (a : α) (e : α × α) : arc a a e = 0 := by simp [arc]
theorem arc_swap (a b : α) (e : α × α) : arc a b e = -arc b a e := by unfold arc; ring

theorem boundary_degenerate {a b c : α} (h : a = b ∨ b = c ∨ c = a) (e : α × α) :
    boundary (a,b,c) e = 0 := by
  rcases h with rfl | rfl | rfl <;> simp only [boundary, arc_self]
  all_goals unfold arc
  all_goals ring

theorem arc_two {a b c p q : α} (ha : a = p ∨ a = q) (hb : b = p ∨ b = q)
    (hc : c = p ∨ c = q) (e : α × α) : arc a b e + arc b c e = arc a c e := by
  have h : a = b ∨ b = c ∨ c = a := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> tauto
  have h0 := boundary_degenerate h e
  dsimp [boundary] at h0
  linarith [arc_swap c a e]
end Chains

theorem square_boundary (A B C D : Fin n) (d : Bool) (e : Fin n × Fin n) :
    ((squareTriangles A B C D d).map (boundary · e)).sum =
    arc A B e - arc D C e + arc B C e - arc A D e := by
  cases d <;> simp [squareTriangles, boundary]
  all_goals linarith [arc_swap A C e, arc_swap B D e, arc_swap D C e, arc_swap D A e]


/-- On a single coarse triangle, its coefficient is read from one boundary edge. -/
theorem triangle_flux {f : Tri n} (hf : f ∈ N.faces) {a b c : Fin n}
    (ha : Corner f a) (hb : Corner f b) (hc : Corner f c) :
    boundary (a,b,c) (f.1,f.2.1) = faceMatch (a,b,c) f := by
  have hd := N.distinct f hf
  rcases f with ⟨p,q,r⟩
  rcases hd with ⟨hpq,hqr,hrp⟩
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    simp_all [boundary, arc, faceMatch, Prod.mk.injEq, ne_comm]
  all_goals grind

/-- A triangle supported in one coarse face counts on no other coarse face. -/
theorem match_off_face {f g : Tri n} (hf : f ∈ N.faces) (hg : g ∈ N.faces) (hfg : f ≠ g)
    {a b c : Fin n} (ha : Corner f a) (hb : Corner f b) (hc : Corner f c) :
    faceMatch (a,b,c) g = 0 := by
  by_contra h
  have hab : a ≠ b := fun h' => h (faceMatch_eq_zero_of_degenerate (N.distinct g hg) (Or.inl h'))
  have hbc : b ≠ c := fun h' => h (faceMatch_eq_zero_of_degenerate (N.distinct g hg) (Or.inr (Or.inl h')))
  have hca : c ≠ a := fun h' => h (faceMatch_eq_zero_of_degenerate (N.distinct g hg) (Or.inr (Or.inr h')))
  have h' := match_corner ha hb hc hab hbc hca
  apply hfg
  exact N.face_eq_of_verts hf hg ((Tri.verts_of_faceMatch h').symm.trans (Tri.verts_of_faceMatch h))

def squareCount (A B C D : Fin n) (d : Bool) (f : Tri n) : ℤ :=
  ((squareTriangles A B C D d).map (faceMatch · f)).sum

theorem square_flux {f : Tri n} (hf : f ∈ N.faces) {A B C D : Fin n}
    (hA : Corner f A) (hB : Corner f B) (hC : Corner f C) (hD : Corner f D) (d : Bool) :
    squareCount A B C D d f =
    arc A B (f.1,f.2.1) - arc D C (f.1,f.2.1) + arc B C (f.1,f.2.1) - arc A D (f.1,f.2.1) := by
  rw [← square_boundary A B C D d]
  unfold squareCount
  congr 1
  apply List.map_congr_left
  intro z hz
  cases d <;> simp only [squareTriangles, Bool.false_eq_true, ↓reduceIte,
    List.mem_cons, List.not_mem_nil, or_false] at hz <;> rcases hz with rfl | rfl
  all_goals symm; apply triangle_flux hf <;> assumption

theorem square_off_face {f g : Tri n} (hf : f ∈ N.faces) (hg : g ∈ N.faces) (hfg : f ≠ g)
    {A B C D : Fin n} (hA : Corner f A) (hB : Corner f B) (hC : Corner f C) (hD : Corner f D)
    (d : Bool) : squareCount A B C D d g = 0 := by
  unfold squareCount
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
  cases d <;> simp only [squareTriangles, Bool.false_eq_true, ↓reduceIte,
    List.mem_cons, List.not_mem_nil, or_false] at ht <;> rcases ht with rfl | rfl
  all_goals apply match_off_face hf hg hfg <;> assumption

namespace CrossingWord
variable {m : ℕ} (R : CrossingWord N m)

theorem row_end (x : Fin m → Bool) (i : Fin m) :
    R.row x i = R.left i ∨ R.row x i = R.right i := by
  simp only [row]; split <;> simp

/-- Counts are independent of the diagonal, for every target coarse face. -/
theorem square_diagonal (x y : Fin m → Bool) (i : Fin m) (d d' : Bool)
    {f : Tri n} (hf : f ∈ N.faces) :
    squareCount (R.row x i) (R.row x (next i)) (R.row y (next i)) (R.row y i) d f =
    squareCount (R.row x i) (R.row x (next i)) (R.row y (next i)) (R.row y i) d' f := by
  have hx := R.row_corner x i
  have hy := R.row_corner y i
  by_cases h : R.face i = f
  · subst f
    rw [square_flux (R.face_mem i) hx.1 hx.2 hy.2 hy.1,
        square_flux (R.face_mem i) hx.1 hx.2 hy.2 hy.1]
  · rw [square_off_face (R.face_mem i) hf h hx.1 hx.2 hy.2 hy.1,
        square_off_face (R.face_mem i) hf h hx.1 hx.2 hy.2 hy.1]

/-- Local strips compose face by face, since vertical triples lie on crossed edges. -/
theorem square_add (x y z : Fin m → Bool) (i : Fin m) (d₁ d₂ d₃ : Bool)
    {f : Tri n} (hf : f ∈ N.faces) :
    squareCount (R.row x i) (R.row x (next i)) (R.row y (next i)) (R.row y i) d₁ f +
    squareCount (R.row y i) (R.row y (next i)) (R.row z (next i)) (R.row z i) d₂ f =
    squareCount (R.row x i) (R.row x (next i)) (R.row z (next i)) (R.row z i) d₃ f := by
  have hx := R.row_corner x i
  have hy := R.row_corner y i
  have hz := R.row_corner z i
  by_cases h : R.face i = f
  · subst f
    rw [square_flux (R.face_mem i) hx.1 hx.2 hy.2 hy.1,
        square_flux (R.face_mem i) hy.1 hy.2 hz.2 hz.1,
        square_flux (R.face_mem i) hx.1 hx.2 hz.2 hz.1]
    have h₁ := arc_two (R.row_end x i) (R.row_end y i) (R.row_end z i) ((R.face i).1,(R.face i).2.1)
    have h₂ := arc_two (R.row_end x (next i)) (R.row_end y (next i)) (R.row_end z (next i))
      ((R.face i).1,(R.face i).2.1)
    linarith
  · rw [square_off_face (R.face_mem i) hf h hx.1 hx.2 hy.2 hy.1,
        square_off_face (R.face_mem i) hf h hy.1 hy.2 hz.2 hz.1,
        square_off_face (R.face_mem i) hf h hx.1 hx.2 hz.2 hz.1]
    simp

/-- W2 for uncompressed strips: the full integer counts telescope, including repetitions. -/
theorem direct_count_add (x y z : Fin m → Bool) (d₁ d₂ d₃ : Fin m → Bool)
    {f : Tri n} (hf : f ∈ N.faces) :
    (R.direct x y d₁).signedCount f + (R.direct y z d₂).signedCount f =
      (R.direct x z d₃).signedCount f := by
  simp only [direct_count]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact R.square_add x y z i _ _ _ hf
end CrossingWord


namespace Ring
variable {m : ℕ} (R : Ring N m)

/-- The two crossed edges in a reduced face have a common left or common right end. -/
theorem shape (i : Fin m) :
    (R.left i = R.left (next i) ∧ R.right i ≠ R.left i ∧
      R.right (next i) ≠ R.left i ∧ R.right i ≠ R.right (next i)) ∨
    (R.right i = R.right (next i) ∧ R.left i ≠ R.right i ∧
      R.left (next i) ≠ R.right i ∧ R.left i ≠ R.left (next i)) := by
  have he := R.enter i
  have hl := R.leave i
  have hr := R.noReturn i
  have hd := N.distinct _ (R.face_mem i)
  rcases h : R.face i with ⟨a,b,c⟩
  rw [h] at he hl hd
  simp only [Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he hl
  rcases he with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
    rcases hl with ⟨h3,h4⟩ | ⟨h3,h4⟩ | ⟨h3,h4⟩ <;> simp_all [Prod.mk.injEq]
  all_goals grind

/-- false = common left end; true = common right end. -/
def turn (i : Fin m) : Bool := decide (R.right i = R.right (next i))

def Free (x : Fin m → Bool) (i : Fin m) : Prop :=
  R.row x i = R.row x (next i)

instance (x : Fin m → Bool) (i : Fin m) : Decidable (R.Free x i) := inferInstanceAs (Decidable (_ = _))

/-- A free face fixes the two crossing choices to its turn. -/
theorem free_iff (x : Fin m → Bool) (i : Fin m) :
    R.Free x i ↔ x i = R.turn i ∧ x (next i) = R.turn i := by
  rcases R.shape i with h | h
  · have ht : R.turn i = false := by simp [turn,h.2.2.2]
    rw [ht]
    unfold Free CrossingWord.row
    cases hx : x i <;> cases hy : x (next i) <;> simp_all
    all_goals grind
  · have ht : R.turn i = true := by simp [turn,h.1]
    rw [ht]
    unfold Free CrossingWord.row
    cases hx : x i <;> cases hy : x (next i) <;> simp_all
    all_goals grind

/-- Opposite consecutive turns cannot both be free. -/
theorem free_independent (x : Fin m → Bool) (i : Fin m)
    (ht : R.turn i ≠ R.turn (next i)) : ¬ (R.Free x i ∧ R.Free x (next i)) := by
  rintro ⟨h,h'⟩
  have h₁ := (R.free_iff x i).mp h
  have h₂ := (R.free_iff x (next i)).mp h'
  exact ht (h₁.2.symm.trans h₂.1)

/-- The number of nonpause steps, before packing into slots. -/
def len (x : Fin m → Bool) : ℕ := ∑ i, if R.Free x i then 0 else 1

theorem len_add_free (x : Fin m → Bool) :
    R.len x + (Finset.univ.filter (R.Free x)).card = m := by
  unfold len
  have h : (Finset.univ.filter (R.Free x)).card = ∑ i : Fin m, if R.Free x i then 1 else 0 := by
    exact Finset.card_filter _ _
  rw [h, ← Finset.sum_add_distrib]
  simp only [ite_add_ite, zero_add, add_zero]
  simp
end Ring


/-! Local tightening with the old number of slots, and an exact facewise count. -/
def twoRows {c : ℕ} (N : Net n) (r s : Fin c → Fin n) (d : Fin c → Bool) : EdgeSweep N c where
  T := 1
  row t := if t.val = 0 then r else s
  diag _ := d

theorem twoRows_square {c : ℕ} (r s : Fin c → Fin n) (d : Fin c → Bool) (t : Fin 1) (i : Fin c) :
    (twoRows N r s d).square t i = squareTriangles (r i) (r (next i)) (s (next i)) (s i) (d i) := by
  have ht : t = 0 := Subsingleton.elim _ _
  subst t
  rfl

theorem twoRows_count {c : ℕ} (r s : Fin c → Fin n) (d : Fin c → Bool) (f : Tri n) :
    (twoRows N r s d).signedCount f = ∑ i : Fin c, squareCount (r i) (r (next i)) (s (next i)) (s i) (d i) f := by
  change (((List.finRange 1).flatMap fun t : Fin 1 => (List.finRange c).flatMap
    fun i => (twoRows N r s d).square t i).map (faceMatch · f)).sum = _
  simp only [twoRows_square]
  rw [show List.finRange 1 = [0] from rfl]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have hflat (l : List (Fin c)) :
      ((l.flatMap fun i => squareTriangles (r i) (r (next i)) (s (next i)) (s i) (d i)).map (faceMatch · f)).sum =
      (l.map fun i => squareCount (r i) (r (next i)) (s (next i)) (s i) (d i) f).sum := by
    induction l with
    | nil => simp
    | cons i l ih => simp [List.flatMap_cons, squareCount, ih]
  rw [hflat, ← List.sum_toFinset _ (List.nodup_finRange c)]
  congr 1
  ext i
  simp

private theorem stationary_spans {a b : Fin n} (h : N.Near a b) (d : Bool) :
    ∀ t ∈ squareTriangles a b b a d, N.Spans t.1 t.2.1 t.2.2 := by
  have h' := Net.near_symm h
  cases d <;> simp only [squareTriangles, Bool.false_eq_true, ↓reduceIte,
    List.mem_cons, List.not_mem_nil, or_false]
  all_goals rintro t (rfl | rfl)
  all_goals first | exact Or.inl ⟨rfl,h⟩ | exact Or.inl ⟨rfl,h'⟩ | exact Or.inr (Or.inl ⟨rfl,h'⟩) | exact Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))

theorem stationary_count {a b : Fin n} {f : Tri n} (hf : f ∈ N.faces) (d : Bool) :
    squareCount a b b a d f = 0 := by
  cases d <;> simp [squareCount, squareTriangles, faceMatch_deg hf]

/-- The two shapes at the last (or an interior) square of a fan collapse. -/
theorem square_fan (a b z : Fin n) {f : Tri n} (hf : f ∈ N.faces) (d : Bool) :
    squareCount a b z z d f = faceMatch (z,a,b) f ∧
    squareCount a b b z d f = faceMatch (z,a,b) f := by
  have hd₁ : faceMatch (a,z,z) f = 0 := faceMatch_deg hf (Or.inr (Or.inl rfl))
  have hd₂ : faceMatch (b,z,z) f = 0 := faceMatch_deg hf (Or.inr (Or.inl rfl))
  have hd₃ : faceMatch (a,b,b) f = 0 := faceMatch_deg hf (Or.inr (Or.inl rfl))
  have hd₄ : faceMatch (b,b,z) f = 0 := faceMatch_deg hf (Or.inl rfl)
  have hr : faceMatch (a,b,z) f = faceMatch (z,a,b) f := by
    rw [faceMatch_rot,faceMatch_rot]
  cases d <;> simp [squareCount,squareTriangles,hd₁,hd₂,hd₃,hd₄,hr]

/-- Replace the interior of the initial q-edge arc by pauses at its first vertex. -/
def collapseRow {c : ℕ} (r : Fin (c+1) → Fin n) (q : Fin (c+1)) (i : Fin (c+1)) : Fin n :=
  if i.val < q.val then r 0 else r i

theorem collapse_zero {c : ℕ} (r : Fin (c+1) → Fin n) (q : Fin (c+1)) : collapseRow r q 0 = r 0 := by
  simp [collapseRow]

theorem next_val {c : ℕ} (i : Fin (c+1)) :
    (next i).val = if i.val+1 = c+1 then 0 else i.val+1 := by
  unfold next
  dsimp
  split_ifs with h
  · simp [h]
  · apply Nat.mod_eq_of_lt
    have := i.isLt
    omega

theorem collapse_fixed {c : ℕ} (r : Fin (c+1) → Fin n) (q i : Fin (c+1)) (hi : ¬ i.val < q.val) :
    collapseRow r q i = r i ∧ collapseRow r q (next i) = r (next i) := by
  constructor
  · simp [collapseRow,hi]
  · by_cases h : i.val+1=c+1
    · have hn : next i = 0 := by apply Fin.ext; simp [next_val,h]
      rw [hn,collapse_zero]
    · have hn : ¬ (next i).val < q.val := by rw [next_val,if_neg h]; omega
      simp [collapseRow,hn]

/-- A local return contraction fits in the original c+1 slots. The premise says
that the old subarc (including its endpoints) lies in a single coarse face. -/
def collapseStrip {c : ℕ} (r : Fin (c+1) → Fin n) (q : Fin (c+1))
    (hr : N.IsRow r) {F : Tri n} (hF : F ∈ N.faces)
    (hlocal : ∀ i, i.val ≤ q.val → Corner F (r i)) : Strip N (c+1) where
  sweep := twoRows N r (collapseRow r q) (fun _ => false)
  rows := by
    intro t
    change N.IsRow (if t.val=0 then r else collapseRow r q)
    split
    · exact hr
    · intro i
      by_cases hi : i.val < q.val
      · have hn : (next i).val ≤ q.val := by
          rw [next_val,if_neg (by have := q.isLt; omega)]
          omega
        have ha := hlocal 0 (by simp)
        apply near_corner hF
        · simpa [collapseRow,hi] using ha
        · unfold collapseRow
          split
          · exact ha
          · exact hlocal _ hn
      · rw [(collapse_fixed r q i hi).1,(collapse_fixed r q i hi).2]
        exact hr i
  vertical := by
    intro t i
    change Fin 1 at t
    have ht : t=0 := Subsingleton.elim _ _
    subst t
    change N.Near (r i) (collapseRow r q i)
    by_cases hi : i.val < q.val
    · simp only [collapseRow,hi,↓reduceIte]
      exact near_corner hF (hlocal i (by omega)) (hlocal 0 (by simp))
    · simp only [collapseRow,hi,↓reduceIte]
      exact Or.inl rfl
  spans := by
    intro z hz
    simp only [EdgeSweep.triangles,List.mem_flatMap,List.mem_finRange,true_and] at hz
    obtain ⟨t,i,hz⟩ := hz
    rw [twoRows_square] at hz
    by_cases hi : i.val < q.val
    · have hn : (next i).val ≤ q.val := by
        rw [next_val,if_neg (by have := q.isLt; omega)]
        omega
      have hA := hlocal i (by omega)
      have hB := hlocal (next i) hn
      have ha := hlocal 0 (by simp)
      have hC : Corner F (collapseRow r q (next i)) := by
        unfold collapseRow; split
        · exact ha
        · exact hB
      have hD : Corner F (collapseRow r q i) := by simpa [collapseRow,hi] using ha
      simp only [squareTriangles,Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl
      all_goals apply spans_corner hF <;> assumption
    · rw [(collapse_fixed r q i hi).1,(collapse_fixed r q i hi).2] at hz
      exact stationary_spans (hr i) false z hz

/-- Exact signed fan count of the contraction, on every coarse face. -/
theorem collapse_count {c : ℕ} (r : Fin (c+1) → Fin n) (q : Fin (c+1))
    (hr : N.IsRow r) {F : Tri n} (hF : F ∈ N.faces)
    (hlocal : ∀ i, i.val ≤ q.val → Corner F (r i)) {f : Tri n} (hf : f ∈ N.faces) :
    (collapseStrip r q hr hF hlocal).sweep.signedCount f =
    ∑ i : Fin (c+1), if i.val < q.val then faceMatch (r 0,r i,r (next i)) f else 0 := by
  change (twoRows N r (collapseRow r q) (fun _ => false)).signedCount f = _
  rw [twoRows_count]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < q.val
  · rw [if_pos hi]
    have hD : collapseRow r q i = r 0 := by simp [collapseRow,hi]
    rw [hD]
    by_cases hn : (next i).val < q.val
    · have hC : collapseRow r q (next i) = r 0 := by simp [collapseRow,hn]
      rw [hC]
      exact (square_fan _ _ _ hf false).1
    · have hC : collapseRow r q (next i) = r (next i) := by simp [collapseRow,hn]
      rw [hC]
      exact (square_fan _ _ _ hf false).2
  · rw [if_neg hi,(collapse_fixed r q i hi).1,(collapse_fixed r q i hi).2]
    exact stationary_count hf false


/-! Integer 2-cycles on a net: the local-to-global vanishing needed in W3. -/

def chainBoundary (N : Net n) (q : Tri n → ℤ) (e : Fin n × Fin n) : ℤ :=
  ∑ f ∈ N.faces.toFinset, q f * boundary f e

private theorem boundary_indicator {f : Tri n}
    (hd : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) (e : Fin n × Fin n) :
    boundary f e = (if e ∈ f.dirEdges then 1 else 0) - (if e.swap ∈ f.dirEdges then 1 else 0) := by
  rcases f with ⟨a,b,c⟩
  rcases e with ⟨u,v⟩
  by_cases h₁ : u=a <;> by_cases h₂ : u=b <;> by_cases h₃ : u=c <;>
    by_cases h₄ : v=a <;> by_cases h₅ : v=b <;> by_cases h₆ : v=c <;>
    simp_all [boundary,arc,Tri.dirEdges,Prod.mk.injEq,eq_comm]

/-- Evaluate a boundary at one edge: the difference of its two incident coefficients. -/
theorem chainBoundary_edge (q : Tri n → ℤ) {f g : Tri n} (hf : f ∈ N.faces) (hg : g ∈ N.faces)
    {e : Fin n × Fin n} (he : e ∈ f.dirEdges) (he' : e.swap ∈ g.dirEdges) :
    chainBoundary N q e = q f - q g := by
  have hsum (d : Fin n × Fin n) (h : Tri n) (hh : h ∈ N.faces) (hd : d ∈ h.dirEdges) :
      (∑ t ∈ N.faces.toFinset, q t * (if d ∈ t.dirEdges then 1 else 0)) = q h := by
    rw [Finset.sum_eq_single h]
    · simp [hd]
    · intro t ht hth
      have hn : d ∉ t.dirEdges := by
        intro htd
        exact hth (N.face_unique (List.mem_toFinset.mp ht) hh htd hd)
      simp [hn]
    · intro hn
      exact (hn (List.mem_toFinset.mpr hh)).elim
  unfold chainBoundary
  have heq : (∑ t ∈ N.faces.toFinset, q t * boundary t e) =
      ∑ t ∈ N.faces.toFinset, q t * ((if e ∈ t.dirEdges then 1 else 0) -
        (if e.swap ∈ t.dirEdges then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [boundary_indicator (N.distinct t (List.mem_toFinset.mp ht))]
  rw [heq]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,hsum e f hf he,hsum e.swap g hg he']

/-- Adjacent coefficients of an integer 2-cycle agree. -/
theorem cycle_adjacent (q : Tri n → ℤ) (hz : ∀ e, chainBoundary N q e = 0)
    {f g : Tri n} (h : N.DualAdj f g) : q f = q g := by
  obtain ⟨hf,hg,e,he,he'⟩ := h
  have h0 := hz e
  rw [chainBoundary_edge q hf hg he he'] at h0
  exact sub_eq_zero.mp h0

/-- A 2-cycle has one coefficient on every face; no sign choice is made. -/
theorem cycle_constant (q : Tri n → ℤ) (hz : ∀ e, chainBoundary N q e = 0)
    {f g : Tri n} (hf : f ∈ N.faces) (hg : g ∈ N.faces) : q f = q g := by
  have h := N.dual_connected hf hg
  induction h with
  | refl => rfl
  | tail h hstep ih => exact (ih hstep.1).trans (cycle_adjacent q hz hstep)

/-- A cycle missing one face is zero, the last algebraic step of W3. -/
theorem cycle_zero_missing (q : Tri n → ℤ) (hz : ∀ e, chainBoundary N q e = 0)
    {f : Tri n} (hf : f ∈ N.faces) (hzero : q f = 0) : ∀ g ∈ N.faces, q g = 0 := by
  intro g hg
  rw [← cycle_constant q hz hf hg,hzero]

/-- Corrected invariant: boundary(q) = -w and boundary(D) = w-rho. -/
theorem compensated_boundary (q D w rho : (Fin n × Fin n) → ℤ)
    (hq : ∀ e, q e = -w e) (hD : ∀ e, D e = w e-rho e) :
    ∀ e, q e+D e = -rho e := by
  intro e
  rw [hq,hD]
  ring

/-- The boundary calculation for C + Dnew - Dold - B. -/
theorem event_boundary (C Dnew Dold B wold wnew rold rnew : (Fin n × Fin n) → ℤ)
    (hC : ∀ e, C e = wold e-wnew e)
    (hDn : ∀ e, Dnew e = wnew e-rnew e)
    (hDo : ∀ e, Dold e = wold e-rold e)
    (hB : ∀ e, B e = rold e-rnew e) :
    ∀ e, C e+Dnew e-Dold e-B e = 0 := by
  intro e
  rw [hC,hDn,hDo,hB]
  ring


/-- Contract an entire row in one face, including the cyclic two-crossing case. -/
def faceFanStrip {c : ℕ} (r : Fin (c+1) → Fin n) {F : Tri n} (hF : F ∈ N.faces)
    (hlocal : ∀ i, Corner F (r i)) : Strip N (c+1) where
  sweep := twoRows N r (fun _ => r 0) (fun _ => false)
  rows := by
    intro t
    change N.IsRow (if t.val=0 then r else fun _ => r 0)
    split
    · intro i; exact near_corner hF (hlocal i) (hlocal (next i))
    · intro i; exact Or.inl rfl
  vertical := by
    intro t i
    change Fin 1 at t
    have ht : t=0 := Subsingleton.elim _ _
    subst t
    exact near_corner hF (hlocal i) (hlocal 0)
  spans := by
    intro z hz
    simp only [EdgeSweep.triangles,List.mem_flatMap,List.mem_finRange,true_and] at hz
    obtain ⟨t,i,hz⟩ := hz
    rw [twoRows_square] at hz
    simp only [squareTriangles,Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    all_goals apply spans_corner hF <;> apply hlocal

theorem faceFan_count {c : ℕ} (r : Fin (c+1) → Fin n) {F : Tri n} (hF : F ∈ N.faces)
    (hlocal : ∀ i, Corner F (r i)) {f : Tri n} (hf : f ∈ N.faces) :
    (faceFanStrip r hF hlocal).sweep.signedCount f =
      ∑ i : Fin (c+1), faceMatch (r 0,r i,r (next i)) f := by
  change (twoRows N r (fun _ => r 0) (fun _ => false)).signedCount f = _
  rw [twoRows_count]
  exact Finset.sum_congr rfl (fun i _ => (square_fan _ _ _ hf false).1)

private theorem next_injective {m : ℕ} : Function.Injective (next : Fin m → Fin m) := by
  have hv (i : Fin m) : (next i).val = if i.val+1=m then 0 else i.val+1 := by
    unfold next
    dsimp
    split_ifs with h
    · simp [h]
    · exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
  intro i j h
  have h' := congrArg Fin.val h
  rw [hv,hv] at h'
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  split_ifs at h' <;> omega

namespace Ring
variable {m : ℕ} (R : Ring N m)

/-- Independent means no adjacent selected faces prescribe opposite crossing bits. -/
def Compatible (S : Finset (Fin m)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, next i = j → R.turn i = R.turn j

/-- A concrete choice extending the constraints of a compatible free-face set. -/
def realize (S : Finset (Fin m)) (i : Fin m) : Bool :=
  if i ∈ S then R.turn i else decide (∃ j ∈ S, next j = i ∧ R.turn j = true)

/-- Every independent face set is contained in the free set of some carried loop. -/
theorem realize_free (S : Finset (Fin m)) (hS : R.Compatible S) {i : Fin m} (hi : i ∈ S) :
    R.Free (R.realize S) i := by
  rw [R.free_iff]
  constructor
  · simp [realize,hi]
  · by_cases hn : next i ∈ S
    · simp only [realize,hn,↓reduceIte]
      exact (hS i hi (next i) hn rfl).symm
    · simp only [realize,hn,↓reduceIte]
      cases ht : R.turn i
      · apply decide_eq_false_iff_not.mpr
        rintro ⟨j,hj,hji,htj⟩
        have h : j=i := next_injective hji
        subst j
        simp_all
      · apply decide_eq_true_iff.mpr
        exact ⟨i,hi,rfl,ht⟩

/-- Conversely the actual free faces form an independent set. -/
theorem free_compatible (x : Fin m → Bool) : R.Compatible (Finset.univ.filter (R.Free x)) := by
  intro i hi j hj hij
  have h₁ := (R.free_iff x i).mp (Finset.mem_filter.mp hi).2
  have h₂ := (R.free_iff x j).mp (Finset.mem_filter.mp hj).2
  rw [hij] at h₁
  exact h₁.2.symm.trans h₂.1
end Ring


/-! The repaired sign checked against the actual generic movie constructors. -/
section MovieBoundary
variable {α : Type*} [DecidableEq α]

def cycleChain (w : List α) (e : α × α) : ℤ :=
  (List.zipWith (fun a b => arc a b e) w (w.rotate 1)).sum

theorem cycleChain_point (a : α) (e : α × α) : cycleChain [a] e = 0 := by
  simp [cycleChain,arc_self]

theorem cycleChain_rotate (w : List α) (k : ℕ) (e : α × α) :
    cycleChain (w.rotate k) e = cycleChain w e := by
  unfold cycleChain
  have hr : (w.rotate k).rotate 1 = (w.rotate 1).rotate k := by simp [List.rotate_rotate,Nat.add_comm]
  rw [hr,← List.zipWith_rotate_distrib _ w (w.rotate 1) k (by simp)]
  exact (List.rotate_perm _ _).sum_eq

theorem cycleChain_insert (u v w : α) (p : List α) (e : α × α) :
    cycleChain (u::w::p) e - cycleChain (u::v::w::p) e = boundary (u,w,v) e := by
  simp only [cycleChain,List.zipWith_rotate_one,List.cons_append,List.zipWith_cons_cons,List.sum_cons,boundary]
  linarith [arc_swap v u e,arc_swap v w e]

theorem cycleChain_delete (u v w : α) (p : List α) (e : α × α) :
    cycleChain (u::v::w::p) e - cycleChain (u::w::p) e = boundary (u,v,w) e := by
  have h := cycleChain_insert u v w p e
  dsimp [boundary] at h ⊢
  linarith [arc_swap w u e,arc_swap v u e,arc_swap v w e]

theorem cycleChain_spike (u v : α) (p : List α) (hp : p ≠ []) (e : α × α) :
    cycleChain (u::v::u::p) e = cycleChain (u::p) e := by
  rcases p with _ | ⟨a,p⟩
  · exact (hp rfl).elim
  · simp only [cycleChain,List.zipWith_rotate_one,List.cons_append,List.zipWith_cons_cons,List.sum_cons]
    linarith [arc_swap u v e]

/-- Insertion and deletion use exactly Lat236's recorded orientation. -/
theorem step_boundary {fs : List (Lat.GTri α)} {w w' : List α} {xs : List (Lat.GTri α)}
    (h : Lat.Step fs w w' xs) (e : α × α) :
    (xs.map (boundary · e)).sum = cycleChain w e - cycleChain w' e := by
  cases h with
  | rotate w w' k h => subst w'; simp [cycleChain_rotate]
  | spikePt u v =>
      simp [cycleChain,arc_self]
      linarith [arc_swap u v e]
  | unspikePt u v =>
      simp [cycleChain,arc_self]
      linarith [arc_swap u v e]
  | spike u v p hp => simp [cycleChain_spike u v p hp]
  | unspike u v p hp => simp [cycleChain_spike u v p hp]
  | ins u v w p hf => simpa using (cycleChain_insert u v w p e).symm
  | del u v w p hf => simpa using (cycleChain_delete u v w p e).symm

/-- All movie triangles have boundary the old row minus the new row. -/
theorem path_boundary {fs : List (Lat.GTri α)} {L : ℕ} {w w' : List α} {xs : List (Lat.GTri α)}
    (h : Lat.Path fs L w w' xs) (e : α × α) :
    (xs.map (boundary · e)).sum = cycleChain w e - cycleChain w' e := by
  induction h with
  | refl w hw hl => simp
  | cons w w' w'' xs ys hw hl hs hp ih =>
      rw [List.map_append,List.sum_append,step_boundary hs,ih]
      ring

theorem path_from_point_boundary {fs : List (Lat.GTri α)} {L : ℕ} {a : α} {w : List α}
    {xs : List (Lat.GTri α)} (h : Lat.Path fs L [a] w xs) (e : α × α) :
    (xs.map (boundary · e)).sum = -cycleChain w e := by
  rw [path_boundary h,cycleChain_point,zero_sub]

theorem point_movie_cycle {fs : List (Lat.GTri α)} {L : ℕ} {a b : α}
    {xs : List (Lat.GTri α)} (h : Lat.Path fs L [a] [b] xs) (e : α × α) :
    (xs.map (boundary · e)).sum = 0 := by
  rw [path_boundary h,cycleChain_point,cycleChain_point,sub_self]
end MovieBoundary


/-! The remaining sharp joining target is stated, not assumed. -/
namespace CrossingWord
variable {m : ℕ} (R : CrossingWord N m)

/-- Equality of the cyclic nonpause words, allowing a change of starting slot. -/
def Carried {c : ℕ} (x : Fin m → Bool) (r : Fin c → Fin n) : Prop :=
  ∃ k, red (List.ofFn r) = (red (List.ofFn (R.row x))).rotate k

theorem carried_self (x : Fin m → Bool) : R.Carried x (R.row x) := by
  exact ⟨0,by simp⟩

/-- A with one slot per crossing, including its prescribed signed count. -/
theorem joining_at_m (x y : Fin m → Bool) : ∃ P : Strip N m,
    R.Carried x (P.sweep.row 0) ∧ R.Carried y (P.sweep.row (Fin.last P.sweep.T)) ∧
    (∀ t, ∃ z, R.Carried z (P.sweep.row t)) ∧
    (∀ f ∈ N.faces, P.sweep.signedCount f = (R.direct x y (fun _ => false)).signedCount f) := by
  refine ⟨R.directStrip x y (fun _ => false),?_,?_,?_,?_⟩
  · exact R.carried_self x
  · exact R.carried_self y
  · intro t
    by_cases ht : t.val=0
    · refine ⟨x,0,?_⟩
      change red (List.ofFn (if t.val=0 then R.row x else R.row y)) = _
      simp [ht]
    · refine ⟨y,0,?_⟩
      change red (List.ofFn (if t.val=0 then R.row x else R.row y)) = _
      simp [ht]
  · intro f hf
    rfl
end CrossingWord

/-- OPEN: full Lemma A, with the nonpause length bound and the integer strip count.
The finite independent-set descent and the m-#s-M strip packing remain to be proved. -/
def JoiningA {m : ℕ} (R : Ring N m) : Prop :=
  ∀ (c : ℕ), 1 ≤ c → ∀ x y : Fin m → Bool, R.len x ≤ c → R.len y ≤ c →
    ∃ P : Strip N c,
      R.Carried x (P.sweep.row 0) ∧ R.Carried y (P.sweep.row (Fin.last P.sweep.T)) ∧
      (∀ t, ∃ z, R.Carried z (P.sweep.row t)) ∧
      (∀ f ∈ N.faces, P.sweep.signedCount f = (R.direct x y (fun _ => false)).signedCount f)

end Chambers.R237
