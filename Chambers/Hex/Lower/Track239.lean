import Chambers.Hex.Lower.Levels239
import Chambers.Hex.Lower.Grid239
import Chambers.Hex.Lower.Word238
import Chambers.Hex.Lower.Screw238

set_option maxHeartbeats 4000000
namespace Chambers.R239.Track
open R237
variable {n : ℕ} {N : Net n}

/-- Public form of the elementary corner-to-spanning fact. -/
theorem spans_corners {f : Tri n} (hf : f ∈ N.faces) {a b c : Fin n}
    (ha : Corner f a) (hb : Corner f b) (hc : Corner f c) : N.Spans a b c := by
  have near (x y : Fin n) (hx : Corner f x) (hy : Corner f y) : N.Near x y := by
    by_cases hxy : x = y
    · exact Or.inl hxy
    · rcases CW.corner_pair hx hy hxy with h | h
      · exact Or.inr (N.mem_dirEdges_of_mem_face hf h)
      · exact Or.inr (N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hf h))
  by_cases hab : a = b
  · exact Or.inl ⟨hab,near b c hb hc⟩
  by_cases hbc : b = c
  · exact Or.inr (Or.inl ⟨hbc,near c a hc ha⟩)
  by_cases hca : c = a
  · exact Or.inr (Or.inr (Or.inl ⟨hca,near a b ha hb⟩))
  refine Or.inr (Or.inr (Or.inr ⟨f,hf,?_⟩))
  rcases f with ⟨p,q,r⟩
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> simp_all [faceMatch]

/-- The face chain of a cone over a cyclic label row, including the empty-word case. -/
def fan {c : ℕ} (base : Fin n) (r : Fin c → Fin n) (g : Tri n) : ℤ :=
  ∑ i : Fin c, faceMatch (base,r i,r (next i)) g

theorem fan_winding {c : ℕ} {f : Tri n} (hf : f ∈ N.faces)
    {base : Fin n} (hbase : Corner f base) (r : Fin c → Fin n)
    (hr : ∀ i, Corner f (r i)) : N.IsWinding r (fan base r) := by
  intro e
  unfold fan
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hbd (i : Fin c) := SixNetLower.bdry_eq_sum N (x := (base,r i,r (next i)))
    (spans_corners hf hbase (hr i) (hr (next i))) e
  simp_rw [← hbd,SixNetLower.bdry_mk]
  simp only [Finset.sum_add_distrib]
  have hs : (∑ i : Fin c, edgeVec (r (next i)) base e) = -∑ i : Fin c, edgeVec base (r i) e := by
    rw [SixNetLower.sum_next (fun i => edgeVec (r i) base e),← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => SixNetLower.edgeVec_swap _ _ _)
  rw [hs]
  unfold Net.walkChain
  ring

/-- The correction vanishes on every face other than the containing face. -/
theorem fan_off {c : ℕ} {f g : Tri n} (hf : f ∈ N.faces) (hg : g ∈ N.faces) (hne : f ≠ g)
    {base : Fin n} (hbase : Corner f base) (r : Fin c → Fin n) (hr : ∀ i, Corner f (r i)) :
    fan base r g = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact match_off_face hf hg hne hbase (hr i) (hr (next i))

def listChain (l : List (Fin n)) (e : Fin n × Fin n) : ℤ :=
  Lat.cycSum (fun a b => edgeVec a b e) l

theorem listChain_ofFn {c : ℕ} (r : Fin c → Fin n) (e : Fin n × Fin n) :
    listChain (List.ofFn r) e = Net.walkChain r e := by
  unfold listChain Lat.cycSum
  have hz : (List.ofFn r).zip (List.ofFn (fun i => r (next i))) =
      List.ofFn (fun i => (r i,r (next i))) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp only [List.getElem_zip,List.getElem_ofFn]
  rw [Lat.cyc_eq_zip, ← R238.ofFn_next r,hz,List.map_ofFn,List.sum_ofFn]
  rfl

def NegativeWinding (l : List (Fin n)) (Q : Tri n → ℤ) : Prop :=
  ∀ e, (∑ f ∈ N.faces.toFinset, Q f * f.bdry e) = -listChain l e

theorem negativeWinding_iff {c : ℕ} (r : Fin c → Fin n) (Q : Tri n → ℤ) :
    NegativeWinding (N := N) (List.ofFn r) Q ↔ N.IsWinding r (fun f => -Q f) := by
  unfold NegativeWinding Net.IsWinding
  simp only [listChain_ofFn,neg_mul,Finset.sum_neg_distrib]
  constructor <;> intro h e <;> have hh := h e <;> omega

theorem insertion_chain (a t b : Fin n) (rest : List (Fin n)) (e : Fin n × Fin n) :
    listChain (a :: t :: b :: rest) e = listChain (a :: b :: rest) e + Tri.bdry (a,t,b) e := by
  simp only [listChain,Lat.cycSum_cons,Lat.ps,SixNetLower.bdry_mk]
  linarith [SixNetLower.edgeVec_swap b a e]

/-- Inserting t between a and b adds the closed path a,t,b,a. Its area must be
SUBTRACTED from a negative winding. This is the sign needed in item 394's track. -/
theorem insertion_track (a t b : Fin n) (rest : List (Fin n)) (Q : Tri n → ℤ)
    (hQ : NegativeWinding (N := N) (a :: b :: rest) Q)
    (hspan : N.Spans a t b) :
    NegativeWinding (N := N) (a :: t :: b :: rest) (fun f => Q f - faceMatch (a,t,b) f) := by
  intro e
  simp only [sub_mul,Finset.sum_sub_distrib]
  rw [hQ e,← SixNetLower.bdry_eq_sum N hspan e,insertion_chain]
  ring

theorem insertion_track_rows {c d : ℕ} (r : Fin c → Fin n) (s : Fin d → Fin n)
    (a t b : Fin n) (rest : List (Fin n)) (Q : Tri n → ℤ)
    (hr : List.ofFn r = a :: b :: rest) (hs : List.ofFn s = a :: t :: b :: rest)
    (hQ : N.IsWinding r (fun f => -Q f)) (hspan : N.Spans a t b) :
    N.IsWinding s (fun f => -(Q f - faceMatch (a,t,b) f)) := by
  apply (negativeWinding_iff s _).mp
  rw [hs]
  apply insertion_track a t b rest Q _ hspan
  rw [← hr]
  exact (negativeWinding_iff r Q).mpr hQ

/-- Area of the closed path from a through the interior labels to b and back to a. -/
def pathArea (a : Fin n) : List (Fin n) → Fin n → Tri n → ℤ
  | [], _, _ => 0
  | t :: ts, b, g => faceMatch (a,t,(ts ++ [b]).head (by simp)) g + pathArea a ts b g

/-- Arbitrarily many labels in a single passage, with an explicit area correction. -/
theorem path_expansion_track {f : Tri n} (hf : f ∈ N.faces)
    (a b : Fin n) (inside rest : List (Fin n)) (Q : Tri n → ℤ)
    (ha : Corner f a) (hb : Corner f b) (hi : ∀ t ∈ inside, Corner f t)
    (hQ : NegativeWinding (N := N) (a :: b :: rest) Q) :
    NegativeWinding (N := N) (a :: (inside ++ b :: rest))
      (fun g => Q g - pathArea a inside b g) := by
  induction inside with
  | nil => simpa [pathArea] using hQ
  | cons t ts ih =>
    have hts : ∀ u ∈ ts, Corner f u := fun u hu => hi u (List.mem_cons_of_mem _ hu)
    have ht := hi t List.mem_cons_self
    have hrec := ih hts
    cases ts with
    | nil =>
      have hins := insertion_track a t b rest (fun g => Q g - pathArea a [] b g) hrec
        (spans_corners hf ha ht hb)
      simpa [pathArea] using hins
    | cons z zs =>
      have hz := hts z List.mem_cons_self
      have hins := insertion_track a t z (zs ++ b :: rest)
        (fun g => Q g - pathArea a (z :: zs) b g) hrec (spans_corners hf ha ht hz)
      have he : (fun g => Q g - pathArea a (t :: z :: zs) b g) =
          (fun g => (Q g - pathArea a (z :: zs) b g) - faceMatch (a,t,z) g) := by
        funext g
        simp only [pathArea,List.cons_append,List.head_cons]
        ring
      rw [he]
      exact hins

theorem negativeWinding_rotate (l : List (Fin n)) (Q : Tri n → ℤ) (k : ℕ)
    (h : NegativeWinding (N := N) l Q) : NegativeWinding (N := N) (l.rotate k) Q := by
  intro e
  simpa only [listChain,Lat.cycSum_rotate] using h e

/-- A local recorded triangle agrees with the subtraction in insertion_track. -/
theorem recorded_insertion {f : Tri n} (hf : f ∈ N.faces) (a t b : Fin n) :
    (twoRows N ![a,a,b] ![a,t,b] (fun _ => false)).signedCount f = -faceMatch (a,t,b) f := by
  rw [twoRows_count]
  norm_num [Fin.sum_univ_succ,next,squareCount,squareTriangles,faceMatch_deg hf]
  exact area_swap hf a b t

/-- Two negative windings with one common face value are equal on all faces.
This is the precise global propagation used after selecting an untouched face. -/
theorem equality_from_one_face {c : ℕ} {r : Fin c → Fin n} {P Q : Tri n → ℤ}
    (hP : N.IsWinding r (fun f => -P f)) (hQ : N.IsWinding r (fun f => -Q f))
    {f : Tri n} (hf : f ∈ N.faces) (heq : P f = Q f) : ∀ g ∈ N.faces, P g = Q g := by
  obtain ⟨k,hk⟩ := R180.winding_unique hP hQ
  have h0 := hk f hf
  have hz : k = 0 := by omega
  intro g hg
  have h := hk g hg
  omega

end Chambers.R239.Track
