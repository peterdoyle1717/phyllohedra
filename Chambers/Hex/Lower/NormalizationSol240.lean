import Chambers.Hex.Lower.PolygonSol240

set_option maxHeartbeats 4000000
namespace Chambers.R240Sol
open Lat R237 R238 R239
variable {n : ℕ} {N : Net n}

noncomputable def polyWinding {k : ℕ} (a : LState N k) (lam : Fin n → ℤ) (f : Tri n) : ℤ :=
  lam f.1 - correction (N := N) k a.P f f.1

theorem polyWinding_corner {k : ℕ} (hk : 1 ≤ k) (a : LState N k) (lam : Fin n → ℤ)
    (hl : IsPot N (wordP N.faces k a.F (entries a.P)) lam) {f : Tri n} (hf : f ∈ N.faces)
    {u : Fin n} (hu : Corner f u) :
    polyWinding a lam f = lam u - correction (N := N) k a.P f u := by
  have hedge {v w : Fin n} (hvw : (v,w) ∈ f.dirEdges) :
      lam v - correction (N := N) k a.P f v = lam w - correction (N := N) k a.P f w := by
    have hc := correction_corner hk a.poly hf hvw
    have hp := hl (v,w) (N.mem_dirEdges_of_mem_face hf hvw)
    dsimp only at hp
    omega
  rcases f with ⟨p,q,r⟩
  rcases hu with rfl | rfl | rfl
  · rfl
  · exact hedge (by simp [Tri.dirEdges])
  · exact (hedge (v := u) (w := p) (by simp [Tri.dirEdges])).symm

theorem labelRow_isRow {k : ℕ} (a : LState N k) : N.IsRow (labelRow a.P) := by
  intro i
  have hm := R238.get_pair_mem_cyc (labels a.P) i
  have hm' : ((labels a.P).get i, (labels a.P).get (next i)) ∈
      (cyc a.P).map (Prod.map LEnt.label LEnt.label) := by
    simpa only [labels,cyc_map] using hm
  obtain ⟨p,hp,he⟩ := List.mem_map.mp hm'
  have h1 := fitsL_mem a.poly.fits _ (fst_mem_of_mem_cyc hp)
  have h2 := poly_cyc_support a.poly p hp _ p.2.positive
  have hnear : N.Near p.1.label p.2.label := by
    by_cases hn : p.1.label = p.2.label
    · exact Or.inl hn
    · rcases CW.corner_pair h1.2.2 h2.1 hn with h | h
      · exact Or.inr (N.mem_dirEdges_of_mem_face h1.1 h)
      · exact Or.inr (N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face h1.1 h))
  change N.Near _ _
  have hl := congrArg Prod.fst he
  have hr := congrArg Prod.snd he
  dsimp only [Prod.map] at hl hr
  change N.Near ((labels a.P).get i) ((labels a.P).get (next i))
  rw [← hl,← hr]
  exact hnear

/-- The explicit correction gives a winding for every potential of the polygon word. -/
theorem polyWinding_winding {k : ℕ} (hk : 1 ≤ k) (a : LState N k) (lam : Fin n → ℤ)
    (hl : IsPot N (wordP N.faces k a.F (entries a.P)) lam) :
    N.IsWinding (labelRow a.P) (polyWinding a lam) := by
  apply R180.winding_of_differences (labelRow_isRow a)
  intro u v huv
  have hf := N.faceOf_spec huv
  have hg := N.faceOf_spec (N.dirEdges_symm _ huv)
  have hu : Corner (N.faceOf u v) u := (corner_of_mem_dirEdges hf.2).1
  have hu' : Corner (N.faceOf v u) u := (corner_of_mem_dirEdges hg.2).2
  rw [polyWinding_corner hk a lam hl hf.1 hu,polyWinding_corner hk a lam hl hg.1 hu']
  have hh := correction_star hk a.poly huv
  dsimp only
  omega

/-- The constant in item 395(b), with all terms now defined from the state. -/
theorem state_normalization {k : ℕ} (hk : 1 ≤ k) (a : LState N k) (lam : Fin n → ℤ)
    (hl : IsPot N (wordP N.faces k a.F (entries a.P)) lam) :
    ∃ c : ℤ, ∀ f ∈ N.faces, ∀ u, Corner f u →
      a.Q f = lam u - correction (N := N) k a.P f u + c := by
  obtain ⟨c,hc⟩ := R180.winding_unique a.winding (polyWinding_winding hk a lam hl)
  refine ⟨c,fun f hf u hu => ?_⟩
  rw [hc f hf,polyWinding_corner hk a lam hl hf hu]

/-- No visit charge remains when the word is empty. -/
theorem visitAccum_empty_word {k : ℕ} {F : Tri n} {P : List (LEnt n)}
    (hw : wordP N.faces k F (entries P) = []) (f : Tri n) (u : Fin n) :
    visitAccum (fun H e => chainCharge (N := N) f u (crossV N.faces k e.ent.1 H e.ent.2) e.label) F P = 0 := by
  induction P generalizing F with
  | nil => rfl
  | cons e P ih =>
    rw [entries,List.map_cons,wordP_cons,List.append_eq_nil_iff] at hw
    simp only [visitAccum,hw.1,chainCharge,List.map_nil,List.sum_nil,zero_add]
    exact ih hw.2

/-- This includes the empty list and constant-labelled empty-word end polygons. -/
theorem correction_constant_empty {k : ℕ} {F : Tri n} {P : List (LEnt n)}
    (hc : lastF F (entries P) = F) (hw : wordP N.faces k F (entries P) = [])
    (hr : ∃ r, ∀ e ∈ P, e.label = r) {f : Tri n} (hf : f ∈ N.faces) (u : Fin n) :
    correction (N := N) k P f u = 0 := by
  unfold correction pairCorrection
  rw [cycSum_sub]
  have hc' := cyc_visits
    (fun H e => chainCharge (N := N) f u (crossV N.faces k e.ent.1 H e.ent.2) e.label) hc
  rw [hc',visitAccum_empty_word hw]
  obtain ⟨r,hr⟩ := hr
  have hz : cycSum (fun e e' : LEnt n => if e.ent.2 = f then faceMatch (u,e.label,e'.label) f else 0) P = 0 := by
    unfold cycSum
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    dsimp only
    rw [hr p.1 (fst_mem_of_mem_cyc hp),hr p.2 (snd_mem_of_mem_cyc hp)]
    simp [faceMatch_eq_zero_of_degenerate (N.distinct f hf) (Or.inr (Or.inl (rfl : r = r)))]
  rw [hz,sub_self]

end Chambers.R240Sol
