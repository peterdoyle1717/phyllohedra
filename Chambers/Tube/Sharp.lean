import Chambers.Tube.SharpData

/-!
# From finite checks to a 6-net that is not a phyllohedron (spec notes/g1-specs/2026-12-16-sharp-r0.md, r2)

`Sharp.of_check`: a 6-net whose balanced closed walks include one of length `g`, and which passes the check for tubes, has
circumference `g` and is not a phyllohedron of any type. The four nets are in `SharpNets.lean`. -/

namespace Chambers

open Tube Grow

variable {n : ℕ} {N : Net n}

/-- A tube of type `(a, b)` can be read with a period `(c − b', b')`, `c = a + b`, `b' < c`, and sign 1. -/
theorem NetTube.exists_per {τ : ℤ × ℤ} {T : ℕ} {ε : ℤ} {a b : ℕ} (Z : NetTube N τ T ε) (h : HasType τ a b) :
    ∃ b' < a + b, Nonempty (NetTube N (Strip.per (a + b) b') T 1) := by
  obtain ⟨a', b', hab, -, ⟨Y⟩⟩ := Z.exists_normal h
  rw [← hab]
  rcases Nat.eq_zero_or_pos a' with rfl | ha
  · have hb' : 0 < b' := Nat.pos_of_ne_zero fun e => Y.tau_ne (by rw [e]; rfl)
    have e : (((0 : ℕ) : ℤ), (b' : ℤ)) = rot (Strip.per (0 + b') 0) := by simp [rot, Strip.per]
    rw [e] at Y
    exact ⟨0, by omega, ⟨Y.rotate⟩⟩
  · have e : ((a' : ℤ), (b' : ℤ)) = Strip.per (a' + b') b' := by simp [Strip.per]
    rw [e] at Y
    exact ⟨b', by omega, ⟨Y⟩⟩

/-- The length of a long tube, by the number of vertices: each end piece has at least two. -/
theorem NetTube.length_le {c b T : ℕ} (Z : NetTube N (Strip.per c b) T 1) (hb : b < c) (hc : 3 ≤ c) (hT : c < T) :
    T + 4 ≤ n + c := by
  obtain ⟨-, K₀, K₁, hE, -, -, -, d₀, d₁⟩ := Z.exists_ends hb hc hT
  have two : ∀ K : Finset (Fin n), ∑ v ∈ K, N.deficit v = 6 → 2 ≤ K.card := fun K hK => by
    have := Finset.sum_le_card_nsmul K N.deficit 3 fun v _ => N.deficit_le_three v
    rw [hK, nsmul_eq_mul] at this
    omega
  have h0 := two K₀ d₀
  have h1 := two K₁ d₁
  have hcard := hE.card
  have hd : (Int.gcd (Strip.per c b).1 (Strip.per c b).2 : ℤ) ∣ c := by
    have := dvd_add (Int.gcd_dvd_left (Strip.per c b).1 (Strip.per c b).2) (Int.gcd_dvd_right ..)
    rwa [show (Strip.per c b).1 + (Strip.per c b).2 = c by simp only [Strip.per]; ring] at this
  have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp hd)
  omega

namespace Sharp

open Refute

/-! ## Nets from a cheaper check -/

/-- The fields of a net, with `k` rounds of search from the vertex `r`, and five rounds in each link. -/
def quick (faces : List (Tri n)) (r : Fin n) (k : ℕ) : Bool :=
  (faces.all fun f => decide (f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1)) && decide (dirEdges faces).Nodup &&
    ((dirEdges faces).all fun e => (dirEdges faces).elem (e.2, e.1)) &&
    ((List.finRange n).all fun v => Nat.ble 3 (linkOf faces v).length && (linkSupport faces v).all fun x =>
      (linkSupport faces v).all fun y => (reachWithin (linkOf faces v) x 5).elem y) &&
    ((List.finRange n).all fun v => (reachWithin (dirEdges faces) r k).elem v) &&
    decide ((n : ℤ) - (((dirEdges faces).length / 2 : ℕ) : ℤ) + (faces.length : ℤ) = 2)

theorem quick_sound {faces : List (Tri n)} {r : Fin n} {k : ℕ} (h : quick faces r k = true) :
    (∀ f ∈ faces, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) ∧ (dirEdges faces).Nodup ∧
      (∀ e ∈ dirEdges faces, (e.2, e.1) ∈ dirEdges faces) ∧
      (∀ v, 3 ≤ (linkOf faces v).length ∧ ∀ x ∈ linkSupport faces v, ∀ y ∈ linkSupport faces v,
        Relation.ReflTransGen (LinkRel faces v) x y) ∧ (edgeGraph faces).Connected ∧
      (n : ℤ) - (((dirEdges faces).length / 2 : ℕ) : ℤ) + (faces.length : ℤ) = 2 := by
  simp only [quick, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.elem_eq_mem, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h3, fun v => ?_, ?_, h6⟩
  · obtain ⟨a, b⟩ := h4 v (List.mem_finRange v)
    exact ⟨a, fun x hx y hy => reachWithin_sound (b x hx y hy)⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨r, fun v => edgeGraph_reachable_of_reflTransGen (reachWithin_sound (h5 v (List.mem_finRange v)))⟩

/-- The net with the given faces, when `quick` accepts them. -/
def netOf (faces : List (Tri n)) (r : Fin n) (k : ℕ) (h : quick faces r k = true) : Net n where
  faces := faces
  distinct := (quick_sound h).1
  dirEdges_nodup := (quick_sound h).2.1
  dirEdges_symm := (quick_sound h).2.2.1
  link := (quick_sound h).2.2.2.1
  connected := (quick_sound h).2.2.2.2.1
  euler := (quick_sound h).2.2.2.2.2

/-! ## The argument -/

/-- the walk for `(c, b)` -/
def walk (W : List (ℕ × ℕ × List Step)) (c b : ℕ) : List Step :=
  ((W.find? fun e => Nat.beq e.1 c && Nat.beq e.2.1 b).map fun e => e.2.2).getD []

/-- No tube of circumference `c < g` has length at least `c`, and none of circumference `c` from `g` to `C` has length more
than `c² / 2`. -/
def check (n g C : ℕ) (R : List (List ℕ)) (W : List (ℕ × ℕ × List Step)) : Bool :=
  (List.range (C + 1)).all fun c => decide (c < 3) ||
    (List.range c).all fun b => noTube n R c b (if c < g then c else c ^ 2 / 2 + 1) (walk W c b)

theorem of_check (h6 : N.SixNet) {g C : ℕ} {R : List (List ℕ)} {W : List (ℕ × ℕ × List Step)} (hR : Table N R) (hle : N.balLen ≤ g) (hg6 : g ≤ 6)
    (h9 : 9 ≤ n) (hgn : (g - 1) ^ 2 - 1 ≤ n) (hC : ∀ c, c ^ 2 < 2 * (n + c - 4) → c ≤ C) (hgC : g ≤ C)
    (h : check n g C R W = true) : N.SixNet ∧ cDisc N = g ∧ ∀ a b, ¬ N.Phyllohedron a b := by
  have key : ∀ c b T, 3 ≤ c → c ≤ C → b < c → (if c < g then c else c ^ 2 / 2 + 1) ≤ T →
      NetTube N (Strip.per c b) T 1 → False := fun c b T h3 hcC hb hT Z => by
    simp only [check, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
    exact Refute.noTube_sound (by split_ifs <;> omega) hb hR ((h c (by omega)).resolve_left (by omega) b hb) hT Z
  refine ⟨h6, ?_, ?_⟩
  · rw [(N.sixNet h6).2]
    refine le_antisymm hle ?_
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨g', hg'⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    rw [← hg'] at hlt
    have hgg : g' < g := by exact_mod_cast hlt
    have h3 : 3 ≤ g' := by have := N.three_le_balLen (by omega); rw [← hg'] at this; exact_mod_cast this
    obtain ⟨a, b, T, ε, Z, -, -, hba, hab, hT, -⟩ := exists_tube_ends N h6 hg'.symm h3 (by omega) (by
      split_ifs with k
      · exact h9
      · have : g' ^ 2 ≤ (g - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega)
    obtain ⟨b', hb', ⟨Y⟩⟩ := Z.exists_per (a := a) (b := b) ⟨hba, fun z => (z.1, z.2), by simp [symmetries], rfl⟩
    rw [hab] at hb' Y
    exact key g' b' T h3 (by omega) hb' (by rw [if_pos hgg]; exact hT) Y
  · rintro a b ⟨-, τ, T, ε, ht, ⟨Z⟩, hT⟩
    obtain ⟨b', hb', ⟨Y⟩⟩ := Z.exists_per ht
    have h3 := Y.three_le hb' hT
    have hcT : a + b < T := by nlinarith
    have := Y.length_le hb' h3 hcT
    refine key (a + b) b' T h3 (hC _ (by omega)) hb' ?_ Y
    split_ifs <;> omega

/-- The chain of a list of directed edges. -/
def chain (D : List (Fin n × Fin n)) (e : Fin n × Fin n) : ℤ := (D.map fun d => edgeVec d.1 d.2 e).sum

theorem chain_zero {D : List (Fin n × Fin n)} {e : Fin n × Fin n} (h : e ∉ D) (h' : (e.2, e.1) ∉ D) : chain D e = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
  have h1 : e ≠ (d.1, d.2) := fun k => h (by rw [k]; exact hd)
  have h2 : e ≠ (d.2, d.1) := fun k => h' (by rw [k]; exact hd)
  simp [edgeVec, h1, h2]

theorem chain_swap (D : List (Fin n × Fin n)) (x y : Fin n) : chain D (y, x) = -chain D (x, y) := by
  induction D with
  | nil => simp [chain]
  | cons d D ih =>
    simp only [chain, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; simp only [edgeVec, Prod.mk.injEq, and_comm (a := y = _)]; ring

theorem chain_dirEdges (A : List (Tri n)) (e : Fin n × Fin n) : (A.map fun f => f.bdry e).sum = chain (dirEdges A) e := by
  induction A with
  | nil => simp [chain, dirEdges]
  | cons f A ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [chain, dirEdges, List.flatMap_cons, List.map_append, List.sum_append, Tri.bdry]

/-- The steps of a closed walk. -/
def steps {g : ℕ} (r : Fin g → Fin n) : List (Fin n × Fin n) := List.ofFn fun i => (r i, r (next i))

/-- The winding identity, from its instances at the edges of the region `A` and of the walk. -/
theorem wind_of {g : ℕ} {A : List (Tri n)} (hA : A.Nodup) (hs : ∀ f ∈ A, f ∈ N.faces) (r : Fin g → Fin n)
    (h : (dirEdges A ++ steps r).all (fun e => decide (chain (dirEdges A) e = chain (steps r) e)) = true) :
    N.IsWinding r fun f => if f ∈ A then 1 else 0 := by
  intro e
  have e1 : ∑ f ∈ N.faces.toFinset, (if f ∈ A then (1 : ℤ) else 0) * f.bdry e = chain (dirEdges A) e := by
    rw [← chain_dirEdges, ← List.sum_toFinset _ hA]
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext f
    simp only [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hs f h, h⟩⟩
  have e2 : Net.walkChain r e = chain (steps r) e := by
    simp only [Net.walkChain, chain, steps, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  rw [e1, e2]
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  by_cases k : e ∈ dirEdges A ++ steps r
  · exact h e k
  by_cases k' : (e.2, e.1) ∈ dirEdges A ++ steps r
  · have := h _ k'
    rw [chain_swap _ e.1 e.2, chain_swap _ e.1 e.2] at this
    exact neg_injective this
  · rw [List.mem_append, not_or] at k k'
    rw [chain_zero k.1 k'.1, chain_zero k.2 k'.2]

/-- The vertices off the walk and off the faces `B` have deficit at most 6 in all. -/
def light (N : Net n) {g : ℕ} (r : Fin g → Fin n) (B : List (Tri n)) : Bool :=
  decide (((List.finRange n).map fun v =>
    if (List.ofFn r).all (fun x => !decide (x = v)) && B.all (fun f => !decide (v ∈ f.verts)) then N.deficit v else 0).sum ≤ 6)

theorem light_sound {g : ℕ} {r : Fin g → Fin n} {B : List (Tri n)} (h : light N r B = true) :
    ∑ v ∈ Finset.univ.filter (fun v => (∀ i, r i ≠ v) ∧ ∀ f ∈ B, v ∉ f.verts), N.deficit v ≤ 6 := by
  simp only [light, decide_eq_true_eq] at h
  rw [Finset.sum_filter, ← List.sum_toFinset _ (List.nodup_finRange n)] at *
  convert h using 2
  · simp
  · simp [List.all_eq_true, List.mem_ofFn]

/-- A closed walk with the first `m` faces on its left is balanced if both sides have deficit at most 6. -/
theorem balLen_le_of {g : ℕ} (m : ℕ) (r : Fin g → Fin n) (hr : N.IsRow r)
    (hw : (dirEdges (N.faces.take m) ++ steps r).all
      (fun e => decide (chain (dirEdges (N.faces.take m)) e = chain (steps r) e)) = true)
    (h1 : light N r (N.faces.drop m) = true) (h0 : light N r (N.faces.take m) = true) : N.balLen ≤ g := by
  have hnd := N.nodup_faces
  have hsub : ∀ f ∈ N.faces.take m, f ∈ N.faces := fun f hf => List.mem_of_mem_take hf
  have hb : N.Balanced r := by
    refine ⟨hr, _, wind_of (hnd.sublist (List.take_sublist m _)) hsub r hw, fun ℓ => ?_⟩
    have dis : ∀ f ∈ N.faces.drop m, f ∉ N.faces.take m := fun f hf hf' => by
      rw [← List.take_append_drop m N.faces] at hnd
      exact (List.nodup_append.mp hnd).2.2 f hf' f hf rfl
    have cov : ∀ f ∈ N.faces, f ∈ N.faces.take m ∨ f ∈ N.faces.drop m := fun f hf => by
      rwa [← List.mem_append, List.take_append_drop]
    by_cases k1 : ℓ = 1
    · refine le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)) (light_sound h1)
      ext v
      simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and, k1]
      refine and_congr_right fun _ => ⟨fun h f hf hv => ?_, fun h f hf hv => if_pos ?_⟩
      · have := h f (List.mem_of_mem_drop hf) hv
        rw [if_neg (dis f hf)] at this; exact zero_ne_one this
      · exact (cov f hf).resolve_right fun k => h f k hv
    by_cases k0 : ℓ = 0
    · refine le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)) (light_sound h0)
      ext v
      simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and, k0]
      refine and_congr_right fun _ => ⟨fun h f hf hv => ?_, fun h f hf hv => if_neg fun k => h f k hv⟩
      have := h f (hsub f hf) hv
      rw [if_pos hf] at this; exact one_ne_zero this
    · rw [Finset.sum_eq_zero]
      · norm_num
      · intro v hv
        obtain ⟨f, hf, hvf⟩ := N.exists_face_of_vertex v
        have : (if f ∈ N.faces.take m then (1 : ℤ) else 0) = ℓ := (Finset.mem_filter.mp hv).2.2 f hf hvf
        split_ifs at this <;> omega
  refine (iInf₂_le (Net.rowLen r) ⟨g, r, hb, rfl⟩).trans ?_
  exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

end Sharp

end Chambers
