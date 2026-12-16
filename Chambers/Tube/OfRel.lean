import Chambers.EdgeSweep
import Chambers.NetFacts

/-!
# A net from its corner triples (spec notes/g1-specs/2026-12-16-splice-r1.md, §3 (O))

`Corners R` says that the relation `R u v w` on `Fin n` is that of the counterclockwise corner triples of a net: it is
cyclic, the pairs `(x, y)` with `R v x y` run round one cycle of length at least 3, any two vertices are joined, and the
deficits `6 − deg v` add up to 12. `Corners.exists_net` gives the net. -/

namespace Chambers

open Classical

variable {n : ℕ} {R : Fin n → Fin n → Fin n → Prop}

/-- The neighbours of `v`. -/
noncomputable def nbrs (R : Fin n → Fin n → Fin n → Prop) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => ∃ y, R v x y

theorem mem_nbrs {v x : Fin n} : x ∈ nbrs R v ↔ ∃ y, R v x y := by simp [nbrs]

/-- `R` is the relation of the counterclockwise corner triples of a net. -/
structure Corners (R : Fin n → Fin n → Fin n → Prop) : Prop where
  rot : ∀ {u v w}, R u v w → R v w u
  next : ∀ {v x y y'}, R v x y → R v x y' → y = y'
  prev : ∀ {v x y}, R v x y → ∃ z, R v z x
  three : ∀ v, 3 ≤ (nbrs R v).card
  link : ∀ v, ∀ x ∈ nbrs R v, ∀ y ∈ nbrs R v, Relation.ReflTransGen (R v) x y
  conn : ∀ u v, Relation.ReflTransGen (fun x y => y ∈ nbrs R x) u v
  deficit : ∑ v, (6 - ((nbrs R v).card : ℤ)) = 12

namespace Corners

variable (h : Corners R)
include h

/-- A vertex is not its own neighbour. -/
theorem ne {u v w : Fin n} (hu : R u v w) : u ≠ v := by
  rintro rfl
  have h1 : R u w u := h.rot hu
  have hsub : nbrs R u ⊆ {u, w} := by
    intro y hy
    have := h.link u u (mem_nbrs.mpr ⟨w, hu⟩) y hy
    refine reflTransGen_closed (s := fun y => y ∈ ({u, w} : Finset (Fin n))) ?_ this (by simp)
    intro a b hab ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl
    · exact .inr (h.next hab hu)
    · exact .inl (h.next hab h1)
  have := Finset.card_le_card hsub
  have := Finset.card_le_two (a := u) (b := w)
  have := h.three u
  omega

/-- One representative of each triple up to rotation: the least corner first. -/
noncomputable def faces (_ : Corners R) : List (Tri n) :=
  (Finset.univ.filter fun f : Tri n => R f.1 f.2.1 f.2.2 ∧ f.1 < f.2.1 ∧ f.1 < f.2.2).toList

theorem mem_faces {f : Tri n} : f ∈ h.faces ↔ R f.1 f.2.1 f.2.2 ∧ f.1 < f.2.1 ∧ f.1 < f.2.2 := by
  simp [faces]

theorem exists_rep {u v w : Fin n} (hu : R u v w) : ∃ f ∈ h.faces, f = (u, v, w) ∨ f = (v, w, u) ∨ f = (w, u, v) := by
  have h1 := h.rot hu
  have h2 := h.rot h1
  have n1 := h.ne hu
  have n2 := h.ne h1
  have n3 := h.ne h2
  rcases lt_or_gt_of_ne n1 with a | a
  · rcases lt_or_gt_of_ne n3 with b | b
    · exact ⟨(w, u, v), h.mem_faces.mpr ⟨h2, b, b.trans a⟩, by simp⟩
    · exact ⟨(u, v, w), h.mem_faces.mpr ⟨hu, a, b⟩, by simp⟩
  · rcases lt_or_gt_of_ne n2 with b | b
    · exact ⟨(v, w, u), h.mem_faces.mpr ⟨h1, b, a⟩, by simp⟩
    · exact ⟨(w, u, v), h.mem_faces.mpr ⟨h2, b.trans a, b⟩, by simp⟩

theorem distinct : ∀ f ∈ h.faces, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1 := fun f hf => by
  have h1 := (h.mem_faces.mp hf).1
  exact ⟨h.ne h1, h.ne (h.rot h1), h.ne (h.rot (h.rot h1))⟩

theorem mem_dirEdges {u v : Fin n} : (u, v) ∈ dirEdges h.faces ↔ v ∈ nbrs R u := by
  rw [mem_nbrs]
  constructor
  · intro he
    obtain ⟨⟨a, b, c⟩, hf, he⟩ := List.mem_flatMap.mp he
    have h1 : R a b c := (h.mem_faces.mp hf).1
    simp only [Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, h1⟩
    · exact ⟨_, h.rot h1⟩
    · exact ⟨_, h.rot (h.rot h1)⟩
  · rintro ⟨w, hw⟩
    obtain ⟨f, hf, e⟩ := h.exists_rep hw
    refine List.mem_flatMap.mpr ⟨f, hf, ?_⟩
    rcases e with rfl | rfl | rfl <;> simp [Tri.dirEdges]

theorem mem_linkOf {v x y : Fin n} : (x, y) ∈ linkOf h.faces v ↔ R v x y := by
  rw [Chambers.mem_linkOf]
  constructor
  · rintro ⟨⟨a, b, c⟩, hf, hl⟩
    have h1 : R a b c := (h.mem_faces.mp hf).1
    simp only [Tri.linkAt] at hl
    split_ifs at hl with e1 e2 e3
    · simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl; subst e1; exact h1
    · simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl; subst e2; exact h.rot h1
    · simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl; subst e3; exact h.rot (h.rot h1)
  · intro hR
    obtain ⟨f, hf, e⟩ := h.exists_rep hR
    have n1 := h.ne hR
    have n2 := h.ne (h.rot hR)
    have n3 := h.ne (h.rot (h.rot hR))
    refine ⟨f, hf, ?_⟩
    rcases e with rfl | rfl | rfl
    · simp [Tri.linkAt]
    · simp [Tri.linkAt, n1.symm, n3]
    · simp [Tri.linkAt, n3]

theorem nodup : (dirEdges h.faces).Nodup := by
  unfold dirEdges
  rw [List.nodup_flatMap]
  constructor
  · rintro ⟨a, b, c⟩ hf
    obtain ⟨d1, d2, d3⟩ := h.distinct _ hf
    simp only at d1 d2 d3
    simp only [Tri.dirEdges, List.nodup_cons, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨?_, fun hh => d2 hh.1⟩
    rintro (hh | hh)
    · exact d1 hh.1
    · exact d3 hh.1.symm
  · refine (Finset.nodup_toList _).imp_of_mem ?_
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ hf hg hne
    obtain ⟨r, l1, l2⟩ := h.mem_faces.mp hf
    obtain ⟨r', l1', l2'⟩ := h.mem_faces.mp hg
    simp only at r l1 l2 r' l1' l2'
    simp only [Function.onFun, List.disjoint_left]
    rintro ⟨u, w⟩ he he'
    simp only [Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he he'
    apply hne
    have ra := h.rot r
    have rb := h.rot ra
    have ra' := h.rot r'
    have rb' := h.rot ra'
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h.next r r']
    · obtain rfl := h.next r ra'; omega
    · obtain rfl := h.next r rb'; omega
    · obtain rfl := h.next ra r'; omega
    · rw [h.next ra ra']
    · obtain rfl := h.next ra rb'; omega
    · obtain rfl := h.next rb r'; omega
    · obtain rfl := h.next rb ra'; omega
    · rw [h.next rb rb']

theorem length_linkOf (v : Fin n) : (linkOf h.faces v).length = (nbrs R v).card := by
  have h1 : (linkSupport h.faces v).toFinset = nbrs R v := by
    ext x
    rw [List.mem_toFinset, mem_nbrs]
    simp only [linkSupport, List.mem_map, Prod.exists, exists_and_right, exists_eq_right, h.mem_linkOf]
  rw [← h1, List.toFinset_card_of_nodup (nodup_linkSupport h.distinct h.nodup v), linkSupport, List.length_map]

omit h in
/-- Each face is at three vertices. -/
theorem sum_length_linkOf : ∀ fs : List (Tri n), (∀ f ∈ fs, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) →
    ∑ v, (linkOf fs v).length = 3 * fs.length
  | [], _ => by simp [linkOf]
  | (a, b, c) :: fs, hd => by
    obtain ⟨d1, d2, d3⟩ := hd _ List.mem_cons_self
    simp only at d1 d2 d3
    have ih := sum_length_linkOf fs fun f hf => hd f (List.mem_cons_of_mem _ hf)
    have e : ∀ v, (linkOf ((a, b, c) :: fs) v).length =
        (linkOf fs v).length + ((if v = a then 1 else 0) + (if v = b then 1 else 0) + if v = c then 1 else 0) := by
      intro v
      simp only [linkOf, List.filterMap_cons, Tri.linkAt]
      by_cases h1 : a = v
      · subst h1; simp [d1, d3.symm]
      · by_cases h2 : b = v
        · subst h2; simp [d1, d1.symm, d2]
        · by_cases h3 : c = v
          · subst h3; simp [d2, d2.symm, d3, d3.symm]
          · simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
    simp only [e, Finset.sum_add_distrib, ih, Finset.sum_ite_eq', Finset.mem_univ, if_true, List.length_cons]
    ring

/-- **The net with the given corner triples.** -/
theorem exists_net : ∃ N : Net n, (∀ u v w, (∃ f ∈ N.faces, faceMatch (u, v, w) f = 1) ↔ R u v w) ∧
    ∀ v, (linkOf N.faces v).length = (nbrs R v).card := by
  have hsym : ∀ {u v : Fin n}, v ∈ nbrs R u → u ∈ nbrs R v := by
    intro u v huv
    obtain ⟨w, hw⟩ := mem_nbrs.mp huv
    obtain ⟨z, hz⟩ := h.prev hw
    exact mem_nbrs.mpr ⟨z, h.rot (h.rot hz)⟩
  have hlen : (n : ℤ) * 6 - 3 * h.faces.length = 12 := by
    have h1 := sum_length_linkOf h.faces h.distinct
    simp only [h.length_linkOf] at h1
    have h2 := h.deficit
    rw [Finset.sum_sub_distrib] at h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : (∑ v, ((nbrs R v).card : ℤ)) = 3 * h.faces.length := by exact_mod_cast h1
    linarith
  have hn : 0 < n := by omega
  refine ⟨⟨h.faces, h.distinct, h.nodup, ?_, ?_, ?_, ?_⟩, ?_, h.length_linkOf⟩
  · rintro ⟨u, v⟩ he
    exact h.mem_dirEdges.mpr (hsym (h.mem_dirEdges.mp he))
  · intro v
    refine ⟨(h.length_linkOf v).symm ▸ h.three v, ?_⟩
    have hs : ∀ x, x ∈ linkSupport h.faces v → x ∈ nbrs R v := fun x hx => by
      obtain ⟨⟨x', y⟩, hp, rfl⟩ := List.mem_map.mp hx
      exact mem_nbrs.mpr ⟨y, h.mem_linkOf.mp hp⟩
    intro x hx y hy
    exact (h.link v x (hs x hx) y (hs y hy)).mono fun a b hab => h.mem_linkOf.mpr hab
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨0, hn⟩, fun v => edgeGraph_reachable_of_reflTransGen ?_⟩
    exact (h.conn _ v).mono fun a b hab => h.mem_dirEdges.mpr hab
  · rw [Net.length_dirEdges_eq]
    omega
  · intro u v w
    constructor
    · rintro ⟨⟨a, b, c⟩, hf, hm⟩
      have h1 : R a b c := (h.mem_faces.mp hf).1
      simp only [faceMatch] at hm
      split_ifs at hm with e1 e2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at e1
        rcases e1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact h1
        · exact h.rot h1
        · exact h.rot (h.rot h1)
      all_goals omega
    · intro hR
      obtain ⟨f, hf, e⟩ := h.exists_rep hR
      refine ⟨f, hf, ?_⟩
      rcases e with rfl | rfl | rfl <;> simp [faceMatch]

end Corners

end Chambers
