import Chambers.Disc.Rim
import Chambers.Ring

/-!
# The peeling bound (spec notes/g1-specs/2026-12-16-peeling-r1.md)

A disc of faces of a 6-net with boundary of length `p` and interior deficit at most 5 has at most `p² − 4` faces
(`peel_bound`). Each layer of faces along the boundary has at most `2p − 1` faces and leaves a region whose boundary is
shorter by at least one (`layer`).
-/

namespace Chambers.Disc

open Classical

variable {n : ℕ} {N : Net n} {A C : Finset (Tri n)} {W : Fin n → Fin n → Prop}

/-- No walls. -/
abbrev NoWall : Fin n → Fin n → Prop := fun _ _ => False

/-! ## The faces next to the boundary -/

/-- The vertices of `f` that are not interior. -/
noncomputable def outer (N : Net n) (A : Finset (Tri n)) (W : Fin n → Fin n → Prop) (f : Tri n) : Finset (Fin n) :=
  f.verts \ interior N A W

/-- The faces of `A` all of whose vertices are interior. -/
noncomputable def inner (N : Net n) (A : Finset (Tri n)) (W : Fin n → Fin n → Prop) : Finset (Tri n) :=
  A.filter fun f => (outer N A W f).card = 0

theorem mem_inner {f : Tri n} : f ∈ inner N A W ↔ f ∈ A ∧ ∀ v ∈ f.verts, v ∈ interior N A W := by
  simp only [inner, outer, Finset.mem_filter, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  exact Iff.rfl

/-- The corners of the faces of `A` at interior vertices:
`3|A| + (interior deficit) = 6 |interior| + (outer corners)`. -/
theorem corners_count (hA : ∀ f ∈ A, f ∈ N.faces) :
    3 * (A.card : ℤ) + ∑ v ∈ interior N A W, N.deficit v =
      6 * (interior N A W).card + ∑ f ∈ A, ((outer N A W f).card : ℤ) := by
  have hdeg : ∀ v ∈ interior N A W, ((linkOf N.faces v).length : ℤ) = ∑ f ∈ A, if v ∈ f.verts then (1 : ℤ) else 0 := by
    intro v hv
    rw [linkOf, SixNetLower.link_len, ← List.sum_toFinset _ N.nodup_faces]
    symm
    refine Finset.sum_subset (fun f hf => List.mem_toFinset.mpr (hA f hf)) fun f hf hn => ?_
    exact if_neg fun h => hn ((mem_interior.mp hv).1 f (List.mem_toFinset.mp hf) h)
  have hswap : ∑ v ∈ interior N A W, ((linkOf N.faces v).length : ℤ) =
      ∑ f ∈ A, ((f.verts ∩ interior N A W).card : ℤ) := by
    rw [Finset.sum_congr rfl hdeg, Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]
  have hface : ∀ f ∈ A, ((f.verts ∩ interior N A W).card : ℤ) = 3 - ((outer N A W f).card : ℤ) := by
    intro f hf
    have h := Finset.card_sdiff_add_card_inter f.verts (interior N A W)
    rw [SixNetLower.card_verts (N.distinct f (hA f hf))] at h
    unfold outer
    omega
  rw [Finset.sum_congr rfl hface, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hswap
  simp only [Net.deficit, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hswap]
  ring

theorem outer_card_le (hA : ∀ f ∈ A, f ∈ N.faces) {f : Tri n} (hf : f ∈ A) : (outer N A W f).card ≤ 3 := by
  have h := Finset.card_le_card (Finset.sdiff_subset (s := f.verts) (t := interior N A W))
  rwa [SixNetLower.card_verts (N.distinct f (hA f hf))] at h

/-- The number of directed edges of a triangle with both ends in a set, by the number of its vertices in the set. -/
theorem card_edges_in {f : Tri n} (hd : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) (I : Finset (Fin n)) :
    ∑ e ∈ Finset.univ.filter (fun e => e ∈ f.dirEdges), (if e.1 ∉ I ∧ e.2 ∉ I then 1 else 0) =
      (if (f.verts \ I).card = 2 then 1 else 0) + 3 * (if (f.verts \ I).card = 3 then 1 else 0) := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨h1, h2, h3⟩ := hd
  simp only at h1 h2 h3
  have hset : (Finset.univ.filter fun e => e ∈ Tri.dirEdges (a, b, c)) = {(a, b), (b, c), (c, a)} := by
    ext e; simp [Tri.dirEdges]
  have hv : (Tri.verts (a, b, c) \ I).card =
      (if a ∉ I then 1 else 0) + ((if b ∉ I then 1 else 0) + (if c ∉ I then 1 else 0)) := by
    rw [Finset.sdiff_eq_filter, Finset.card_filter, Tri.verts,
      Finset.sum_insert (by simp [h1, h3.symm]), Finset.sum_insert (by simp [h2]), Finset.sum_singleton]
  rw [hset, Finset.sum_insert (by simp [h1, h3.symm]), Finset.sum_insert (by simp [h2]), Finset.sum_singleton, hv]
  by_cases ha : a ∈ I <;> by_cases hb : b ∈ I <;> by_cases hc : c ∈ I <;> simp [ha, hb, hc]

/-- The open directed edges with both ends off the interior (the two directions of each chord). -/
noncomputable def chords (N : Net n) (A : Finset (Tri n)) (W : Fin n → Fin n → Prop) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => (e ∈ dirEdges N.faces ∧ N.faceOf e.1 e.2 ∈ A ∧ N.faceOf e.2 e.1 ∈ A ∧ ¬ W e.1 e.2) ∧
    e.1 ∉ interior N A W ∧ e.2 ∉ interior N A W

/-- The directed edges with both ends off the interior, counted by faces and by kind. -/
theorem edges_count (hA : ∀ f ∈ A, f ∈ N.faces) (hW : ∀ u w, W u w → W w u) :
    (A.filter fun f => (outer N A W f).card = 2).card + 3 * (A.filter fun f => (outer N A W f).card = 3).card =
      (frontier N A W).card + (chords N A W).card := by
  have h := sum_leftEdges hA fun e => if e.1 ∉ interior N A W ∧ e.2 ∉ interior N A W then 1 else 0
  rw [Finset.sum_congr rfl fun f hf => card_edges_in (N.distinct f (hA f hf)) (interior N A W), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.card_filter, ← Finset.card_filter, ← Finset.card_filter] at h
  change _ = (A.filter fun f => (outer N A W f).card = 2).card +
    3 * (A.filter fun f => (outer N A W f).card = 3).card at h
  rw [← h, ← Finset.card_union_of_disjoint]
  · congr 1
    ext e
    simp only [leftEdges, chords, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases h4 : N.faceOf e.2 e.1 ∉ A ∨ W e.1 e.2
      · exact Or.inl (mem_frontier.mpr ⟨h1, h2, h4⟩)
      · push Not at h4
        exact Or.inr ⟨⟨h1, h2, h4.1, h4.2⟩, h3⟩
    · rintro (h1 | ⟨⟨h1, h2, -, -⟩, h3⟩)
      · obtain ⟨h2, h3, -⟩ := mem_frontier.mp h1
        exact ⟨⟨h2, h3⟩, (rim_of_frontier h1).left, (rim_of_frontier h1).right hW⟩
      · exact ⟨⟨h1, h2⟩, h3⟩
  · refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    obtain ⟨-, -, h3⟩ := mem_frontier.mp h1
    obtain ⟨⟨-, -, h4, h5⟩, -⟩ := (Finset.mem_filter.mp h2).2
    exact h3.elim (fun h => h h4) h5

/-- Distances: for a relation under which everything in `S` is reached from `a`, each other element of `S` follows one
at smaller distance. -/
theorem exists_height {α : Type*} {r : α → α → Prop} {a : α} {S : Set α} (h : ∀ x ∈ S, Relation.ReflTransGen r a x) :
    ∃ d : α → ℕ, ∀ x ∈ S, x ≠ a → ∃ y, r y x ∧ d y < d x := by
  let P : ℕ → α → Prop := fun k => Nat.rec (motive := fun _ => α → Prop) (fun x => x = a)
    (fun _ Q x => ∃ y, Q y ∧ r y x) k
  have hex : ∀ x, Relation.ReflTransGen r a x → ∃ k, P k x := by
    intro x hx
    induction hx with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, _, hk, hbc⟩
  refine ⟨fun x => if hx : ∃ k, P k x then Nat.find (p := fun k => P k x) hx else 0, fun x hx hne => ?_⟩
  have hx' := hex x (h x hx)
  have hs := Nat.find_spec (p := fun k => P k x) hx'
  cases hk : Nat.find (p := fun k => P k x) hx' with
  | zero => rw [hk] at hs; exact absurd hs hne
  | succ k =>
    rw [hk] at hs
    obtain ⟨y, hy, hyx⟩ := hs
    refine ⟨y, hyx, ?_⟩
    simp only [dif_pos hx', hk, dif_pos (⟨k, hy⟩ : ∃ k, P k y)]
    exact Nat.lt_succ_of_le (Nat.find_min' _ hy)

/-- The faces with no interior vertex, other than one chosen face of `A`, are at most half as many as the directed
chords: each is joined to a nearer face through a chord. -/
theorem chord_bound (hA : ∀ f ∈ A, f ∈ N.faces) (hW : ∀ u w, W u w → W w u) (hC : Conn A W) {a : Tri n} (ha : a ∈ A) :
    2 * ((A.filter fun f => (outer N A W f).card = 3).erase a).card ≤ (chords N A W).card := by
  obtain ⟨d, hd⟩ := exists_height (S := {f | f ∈ A}) (r := Step A W) (a := a) fun f hf => hC a ha f hf
  set M := (A.filter fun f => (outer N A W f).card = 3).erase a with hM
  have hpick : ∀ f ∈ M, ∃ e : Fin n × Fin n, e ∈ f.dirEdges ∧ N.faceOf e.2 e.1 ∈ A ∧ d (N.faceOf e.2 e.1) < d f ∧
      ¬ W e.1 e.2 := by
    intro f hf
    obtain ⟨hne, hf⟩ := Finset.mem_erase.mp hf
    obtain ⟨g, ⟨hg, hfA, e, he, he', hw⟩, hlt⟩ := hd f (Finset.mem_filter.mp hf).1 hne
    refine ⟨(e.2, e.1), he', ?_, ?_, fun h => hw (hW _ _ h)⟩
    · rw [N.faceOf_eq_of_mem (hA g hg) he]; exact hg
    · rw [N.faceOf_eq_of_mem (hA g hg) he]; exact hlt
  haveI : Nonempty (Fin n × Fin n) := ⟨(a.1, a.1)⟩
  choose! φ h1 h2 h3 h4 using hpick
  have hfA : ∀ f ∈ M, f ∈ A := fun f hf => (Finset.mem_filter.mp (Finset.mem_erase.mp hf).2).1
  have hface : ∀ f ∈ M, N.faceOf (φ f).1 (φ f).2 = f := fun f hf => N.faceOf_eq_of_mem (hA f (hfA f hf)) (h1 f hf)
  have hout : ∀ f ∈ M, ∀ v ∈ f.verts, v ∉ interior N A W := by
    intro f hf v hv hi
    have h := (Finset.mem_filter.mp (Finset.mem_erase.mp hf).2).2
    have h' := Finset.card_sdiff_add_card_inter f.verts (interior N A W)
    rw [SixNetLower.card_verts (N.distinct f (hA f (hfA f hf)))] at h'
    have h'' : 0 < (f.verts ∩ interior N A W).card := Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hv, hi⟩⟩
    unfold outer at h
    omega
  have hch : ∀ f ∈ M, φ f ∈ chords N A W ∧ (φ f).swap ∈ chords N A W := by
    intro f hf
    have he := N.mem_dirEdges_of_mem_face (hA f (hfA f hf)) (h1 f hf)
    have hv := Tri.mem_verts_of_mem_dirEdges (h1 f hf)
    have h5 : N.faceOf (φ f).1 (φ f).2 ∈ A := by rw [hface f hf]; exact hfA f hf
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨he, h5, h2 f hf, h4 f hf⟩, hout f hf _ hv.1, hout f hf _ hv.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨N.dirEdges_symm _ he, h2 f hf, h5, fun h => h4 f hf (hW _ _ h)⟩,
        hout f hf _ hv.2, hout f hf _ hv.1⟩⟩
  have hinj : Set.InjOn φ M := fun f hf g hg h => by rw [← hface f hf, ← hface g hg, h]
  have hinj' : Set.InjOn (fun f => (φ f).swap) M := fun f hf g hg h => hinj hf hg (Prod.swap_injective h)
  have hdis : Disjoint (M.image φ) (M.image fun f => (φ f).swap) := by
    refine Finset.disjoint_left.mpr fun e he he' => ?_
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨g, hg, hfg⟩ := Finset.mem_image.mp he'
    have hg1 : (φ g).2 = (φ f).1 := congrArg Prod.fst hfg
    have hg2 : (φ g).1 = (φ f).2 := congrArg Prod.snd hfg
    have e1 := h3 f hf
    have e2 := h3 g hg
    rw [← hg1, ← hg2, hface g hg] at e1
    rw [hg1, hg2, hface f hf] at e2
    exact lt_asymm e1 e2
  have hsub : M.image φ ∪ M.image (fun f => (φ f).swap) ⊆ chords N A W := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he; exact (hch f hf).1
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he; exact (hch f hf).2
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injOn hinj, Finset.card_image_of_injOn hinj'] at h
  omega

/-- A frontier edge of the inner faces has a face with one outer vertex on its right. -/
theorem frontier_inner_le :
    (frontier N (inner N A W) NoWall).card ≤ (A.filter fun f => (outer N A W f).card = 1).card := by
  have key : ∀ e ∈ frontier N (inner N A W) NoWall, (e ∈ dirEdges N.faces ∧ (e.2, e.1) ∈ dirEdges N.faces) ∧
      N.faceOf e.2 e.1 ∈ A ∧ outer N A W (N.faceOf e.2 e.1) = (N.faceOf e.2 e.1).verts \ {e.1, e.2} ∧
      (outer N A W (N.faceOf e.2 e.1)).card = 1 := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := mem_frontier.mp he
    have h3 := h3.resolve_right id
    obtain ⟨h4, h5⟩ := mem_inner.mp h2
    have hr := N.dirEdges_symm _ h1
    have i1 := h5 _ (fst_mem_faceOf h1)
    have i2 := h5 _ (snd_mem_faceOf h1)
    have hgA : N.faceOf e.2 e.1 ∈ A := (mem_interior.mp i1).1 _ (N.faceOf_spec hr).1 (snd_mem_faceOf hr)
    have hne : e.1 ≠ e.2 := N.dirEdge_ne h1
    have hsub : ({e.1, e.2} : Finset (Fin n)) ⊆ (N.faceOf e.2 e.1).verts := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact snd_mem_faceOf hr
      · rw [Finset.mem_singleton.mp hv]; exact fst_mem_faceOf hr
    have h3c : (N.faceOf e.2 e.1).verts.card = 3 := SixNetLower.card_verts (N.distinct _ (N.faceOf_spec hr).1)
    have hone : ((N.faceOf e.2 e.1).verts \ {e.1, e.2}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, h3c, Finset.card_pair hne]
    have hle : outer N A W (N.faceOf e.2 e.1) ⊆ (N.faceOf e.2 e.1).verts \ {e.1, e.2} := by
      intro v hv
      obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.mp hv
      refine Finset.mem_sdiff.mpr ⟨hv1, fun h => hv2 ?_⟩
      rcases Finset.mem_insert.mp h with rfl | h
      · exact i1
      · rw [Finset.mem_singleton.mp h]; exact i2
    have hpos : (outer N A W (N.faceOf e.2 e.1)).card ≠ 0 := fun h => h3 (Finset.mem_filter.mpr ⟨hgA, h⟩)
    have heq := Finset.eq_of_subset_of_card_le hle (by omega)
    exact ⟨⟨h1, hr⟩, hgA, heq, by rw [heq]; exact hone⟩
  refine Finset.card_le_card_of_injOn (fun e => N.faceOf e.2 e.1)
    (fun e he => Finset.mem_filter.mpr ⟨(key e he).2.1, (key e he).2.2.2⟩) ?_
  intro e he e' he' h
  obtain ⟨⟨h1, h2⟩, -, h3, -⟩ := key e he
  obtain ⟨⟨h1', h2'⟩, -, h3', -⟩ := key e' he'
  simp only at h
  rw [h] at h3
  have hd := N.distinct _ (N.faceOf_spec h2').1
  have m1 := (N.faceOf_spec h2).2
  have m2 := (N.faceOf_spec h2').2
  rw [h] at m1
  have hv : ∀ v ∈ (N.faceOf e'.2 e'.1).verts,
      (v ∈ ({e.1, e.2} : Finset (Fin n)) ↔ v ∈ ({e'.1, e'.2} : Finset (Fin n))) := by
    intro v hv
    have : v ∈ (N.faceOf e'.2 e'.1).verts \ {e.1, e.2} ↔ v ∈ (N.faceOf e'.2 e'.1).verts \ {e'.1, e'.2} := by
      rw [← h3, ← h3']
    simp only [Finset.mem_sdiff, hv, true_and] at this
    exact not_iff_not.mp this
  have e1 := (hv _ (Tri.mem_verts_of_mem_dirEdges m1).2).mp (by simp)
  have e2 := (hv _ (Tri.mem_verts_of_mem_dirEdges m1).1).mp (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at e1 e2
  have hne := N.dirEdge_ne h1
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
  · exact absurd (e1.trans e2.symm) hne
  · exact Prod.ext e1 e2
  · rw [e1, e2] at m1
    exact (Tri.not_mem_swap hd m1 m2).elim
  · exact absurd (e1.trans e2.symm) hne

/-- **The layer.** In a connected region with connected rim, boundary length `p ≥ 3` and interior deficit at most 5,
either no face is inner and there are at most `p² − 4` faces, or the faces next to the boundary number at most `2p − 1`
and the inner faces have boundary length at most `p − 1`. -/
theorem layer (hA : ∀ f ∈ A, f ∈ N.faces) (hne : A.Nonempty) (hW : ∀ u w, W u w → W w u) (hC : Conn A W)
    (hR : RimConn N A W) (hp : 3 ≤ (frontier N A W).card) (hδ : ∑ v ∈ interior N A W, N.deficit v ≤ 5) :
    (inner N A W = ∅ ∧ A.card + 4 ≤ (frontier N A W).card ^ 2) ∨
      (A.card + 1 ≤ (inner N A W).card + 2 * (frontier N A W).card ∧
        (frontier N (inner N A W) NoWall).card + 1 ≤ (frontier N A W).card) := by
  have h1 := corners_count (W := W) hA
  have h2 := edges_count hA hW
  have h3 := frontier_inner_le (N := N) (A := A) (W := W)
  have h4 := rim_count hA hne hW hR
  set p := (frontier N A W).card
  set m₁ := (A.filter fun f => (outer N A W f).card = 1).card with hm₁
  set m₂ := (A.filter fun f => (outer N A W f).card = 2).card with hm₂
  set m₃ := (A.filter fun f => (outer N A W f).card = 3).card with hm₃
  have hAc : A.card = (inner N A W).card + m₁ + m₂ + m₃ ∧
      ∑ f ∈ A, (outer N A W f).card = m₁ + 2 * m₂ + 3 * m₃ := by
    have hp : ∀ f ∈ A, (1 = (if (outer N A W f).card = 0 then 1 else 0) + (if (outer N A W f).card = 1 then 1 else 0) +
        (if (outer N A W f).card = 2 then 1 else 0) + (if (outer N A W f).card = 3 then 1 else 0)) ∧
        (outer N A W f).card = (if (outer N A W f).card = 1 then 1 else 0) +
          2 * (if (outer N A W f).card = 2 then 1 else 0) + 3 * (if (outer N A W f).card = 3 then 1 else 0) := by
      intro f hf
      have := outer_card_le (W := W) hA hf
      interval_cases (outer N A W f).card <;> simp
    constructor
    · rw [Finset.card_eq_sum_ones, Finset.sum_congr rfl fun f hf => (hp f hf).1]
      simp only [Finset.sum_add_distrib, ← Finset.card_filter]
      rfl
    · rw [Finset.sum_congr rfl fun f hf => (hp f hf).2]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter]
      rfl
  obtain ⟨h5, h6⟩ := hAc
  have h6' : ∑ f ∈ A, ((outer N A W f).card : ℤ) = m₁ + 2 * m₂ + 3 * m₃ := by exact_mod_cast h6
  rw [h6'] at h1
  by_cases hM : ∃ a ∈ A, (outer N A W a).card ≠ 3
  · obtain ⟨a, ha, ha3⟩ := hM
    have h7 := chord_bound hA hW hC ha
    have hna : a ∉ A.filter fun f => (outer N A W f).card = 3 := fun h => ha3 (Finset.mem_filter.mp h).2
    rw [Finset.erase_eq_of_notMem hna] at h7
    change 2 * m₃ ≤ _ at h7
    by_cases hi : inner N A W = ∅
    · refine Or.inl ⟨hi, ?_⟩
      rw [hi, Finset.card_empty] at h5
      have : A.card + 1 ≤ 2 * p := by omega
      nlinarith
    · exact Or.inr ⟨by omega, by omega⟩
  · push Not at hM
    obtain ⟨a, ha⟩ := hne
    have h7 := chord_bound hA hW hC ha
    have h8 : ((A.filter fun f => (outer N A W f).card = 3).erase a).card + 1 = m₃ :=
      Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨ha, hM a ha⟩)
    have h9 : m₃ = A.card := by rw [hm₃, Finset.filter_true_of_mem hM]
    have hi : inner N A W = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun f hf => ?_
      obtain ⟨hf1, hf2⟩ := Finset.mem_filter.mp hf
      rw [hM f hf1] at hf2
      omega
    refine Or.inl ⟨hi, ?_⟩
    have : A.card ≤ p := by omega
    nlinarith

/-! ## The induction -/

/-- The face reached from a directed edge at a vertex of a face. -/
theorem exists_out {f : Tri n} (hf : f ∈ N.faces) {v : Fin n} (hv : v ∈ f.verts) :
    ∃ x, (v, x) ∈ dirEdges N.faces ∧ N.faceOf v x = f := by
  obtain ⟨x, hx⟩ := Tri.exists_mem_dirEdges_of_mem_verts hv
  exact ⟨x, N.mem_dirEdges_of_mem_face hf hx, N.faceOf_eq_of_mem hf hx⟩

/-- Two vertices of a face off `A` are joined by a rim edge or equal. -/
theorem rim_of_face {f : Tri n} (hf : f ∈ N.faces) (hfA : f ∉ A) {u v : Fin n} (hu : u ∈ f.verts) (hv : v ∈ f.verts) :
    Relation.ReflTransGen (Rim N A W) u v := by
  by_cases huv : u = v
  · rw [huv]
  · rcases R225.corners_edge hu hv huv with h | h
    · refine Relation.ReflTransGen.single ⟨N.mem_dirEdges_of_mem_face hf h, fun h' => hfA ?_⟩
      rw [← N.faceOf_eq_of_mem hf h]; exact h'.1
    · refine Relation.ReflTransGen.single ⟨N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hf h), fun h' => hfA ?_⟩
      rw [← N.faceOf_eq_of_mem hf h]; exact h'.2.1

/-- A vertex that is not interior, with no walls, has a face off `A`. -/
theorem exists_face_off {v : Fin n} (hv : v ∉ interior N A NoWall) : ∃ f ∈ N.faces, v ∈ f.verts ∧ f ∉ A := by
  by_contra h
  push Not at h
  exact hv (mem_interior.mpr ⟨fun f hf hvf => h f hf hvf, fun _ _ => id⟩)

/-- If the vertices of `Y` are joined by rim edges of `C` and every vertex not interior to `C` is joined to `Y`, the rim
of `C` is connected. -/
theorem rimConn_of_reach {Y : Set (Fin n)} (hy : ∃ y ∈ Y, y ∉ interior N C NoWall)
    (hY : ∀ u ∈ Y, ∀ v ∈ Y, Relation.ReflTransGen (Rim N C NoWall) u v)
    (h : ∀ v, v ∉ interior N C NoWall → ∃ y ∈ Y, Relation.ReflTransGen (Rim N C NoWall) v y) : RimConn N C NoWall := by
  obtain ⟨y, -, hy⟩ := hy
  refine ⟨⟨y, hy⟩, fun u v hu hv => ?_⟩
  obtain ⟨a, ha, hua⟩ := h u hu
  obtain ⟨b, hb, hvb⟩ := h v hv
  have hsymm : Symmetric (Rim N C NoWall) := fun _ _ h => h.symm fun _ _ => id
  exact hua.trans ((hY a ha b hb).trans (Relation.ReflTransGen.symmetric hsymm hvb))

/-- The rim of the inner faces is connected. -/
theorem rimConn_inner (hR : RimConn N A W) : RimConn N (inner N A W) NoWall := by
  have hmono : ∀ u w, Rim N A W u w → Rim N (inner N A W) NoWall u w := by
    intro u w h
    refine ⟨h.1, fun h' => ?_⟩
    exact h.left ((mem_inner.mp h'.1).2 _ (fst_mem_faceOf h.1))
  have hout : ∀ v, v ∉ interior N A W → v ∉ interior N (inner N A W) NoWall := by
    intro v hv hi
    obtain ⟨y, z, hyz⟩ : ∃ y z, (y, z) ∈ linkOf N.faces v := by
      have h3 := (N.link v).1
      cases hL : linkOf N.faces v with
      | nil => rw [hL] at h3; simp at h3
      | cons p _ => exact ⟨p.1, p.2, List.mem_cons_self⟩
    obtain ⟨f, hf, h1, -, -⟩ := N.exists_face_of_mem_linkOf hyz
    have hvf := (Tri.mem_verts_of_mem_dirEdges h1).1
    exact hv ((mem_inner.mp ((mem_interior.mp hi).1 f hf hvf)).2 v hvf)
  obtain ⟨⟨v₀, hv₀⟩, hconn⟩ := hR
  refine rimConn_of_reach (Y := {v | v ∉ interior N A W}) ⟨v₀, hv₀, hout v₀ hv₀⟩
    (fun u hu v hv => (hconn u v hu hv).mono hmono) fun v hv => ?_
  by_cases hvA : v ∉ interior N A W
  · exact ⟨v, hvA, Relation.ReflTransGen.refl⟩
  · obtain ⟨f, hf, hvf, hfi⟩ := exists_face_off hv
    have hfA : f ∈ A := (mem_interior.mp (not_not.mp hvA)).1 f hf hvf
    have : ∃ y ∈ f.verts, y ∉ interior N A W := by
      by_contra h
      push Not at h
      exact hfi (mem_inner.mpr ⟨hfA, h⟩)
    obtain ⟨y, hy, hy'⟩ := this
    exact ⟨y, hy', rim_of_face hf hfi hvf hy⟩

/-- The rim of a union of components of `A` (with no walls) is connected. -/
theorem rimConn_part (hR : RimConn N A NoWall) (hCA : C ⊆ A) (hC : ∀ f g, Step A NoWall f g → f ∈ C → g ∈ C) :
    RimConn N C NoWall := by
  have hmono : ∀ u w, Rim N A NoWall u w → Rim N C NoWall u w := fun u w h =>
    ⟨h.1, fun h' => h.2 ⟨hCA h'.1, hCA h'.2.1, id⟩⟩
  have hout : ∀ v, v ∉ interior N A NoWall → v ∉ interior N C NoWall := fun v hv hi =>
    hv (mem_interior.mpr ⟨fun f hf hvf => hCA ((mem_interior.mp hi).1 f hf hvf), fun _ _ => id⟩)
  -- at a vertex interior to `A` and not to `C` no face is in `C`
  have hstar : ∀ v, v ∈ interior N A NoWall → v ∉ interior N C NoWall → ∀ f ∈ N.faces, v ∈ f.verts → f ∉ C := by
    intro v hvA hvC f hf hvf hfC
    obtain ⟨g, hg, hvg, hgC⟩ := exists_face_off hvC
    obtain ⟨x, hx, hxf⟩ := exists_out hf hvf
    obtain ⟨y, hy, hyg⟩ := exists_out hg hvg
    have hA' := (mem_interior.mp hvA).1
    have hreach := (N.link v).2 x (N.mem_linkSupport_iff.mpr hx) y (N.mem_linkSupport_iff.mpr hy)
    have : N.faceOf v y ∈ C := by
      clear hy hyg
      induction hreach with
      | refl => rw [hxf]; exact hfC
      | @tail b c _ hbc ih =>
        obtain ⟨h1, h2, e, he, he'⟩ := N.dualAdj_of_mem_linkOf hbc
        have hvb : (v, b) ∈ dirEdges N.faces := N.mem_linkSupport_iff.mp (List.mem_map.mpr ⟨(b, c), hbc, rfl⟩)
        have hvc : (v, c) ∈ dirEdges N.faces := by
          obtain ⟨k, hk, -, -, h3⟩ := N.exists_face_of_mem_linkOf hbc
          exact N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hk h3)
        exact hC _ _ ⟨hA' _ h1 (fst_mem_faceOf hvb), hA' _ h2 (fst_mem_faceOf hvc), e, he, he', id⟩ ih
    rw [hyg] at this
    exact hgC this
  obtain ⟨⟨v₀, hv₀⟩, hconn⟩ := hR
  refine rimConn_of_reach (Y := {v | v ∉ interior N A NoWall}) ⟨v₀, hv₀, hout v₀ hv₀⟩
    (fun u hu v hv => (hconn u v hu hv).mono hmono) fun v hv => ?_
  have hw : Relation.ReflTransGen N.graph.Adj v v₀ :=
    (SimpleGraph.reachable_iff_reflTransGen v v₀).mp (N.connected.preconnected v v₀)
  induction hw using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨v₀, hv₀, Relation.ReflTransGen.refl⟩
  | @head a b hab _ ih =>
    by_cases haA : a ∉ interior N A NoWall
    · exact ⟨a, haA, Relation.ReflTransGen.refl⟩
    · have he := N.mem_dirEdges_of_adj hab
      have hf := hstar a (not_not.mp haA) hv _ (N.faceOf_spec he).1 (fst_mem_faceOf he)
      have hrim : Rim N C NoWall a b := ⟨he, fun h => hf h.1⟩
      obtain ⟨y, hy, hby⟩ := ih (hrim.right fun _ _ => id)
      exact ⟨y, hy, hby.head hrim⟩

/-- The rim of `A` is connected when the faces off `A` are connected and there is one. -/
theorem rimConn_of_conn (hne : ∃ f ∈ N.faces, f ∉ A) (hC : Conn (N.faces.toFinset \ A) NoWall) :
    RimConn N A NoWall := by
  have hoff : ∀ {f}, f ∈ N.faces → f ∉ A → f ∈ N.faces.toFinset \ A := fun hf hfA =>
    Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hf, hfA⟩
  obtain ⟨f₀, hf₀, hfA₀⟩ := hne
  have hv₀ : f₀.1 ∈ f₀.verts := by simp [Tri.verts]
  refine ⟨⟨f₀.1, fun h => hfA₀ ((mem_interior.mp h).1 f₀ hf₀ hv₀)⟩, fun u v hu hv => ?_⟩
  obtain ⟨f, hf, huf, hfA⟩ := exists_face_off hu
  obtain ⟨g, hg, hvg, hgA⟩ := exists_face_off hv
  have hfg := hC f (hoff hf hfA) g (hoff hg hgA)
  have key : ∀ g, Relation.ReflTransGen (Step (N.faces.toFinset \ A) NoWall) f g →
      ∀ v ∈ g.verts, Relation.ReflTransGen (Rim N A NoWall) u v := by
    intro g h
    induction h with
    | refl => exact fun v hv => rim_of_face hf hfA huf hv
    | @tail b c _ hbc ih =>
      intro v hv
      obtain ⟨-, hc, e, he, he', -⟩ := hbc
      obtain ⟨hc1, hc2⟩ := Finset.mem_sdiff.mp hc
      exact (ih _ (Tri.mem_verts_of_mem_dirEdges he).1).trans
        (rim_of_face (List.mem_toFinset.mp hc1) hc2 (Tri.mem_verts_of_mem_dirEdges he').2 hv)
  exact key g hfg v hvg

/-- A region with a connected rim has a boundary of length at least 3. -/
theorem three_le_frontier (hA : ∀ f ∈ A, f ∈ N.faces) (hne : A.Nonempty) (hR : RimConn N A NoWall) :
    3 ≤ (frontier N A NoWall).card := by
  -- one frontier edge
  obtain ⟨e, he⟩ : (frontier N A NoWall).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    obtain ⟨f, hf⟩ := hne
    obtain ⟨v, hv⟩ := hR.1
    obtain ⟨g, hg, -, hgA⟩ := exists_face_off hv
    refine hgA (reflTransGen_closed (s := fun g => g ∈ A) ?_ (N.dual_connected (hA f hf) hg) hf)
    rintro a b ⟨ha, hb, e, he, he'⟩ haA
    by_contra hbA
    have : e ∈ frontier N A NoWall := mem_frontier.mpr ⟨N.mem_dirEdges_of_mem_face ha he,
      by rw [N.faceOf_eq_of_mem ha he]; exact haA, Or.inl (by rw [N.faceOf_eq_of_mem hb he']; exact hbA)⟩
    rw [h] at this
    exact Finset.notMem_empty _ this
  -- as many frontier edges leave a vertex as enter it
  have hbal : ∀ v, ((frontier N A NoWall).filter fun e => e.1 = v).card =
      ((frontier N A NoWall).filter fun e => e.2 = v).card := by
    intro v
    let S := Finset.univ.filter fun x => (v, x) ∈ dirEdges N.faces
    have h1 : ((frontier N A NoWall).filter fun e => e.1 = v).card =
        (S.filter fun x => N.faceOf v x ∈ A ∧ N.faceOf x v ∉ A).card := by
      refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
      · rintro ⟨a, b⟩ h
        obtain ⟨h1, rfl⟩ := Finset.mem_filter.mp h
        obtain ⟨h2, h3, h4⟩ := mem_frontier.mp h1
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, h3, h4.resolve_right id⟩
      · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' heq
        obtain ⟨-, rfl⟩ := Finset.mem_filter.mp h
        obtain ⟨-, h2⟩ := Finset.mem_filter.mp h'
        exact Prod.ext h2.symm heq
      · intro x hx
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hx
        exact ⟨(v, x), Finset.mem_filter.mpr ⟨mem_frontier.mpr ⟨(Finset.mem_filter.mp h1).2, h2, Or.inl h3⟩, rfl⟩, rfl⟩
    have h2 : ((frontier N A NoWall).filter fun e => e.2 = v).card =
        (S.filter fun x => N.faceOf x v ∈ A ∧ N.faceOf v x ∉ A).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · rintro ⟨a, b⟩ h
        obtain ⟨k1, hb⟩ := Finset.mem_filter.mp h
        simp only at hb
        obtain ⟨k2, k3, k4⟩ := mem_frontier.mp k1
        rw [hb] at k2 k3 k4
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, N.dirEdges_symm _ k2⟩, k3,
          k4.resolve_right id⟩
      · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' heq
        obtain ⟨-, rfl⟩ := Finset.mem_filter.mp h
        obtain ⟨-, h2⟩ := Finset.mem_filter.mp h'
        exact Prod.ext heq h2.symm
      · intro x hx
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hx
        exact ⟨(x, v), Finset.mem_filter.mpr ⟨mem_frontier.mpr
          ⟨N.dirEdges_symm _ (Finset.mem_filter.mp h1).2, h2, Or.inl h3⟩, rfl⟩, rfl⟩
    have hmap : (S.filter fun x => N.faceOf v x ∈ A).card = (S.filter fun x => N.faceOf x v ∈ A).card := by
      refine Finset.card_bij (fun x _ => N.succAt v x) ?_ ?_ ?_
      · intro x hx
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
        have h1 := (Finset.mem_filter.mp h1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, N.succAt_mem h1⟩,
          by rw [N.faceOf_succAt h1]; exact h2⟩
      · intro x hx y hy h
        change N.succAt v x = N.succAt v y at h
        have hx := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
        have hy := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
        have h3 : N.faceOf v x = N.faceOf v y := by
          rw [← N.faceOf_succAt hx, ← N.faceOf_succAt hy, h]
        have h4 := (N.faceOf_spec hx).2
        have h5 := (N.faceOf_spec hy).2
        rw [h3] at h4
        exact (Tri.out_unique (N.distinct _ (N.faceOf_spec hy).1) h4 h5)
      · intro y hy
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy
        have h1 := (Finset.mem_filter.mp h1).2
        have hr := N.dirEdges_symm _ h1
        obtain ⟨hf, hfe⟩ := N.faceOf_spec hr
        obtain ⟨x, hx⟩ := Tri.exists_mem_dirEdges_of_mem_verts (Tri.mem_verts_of_mem_dirEdges hfe).2
        obtain ⟨k, hk, -, hk2, hk3⟩ := N.exists_face_of_mem_linkOf (N.mem_linkOf_of_face hf hfe hx)
        have hl := N.mem_linkOf_of_face hk hk2 hk3
        have hvx := N.mem_dirEdges_of_mem_face hf hx
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx⟩,
          by rw [N.faceOf_eq_of_mem hf hx]; exact h2⟩, N.succAt_eq_of_mem hl⟩
    have s1 := Finset.card_filter_add_card_filter_not (s := S.filter fun x => N.faceOf v x ∈ A)
      (fun x => N.faceOf x v ∈ A)
    have s2 := Finset.card_filter_add_card_filter_not (s := S.filter fun x => N.faceOf x v ∈ A)
      (fun x => N.faceOf v x ∈ A)
    simp only [Finset.filter_filter] at s1 s2 hmap h1 h2
    have s3 : (S.filter fun x => N.faceOf v x ∈ A ∧ N.faceOf x v ∈ A) =
        S.filter fun x => N.faceOf x v ∈ A ∧ N.faceOf v x ∈ A := Finset.filter_congr fun _ _ => and_comm
    rw [s3] at s1
    rw [h1, h2]
    omega
  obtain ⟨u, v⟩ := e
  have hin : ((frontier N A NoWall).filter fun e => e.2 = u).Nonempty := by
    rw [← Finset.card_pos, ← hbal]
    exact Finset.card_pos.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨he, rfl⟩⟩
  have hon : ((frontier N A NoWall).filter fun e => e.1 = v).Nonempty := by
    rw [← Finset.card_pos, hbal]
    exact Finset.card_pos.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨he, rfl⟩⟩
  obtain ⟨⟨x, u'⟩, hx⟩ := hin
  obtain ⟨⟨v', w⟩, hw⟩ := hon
  obtain ⟨kx, hu'⟩ := Finset.mem_filter.mp hx
  obtain ⟨kw, hv'⟩ := Finset.mem_filter.mp hw
  simp only at hu' hv'
  rw [hu'] at kx
  rw [hv'] at kw
  have hne' : u ≠ v := N.dirEdge_ne (mem_frontier.mp he).1
  have hxv : x ≠ v := by
    intro h
    rw [h] at kx
    exact (mem_frontier.mp he).2.2.resolve_right id (mem_frontier.mp kx).2.1
  have hxu : x ≠ u := N.dirEdge_ne (mem_frontier.mp kx).1
  have hsub : ({(u, v), (x, u), (v, w)} : Finset (Fin n × Fin n)) ⊆ frontier N A NoWall := by
    intro e h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> assumption
  have h := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem (by simp [hne', hxu.symm]), Finset.card_pair (by simp [hxv])] at h

theorem interior_mono (hCA : C ⊆ A) : interior N C NoWall ⊆ interior N A NoWall := fun _ hv =>
  mem_interior.mpr ⟨fun f hf hvf => hCA ((mem_interior.mp hv).1 f hf hvf), fun _ _ => id⟩

/-- **The peeling bound.** In a net with every degree at most 6, a nonempty set of faces with connected rim and interior
deficit at most 5 has at most `p² − 4` faces, `p` the number of its frontier edges. -/
theorem peel_bound (h6 : N.SixNet) : ∀ {A : Finset (Tri n)}, (∀ f ∈ A, f ∈ N.faces) → A.Nonempty →
    RimConn N A NoWall → ∑ v ∈ interior N A NoWall, N.deficit v ≤ 5 → A.card + 4 ≤ (frontier N A NoWall).card ^ 2 := by
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
    intro hA hne hR hδ
    have hsum : ∀ C ⊆ A, ∑ v ∈ interior N C NoWall, N.deficit v ≤ 5 := fun C hC =>
      (Finset.sum_le_sum_of_subset_of_nonneg (interior_mono hC) fun v _ _ => N.deficit_nonneg h6 v).trans hδ
    have hp := three_le_frontier hA hne hR
    by_cases hC : Conn A NoWall
    · rcases layer hA hne (fun _ _ => id) hC hR hp hδ with ⟨-, h⟩ | ⟨h1, h2⟩
      · exact h
      · by_cases hi : (inner N A NoWall).Nonempty
        · have hsub : inner N A NoWall ⊆ A := Finset.filter_subset _ _
          have hss : inner N A NoWall ⊂ A := by
            refine hsub.ssubset_of_ne fun h => ?_
            rw [h] at h2
            omega
          have h3 := ih _ hss (fun f hf => hA f (hsub hf)) hi (rimConn_inner hR) (hsum _ hsub)
          have h4 := Nat.pow_le_pow_left (show (frontier N (inner N A NoWall) NoWall).card ≤
            (frontier N A NoWall).card - 1 by omega) 2
          obtain ⟨q, hq⟩ : ∃ q, (frontier N A NoWall).card = q + 1 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
          rw [hq] at h1 h4 ⊢
          simp only [Nat.add_sub_cancel] at h4
          nlinarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hi
          rw [hi, Finset.card_empty] at h1
          nlinarith
    · -- `A` is a disjoint union of two closed parts
      unfold Conn at hC
      push Not at hC
      obtain ⟨f, hf, g, hg, hfg⟩ := hC
      have hsymm : ∀ a b, Step A NoWall a b → Step A NoWall b a := fun a b ⟨ha, hb, e, he, he', _⟩ =>
        ⟨hb, ha, (e.2, e.1), he', he, id⟩
      set C := A.filter fun h => Relation.ReflTransGen (Step A NoWall) f h with hCdef
      have hCA : C ⊆ A := Finset.filter_subset _ _
      have hclosed : ∀ a b, Step A NoWall a b → a ∈ C → b ∈ C := fun a b h ha =>
        Finset.mem_filter.mpr ⟨h.2.1, (Finset.mem_filter.mp ha).2.tail h⟩
      have hclosed' : ∀ a b, Step A NoWall a b → a ∈ A \ C → b ∈ A \ C := fun a b h ha =>
        Finset.mem_sdiff.mpr ⟨h.2.1, fun hb => (Finset.mem_sdiff.mp ha).2 (hclosed b a (hsymm a b h) hb)⟩
      have hfC : f ∈ C := Finset.mem_filter.mpr ⟨hf, Relation.ReflTransGen.refl⟩
      have hgC : g ∈ A \ C := Finset.mem_sdiff.mpr ⟨hg, fun h => hfg (Finset.mem_filter.mp h).2⟩
      have hDA : A \ C ⊆ A := Finset.sdiff_subset
      have hfr : (frontier N C NoWall).card + (frontier N (A \ C) NoWall).card ≤ (frontier N A NoWall).card := by
        rw [← Finset.card_union_of_disjoint]
        · refine Finset.card_le_card fun e he => ?_
          have key : ∀ D ⊆ A, (∀ a b, Step A NoWall a b → a ∈ D → b ∈ D) → e ∈ frontier N D NoWall →
              e ∈ frontier N A NoWall := by
            intro D hDA hD he
            obtain ⟨h1, h2, h3⟩ := mem_frontier.mp he
            refine mem_frontier.mpr ⟨h1, hDA h2, Or.inl fun h4 => h3.resolve_right id (hD _ _ ?_ h2)⟩
            exact ⟨hDA h2, h4, e, (N.faceOf_spec h1).2, (N.faceOf_spec (N.dirEdges_symm _ h1)).2, id⟩
          rcases Finset.mem_union.mp he with he | he
          · exact key _ hCA hclosed he
          · exact key _ hDA hclosed' he
        · refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
          exact (Finset.mem_sdiff.mp (mem_frontier.mp h2).2.1).2 (mem_frontier.mp h1).2.1
      have h1 := ih C (hCA.ssubset_of_ne fun h => (Finset.mem_sdiff.mp hgC).2 (h ▸ hg)) (fun f hf => hA f (hCA hf))
        ⟨f, hfC⟩ (rimConn_part hR hCA hclosed) (hsum C hCA)
      have hfD : A \ C ≠ A := fun h => by
        have h' : f ∈ A \ C := by rw [h]; exact hf
        exact (Finset.mem_sdiff.mp h').2 hfC
      have h2 := ih (A \ C) (hDA.ssubset_of_ne hfD)
        (fun f hf => hA f (hDA hf)) ⟨g, hgC⟩ (rimConn_part hR hDA hclosed') (hsum _ hDA)
      have h3 := Finset.card_sdiff_add_card_eq_card hCA
      have h4 := Nat.pow_le_pow_left hfr 2
      nlinarith [Nat.zero_le ((frontier N C NoWall).card * (frontier N (A \ C) NoWall).card)]

/-- The peeling bound for a set of faces whose complement is nonempty and connected. -/
theorem peel_bound_of_conn (h6 : N.SixNet) (hA : ∀ f ∈ A, f ∈ N.faces) (hne : A.Nonempty) (hoff : ∃ f ∈ N.faces, f ∉ A)
    (hC : Conn (N.faces.toFinset \ A) NoWall) (hδ : ∑ v ∈ interior N A NoWall, N.deficit v ≤ 5) :
    A.card + 4 ≤ (frontier N A NoWall).card ^ 2 :=
  peel_bound h6 hA hne (rimConn_of_conn hoff hC) hδ

/-- The peeling bound for a connected region with walls. -/
theorem peel_bound_walls (h6 : N.SixNet) (hA : ∀ f ∈ A, f ∈ N.faces) (hne : A.Nonempty) (hW : ∀ u w, W u w → W w u)
    (hC : Conn A W) (hR : RimConn N A W) (hp : 3 ≤ (frontier N A W).card)
    (hδ : ∑ v ∈ interior N A W, N.deficit v ≤ 5) : A.card + 4 ≤ (frontier N A W).card ^ 2 := by
  rcases layer hA hne hW hC hR hp hδ with ⟨-, h⟩ | ⟨h1, h2⟩
  · exact h
  · by_cases hi : (inner N A W).Nonempty
    · have hsub : interior N (inner N A W) NoWall ⊆ interior N A W := by
        intro v hv
        obtain ⟨y, hy⟩ : ∃ y, (v, y) ∈ dirEdges N.faces := by
          obtain ⟨k, hk⟩ : ∃ k, k ∈ linkSupport N.faces v := ⟨_, N.linkBase_mem v⟩
          exact ⟨k, N.mem_linkSupport_iff.mp hk⟩
        exact (mem_inner.mp ((mem_interior.mp hv).1 _ (N.faceOf_spec hy).1 (fst_mem_faceOf hy))).2 v (fst_mem_faceOf hy)
      have h3 := peel_bound h6 (fun f hf => hA f (mem_inner.mp hf).1) hi (rimConn_inner hR)
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => N.deficit_nonneg h6 v).trans hδ)
      have h4 := Nat.pow_le_pow_left (show (frontier N (inner N A W) NoWall).card ≤
        (frontier N A W).card - 1 by omega) 2
      obtain ⟨q, hq⟩ : ∃ q, (frontier N A W).card = q + 1 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
      rw [hq] at h1 h4 ⊢
      simp only [Nat.add_sub_cancel] at h4
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hi
      rw [hi, Finset.card_empty] at h1
      nlinarith

end Chambers.Disc
