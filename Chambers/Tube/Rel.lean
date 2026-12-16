import Chambers.Tube.Faces
import Chambers.Tube.OfRel

/-!
# The corner triples of a net, with a sign (spec notes/g1-specs/2026-12-16-splice-r1.md, §1)

`N.srel ε u v w` says that `u, v, w` are the corners of a face, counterclockwise for `ε = 1` and clockwise for
`ε = −1`. For either sign the relation is cyclic, and the pairs at a vertex run round its link. -/

namespace Chambers

open Classical Tube

variable {n : ℕ}

namespace Net

/-- `u, v, w` are the corners of a face of `N`, in its orientation for `ε = 1`, against it for `ε = −1`. -/
def srel (N : Net n) (ε : ℤ) (u v w : Fin n) : Prop := ∃ f ∈ N.faces, faceMatch (u, v, w) f = ε

variable {N : Net n} {ε : ℤ} {u v w x y y' : Fin n}

theorem srel_one : N.srel 1 v x y ↔ (x, y) ∈ linkOf N.faces v := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact mem_link_of_match hf h
  · intro h
    obtain ⟨⟨p, q, r⟩, hf, hl⟩ := mem_linkOf.mp h
    refine ⟨_, hf, ?_⟩
    simp only [Tri.linkAt] at hl
    split_ifs at hl with e1 e2 e3
    all_goals
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      simp [faceMatch, *]

theorem srel_neg : N.srel (-1) v x y ↔ N.srel 1 v y x := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, match_swap hf h⟩
  · rintro ⟨f, hf, h⟩
    refine ⟨f, hf, ?_⟩
    obtain ⟨d1, d2, d3⟩ := N.distinct _ hf
    obtain ⟨p, q, r⟩ := f
    simp only at d1 d2 d3
    simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h ⊢
    split_ifs at h with h1 h2
    · rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        simp [d1, d2, d3, d1.symm, d2.symm, d3.symm]
    all_goals omega

theorem srel_rot (h : N.srel ε u v w) : N.srel ε v w u := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f, hf, match_rot.trans h⟩

theorem srel_next (hε : ε = 1 ∨ ε = -1) (h : N.srel ε v x y) (h' : N.srel ε v x y') : y = y' := by
  rcases hε with rfl | rfl
  · exact N.linkOf_snd_unique (srel_one.mp h) (srel_one.mp h')
  · have h1 := srel_rot (srel_rot (srel_neg.mp h))
    have h2 := srel_rot (srel_rot (srel_neg.mp h'))
    exact N.linkOf_snd_unique (srel_one.mp h1) (srel_one.mp h2)

theorem srel_prev_inj (hε : ε = 1 ∨ ε = -1) (h : N.srel ε v x y) (h' : N.srel ε v w y) : x = w :=
  srel_next hε (srel_rot (srel_rot h)) (srel_rot (srel_rot h'))

theorem mem_dir_iff_one : (v, x) ∈ dirEdges N.faces ↔ ∃ y, N.srel 1 v x y := by
  rw [← N.mem_linkSupport_iff]
  simp [linkSupport, srel_one]

theorem mem_dir_iff (hε : ε = 1 ∨ ε = -1) : (v, x) ∈ dirEdges N.faces ↔ ∃ y, N.srel ε v x y := by
  rcases hε with rfl | rfl
  · exact mem_dir_iff_one
  · constructor
    · intro h
      obtain ⟨y, hy⟩ := mem_dir_iff_one.mp (N.dirEdges_symm _ h)
      exact ⟨y, srel_neg.mpr (srel_rot hy)⟩
    · rintro ⟨y, hy⟩
      exact N.dirEdges_symm _ (mem_dir_iff_one.mpr ⟨y, srel_rot (srel_rot (srel_neg.mp hy))⟩)

theorem srel_prev (hε : ε = 1 ∨ ε = -1) (h : N.srel ε v x y) : ∃ z, N.srel ε v z x := by
  obtain ⟨z, hz⟩ := (mem_dir_iff hε).mp (N.dirEdges_symm _ ((mem_dir_iff hε).mpr ⟨y, h⟩))
  exact ⟨z, srel_rot hz⟩

theorem mem_nbrs_srel (hε : ε = 1 ∨ ε = -1) : x ∈ nbrs (N.srel ε) v ↔ (v, x) ∈ dirEdges N.faces := by
  rw [mem_nbrs, mem_dir_iff hε]

theorem card_nbrs_srel (hε : ε = 1 ∨ ε = -1) (v : Fin n) : (nbrs (N.srel ε) v).card = (linkOf N.faces v).length := by
  have h1 : (linkSupport N.faces v).toFinset = nbrs (N.srel ε) v := by
    ext x
    rw [List.mem_toFinset, mem_nbrs_srel hε, N.mem_linkSupport_iff]
  rw [← h1, List.toFinset_card_of_nodup (N.linkSupport_nodup v), linkSupport, List.length_map]

theorem srel_link (hε : ε = 1 ∨ ε = -1) (hx : x ∈ nbrs (N.srel ε) v) (hy : y ∈ nbrs (N.srel ε) v) :
    Relation.ReflTransGen (N.srel ε v) x y := by
  rw [mem_nbrs_srel hε, ← N.mem_linkSupport_iff] at hx hy
  rcases hε with rfl | rfl
  · exact ((N.link v).2 x hx y hy).mono fun a b h => srel_one.mpr h
  · exact (Relation.ReflTransGen.swap ((N.link v).2 y hy x hx)).mono fun a b h => srel_neg.mpr (srel_one.mpr h)

theorem srel_dir (hε : ε = 1 ∨ ε = -1) (h : N.srel ε u v w) : (u, v) ∈ dirEdges N.faces := (mem_dir_iff hε).mpr ⟨w, h⟩

end Net

end Chambers
