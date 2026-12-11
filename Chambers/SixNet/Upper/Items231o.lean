import Chambers.SixNet.Upper.NonCut231o
import Chambers.SixNet.Upper.Removable230o
import Chambers.SixNet.Upper.Splice231o

/-! Round 231, Opus seat: `ItemsConnected` (Removable230o), PROVED. A good pair's row moves (else open `X` or a
piece would hold all of the deficit 12); each slot's edge lies in one item, which holds both ends; consecutive
slots share a vertex on the row; every item has a vertex on the row (a piece by a dual path to a face of the row,
crossing out of the region only over a support edge). Only `PairRow` and the two deficit bounds are used. -/

namespace Chambers.R231o
open Classical Chambers.R229o Chambers.R230o
variable {n c : ℕ} {N : Net n}

theorem vertex_on_face (N : Net n) (v : Fin n) : ∃ f ∈ N.faces, v ∈ f.verts := by
  have h := (N.link v).1
  obtain ⟨⟨y, z⟩, hm⟩ := List.exists_mem_of_length_pos (by omega : 0 < (linkOf N.faces v).length)
  obtain ⟨f, hf, h1, -, -⟩ := N.exists_face_of_mem_linkOf hm
  exact ⟨f, hf, (Tri.mem_verts_of_mem_dirEdges h1).1⟩

theorem mem_piece_verts {r : Fin c → Fin n} {f g : Tri n} {v : Fin n} (hg : g ∈ N.faces)
    (hfg : Relation.ReflTransGen (N.RegionAdj r) f g) (hv : v ∈ g.verts) :
    v ∈ R229s.itemVerts (Sum.inl (R188.regionFaces N r f) : R229s.Item n) := by
  simp only [R229s.itemVerts, Finset.mem_biUnion, R188.regionFaces, Finset.mem_filter, List.mem_toFinset]
  exact ⟨g, ⟨hg, hfg⟩, hv⟩

theorem wire_mem_items {r : Fin c → Fin n} {F : Finset (Tri n)} {e : Fin n × Fin n} (h1 : e.1 < e.2)
    (h2 : Net.SuppEdge r e.1 e.2) (h3 : N.faceOf e.1 e.2 ∉ F) (h4 : N.faceOf e.2 e.1 ∉ F) :
    (Sum.inr e : R229s.Item n) ∈ R229s.items N r F :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp [h1, h2, h3, h4]))

theorem mem_boundary {r : Fin c → Fin n} {it : R229s.Item n} {i : Fin c} (h : r i ∈ R229s.itemVerts it) :
    r i ∈ R229s.itemBoundary r it :=
  Finset.mem_inter.mpr ⟨h, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- The item of a moving slot holds both its ends. -/
theorem slot_item {r : Fin c → Fin n} {F : Finset (Tri n)} (hrow : N.IsRow r) (i : Fin c)
    (hi : r i ≠ r (next i)) : ∃ it ∈ R229s.items N r F,
      r i ∈ R229s.itemBoundary r it ∧ r (next i) ∈ R229s.itemBoundary r it := by
  have hs : Net.SuppEdge r (r i) (r (next i)) := ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩
  have hd := R205.suppEdge_dir hrow hs
  have hd' := N.dirEdges_symm _ hd
  by_cases h1 : N.faceOf (r i) (r (next i)) ∈ F
  · have hv := Tri.mem_verts_of_mem_dirEdges (N.faceOf_spec hd).2
    exact ⟨_, piece_mem_items h1, mem_boundary (mem_piece_verts (N.faceOf_spec hd).1 .refl hv.1),
      mem_boundary (mem_piece_verts (N.faceOf_spec hd).1 .refl hv.2)⟩
  by_cases h2 : N.faceOf (r (next i)) (r i) ∈ F
  · have hv := Tri.mem_verts_of_mem_dirEdges (N.faceOf_spec hd').2
    exact ⟨_, piece_mem_items h2, mem_boundary (mem_piece_verts (N.faceOf_spec hd').1 .refl hv.2),
      mem_boundary (mem_piece_verts (N.faceOf_spec hd').1 .refl hv.1)⟩
  rcases lt_or_gt_of_ne hi with hlt | hlt
  · refine ⟨Sum.inr (r i, r (next i)), wire_mem_items hlt hs h1 h2, mem_boundary ?_, mem_boundary ?_⟩ <;>
      simp [R229s.itemVerts]
  · refine ⟨Sum.inr (r (next i), r i), wire_mem_items hlt ((R185.supp_symm r _ _).mp hs) h2 h1,
      mem_boundary ?_, mem_boundary ?_⟩ <;> simp [R229s.itemVerts]

/-- Every item has a vertex on the row. -/
theorem item_on_row {r : Fin c → Fin n} {F : Finset (Tri n)} (hrow : N.IsRow r) (hFf : ∀ f ∈ F, f ∈ N.faces)
    (i0 : Fin c) (hi0 : r i0 ≠ r (next i0)) {a : R229s.Item n} (ha : a ∈ R229s.items N r F) :
    ∃ i, r i ∈ R229s.itemBoundary r a := by
  simp only [R229s.items, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at ha
  rcases ha with ⟨f, hf, rfl⟩ | ⟨e, ⟨_, ⟨j, _, hj⟩, _, _⟩, rfl⟩
  · have hd := R205.suppEdge_dir hrow (⟨i0, hi0, Or.inl ⟨rfl, rfl⟩⟩ : Net.SuppEdge r (r i0) (r (next i0)))
    have hg0 := N.faceOf_spec hd
    let P := fun h => Relation.ReflTransGen (N.RegionAdj r) f h
    by_cases hP : P (N.faceOf (r i0) (r (next i0)))
    · exact ⟨i0, mem_boundary (mem_piece_verts hg0.1 hP (Tri.mem_verts_of_mem_dirEdges hg0.2).1)⟩
    · obtain ⟨x, y, ⟨hx, hy, e, he, he'⟩, hPx, hPy⟩ :=
        exists_cross (N.dual_connected (hFf f hf) hg0.1) (Relation.ReflTransGen.refl : P f) hP
      by_cases hs : Net.SuppEdge r e.1 e.2
      · obtain ⟨k, _, ⟨h1, _⟩ | ⟨_, h1⟩⟩ := hs
        · exact ⟨k, mem_boundary (mem_piece_verts hx hPx (by
            rw [h1]; exact (Tri.mem_verts_of_mem_dirEdges he).1))⟩
        · exact ⟨next k, mem_boundary (mem_piece_verts hx hPx (by
            rw [h1]; exact (Tri.mem_verts_of_mem_dirEdges he).1))⟩
      · exact absurd (hPx.tail ⟨hx, hy, e, he, he', hs⟩) hPy
  · rcases hj with ⟨h1, _⟩ | ⟨_, h1⟩
    · exact ⟨j, mem_boundary (by rw [h1]; simp [R229s.itemVerts])⟩
    · exact ⟨next j, mem_boundary (by rw [h1]; simp [R229s.itemVerts])⟩

/-- PROVED: all the items of a good pair form one connected set. -/
theorem itemsConnected : ItemsConnected N := by
  intro _ _ c r F hG
  obtain ⟨⟨hrow, hpf, hFf, -, -⟩, hpc, hX, -⟩ := hG
  have hc : 0 < c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    subst hc0
    by_cases hF : F = ∅
    · have e : N.levelSet r (fun f => if f ∈ F then 1 else 0) 0 = Finset.univ := by
        ext v; simp [Net.levelSet, hF]
      rw [e, N.sum_deficit] at hX; norm_num at hX
    · obtain ⟨f, hf⟩ := Finset.nonempty_iff_ne_empty.mpr hF
      have e : N.regionVerts r f = Finset.univ := by
        ext v
        simp only [Net.regionVerts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        obtain ⟨g, hg, hv⟩ := vertex_on_face N v
        exact ⟨g, (N.dual_connected (hFf f hf) hg).mono
          (fun a b ⟨ha, hb, e, he, he'⟩ => ⟨ha, hb, e, he, he', fun ⟨i, _⟩ => i.elim0⟩), hv⟩
      have h5 := hpc f hf
      rw [e, N.sum_deficit] at h5; norm_num at h5
  let I := R229s.items N r F
  let Rel := fun a b => a ∈ I ∧ b ∈ I ∧ (R229s.itemBoundary r a ∩ R229s.itemBoundary r b).Nonempty
  have hsym : Symmetric fun a b : R229s.Item n =>
      (R229s.itemBoundary r a ∩ R229s.itemBoundary r b).Nonempty :=
    fun a b h => by simpa only [Finset.inter_comm] using h
  choose it hit hb1 hb2 using fun i => slot_item (F := F) hrow i (hpf i)
  let i0 : Fin c := ⟨0, hc⟩
  have chain : ∀ m (hm : m < c), Relation.ReflTransGen Rel (it i0) (it ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero => intro _; exact .refl
    | succ m ih =>
      intro hm
      have hn : next (⟨m, by omega⟩ : Fin c) = ⟨m + 1, hm⟩ := by ext; rw [next_val]; simp [hm]
      refine (ih (by omega)).tail ⟨hit _, hit _, r ⟨m + 1, hm⟩, Finset.mem_inter.mpr ⟨?_, hb1 _⟩⟩
      have := hb2 ⟨m, by omega⟩; rwa [hn] at this
  have toBase : ∀ a ∈ I, Relation.ReflTransGen Rel a (it i0) := by
    intro a ha
    obtain ⟨i, hi⟩ := item_on_row hrow hFf i0 (hpf i0) ha
    have h1 : Rel a (it i) := ⟨ha, hit i, r i, Finset.mem_inter.mpr ⟨hi, hb1 i⟩⟩
    exact (Relation.ReflTransGen.single h1).trans (connR_symm hsym (chain i.val i.isLt))
  obtain ⟨a0, ha0⟩ := (⟨it i0, hit i0⟩ : I.Nonempty)
  exact ⟨⟨a0, ha0⟩, fun a ha b hb => (toBase a ha).trans (connR_symm hsym (toBase b hb))⟩

end Chambers.R231o
