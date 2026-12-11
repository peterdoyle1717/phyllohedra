import Chambers.SixNet.Upper.Descent232s
import Chambers.SixNet.Upper.Items231o
import Chambers.SixNet.Upper.Link224o
import Chambers.SixNet.Upper.Pos232o
import Chambers.SixNet.Upper.Simple194o

/-! Round 233, Opus seat: the local half of 388(b)(1). The faces of a sector at `x` lie in one region; a sector
with an `F`-face, of at most two faces, with a third spoke at `x` and one radial edge kept, is a `PushSite`
(connectivity by `different_regions_alternate` for the radial edge that goes). -/

namespace Chambers.R233o
open Classical R205 R206 R229s R230s R231s R232s
variable {n c : ℕ} {N : Net n}

theorem iter_dir {x y : Fin n} (h : (x, y) ∈ dirEdges N.faces) (i : ℕ) :
    (x, (N.succAt x)^[i] y) ∈ dirEdges N.faces := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact N.succAt_mem ih

theorem colour_reach {r : Fin c → Fin n} {F : Finset (Tri n)}
    (hw : N.IsWinding r (fun f => if f ∈ F then 1 else 0)) {f g : Tri n}
    (h : Relation.ReflTransGen (N.RegionAdj r) f g) : (f ∈ F ↔ g ∈ F) := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hab ih => exact ih.trans (pair_colour_adj r F hw _ _ hab)

theorem reach_symm {r : Fin c → Fin n} {f g : Tri n}
    (h : Relation.ReflTransGen (N.RegionAdj r) f g) : Relation.ReflTransGen (N.RegionAdj r) g f :=
  Relation.ReflTransGen.symmetric (fun _ _ h => R194o.regionAdj_symm h) h

/-- Consecutive faces at `x` across a non-support spoke are region-adjacent. -/
theorem fan_adj {r : Fin c → Fin n} {x y : Fin n} (h : (x, y) ∈ dirEdges N.faces) (i : ℕ)
    (hns : ¬ Net.SuppEdge r x ((N.succAt x)^[i+1] y)) :
    N.RegionAdj r (N.faceOf x ((N.succAt x)^[i] y)) (N.faceOf x ((N.succAt x)^[i+1] y)) := by
  have hi := iter_dir h i
  have hi1 := iter_dir h (i+1)
  obtain ⟨hf, -, -, h3⟩ := R229o.faceOf_link (N := N) hi
  rw [Function.iterate_succ_apply'] at hns hi1 ⊢
  exact ⟨hf, (N.faceOf_spec hi1).1, (N.succAt x ((N.succAt x)^[i] y), x), h3, (N.faceOf_spec hi1).2,
    fun hs => hns ((R185.supp_symm r _ _).mp hs)⟩

/-- The faces of a run of the fan at `x` with no spoke inside lie in one region. -/
theorem fan_chain {r : Fin c → Fin n} {x y : Fin n} (h : (x, y) ∈ dirEdges N.faces) (i : ℕ) :
    ∀ m, (∀ t, i < t → t ≤ i + m → ¬ Net.SuppEdge r x ((N.succAt x)^[t] y)) →
    Relation.ReflTransGen (N.RegionAdj r) (N.faceOf x ((N.succAt x)^[i] y))
      (N.faceOf x ((N.succAt x)^[i+m] y)) := by
  intro m
  induction m with
  | zero => intro _; exact .refl
  | succ m ih =>
    intro hm
    exact (ih fun t h1 h2 => hm t h1 (by omega)).tail
      (fan_adj (r := r) h (i+m) (hm (i+m+1) (by omega) (by omega)))

/-- The face before the spoke `y`, all the way round. -/
theorem faceOf_last {x y : Fin n} (h : (x, y) ∈ dirEdges N.faces) :
    N.faceOf x ((N.succAt x)^[(linkOf N.faces x).length - 1] y) = N.faceOf y x := by
  have hD := R224o.deg_ge_three (N := N) x
  have e := N.faceOf_succAt (iter_dir h ((linkOf N.faces x).length - 1))
  rw [← Function.iterate_succ_apply' (N.succAt x), show ((linkOf N.faces x).length - 1).succ =
    (linkOf N.faces x).length by omega, (R224o.link_orbit_spec h).1] at e
  exact e.symm

theorem regions_ne {r : Fin c → Fin n} {F : Finset (Tri n)}
    (hw : N.IsWinding r (fun f => if f ∈ F then 1 else 0)) {f g : Tri n} (hf : f ∈ N.faces)
    (hfF : f ∈ F) (hgF : g ∉ F) : R188.regionFaces N r f ≠ R188.regionFaces N r g := by
  intro e
  have h : f ∈ R188.regionFaces N r g := e ▸ R230o.mem_regionFaces_self hf
  unfold R188.regionFaces at h
  exact hgF ((colour_reach hw (Finset.mem_filter.mp h).2).mpr hfF)

/-- The new support is connected when at least one radial edge stays. -/
theorem push_conn {r : Fin c → Fin n} {F : Finset (Tri n)} (hr : R229o.PairRow N r F)
    {x y : Fin n} {k : ℕ} (hxy : Net.SuppEdge r x y) (hk : 1 ≤ k)
    (hkD : k < (linkOf N.faces x).length) (hfan : pushFan N x y k ⊆ F)
    (hstay : N.faceOf y x ∈ F ∨ N.faceOf x ((N.succAt x)^[k] y) ∈ F) :
    ∀ e ∈ pushEdges N r F x y k, ∀ e' ∈ pushEdges N r F x y k,
      Relation.ReflTransGen (fun a b => (a,b) ∈ pushEdges N r F x y k) e.1 e'.1 := by
  set G := fun a b => (a,b) ∈ pushEdges N r F x y k with hG
  have hsymm : Symmetric G := fun a b h => (pushEdges_symm r F x y k a b).mp h
  have hE : Equivalence (Relation.ReflTransGen G) :=
    ⟨fun _ => .refl, fun h => Relation.ReflTransGen.symmetric hsymm h, fun h1 h2 => h1.trans h2⟩
  have hw := hr.2.2.2.1
  have hdir := suppEdge_dir hr.1 hxy
  obtain ⟨hA, -, hB, -⟩ := fan_radial_sides x y k hdir hk hkD
  set yk := (N.succAt x)^[k] y with hyk
  have hxt_dir : (x, yk) ∈ dirEdges N.faces := iter_dir hdir k
  -- the path of a radial edge that goes stays in the new support
  have alt : ∀ a b, Net.SuppEdge r a b →
      R188.regionFaces N r (N.faceOf a b) ≠ R188.regionFaces N r (N.faceOf b a) →
      (∀ u v, dropSupport r a b u v → (u,v) ∈ pushEdges N r F x y k) →
      Relation.ReflTransGen G a b := fun a b hab hne hsub =>
    (different_regions_alternate r hr.1 a b hab hne).mono hsub
  have hold : ∀ u v, Net.SuppEdge r u v → Relation.ReflTransGen G u v := by
    intro u v huv
    by_cases hin : (u,v) ∈ pushEdges N r F x y k
    · exact .single hin
    · have hrem : (((u,v) = (x,y) ∨ (u,v) = (y,x)) ∧ N.faceOf y x ∉ F) ∨
          (((u,v) = (x,yk) ∨ (u,v) = (yk,x)) ∧ N.faceOf x yk ∉ F) := by
        by_contra hc
        exact hin (by unfold pushEdges; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      exact Or.inl ⟨huv, hc⟩)
      rcases hrem with ⟨he, hn⟩ | ⟨he, hn⟩
      · have hk' : N.faceOf x yk ∈ F := hstay.resolve_left hn
        have hxy' : Relation.ReflTransGen G x y := by
          refine alt x y hxy (regions_ne hw (N.faceOf_spec hdir).1 (hfan hA) hn) ?_
          intro a b ⟨hab, h1, h2⟩
          unfold pushEdges; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine Or.inl ⟨hab, ?_⟩
          rintro (⟨h | h, -⟩ | ⟨-, h⟩)
          · exact h1 h
          · exact h2 (by simp only [Prod.mk.injEq] at h ⊢; tauto)
          · exact h hk'
        rcases he with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
        · exact hxy'
        · exact hE.symm hxy'
      · have hk' : N.faceOf y x ∈ F := hstay.resolve_right hn
        have hxt : Net.SuppEdge r x yk := by
          rcases he with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
          · exact huv
          · exact (R185.supp_symm r _ _).mp huv
        have hxk : Relation.ReflTransGen G x yk := by
          refine alt x yk hxt (regions_ne hw (N.faceOf_spec (N.dirEdges_symm _ hxt_dir)).1
            (hfan hB) hn).symm ?_
          intro a b ⟨hab, h1, h2⟩
          unfold pushEdges; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine Or.inl ⟨hab, ?_⟩
          rintro (⟨-, h⟩ | ⟨h | h, -⟩)
          · exact h hk'
          · exact h1 h
          · exact h2 (by simp only [Prod.mk.injEq] at h ⊢; tauto)
        rcases he with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
        · exact hxk
        · exact hE.symm hxk
  have hrow : ∀ i j, Relation.ReflTransGen G (r i) (r j) :=
    row_reach_of_steps r _ hE (fun i => hold _ _ ⟨i, hr.2.1 i, Or.inl ⟨rfl, rfl⟩⟩)
  obtain ⟨-, ⟨iy, hiy⟩⟩ := support_endpoints r hxy
  have hpath : ∀ j, j ≤ k → Relation.ReflTransGen G y ((N.succAt x)^[j] y) := by
    intro j
    induction j with
    | zero => intro _; exact .refl
    | succ j ih =>
      intro hj
      refine (ih (by omega)).tail ?_
      show _ ∈ pushEdges N r F x y k
      unfold pushEdges; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr ⟨j, by omega, Or.inl rfl⟩
  have hreach : ∀ e ∈ pushEdges N r F x y k, ∃ i, Relation.ReflTransGen G (r i) e.1 := by
    intro e he
    unfold pushEdges at he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ⟨hs, -⟩ | ⟨j, hj, h | h⟩
    · obtain ⟨⟨i, hi⟩, -⟩ := support_endpoints r hs
      exact ⟨i, hi ▸ .refl⟩
    · exact ⟨iy, hiy ▸ (by rw [h]; exact hpath j (by omega))⟩
    · exact ⟨iy, hiy ▸ (by rw [h]; exact hpath (j+1) (by omega))⟩
  intro e he e' he'
  obtain ⟨i, hi⟩ := hreach e he
  obtain ⟨i', hi'⟩ := hreach e' he'
  exact (hE.symm hi).trans ((hrow i i').trans hi')

/-- A sector of at most two faces, its first face in `F`, a third spoke, one radial edge kept: a push site. -/
theorem site_of_sector {r : Fin c → Fin n} {F : Finset (Tri n)} (hr : R229o.PairRow N r F)
    {x y : Fin n} {k : ℕ} (hxy : Net.SuppEdge r x y) (hk : 1 ≤ k) (hk2 : k ≤ 2)
    (hkD : k < (linkOf N.faces x).length) (hxt : Net.SuppEdge r x ((N.succAt x)^[k] y))
    (hinner : ∀ j, 0 < j → j < k → ¬ Net.SuppEdge r x ((N.succAt x)^[j] y))
    (hstart : N.faceOf x y ∈ F)
    (hz : ∃ z, Net.SuppEdge r x z ∧ z ≠ y ∧ z ≠ (N.succAt x)^[k] y)
    (hstay : N.faceOf y x ∈ F ∨ N.faceOf x ((N.succAt x)^[k] y) ∈ F) : PushSite N r F := by
  have hdir := suppEdge_dir hr.1 hxy
  have hfan : pushFan N x y k ⊆ F := by
    intro f hf
    unfold pushFan at hf
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf
    have hi' := Finset.mem_range.mp hi
    have hc := fan_chain (r := r) hdir 0 i (fun t h1 h2 => hinner t h1 (by omega))
    rw [Nat.zero_add] at hc
    exact (colour_reach hr.2.2.2.1 hc).mp hstart
  exact ⟨x, y, hxy, k, hk, hk2, hkD, hxt, hinner, hfan, hz, push_conn hr hxy hk hkD hfan hstay⟩

/-- 388(b)(1), first point: an edge with `F` on both sides at a vertex with at least three spokes gives a push
site at that vertex. -/
theorem site_of_three {r : Fin c → Fin n} {F : Finset (Tri n)} (h6 : N.SixNet)
    (hr : R229o.PairRow N r F) {x y : Fin n} (hxy : Net.SuppEdge r x y)
    (hF1 : N.faceOf x y ∈ F) (hF2 : N.faceOf y x ∈ F) {z1 z2 : Fin n}
    (h1 : Net.SuppEdge r x z1) (h2 : Net.SuppEdge r x z2) (hz1 : z1 ≠ y) (hz2 : z2 ≠ y) (hz12 : z1 ≠ z2) :
    PushSite N r F := by
  have hdir := suppEdge_dir hr.1 hxy
  set D := (linkOf N.faces x).length with hDdef
  have hD6 : D ≤ 6 := h6 x
  have hD3 : 3 ≤ D := R224o.deg_ge_three (N := N) x
  have horb := R224o.link_orbit_spec hdir
  obtain ⟨i1, hi1, e1⟩ := horb.2.2 z1 (suppEdge_dir hr.1 h1)
  obtain ⟨i2, hi2, e2⟩ := horb.2.2 z2 (suppEdge_dir hr.1 h2)
  have hinj : ∀ {a b}, a < D → b < D → (N.succAt x)^[a] y = (N.succAt x)^[b] y → a = b :=
    fun ha hb h => R224o.iter_inj_lt hdir ha hb h
  have i1ne : i1 ≠ 0 := by rintro rfl; exact hz1 e1.symm
  have i2ne : i2 ≠ 0 := by rintro rfl; exact hz2 e2.symm
  have i12 : i1 ≠ i2 := by rintro rfl; exact hz12 (e1.symm.trans e2)
  have hex : ∃ p, 0 < p ∧ p < D ∧ Net.SuppEdge r x ((N.succAt x)^[p] y) :=
    ⟨i1, by omega, hi1, e1 ▸ h1⟩
  have hex' : ∃ q, 0 < q ∧ q < D ∧ Net.SuppEdge r x ((N.succAt x)^[D - q] y) :=
    ⟨D - i1, by omega, by omega, by rw [show D - (D - i1) = i1 by omega, e1]; exact h1⟩
  set p := Nat.find hex with hp
  set q := Nat.find hex' with hq
  obtain ⟨hp0, hpD, hpS⟩ := Nat.find_spec hex
  obtain ⟨hq0, hqD, hqS⟩ := Nat.find_spec hex'
  have hp1 : p ≤ i1 := Nat.find_min' hex ⟨by omega, hi1, e1 ▸ h1⟩
  have hp2 : p ≤ i2 := Nat.find_min' hex ⟨by omega, hi2, e2 ▸ h2⟩
  have hq1 : q ≤ D - i1 := Nat.find_min' hex'
    ⟨by omega, by omega, by rw [show D - (D - i1) = i1 by omega, e1]; exact h1⟩
  have hq2 : q ≤ D - i2 := Nat.find_min' hex'
    ⟨by omega, by omega, by rw [show D - (D - i2) = i2 by omega, e2]; exact h2⟩
  have hpq : p < D - q := by omega
  have hpmin : ∀ j, 0 < j → j < p → ¬ Net.SuppEdge r x ((N.succAt x)^[j] y) :=
    fun j hj0 hjp hs => Nat.find_min hex hjp ⟨hj0, by omega, hs⟩
  have hqmin : ∀ j, 0 < j → j < q → ¬ Net.SuppEdge r x ((N.succAt x)^[D - j] y) :=
    fun j hj0 hjq hs => Nat.find_min hex' hjq ⟨hj0, by omega, hs⟩
  rcases (show p ≤ 2 ∨ q ≤ 2 by omega) with hp2' | hq2'
  · refine site_of_sector hr hxy (by omega) hp2' hpD hpS hpmin hF1
      ⟨(N.succAt x)^[D - q] y, hqS, fun h => ?_, fun h => ?_⟩ (Or.inl hF2)
    · exact R224o.iter_ne_self hdir (t := D - q) (by omega) (by omega) h
    · have := hinj (by omega) hpD h; omega
  · have hiter : (N.succAt x)^[q] ((N.succAt x)^[D - q] y) = y := by
      rw [← Function.iterate_add_apply, show q + (D - q) = D by omega]; exact horb.1
    have hshift : ∀ j, j ≤ q → (N.succAt x)^[j] ((N.succAt x)^[D - q] y) =
        (N.succAt x)^[D - (q - j)] y := by
      intro j hj
      rw [← Function.iterate_add_apply, show j + (D - q) = D - (q - j) by omega]
    have hdir' := iter_dir hdir (D - q)
    have hstart : N.faceOf x ((N.succAt x)^[D - q] y) ∈ F := by
      have hc := fan_chain (r := r) hdir (D - q) (q - 1) (fun t h1 h2 => by
        have := hqmin (D - t) (by omega) (by omega)
        rwa [show D - (D - t) = t by omega] at this)
      rw [show D - q + (q - 1) = D - 1 by omega, faceOf_last hdir] at hc
      exact (colour_reach hr.2.2.2.1 hc).mpr hF2
    refine site_of_sector hr hqS (by omega) hq2' (by omega) (by rw [hiter]; exact hxy) ?_ hstart
      ⟨(N.succAt x)^[p] y, hpS, fun h => ?_, fun h => ?_⟩ (Or.inr (by rw [hiter]; exact hF1))
    · intro j hj0 hjq
      rw [hshift j (by omega)]
      exact hqmin (q - j) (by omega) (by omega)
    · have := hinj hpD (by omega) h; omega
    · rw [hiter] at h
      exact R224o.iter_ne_self hdir (t := p) hp0 hpD h

end Chambers.R233o
