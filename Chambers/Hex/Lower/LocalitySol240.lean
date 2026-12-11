import Chambers.Hex.Lower.NormalizationSol240

set_option maxHeartbeats 4000000
namespace Chambers.R240Sol
open Lat R237 R238 R239
variable {n : ℕ} {N : Net n}

theorem charge_zero_off {k : ℕ} {c : Cross n} (hc : c.OK N k) {z : Fin n}
    (hz : 0 < c.x z) {f : Tri n} (_hf : f ∈ N.faces) (hnot : z ∉ f.verts) (u r : Fin n) :
    crossCharge (N := N) f u c r = 0 := by
  have hs := hc.supp z hz
  have h1 : N.faceOf c.e.1 c.e.2 ≠ f := by
    intro h
    have he : c.e ∈ f.dirEdges := h ▸ (N.faceOf_spec hc.edge).2
    have hv := Tri.mem_verts_of_mem_dirEdges he
    rcases hs with rfl | rfl
    exacts [hnot hv.1,hnot hv.2]
  have h2 : N.faceOf c.e.2 c.e.1 ≠ f := by
    intro h
    have he : c.e.swap ∈ f.dirEdges := h ▸ (N.faceOf_spec (N.dirEdges_symm _ hc.edge)).2
    have hv := Tri.mem_verts_of_mem_dirEdges he
    rcases hs with rfl | rfl
    exacts [hnot hv.2,hnot hv.1]
  simp [crossCharge,h1,h2]

theorem visitAccum_append (h : Tri n → LEnt n → ℤ) (F : Tri n) (A B : List (LEnt n)) :
    visitAccum h F (A ++ B) = visitAccum h F A + visitAccum h (lastF F (entries A)) B := by
  induction A generalizing F with
  | nil => simp [visitAccum,entries,lastF]
  | cons e A ih => simp [visitAccum,entries,lastF,ih,add_assoc]

theorem visits_zero_off {k : ℕ} (hk : 1 ≤ k) {F f : Tri n} {P : List (LEnt n)}
    (hF : F ∈ N.faces) (hP : Fits N k F (entries P)) {z : Fin n}
    (hz : ∀ e ∈ P, 0 < e.ent.1 z) (hf : f ∈ N.faces) (hnot : z ∉ f.verts) (u : Fin n) :
    visitAccum (fun H e => chainCharge (N := N) f u (crossV N.faces k e.ent.1 H e.ent.2) e.label) F P = 0 := by
  induction P generalizing F with
  | nil => rfl
  | cons e P ih =>
    rcases hP with ⟨he,hs,hsupp,hP⟩
    have ho := (crossV_spec N hk hF he hsupp hs).2
    have hv : chainCharge (N := N) f u (crossV N.faces k e.ent.1 F e.ent.2) e.label = 0 := by
      unfold chainCharge
      apply List.sum_eq_zero
      intro t ht
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
      apply charge_zero_off (ho c hc) _ hf hnot
      rw [mem_crossV_x c hc]
      exact hz e List.mem_cons_self
    simp only [visitAccum,hv,zero_add]
    exact ih he hP (fun e he => hz e (List.mem_cons_of_mem _ he))

/-- An open polygon's area, including its final edge to s. -/
def areaPath (f : Tri n) (u : Fin n) : Tri n → Fin n → List (LEnt n) → Fin n → ℤ
  | F, r, [], s => if F = f then faceMatch (u,r,s) f else 0
  | F, r, e :: P, s => (if F = f then faceMatch (u,r,e.label) f else 0) + areaPath f u e.ent.2 e.label P s

theorem areaPath_ps (f : Tri n) (u : Fin n) (e a : LEnt n) (P : List (LEnt n)) :
    areaPath f u e.ent.2 e.label P a.label =
      ps (fun e e' => if e.ent.2 = f then faceMatch (u,e.label,e'.label) f else 0) e P a := by
  induction P generalizing e with
  | nil => rfl
  | cons b P ih => simp only [areaPath,ps,ih]

theorem areaPath_off_start (f : Tri n) (u : Fin n) {F G : Tri n} (hF : F ≠ f) (hG : G ≠ f)
    (r r' : Fin n) (P : List (LEnt n)) (s : Fin n) :
    areaPath f u F r P s = areaPath f u G r' P s := by
  cases P <;> simp [areaPath,hF,hG]

theorem areaPath_skip (f : Tri n) (u : Fin n) {F : Tri n} (hF : F ≠ f)
    (r : Fin n) (B C : List (LEnt n)) (s : Fin n) (hB : ∀ e ∈ B, e.ent.2 ≠ f) :
    areaPath f u F r (B ++ C) s = areaPath f u F r C s := by
  induction B generalizing F r with
  | nil => rfl
  | cons e B ih =>
    have he := hB e List.mem_cons_self
    simp only [List.cons_append,areaPath,hF,if_false,zero_add]
    rw [ih he e.label (fun e he => hB e (List.mem_cons_of_mem _ he))]
    exact areaPath_off_start f u he hF _ _ _ _

theorem areaPath_replace (f : Tri n) (u : Fin n) (F : Tri n) (r : Fin n)
    (A B B' C : List (LEnt n)) (s : Fin n)
    (hG : lastF F (entries A) ≠ f)
    (hB : ∀ e ∈ B ++ B', e.ent.2 ≠ f) :
    areaPath f u F r (A ++ B ++ C) s = areaPath f u F r (A ++ B' ++ C) s := by
  induction A generalizing F r with
  | nil =>
    change F ≠ f at hG
    simp only [List.nil_append]
    rw [areaPath_skip f u hG r B C s (fun e he => hB e (List.mem_append_left _ he)),
      areaPath_skip f u hG r B' C s (fun e he => hB e (List.mem_append_right _ he))]
  | cons e A ih =>
    simp only [List.cons_append,areaPath]
    congr 1
    apply ih
    exact hG

/-- Cyclic area locality with an explicitly nonempty unchanged prefix. -/
theorem cyc_area_replace_prefix (f : Tri n) (u : Fin n) (F : Tri n)
    (A B B' C : List (LEnt n)) (hA : A ≠ [])
    (hG : lastF F (entries A) ≠ f) (hB : ∀ e ∈ B ++ B', e.ent.2 ≠ f) :
    cycSum (fun e e' => if e.ent.2 = f then faceMatch (u,e.label,e'.label) f else 0) (A ++ B ++ C) =
      cycSum (fun e e' => if e.ent.2 = f then faceMatch (u,e.label,e'.label) f else 0) (A ++ B' ++ C) := by
  obtain ⟨a,A,rfl⟩ := List.exists_cons_of_ne_nil hA
  simp only [List.cons_append,cycSum_cons,← areaPath_ps]
  apply areaPath_replace f u a.ent.2 a.label A B B' C a.label hG hB

theorem cyc_area_all_off (f : Tri n) (u : Fin n) (B : List (LEnt n))
    (hB : ∀ e ∈ B, e.ent.2 ≠ f) :
    cycSum (fun e e' => if e.ent.2 = f then faceMatch (u,e.label,e'.label) f else 0) B = 0 := by
  unfold cycSum
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
  dsimp only
  rw [if_neg (hB _ (fst_mem_of_mem_cyc hp))]

theorem fitsL_support_mem {k : ℕ} {F : Tri n} {P : List (LEnt n)}
    (hp : Fits N k F (entries P)) :
    ∀ e ∈ P, ∀ z, 0 < e.ent.1 z → Corner e.ent.2 z := by
  induction P generalizing F with
  | nil => simp
  | cons a P ih =>
    rcases hp with ⟨_,_,hs,hP⟩
    intro e he z hz
    rcases List.mem_cons.mp he with rfl | he
    · exact (hs z hz).2
    · exact ih hP e he z hz

theorem fitsL_append {k : ℕ} (F : Tri n) (A B : List (LEnt n)) :
    Fits N k F (entries (A ++ B)) ↔ Fits N k F (entries A) ∧ Fits N k (lastF F (entries A)) (entries B) := by
  rw [entries,List.map_append]
  exact fits_append F (entries A) (entries B)

theorem first_face_off {k : ℕ} {F f : Tri n} {P : List (LEnt n)}
    (hp : Fits N k F (entries P)) (hne : P ≠ []) {z : Fin n}
    (hz : ∀ e ∈ P, 0 < e.ent.1 z) (hnot : z ∉ f.verts) : F ≠ f := by
  obtain ⟨e,P,rfl⟩ := List.exists_cons_of_ne_nil hne
  intro heq
  have hc := (hp.2.2.1 _ (hz e List.mem_cons_self)).1
  exact hnot (by simpa [heq,IsCorner,Tri.verts] using hc)

theorem cycSum_swap_append {α : Type*} (d : α → α → ℤ) (A B : List α) :
    cycSum d (A ++ B) = cycSum d (B ++ A) := by
  rw [← cycSum_rotate d (A ++ B) A.length,List.rotate_append_length_eq]

/-- All area changes are supported on the faces meeting the replaced stretch. -/
theorem cyc_area_replace {k : ℕ} {F f : Tri n} {A B B' C : List (LEnt n)}
    (hp : IsPoly N k F (entries (A ++ B ++ C))) (hp' : IsPoly N k F (entries (A ++ B' ++ C)))
    {z : Fin n} (hz : ∀ e ∈ B ++ B', 0 < e.ent.1 z) (hnot : z ∉ f.verts) (u : Fin n) :
    cycSum (fun e e' => if e.ent.2 = f then faceMatch (u,e.label,e'.label) f else 0) (A ++ B ++ C) =
      cycSum (fun e e' => if e.ent.2 = f then faceMatch (u,e.label,e'.label) f else 0) (A ++ B' ++ C) := by
  have hB : ∀ e ∈ B ++ B', e.ent.2 ≠ f := by
    intro e he heq
    have hc : Corner e.ent.2 z := by
      rcases List.mem_append.mp he with h | h
      · exact fitsL_support_mem hp.fits e (by simp [h]) z (hz e he)
      · exact fitsL_support_mem hp'.fits e (by simp [h]) z (hz e he)
    exact hnot (by simpa [heq,Corner,Tri.verts] using hc)
  by_cases h0 : B = [] ∧ B' = []
  · rw [h0.1,h0.2]
  have hG : lastF F (entries A) ≠ f := by
    have hb := ((fitsL_append F A (B ++ C)).mp (by simpa only [List.append_assoc] using hp.fits)).2
    have hb' := ((fitsL_append F A (B' ++ C)).mp (by simpa only [List.append_assoc] using hp'.fits)).2
    by_cases h : B = []
    · have h' : B' ≠ [] := fun hh => h0 ⟨h,hh⟩
      exact first_face_off ((fitsL_append _ B' C).mp hb').1 h'
        (fun e he => hz e (List.mem_append_right _ he)) hnot
    · exact first_face_off ((fitsL_append _ B C).mp hb).1 h
        (fun e he => hz e (List.mem_append_left _ he)) hnot
  by_cases hA : A = []
  · subst A
    simp only [List.nil_append] at *
    by_cases hC : C = []
    · subst C
      simp only [List.append_nil]
      rw [cyc_area_all_off f u B (fun e he => hB e (List.mem_append_left _ he)),
        cyc_area_all_off f u B' (fun e he => hB e (List.mem_append_right _ he))]
    · rw [cycSum_swap_append _ B C,cycSum_swap_append _ B' C]
      have hclose : lastF (lastF F (entries B)) (entries C) = F := by
        simpa only [entries,List.map_append,lastF_append] using hp.closed
      have hG' : lastF (lastF F (entries B)) (entries C) ≠ f := by rw [hclose]; exact hG
      simpa only [List.append_nil] using
        cyc_area_replace_prefix f u (lastF F (entries B)) C B B' [] hC hG' hB
  · exact cyc_area_replace_prefix f u F A B B' C hA hG hB

theorem correction_decomp {k : ℕ} {F : Tri n} {P : List (LEnt n)}
    (hc : lastF F (entries P) = F) (f : Tri n) (u : Fin n) :
    correction (N := N) k P f u =
      visitAccum (fun H e => chainCharge (N := N) f u (crossV N.faces k e.ent.1 H e.ent.2) e.label) F P -
      cycSum (fun e e' => if e.ent.2 = f then faceMatch (u,e.label,e'.label) f else 0) P := by
  unfold correction pairCorrection
  rw [cycSum_sub]
  have hv := cyc_visits (fun H e => chainCharge (N := N) f u (crossV N.faces k e.ent.1 H e.ent.2) e.label) hc
  rw [hv]

theorem correction_replace {k : ℕ} (hk : 1 ≤ k) {F f : Tri n} {A B B' C : List (LEnt n)}
    (hp : IsPoly N k F (entries (A ++ B ++ C))) (hp' : IsPoly N k F (entries (A ++ B' ++ C)))
    (hface : lastF (lastF F (entries A)) (entries B) = lastF (lastF F (entries A)) (entries B'))
    {z : Fin n} (hz : ∀ e ∈ B ++ B', 0 < e.ent.1 z) (hf : f ∈ N.faces) (hnot : z ∉ f.verts) (u : Fin n) :
    correction (N := N) k (A ++ B ++ C) f u = correction (N := N) k (A ++ B' ++ C) f u := by
  rw [correction_decomp hp.closed,correction_decomp hp'.closed]
  rw [cyc_area_replace hp hp' hz hnot]
  congr 1
  have hfit := (fitsL_append F A (B ++ C)).mp (by simpa only [List.append_assoc] using hp.fits)
  have hfit' := (fitsL_append F A (B' ++ C)).mp (by simpa only [List.append_assoc] using hp'.fits)
  have hG := lastF_mem (entries A) F hp.face hfit.1
  have hB := (fitsL_append _ B C).mp hfit.2
  have hB' := (fitsL_append _ B' C).mp hfit'.2
  have h1 := visits_zero_off hk hG hB.1 (fun e he => hz e (List.mem_append_left _ he)) hf hnot u
  have h2 := visits_zero_off hk hG hB'.1 (fun e he => hz e (List.mem_append_right _ he)) hf hnot u
  simp only [visitAccum_append,h1,h2]
  simp only [entries,List.map_append,lastF_append] at hface ⊢
  rw [hface]

theorem correction_rotate (k : ℕ) (P : List (LEnt n)) (j : ℕ) (f : Tri n) (u : Fin n) :
    correction (N := N) k (P.rotate j) f u = correction (N := N) k P f u :=
  cycSum_rotate _ _ _

/-- A face disjoint from a specified vertex exists on every net. -/
theorem exists_face_off (N : Net n) (z : Fin n) : ∃ f ∈ N.faces, z ∉ f.verts := by
  obtain ⟨f,hf,hzf⟩ := N.exists_face_of_vertex z
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, third f i = z := by
    rcases f with ⟨a,b,c⟩
    simp only [Tri.verts,Finset.mem_insert,Finset.mem_singleton] at hzf
    rcases hzf with rfl | rfl | rfl
    exacts [⟨1,rfl⟩,⟨2,rfl⟩,⟨0,rfl⟩]
  have he : edgeAt f i ∈ dirEdges N.faces := N.mem_dirEdges_of_mem_face hf ((mem_dirEdges_iff _ _).mpr ⟨i,rfl⟩)
  have hg := N.faceOf_spec (N.dirEdges_symm _ he)
  obtain ⟨j,hj⟩ := (mem_dirEdges_iff _ _).mp hg.2
  refine ⟨_,hg.1,?_⟩
  intro hz
  have hz' : IsCorner (N.faceOf (edgeAt f i).2 (edgeAt f i).1) z := by simpa only [IsCorner,Tri.verts,Finset.mem_insert,Finset.mem_singleton] using hz
  have hc := (corners _ j z).mp hz'
  have hn := edgeAt_ne f (N.distinct f hf) i
  rw [hi] at hn
  rw [hj] at hc
  rcases hc with hc | hc | hc
  · exact hn.2.2 hc
  · exact hn.2.1 hc
  · exact net_noFold N f hf _ hg.1 i j hj (hc.symm.trans hi.symm)

end Chambers.R240Sol
