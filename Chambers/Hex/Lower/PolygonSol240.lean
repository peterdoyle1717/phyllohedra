import Chambers.Hex.Lower.CornerSol240

set_option maxHeartbeats 4000000
namespace Chambers.R240Sol
open Lat R237 R238 R239
variable {n : ℕ} {N : Net n}

def visitAccum (h : Tri n → LEnt n → ℤ) : Tri n → List (LEnt n) → ℤ
  | _, [] => 0
  | F, e :: P => h F e + visitAccum h e.ent.2 P

theorem ps_visits (h : Tri n → LEnt n → ℤ) (e a : LEnt n) (P : List (LEnt n)) :
    ps (fun e e' => h e.ent.2 e') e P a =
      visitAccum h e.ent.2 P + h (lastF e.ent.2 (entries P)) a := by
  induction P generalizing e with
  | nil => simp [ps,visitAccum,entries,lastF]
  | cons b P ih => simp [ps,visitAccum,entries,lastF,ih,add_assoc]

theorem cyc_visits (h : Tri n → LEnt n → ℤ) {F : Tri n} {P : List (LEnt n)}
    (hc : lastF F (entries P) = F) :
    cycSum (fun e e' => h e.ent.2 e') P = visitAccum h F P := by
  cases P with
  | nil => rfl
  | cons e P =>
    rw [cycSum_cons,ps_visits]
    change lastF e.ent.2 (entries P) = F at hc
    rw [hc]
    simp only [visitAccum]
    ring

theorem visitAccum_net (F : Tri n) (P : List (LEnt n)) (k : ℕ) (d : Fin n × Fin n) :
    visitAccum (fun F e => netX (crossV N.faces k e.ent.1 F e.ent.2) d) F P =
      netX (wordP N.faces k F (entries P)) d := by
  induction P generalizing F with
  | nil => simp [visitAccum,entries,wordP,prevs,netX]
  | cons e P ih => simp only [visitAccum,entries,List.map_cons,wordP_cons,netX_append,ih]

theorem cycSum_sub {α : Type*} (h j : α → α → ℤ) (P : List α) :
    cycSum (fun e e' => h e e' - j e e') P = cycSum h P - cycSum j P := by
  unfold cycSum
  exact sum_map_sub' _ _ _

theorem cycSum_add {α : Type*} (h j : α → α → ℤ) (P : List α) :
    cycSum (fun e e' => h e e' + j e e') P = cycSum h P + cycSum j P := by
  unfold cycSum
  exact sum_map_add' _ _ _

theorem cycSum_telescope {α : Type*} (h : α → ℤ) (P : List α) :
    cycSum (fun e e' => h e - h e') P = 0 := by
  unfold cycSum
  rw [sum_map_sub']
  have h1 : ((cyc P).map fun p => h p.1) = P.map h := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map h) (map_fst_cyc P)
  have h2 : ((cyc P).map fun p => h p.2) = (P.rotate 1).map h := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map h) (map_snd_cyc P)
  rw [h1,h2, ((List.rotate_perm P 1).map h).sum_eq,sub_self]

theorem fitsL_mem {k : ℕ} {F : Tri n} {P : List (LEnt n)} (h : Fits N k F (entries P)) :
    ∀ e ∈ P, e.ent.2 ∈ N.faces ∧ ∑ v, e.ent.1 v = k ∧ Corner e.ent.2 e.label := by
  induction P generalizing F with
  | nil => simp
  | cons a P ih =>
    rcases h with ⟨ha,hs,hc,hP⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨ha,hs,(hc _ e.positive).2⟩
    · exact ih hP e he

theorem fitsL_pairs {k : ℕ} {F : Tri n} {P : List (LEnt n)} (h : Fits N k F (entries P)) :
    ∀ p ∈ P.zip P.tail, ∀ u, 0 < p.2.ent.1 u → IsCorner p.1.ent.2 u ∧ IsCorner p.2.ent.2 u := by
  induction P generalizing F with
  | nil => simp
  | cons a P ih =>
    rcases h with ⟨_,_,_,hP⟩
    cases P with
    | nil => simp
    | cons b P =>
      intro p hp
      simp only [List.tail_cons,List.zip_cons_cons,List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hP.2.2.1
      · exact ih hP p hp

theorem lastF_getLast (F : Tri n) (P : List (LEnt n)) (hn : P ≠ []) :
    lastF F (entries P) = (P.getLast hn).ent.2 := by
  induction P generalizing F with
  | nil => contradiction
  | cons a P ih =>
    cases P with
    | nil => rfl
    | cons b P => simpa [entries,lastF] using ih (F := a.ent.2) (by simp)

theorem poly_cyc_support {k : ℕ} {F : Tri n} {P : List (LEnt n)} (h : IsPoly N k F (entries P)) :
    ∀ p ∈ cyc P, ∀ u, 0 < p.2.ent.1 u → IsCorner p.1.ent.2 u ∧ IsCorner p.2.ent.2 u := by
  intro p hp
  cases P with
  | nil => simp [cyc] at hp
  | cons a P =>
    rw [cyc_cons] at hp
    rcases mem_zip_snoc a P a p hp with hp | rfl
    · exact fitsL_pairs h.fits p hp
    · have hlast := lastF_getLast F (a :: P) (by simp)
      rw [h.closed] at hlast
      intro u hu
      rw [← hlast]
      exact h.fits.2.2.1 u hu

/-- A pair contributes its visit at the second endpoint and the oriented area of the preceding polygon step. -/
noncomputable def pairCorrection (k : ℕ) (f : Tri n) (u : Fin n) (e e' : LEnt n) : ℤ :=
  chainCharge (N := N) f u (crossV N.faces k e'.ent.1 e.ent.2 e'.ent.2) e'.label -
    if e.ent.2 = f then faceMatch (u,e.label,e'.label) f else 0

noncomputable def correction (k : ℕ) (P : List (LEnt n)) (f : Tri n) (u : Fin n) : ℤ :=
  cycSum (pairCorrection (N := N) k f u) P

theorem area_corner_diff {f : Tri n} (hf : f ∈ N.faces) {u v r s : Fin n}
    (huv : (u,v) ∈ f.dirEdges) (hr : Corner f r) (hs : Corner f s) :
    faceMatch (u,r,s) f - faceMatch (v,r,s) f = faceMatch (u,v,s) f - faceMatch (u,v,r) f := by
  have hc := corner_of_mem_dirEdges huv
  have h := area_cocycle hf hc.1 hc.2 hr hs
  dsimp only at h
  omega

theorem pairCorrection_corner {k : ℕ} (hk : 1 ≤ k) {F f : Tri n} {P : List (LEnt n)}
    (hp : IsPoly N k F (entries P)) (hf : f ∈ N.faces) {u v : Fin n} (huv : (u,v) ∈ f.dirEdges)
    {p : LEnt n × LEnt n} (hmem : p ∈ cyc P) :
    pairCorrection (N := N) k f u p.1 p.2 - pairCorrection (N := N) k f v p.1 p.2 =
      (if p.1.ent.2 = f then faceMatch (u,v,p.1.label) f else 0) -
      (if p.2.ent.2 = f then faceMatch (u,v,p.2.label) f else 0) -
      netX (crossV N.faces k p.2.ent.1 p.1.ent.2 p.2.ent.2) (u,v) := by
  have h1 := fitsL_mem hp.fits _ (fst_mem_of_mem_cyc hmem)
  have h2 := fitsL_mem hp.fits _ (snd_mem_of_mem_cyc hmem)
  have hs := poly_cyc_support hp p hmem
  obtain ⟨hch,hok⟩ := crossV_spec N hk h1.1 h2.1 hs h2.2.1
  have hr : ∀ c ∈ crossV N.faces k p.2.ent.1 p.1.ent.2 p.2.ent.2,
      p.2.label = c.e.1 ∨ p.2.label = c.e.2 := by
    intro c hc
    apply (hok c hc).supp
    rw [mem_crossV_x c hc]
    exact p.2.positive
  have hh := chainCharge_corner_diff hf huv hch hr
  by_cases hF : p.1.ent.2 = f
  · have ha : Corner f p.1.label := hF ▸ h1.2.2
    have hb : Corner f p.2.label := hF ▸ (hs _ p.2.positive).1
    have ht := area_corner_diff hf huv ha hb
    simp only [pairCorrection,hF,if_true] at *
    omega
  · simp only [pairCorrection,hF,if_false,sub_zero] at *
    exact hh

/-- The corrected corner expression has precisely the positive potential's differences. -/
theorem correction_corner {k : ℕ} (hk : 1 ≤ k) {F f : Tri n} {P : List (LEnt n)}
    (hp : IsPoly N k F (entries P)) (hf : f ∈ N.faces) {u v : Fin n} (huv : (u,v) ∈ f.dirEdges) :
    correction (N := N) k P f u - correction (N := N) k P f v =
      -netX (wordP N.faces k F (entries P)) (u,v) := by
  rw [correction,correction,← cycSum_sub]
  have he : cycSum (fun e e' => pairCorrection (N := N) k f u e e' - pairCorrection (N := N) k f v e e') P =
      cycSum (fun e e' => ((if e.ent.2 = f then faceMatch (u,v,e.label) f else 0) -
        (if e'.ent.2 = f then faceMatch (u,v,e'.label) f else 0)) -
        netX (crossV N.faces k e'.ent.1 e.ent.2 e'.ent.2) (u,v)) P := by
    unfold cycSum
    congr 1
    apply List.map_congr_left
    intro p hp'
    exact pairCorrection_corner hk hp hf huv hp'
  rw [he,cycSum_sub,cycSum_telescope]
  have hv := cyc_visits (fun H e => netX (crossV N.faces k e.ent.1 H e.ent.2) (u,v)) hp.closed
  rw [hv,visitAccum_net,zero_sub]

theorem area_out_edge {f : Tri n} (hf : f ∈ N.faces) {u v r s : Fin n}
    (huv : (u,v) ∈ f.dirEdges) (hr : Corner f r) (hs : Corner f s) :
    -faceMatch (u,r,s) f + edgeVec r s (u,v) =
      (if s = v then 1 else 0) - (if r = v then 1 else 0) := by
  have hd := N.distinct f hf
  rcases f with ⟨p,q,t⟩
  obtain ⟨hpq,hqt,htp⟩ := hd
  have hqp := Ne.symm hpq
  have htq := Ne.symm hqt
  have hpt := Ne.symm htp
  simp only [Tri.dirEdges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at huv
  rcases huv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;>
    simp_all [faceMatch,edgeVec,Prod.mk.injEq]

theorem area_in_edge {f : Tri n} (hf : f ∈ N.faces) {u v r s : Fin n}
    (hvu : (v,u) ∈ f.dirEdges) (hr : Corner f r) (hs : Corner f s) :
    faceMatch (u,r,s) f + edgeVec r s (u,v) =
      (if s = v then 1 else 0) - (if r = v then 1 else 0) := by
  have hd := N.distinct f hf
  rcases f with ⟨p,q,t⟩
  obtain ⟨hpq,hqt,htp⟩ := hd
  have hqp := Ne.symm hpq
  have htq := Ne.symm hqt
  have hpt := Ne.symm htp
  simp only [Tri.dirEdges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hvu
  rcases hvu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;>
    simp_all [faceMatch,edgeVec,Prod.mk.injEq]

theorem area_star {u v : Fin n} (huv : (u,v) ∈ dirEdges N.faces)
    {H : Tri n} (hH : H ∈ N.faces) {r s : Fin n} (hr : Corner H r) (hs : Corner H s) :
    -(if H = N.faceOf u v then faceMatch (u,r,s) (N.faceOf u v) else 0) +
      (if H = N.faceOf v u then faceMatch (u,r,s) (N.faceOf v u) else 0) + edgeVec r s (u,v) =
      psi (N.faceOf u v) (N.faceOf v u) H v s - psi (N.faceOf u v) (N.faceOf v u) H v r := by
  have hf := N.faceOf_spec huv
  have hg := N.faceOf_spec (N.dirEdges_symm _ huv)
  have hfg := N.faceOf_ne_swap huv
  by_cases hF : H = N.faceOf u v
  · subst H
    have hh := area_out_edge hf.1 hf.2 hr hs
    simp only [psi,hfg,if_true,if_false,add_zero]
    omega
  by_cases hG : H = N.faceOf v u
  · subst H
    have hh := area_in_edge hg.1 hg.2 hr hs
    simpa only [psi,hfg.symm,if_true,if_false,neg_zero,zero_add] using hh
  · have hzero : edgeVec r s (u,v) = 0 := by
      have huv' : u ≠ v := dart_ne (N.distinct _ hf.1) hf.2
      have hbad (ha : Corner H u) (hb : Corner H v) : False := by
        rcases CW.corner_pair ha hb huv' with h | h
        · exact hF (N.faceOf_eq_of_mem hH h).symm
        · exact hG (N.faceOf_eq_of_mem hH h).symm
      have hno : ¬ (r = u ∧ s = v) ∧ ¬ (r = v ∧ s = u) := by
        constructor
        · rintro ⟨h1,h2⟩
          exact hbad (h1 ▸ hr) (h2 ▸ hs)
        · rintro ⟨h1,h2⟩
          exact hbad (h2 ▸ hs) (h1 ▸ hr)
      simp only [edgeVec,Prod.mk.injEq]
      split_ifs <;> grind
    simp [psi,hF,hG,hzero]

theorem pairCorrection_star {k : ℕ} (hk : 1 ≤ k) {F : Tri n} {P : List (LEnt n)}
    (hp : IsPoly N k F (entries P)) {u v : Fin n} (huv : (u,v) ∈ dirEdges N.faces)
    {p : LEnt n × LEnt n} (hmem : p ∈ cyc P) :
    pairCorrection (N := N) k (N.faceOf u v) u p.1 p.2 -
      pairCorrection (N := N) k (N.faceOf v u) u p.1 p.2 + edgeVec p.1.label p.2.label (u,v) =
      psi (N.faceOf u v) (N.faceOf v u) p.2.ent.2 v p.2.label -
      psi (N.faceOf u v) (N.faceOf v u) p.1.ent.2 v p.1.label := by
  have h1 := fitsL_mem hp.fits _ (fst_mem_of_mem_cyc hmem)
  have h2 := fitsL_mem hp.fits _ (snd_mem_of_mem_cyc hmem)
  have hs := poly_cyc_support hp p hmem
  obtain ⟨hch,hok⟩ := crossV_spec N hk h1.1 h2.1 hs h2.2.1
  have hr : ∀ c ∈ crossV N.faces k p.2.ent.1 p.1.ent.2 p.2.ent.2,
      p.2.label = c.e.1 ∨ p.2.label = c.e.2 := by
    intro c hc
    apply (hok c hc).supp
    rw [mem_crossV_x c hc]
    exact p.2.positive
  have hh := chainCharge_star huv hch hr
  have ht := area_star huv h1.1 h1.2.2 (hs _ p.2.positive).1
  unfold pairCorrection
  omega

theorem labelRow_chain (P : List (LEnt n)) (e : Fin n × Fin n) :
    Net.walkChain (labelRow P) e = cycSum (fun a b => edgeVec a.label b.label e) P := by
  rw [← R239.Track.listChain_ofFn]
  simp only [labelRow,List.ofFn_get,R239.Track.listChain,labels,cycSum_map]
  rfl

/-- The correction converts a label winding into a vertex-level function on every star. -/
theorem correction_star {k : ℕ} (hk : 1 ≤ k) {F : Tri n} {P : List (LEnt n)}
    (hp : IsPoly N k F (entries P)) {u v : Fin n} (huv : (u,v) ∈ dirEdges N.faces) :
    correction (N := N) k P (N.faceOf u v) u - correction (N := N) k P (N.faceOf v u) u =
      -Net.walkChain (labelRow P) (u,v) := by
  rw [labelRow_chain,correction,correction,← cycSum_sub]
  have he : cycSum (fun e e' => pairCorrection (N := N) k (N.faceOf u v) u e e' -
      pairCorrection (N := N) k (N.faceOf v u) u e e') P =
      cycSum (fun e e' =>
        (psi (N.faceOf u v) (N.faceOf v u) e'.ent.2 v e'.label -
          psi (N.faceOf u v) (N.faceOf v u) e.ent.2 v e.label) - edgeVec e.label e'.label (u,v)) P := by
    unfold cycSum
    congr 1
    apply List.map_congr_left
    intro p hp'
    have h := pairCorrection_star hk hp huv hp'
    dsimp only at h ⊢
    omega
  rw [he,cycSum_sub]
  have hz : cycSum (fun e e' =>
      psi (N.faceOf u v) (N.faceOf v u) e'.ent.2 v e'.label -
        psi (N.faceOf u v) (N.faceOf v u) e.ent.2 v e.label) P = 0 := by
    have h := cycSum_telescope (fun e : LEnt n => -psi (N.faceOf u v) (N.faceOf v u) e.ent.2 v e.label) P
    simpa only [neg_sub_neg] using h
  rw [hz,zero_sub]

end Chambers.R240Sol
