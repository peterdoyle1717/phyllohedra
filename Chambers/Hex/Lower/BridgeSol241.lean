import Chambers.Hex.Lower.LMovie240
import Chambers.Hex.Lower.TheoremPSol240

set_option maxHeartbeats 4000000
namespace Chambers.R241Sol
open scoped ENNReal
open Lat R237 R238 R239
variable {n : ℕ} {N : Net n}

def pack (P : List (Lat.LEnt n)) (h : ∀ e ∈ P, 0 < e.1.1 e.2) : List (R240Sol.LEnt n) :=
  P.pmap (fun e he => ⟨e.1,e.2,he⟩) h

@[simp] theorem entries_pack (P : List (Lat.LEnt n)) (h) :
    R240Sol.entries (pack P h) = P.map Prod.fst := by
  induction P with
  | nil => rfl
  | cons e P ih => simpa only [pack,List.pmap_cons,R240Sol.entries,List.map_cons] using congrArg (List.cons e.1) (ih (fun d hd => h d (List.mem_cons_of_mem _ hd)))

@[simp] theorem labels_pack (P : List (Lat.LEnt n)) (h) :
    R240Sol.labels (pack P h) = P.map Prod.snd := by
  induction P with
  | nil => rfl
  | cons e P ih => simpa only [pack,List.pmap_cons,R240Sol.labels,List.map_cons] using congrArg (List.cons e.2) (ih (fun d hd => h d (List.mem_cons_of_mem _ hd)))

@[simp] theorem pack_append (A B : List (Lat.LEnt n)) (h) :
    pack (A ++ B) h = pack A (fun e he => h e (List.mem_append_left _ he)) ++
      pack B (fun e he => h e (List.mem_append_right _ he)) := by
  simp [pack,List.pmap_append]

@[simp] theorem pack_cons (e : Lat.LEnt n) (P : List (Lat.LEnt n)) (h) :
    pack (e :: P) h = ⟨e.1,e.2,h e List.mem_cons_self⟩ :: pack P (fun d hd => h d (List.mem_cons_of_mem _ hd)) := rfl

theorem winding_pack (P : List (Lat.LEnt n)) (h) (Q : Tri n → ℤ)
    (hw : N.IsWinding (Lat.labRow P) Q) : N.IsWinding (R240Sol.labelRow (pack P h)) Q := by
  have heq : ∀ i : Fin (R240Sol.labels (pack P h)).length,
      R240Sol.labelRow (pack P h) i = Lat.labRow P (Fin.cast (by simp) i) := by
    intro i
    simp [R240Sol.labelRow,labels_pack,Lat.labRow,List.get_eq_getElem]
  have heqfun := funext heq
  rw [heqfun]
  exact (R240Sol.winding_cast N (by simp : (R240Sol.labels (pack P h)).length = P.length)
    (Lat.labRow P) Q).mpr hw

def packState {k : ℕ} (a : Lat.LState n) (h : a.Ok N k) : R240Sol.LState N k :=
  ⟨a.1,pack a.2.1 h.label,a.2.2,by simpa using h.poly,winding_pack _ _ _ h.winding⟩

theorem pack_step {k ρ : ℕ} {κ : Option (Fin n)} {a b : Lat.LState n}
    (ha : a.Ok N k) (hb : b.Ok N k) (hs : Lat.LStep N k ρ κ a b) :
    R240Sol.LStep k ρ κ (packState a ha) (packState b hb) := by
  cases hs with
  | rot F e P Q =>
    exact R240Sol.LStep.rot _ _ ⟨e.1,e.2,ha.label e List.mem_cons_self⟩
      (pack P (fun d hd => ha.label d (List.mem_cons_of_mem _ hd))) rfl (by simp [packState,pack]) rfl rfl
  | edge F A B B' C Q Q' u v hface huv hB hQ =>
    have hA : ∀ e ∈ A, 0 < e.1.1 e.2 := fun e he => ha.label e (by simp [he])
    have hBB : ∀ e ∈ B, 0 < e.1.1 e.2 := fun e he => ha.label e (by simp [he])
    have hBB' : ∀ e ∈ B', 0 < e.1.1 e.2 := fun e he => hb.label e (by simp [he])
    have hC : ∀ e ∈ C, 0 < e.1.1 e.2 := fun e he => ha.label e (by simp [he])
    apply R240Sol.LStep.edge (packState _ ha) (packState _ hb) (pack A hA) (pack B hBB) (pack B' hBB') (pack C hC) u v rfl
      (by simp [packState]) (by simp [packState]) (by simpa [packState] using hface) huv _ hQ
    intro e he
    simp only [List.mem_append] at he
    rcases he with he | he
    all_goals
      obtain ⟨d,hd,_,rfl⟩ := List.mem_pmap.mp he
      apply hB d
      simp [hd]
  | vertex F A B B' C Q Q' z hface hB hQ =>
    have hA : ∀ e ∈ A, 0 < e.1.1 e.2 := fun e he => ha.label e (by simp [he])
    have hBB : ∀ e ∈ B, 0 < e.1.1 e.2 := fun e he => ha.label e (by simp [he])
    have hBB' : ∀ e ∈ B', 0 < e.1.1 e.2 := fun e he => hb.label e (by simp [he])
    have hC : ∀ e ∈ C, 0 < e.1.1 e.2 := fun e he => ha.label e (by simp [he])
    apply R240Sol.LStep.vertex (packState _ ha) (packState _ hb) (pack A hA) (pack B hBB) (pack B' hBB') (pack C hC) z rfl
      (by simp [packState]) (by simp [packState]) (by simpa [packState] using hface) _ hQ
    intro e he
    simp only [List.mem_append] at he
    rcases he with he | he
    all_goals
      obtain ⟨d,hd,_,rfl⟩ := List.mem_pmap.mp he
      apply hB d
      simp [hd]


/-- Convert constant labels; a net supplies a label even when the list is empty. -/
theorem const_pack (N : Net n) {P : List (Lat.LEnt n)} (h) (hc : Lat.ConstLab P) :
    ∃ r, ∀ e ∈ pack P h, e.label = r := by
  cases P with
  | nil =>
    obtain ⟨v⟩ := N.connected.nonempty
    exact ⟨v,by simp [pack]⟩
  | cons a P =>
    refine ⟨a.2,?_⟩
    intro e he
    obtain ⟨d,hd,_,rfl⟩ := List.mem_pmap.mp he
    exact hc d hd a List.mem_cons_self

/-- P′ on the interface used by Q′, in the parameter range used by Theorem P. -/
theorem movie_tracks {k ρ : ℕ} (hk : 1 ≤ k) (hρk : ρ < k) (M : Lat.LMovie N k ρ)
    (lam : ℕ → Fin n → ℤ) (ht : M.toPMovie.Track lam) :
    ∀ t (hT : t ≤ M.T), R240Sol.TracksState (packState (M.w t) (M.ok t hT)) (lam t) := by
  intro t
  induction t with
  | zero =>
    intro hT f hf u hu
    change (M.w 0).2.2 f = _
    rw [M.startQ f hf,ht.1]
    have hc := R240Sol.correction_constant_empty
      (packState (M.w 0) (M.ok 0 hT)).poly.closed
      (by simpa [packState] using M.start)
      (const_pack (N := N) _ M.startLab) hf u
    simp only [hc,Pi.zero_apply,sub_self]
  | succ t ih =>
    intro hT
    apply R240Sol.LStep.tracks hk hρk
      (pack_step (M.ok t (by omega)) (M.ok (t+1) hT) (M.step t (by omega)))
      (by simpa [packState,Lat.wordOf,Lat.LState.poly,Lat.LMovie.toPMovie]
        using (ht.2 t (by change t < M.T; omega)).1)
      (ht.2 t (by change t < M.T; omega)).2 (ih (by omega))

theorem theoremP'_hend {k ρ : ℕ} (hk : 1 ≤ k) (hρk : ρ < k) (M : Lat.LMovie N k ρ)
    (lam : ℕ → Fin n → ℤ) (ht : M.toPMovie.Track lam) : ∀ u, lam M.T u = M.sgn := by
  intro u
  obtain ⟨f,hf,hu⟩ := N.exists_face_of_vertex u
  have h := movie_tracks hk hρk M lam ht M.T le_rfl f hf u
    (by simpa [Corner,Tri.verts] using hu)
  have hc := R240Sol.correction_constant_empty
    (packState (M.w M.T) (M.ok M.T le_rfl)).poly.closed
    (by simpa [packState] using M.stop)
    (const_pack (N := N) _ M.stopLab) hf u
  change (M.w M.T).2.2 f = _ at h
  rw [M.stopQ f hf,hc,sub_zero] at h
  exact h.symm

/-- The range actually requested of Q′. -/
def StmtPRange (N : Net n) : Prop :=
  ∀ k ρ, 1 ≤ ρ → 2 * ρ < k → ∀ (M : Lat.LMovie N k ρ) (lam : ℕ → Fin n → ℤ),
    M.toPMovie.Track lam → ∀ u, lam M.T u = M.sgn

theorem stmtPRange (N : Net n) : StmtPRange N := by
  intro k ρ hρ hρk M lam ht
  exact theoremP'_hend (by omega) (by omega) M lam ht

theorem not_le_balLen_of_Q (N : Net n) (h6 : N.SixNet) (hQ : Lat.StmtQ' N)
    (S : HexSweepout N) (m : ℕ) (hm : S.maxLen < m) : ¬ ((m : ℕ∞) ≤ N.balLen) := by
  obtain ⟨k,ρ,hρ,hρk,M,hlen⟩ := hQ S m hm
  apply Lat.theoremP N h6 (by omega) hρ hρk (R240Sol.part3 N k) M.toPMovie hlen
  intro lam ht
  refine ⟨M.sgn,?_,theoremP'_hend (by omega) (by omega) M lam ht⟩
  rcases M.sgn_eq with h | h <;> omega

/-- P′ and Part3 are discharged for the final 6-net inequality; only Q′ remains. -/
theorem balLen_le_hexC_of_Q (N : Net n) (h6 : N.SixNet) (hQ : Lat.StmtQ' N) :
    ((N.balLen : ℕ∞) : ℝ≥0∞) ≤ hexC N := by
  unfold hexC
  refine le_iInf fun S => ?_
  by_contra hlt
  push Not at hlt
  have key : ∀ m : ℕ, S.maxLen < m → (N.balLen : ℕ∞) < m := fun m hm =>
    lt_of_not_ge (not_le_balLen_of_Q N h6 hQ S m hm)
  induction h : N.balLen using ENat.recTopCoe with
  | top =>
    rw [h] at hlt
    obtain ⟨m,hm⟩ := ENNReal.exists_nat_gt (lt_top_iff_ne_top.1 (by simpa using hlt))
    have he := key m hm
    rw [h] at he
    exact absurd he (not_lt.2 le_top)
  | coe b =>
    rw [h] at hlt
    have hb : S.maxLen < (b : ℝ≥0∞) := by simpa using hlt
    have he := key b hb
    rw [h] at he
    exact lt_irrefl _ he

end Chambers.R241Sol
