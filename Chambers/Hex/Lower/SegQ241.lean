import Chambers.Hex.Lower.LMove240
import Chambers.Hex.Lower.Rot240
import Chambers.Hex.Lower.RPoly240
import Chambers.Hex.Lower.Label240

/-!
# Segments and states of the sampled movie (round 241, Opus seat)

A *kit* is a rounding scale `k`, a chain `ch p q` for each pair of points and a face `Ff q` for each point. The real
segment from `p` to `q` is `ch p q` followed by the entry `(q, Ff q)`; the labelled segment rounds it and labels every
entry `top p`. The state at head `h` of a cyclic point sequence `p` is the face `Ff (p h)` and the `M` labelled segments
from `p h` to `p (h + M) = p h`.
-/

namespace Chambers.Q241

open Chambers.Lat Chambers.Ch240 Chambers.Net

variable {n : ℕ}

/-! ## Blocks -/

/-- `blocks f h m = f h ++ f (h+1) ++ ⋯ ++ f (h+m-1)`. -/
def blocks {α : Type*} (f : ℕ → List α) : ℕ → ℕ → List α
  | _, 0 => []
  | h, m + 1 => f h ++ blocks f (h + 1) m

theorem blocks_succ_right {α : Type*} (f : ℕ → List α) : ∀ h m, blocks f h (m + 1) = blocks f h m ++ f (h + m)
  | h, 0 => by simp [blocks]
  | h, m + 1 => by
    rw [blocks, blocks_succ_right f (h + 1) m, blocks, List.append_assoc, show h + 1 + m = h + (m + 1) by omega]

theorem blocks_congr {α : Type*} {f g : ℕ → List α} : ∀ h m, (∀ i, h ≤ i → i < h + m → f i = g i) →
    blocks f h m = blocks g h m
  | _, 0, _ => rfl
  | h, m + 1, H => by
    rw [blocks, blocks, H h le_rfl (by omega), blocks_congr (h + 1) m (fun i h1 h2 => H i (by omega) (by omega))]

theorem mem_blocks {α : Type*} {f : ℕ → List α} {a : α} : ∀ {h m}, a ∈ blocks f h m → ∃ i, h ≤ i ∧ i < h + m ∧ a ∈ f i
  | _, 0, H => by simp [blocks] at H
  | h, m + 1, H => by
    rw [blocks, List.mem_append] at H
    rcases H with H | H
    · exact ⟨h, le_rfl, by omega, H⟩
    · obtain ⟨i, h1, h2, h3⟩ := mem_blocks H
      exact ⟨i, by omega, by omega, h3⟩

theorem map_blocks {α β : Type*} (f : ℕ → List α) (g : α → β) : ∀ h m,
    (blocks f h m).map g = blocks (fun i => (f i).map g) h m
  | _, 0 => rfl
  | h, m + 1 => by rw [blocks, blocks, List.map_append, map_blocks f g (h + 1) m]

theorem length_blocks {α : Type*} (f : ℕ → List α) : ∀ h m, (blocks f h m).length = ∑ i ∈ Finset.range m, (f (h + i)).length
  | _, 0 => rfl
  | h, m + 1 => by
    rw [blocks, List.length_append, length_blocks f (h + 1) m, Finset.sum_range_succ']
    simp only [add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show h + 1 + i = h + (i + 1) by omega]

/-- A sum over a full period does not depend on where it starts. -/
theorem sum_period {M : ℕ} (F : ℕ → ℝ) (hF : ∀ i, F (i + M) = F i) :
    ∀ h, ∑ i ∈ Finset.range M, F (h + i) = ∑ i ∈ Finset.range M, F i
  | 0 => by simp
  | h + 1 => by
    rw [← sum_period F hF h]
    cases M with
    | zero => simp
    | succ M =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun i => F (h + i))]
      have : ∀ i, h + 1 + i = h + (i + 1) := fun i => by omega
      simp only [this, add_zero]
      rw [show h + (M + 1) = h + (M + 1) from rfl, show h + (M + 1) = h + M + 1 by omega]
      have h2 := hF h
      rw [show h + (M + 1) = h + M + 1 by omega] at h2
      rw [h2]

/-! ## Kits -/

/-- A rounding scale, a chain for each pair of points, and a face for each point. -/
structure Kit (n : ℕ) where
  hn : 0 < n
  k : ℕ
  ch : (Fin n → ℝ) → (Fin n → ℝ) → List ((Fin n → ℝ) × Tri n)
  Ff : (Fin n → ℝ) → Tri n

namespace Kit

variable (K : Kit n)

/-- The real segment from `p` to `q`. -/
def rseg (p q : Fin n → ℝ) : List ((Fin n → ℝ) × Tri n) := K.ch p q ++ [(q, K.Ff q)]

/-- The labelled segment from `p` to `q`: rounded, every entry labelled `top p`. -/
noncomputable def lseg (p q : Fin n → ℝ) : List (LEnt n) := (rpoly K.hn K.k (K.rseg p q)).map fun e => (e, top K.hn p)

/-- The real closed chain of a state. -/
def rst (M : ℕ) (p : ℕ → Fin n → ℝ) (h : ℕ) : List ((Fin n → ℝ) × Tri n) :=
  blocks (fun i => K.rseg (p i) (p (i + 1))) h M

/-- The labelled list of a state. -/
noncomputable def lst (M : ℕ) (p : ℕ → Fin n → ℝ) (h : ℕ) : List (LEnt n) :=
  blocks (fun i => K.lseg (p i) (p (i + 1))) h M

/-- The state at head `h`. -/
noncomputable def state (M : ℕ) (p : ℕ → Fin n → ℝ) (h : ℕ) (Q : Tri n → ℤ) : LState n :=
  (K.Ff (p h), K.lst M p h, Q)

theorem lseg_ne_nil (p q : Fin n → ℝ) : K.lseg p q ≠ [] := by
  simp [lseg, rpoly, rseg]

theorem map_fst_lseg (p q : Fin n → ℝ) : (K.lseg p q).map Prod.fst = rpoly K.hn K.k (K.rseg p q) := by
  simp [lseg, List.map_map, Function.comp_def]

theorem map_snd_lseg (p q : Fin n → ℝ) :
    (K.lseg p q).map Prod.snd = List.replicate (K.lseg p q).length (top K.hn p) := by
  simp only [lseg, List.map_map, Function.comp_def, List.map_const', List.length_map]

theorem label_lseg {p q : Fin n → ℝ} {e : LEnt n} (he : e ∈ K.lseg p q) : e.2 = top K.hn p := by
  simp only [lseg, List.mem_map] at he
  obtain ⟨_, _, rfl⟩ := he
  rfl

theorem mem_lseg {p q : Fin n → ℝ} {e : LEnt n} (he : e ∈ K.lseg p q) :
    ∃ e0 ∈ K.rseg p q, e.1 = (rnd K.hn K.k e0.1, e0.2) ∧ e.2 = top K.hn p := by
  simp only [lseg, rpoly, List.mem_map] at he
  obtain ⟨_, ⟨e0, h0, rfl⟩, rfl⟩ := he
  exact ⟨e0, h0, rfl, rfl⟩

theorem lastF_lseg (F : Tri n) (p q : Fin n → ℝ) : lastF F ((K.lseg p q).map Prod.fst) = K.Ff q := by
  rw [map_fst_lseg]
  simp [rpoly, rseg, lastF_append, lastF]

theorem map_fst_lst (M : ℕ) (p : ℕ → Fin n → ℝ) (h : ℕ) :
    (K.lst M p h).map Prod.fst = rpoly K.hn K.k (K.rst M p h) := by
  unfold lst rst rpoly
  rw [map_blocks, map_blocks]
  congr 1
  funext i
  rw [map_fst_lseg]; rfl

/-! ## Good segments -/

variable (N : Net n)

/-- What a segment needs: a chain of points of the surface, the end in its face, `k` large at every point, and every
point within `1/6` of the start. -/
structure SegOK (p q : Fin n → ℝ) : Prop where
  chain : RCh N p (K.ch p q) q
  surf : ∀ e ∈ K.rseg p q, e.1 ∈ N.Surface
  face : K.Ff q ∈ N.faces
  inface : InFace (K.Ff q) q
  large : KLarge K.k (K.rseg p q)
  near : ∀ e ∈ K.rseg p q, hd p e.1 < 1 / 6
  start : p ∈ N.Surface

variable {K N}

theorem SegOK.rch {p q : Fin n → ℝ} (h : K.SegOK N p q) :
    RCh N p (K.rseg p q) q ∧ rlen p (K.rseg p q) q = rlen p (K.ch p q) q := by
  have h1 := RCh.single (N := N) h.face h.inface h.inface
  have h2 := RCh.append h.chain h1.1
  refine ⟨h2.1, ?_⟩
  unfold rseg
  rw [h2.2, h1.2, hd_self, add_zero]

theorem rst_rch (M : ℕ) (p : ℕ → Fin n → ℝ) : ∀ (m h : ℕ), (∀ i, h ≤ i → i < h + m → K.SegOK N (p i) (p (i + 1))) →
    RCh N (p h) (blocks (fun i => K.rseg (p i) (p (i + 1))) h m) (p (h + m)) ∧
      rlen (p h) (blocks (fun i => K.rseg (p i) (p (i + 1))) h m) (p (h + m)) =
        ∑ i ∈ Finset.range m, rlen (p (h + i)) (K.ch (p (h + i)) (p (h + i + 1))) (p (h + i + 1))
  | 0, h, _ => by simp [blocks, RCh, rlen]
  | m + 1, h, H => by
    have hs := (H h le_rfl (by omega)).rch
    have ih := rst_rch M p m (h + 1) (fun i h1 h2 => H i (by omega) (by omega))
    rw [show h + 1 + m = h + (m + 1) by omega] at ih
    have ha := RCh.append hs.1 ih.1
    refine ⟨ha.1, ?_⟩
    rw [blocks, ha.2, hs.2, ih.2, Finset.sum_range_succ' _ m]
    simp only [add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show h + 1 + i = h + (i + 1) by omega]

theorem rst_surf {M : ℕ} {p : ℕ → Fin n → ℝ} {h : ℕ} (H : ∀ i, h ≤ i → i < h + M → K.SegOK N (p i) (p (i + 1))) :
    ∀ e ∈ K.rst M p h, e.1 ∈ N.Surface := by
  intro e he
  obtain ⟨i, h1, h2, h3⟩ := mem_blocks he
  exact (H i h1 h2).surf e h3

theorem rst_large {M : ℕ} {p : ℕ → Fin n → ℝ} {h : ℕ} (H : ∀ i, h ≤ i → i < h + M → K.SegOK N (p i) (p (i + 1))) :
    KLarge K.k (K.rst M p h) := by
  intro e he
  obtain ⟨i, h1, h2, h3⟩ := mem_blocks he
  exact (H i h1 h2).large e h3

theorem rst_ne_nil {M : ℕ} (hM : 0 < M) (p : ℕ → Fin n → ℝ) (h : ℕ) : K.rst M p h ≠ [] := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  simp [rst, blocks, rseg]

theorem rst_getLast {M : ℕ} (hM : 0 < M) (p : ℕ → Fin n → ℝ) (h : ℕ) :
    ((K.rst M p h).getLast (K.rst_ne_nil hM p h)).2 = K.Ff (p (h + M)) := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have : K.rst (m + 1) p h = (K.rst m p h ++ K.ch (p (h + m)) (p (h + m + 1))) ++ [(p (h + m + 1), K.Ff (p (h + m + 1)))] := by
    unfold rst; rw [blocks_succ_right]; simp [rseg]
  simp only [this, List.getLast_append_singleton]
  rw [show h + m + 1 = h + (m + 1) by omega]

/-- **A state is a polygon.** -/
theorem isPoly_state {M : ℕ} (hM : 0 < M) {p : ℕ → Fin n → ℝ} {h : ℕ} (hp : p (h + M) = p h)
    (H : ∀ i, h ≤ i → i < h + M → K.SegOK N (p i) (p (i + 1))) :
    IsPoly N K.k (K.Ff (p h)) ((K.lst M p h).map Prod.fst) := by
  rw [map_fst_lst]
  have hr := (rst_rch M p M h H).1
  rw [hp] at hr
  change RCh N (p h) (K.rst M p h) (p h) at hr
  have hl := K.rst_getLast hM p h
  rw [hp] at hl
  have key : ∀ (R : List ((Fin n → ℝ) × Tri n)) (hR : R ≠ []), RCh N (p h) R (p h) →
      (∀ e ∈ R, e.1 ∈ N.Surface) → KLarge K.k R → (R.getLast hR).2 = K.Ff (p h) →
      IsPoly N K.k (K.Ff (p h)) (rpoly K.hn K.k R) := by
    intro R hR
    obtain ⟨e, L, rfl⟩ := List.exists_cons_of_ne_nil hR
    intro hr hs hk hl
    have := isPoly_rpoly K.hn K.k hr hs hk
    rwa [hl] at this
  exact key _ _ hr (rst_surf H) (rst_large H) hl

/-- **Every label is positive at its rounded point.** -/
theorem label_state {M : ℕ} {p : ℕ → Fin n → ℝ} {h : ℕ}
    (H : ∀ i, h ≤ i → i < h + M → K.SegOK N (p i) (p (i + 1))) :
    ∀ e ∈ K.lst M p h, 0 < e.1.1 e.2 := by
  intro e he
  obtain ⟨i, h1, h2, h3⟩ := mem_blocks he
  obtain ⟨e0, h0, he1, he2⟩ := K.mem_lseg h3
  have hS := H i h1 h2
  rw [he1, he2]
  have hy := hS.surf e0 h0
  have hpos := top_pos_near K.hn hS.start (hS.near e0 h0)
  exact (rnd_pos_iff K.hn K.k (fun v => hy.1 v) hy.2.1 (fun v hv => hS.large e0 h0 v hv) _).2 hpos

/-- **The length of a state.** -/
theorem lenP_state {M : ℕ} (hM : 0 < M) {p : ℕ → Fin n → ℝ} {h : ℕ} (hp : p (h + M) = p h)
    (H : ∀ i, h ≤ i → i < h + M → K.SegOK N (p i) (p (i + 1))) :
    (lenP ((K.lst M p h).map Prod.fst) : ℝ) ≤
      2 * K.k * ∑ i ∈ Finset.range M, rlen (p (h + i)) (K.ch (p (h + i)) (p (h + i + 1))) (p (h + i + 1)) +
        4 * n * (K.rst M p h).length := by
  rw [map_fst_lst]
  have hr := rst_rch M p M h H
  rw [hp] at hr
  obtain ⟨e, L, hL⟩ := List.exists_cons_of_ne_nil (K.rst_ne_nil hM p h)
  unfold rst at hL
  rw [hL] at hr
  have := lenP_rpoly_le K.hn K.k hr.1 (by rw [← hL]; exact rst_surf H)
  rw [hr.2] at this
  unfold rst; rw [hL]; exact this

/-! ## Rotation -/

theorem lst_split {M : ℕ} (p : ℕ → Fin n → ℝ) (h : ℕ) :
    K.lst (M + 1) p h = K.lseg (p h) (p (h + 1)) ++ blocks (fun i => K.lseg (p i) (p (i + 1))) (h + 1) M := rfl

theorem lst_rot {M : ℕ} {p : ℕ → Fin n → ℝ} {h : ℕ} (hp : p (h + 1 + M) = p h) (hp1 : p (h + 1 + M + 1) = p (h + 1)) :
    blocks (fun i => K.lseg (p i) (p (i + 1))) (h + 1) M ++ K.lseg (p h) (p (h + 1)) = K.lst (M + 1) p (h + 1) := by
  unfold lst
  rw [blocks_succ_right, hp1, hp]

/-- **Rotating a state by one segment.** -/
theorem rot_state {k ρ : ℕ} {Good : LState n → Prop}
    (hG : ∀ F e P Q, Good (F, e :: P, Q) → Good (e.1.2, P ++ [e], Q)) {M : ℕ} {p : ℕ → Fin n → ℝ} {h : ℕ}
    (hp : p (h + 1 + M) = p h) (hp1 : p (h + 1 + M + 1) = p (h + 1)) (Q : Tri n → ℤ)
    (hg : Good (K.state (M + 1) p h Q)) :
    Relation.ReflTransGen (GStep N k ρ Good) (K.state (M + 1) p h Q) (K.state (M + 1) p (h + 1) Q) := by
  have := rot_block (N := N) (k := k) (ρ := ρ) hG Q (K.lseg (p h) (p (h + 1)))
    (blocks (fun i => K.lseg (p i) (p (i + 1))) (h + 1) M) (K.Ff (p h)) hg
  rw [lastF_lseg, lst_rot hp hp1] at this
  exact this

/-! ## Constant states -/

theorem wordP_const (fs : List (Tri n)) (k : ℕ) (F : Tri n) : ∀ P : List (PEnt n), (∀ e ∈ P, e.2 = F) →
    wordP fs k F P = []
  | [], _ => by simp [wordP, prevs]
  | e :: P, H => by
    rw [wordP_cons, H e List.mem_cons_self, wordP_const fs k F P (fun e' he' => H e' (List.mem_cons_of_mem _ he'))]
    simp [crossV]

theorem lst_const {M : ℕ} {p : ℕ → Fin n → ℝ} {h : ℕ} {x : Fin n → ℝ} (hx : ∀ i, p i = x)
    (hch : K.ch x x = [(x, K.Ff x)]) : ∀ e ∈ K.lst M p h, e = ((rnd K.hn K.k x, K.Ff x), top K.hn x) := by
  intro e he
  obtain ⟨i, -, -, h3⟩ := mem_blocks he
  rw [hx, hx] at h3
  simp only [lseg, rseg, hch, rpoly, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at h3
  rcases h3 with h3 | h3 <;> exact h3

theorem word_const {M : ℕ} {p : ℕ → Fin n → ℝ} {h : ℕ} {x : Fin n → ℝ} (hx : ∀ i, p i = x)
    (hch : K.ch x x = [(x, K.Ff x)]) : wordP N.faces K.k (K.Ff (p h)) ((K.lst M p h).map Prod.fst) = [] := by
  apply wordP_const
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  rw [K.lst_const hx hch e' he', hx]

theorem constLab_const {M : ℕ} {p : ℕ → Fin n → ℝ} {h : ℕ} {x : Fin n → ℝ} (hx : ∀ i, p i = x)
    (hch : K.ch x x = [(x, K.Ff x)]) : ConstLab (K.lst M p h) := by
  intro e he e' he'
  rw [K.lst_const hx hch e he, K.lst_const hx hch e' he']

theorem cycSum_const {α : Type*} (d : α → α → ℤ) (y : α) (hd : d y y = 0) (l : List α) (hl : ∀ a ∈ l, a = y) :
    cycSum d l = 0 := by
  unfold cycSum
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
  have h1 : q.1 ∈ l := by rw [← map_fst_cyc l]; exact List.mem_map_of_mem hq
  have h2 : q.2 ∈ l := by
    have : q.2 ∈ l.rotate 1 := by rw [← map_snd_cyc l]; exact List.mem_map_of_mem hq
    exact (List.mem_rotate).1 this
  rw [hl _ h1, hl _ h2, hd]

theorem winding_const {M : ℕ} {p : ℕ → Fin n → ℝ} {h : ℕ} {x : Fin n → ℝ} (hx : ∀ i, p i = x)
    (hch : K.ch x x = [(x, K.Ff x)]) : N.IsWinding (labRow (K.lst M p h)) 0 := by
  intro e
  rw [walkChain_labRow]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  symm
  apply cycSum_const _ (top K.hn x) (by simp [edgeVec])
  intro a ha
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 ha
  rw [K.lst_const hx hch e' he']

end Kit

end Chambers.Q241
