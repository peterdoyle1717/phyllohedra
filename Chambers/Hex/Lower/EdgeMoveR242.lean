import Chambers.Hex.Lower.UniqR242
import Chambers.Hex.Lower.Move239

/-!
# 397(b) part 5, the EDGE MOVE and the rotation step: the rings agree (round 242, Opus seat)

A stretch whose crossings are all of one edge `uv` reduces, in any context, to nothing (same first and last face)
or to the one crossing of `uv` out of the first face; so the words of the two polygons of an edge move have a common
reduct as words of directed edges, and by part 3 their rings agree up to rotation (`edge_move_rings`). The same for
the rotation step of an LMovie (`rot_rings`).
-/

namespace Chambers.R242O

open Lat

variable {n : ℕ}

theorem ared_mid {α : Type*} {inv : α → α} (A C : List α) (a : α) : ARed inv (A ++ a :: inv a :: C) (A ++ C) := by
  refine ARed.rot_head A.length ?_
  rw [List.rotate_append_length_eq]
  refine .head (AStep.cancel a (C ++ A)) ?_
  refine ARed.rot_head C.length ?_
  rw [List.rotate_append_length_eq]; exact .refl

/-- Words with a common reduct as words of directed edges have rings that agree up to rotation. -/
theorem rings_agree_e {l l' R R' : List (Cross n)} {E : List (Fin n × Fin n)}
    (hl : ∀ c ∈ l, c.e.1 ≠ c.e.2) (hl' : ∀ c ∈ l', c.e.1 ≠ c.e.2)
    (hE : ARed Prod.swap (l.map Cross.e) E) (hE' : ARed Prod.swap (l'.map Cross.e) E)
    (h : IsRing l R) (h' : IsRing l' R') : ∃ j, R'.map Cross.e = (R.map Cross.e).rotate j := by
  have fp : ∀ (L : List (Cross n)), (∀ c ∈ L, c.e.1 ≠ c.e.2) → ∀ x ∈ L.map Cross.e, Prod.swap x ≠ x := by
    intro L hL x hx heq
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    exact hL c hc (congrArg Prod.fst heq).symm
  obtain ⟨R3, h3, hR3⟩ := exists_acyc E (fun x hx => fp l hl x (hE.mem x hx))
  obtain ⟨j1, hj1⟩ := acyc_unique (fun a => Prod.swap_swap a) _ (fp l hl) _ _ (red_map_e h.1) (acyc_map_e h.2)
    (hE.trans h3) hR3
  obtain ⟨j2, hj2⟩ := acyc_unique (fun a => Prod.swap_swap a) _ (fp l' hl') _ _ (hE'.trans h3) hR3
    (red_map_e h'.1) (acyc_map_e h'.2)
  exact ⟨j1 + j2, by rw [hj2, hj1, List.rotate_rotate]⟩

/-- What a stretch of crossings of `uv` from `G` to `H` reduces to. -/
def stretchRed (G H : Tri n) (u v : Fin n) : List (Fin n × Fin n) :=
  if G = H then [] else if (u, v) ∈ G.dirEdges then [(u, v)] else [(v, u)]

theorem stretchRed_eq {N : Net n} {G H : Tri n} (hG : G ∈ N.faces) (hGH : G ≠ H) {u v : Fin n}
    {d : Fin n × Fin n} (hd : d = (u, v) ∨ d = (v, u)) (hdG : d ∈ G.dirEdges) : stretchRed G H u v = [d] := by
  unfold stretchRed
  rw [if_neg hGH]
  rcases hd with rfl | rfl
  · rw [if_pos hdG]
  · rw [if_neg (by simpa using not_both (N.distinct G hG) hdG)]

theorem chain_uv_red (N : Net n) {u v : Fin n} {G H : Tri n} {S : List (Cross n)} (h : Chain N G S H)
    (hS : ∀ c ∈ S, c.e = (u, v) ∨ c.e = (v, u)) :
    (∀ A C, ARed Prod.swap (A ++ S.map Cross.e ++ C) (A ++ stretchRed G H u v ++ C)) ∧
      (G = H ∨ ∃ d, (d = (u, v) ∨ d = (v, u)) ∧ d ∈ G.dirEdges ∧ H ∈ N.faces ∧ d.swap ∈ H.dirEdges) := by
  induction h with
  | nil F => exact ⟨fun A C => by simp [stretchRed]; exact .refl, Or.inl rfl⟩
  | cons F G' H c L hF hc hG hc' hL ih =>
    have hce := hS c List.mem_cons_self
    obtain ⟨ihR, ihF⟩ := ih (fun c' hc'' => hS c' (List.mem_cons_of_mem _ hc''))
    have hFG : F ≠ G' := by
      rintro rfl; exact not_both (N.distinct F hF) hc hc'
    have hsw : c.e.swap = (u, v) ∨ c.e.swap = (v, u) := by
      rcases hce with h | h <;> rw [h] <;> simp
    rcases ihF with rfl | ⟨d, hd, hdG, hH, hdH⟩
    · refine ⟨fun A C => ?_, Or.inr ⟨c.e, hce, hc, hG, hc'⟩⟩
      rw [stretchRed_eq hF hFG hce hc]
      have := ihR (A ++ [c.e]) C
      simp only [stretchRed, if_true, List.append_nil] at this
      simpa using this
    · have hdc : d = c.e.swap := by
        rcases hd with rfl | rfl <;> rcases hsw with h | h
        · exact h.symm
        · exfalso
          have : (v, u) ∈ G'.dirEdges := h ▸ hc'
          exact not_both (N.distinct G' hG) hdG (by simpa using this)
        · exfalso
          have : (u, v) ∈ G'.dirEdges := h ▸ hc'
          exact not_both (N.distinct G' hG) hdG (by simpa using this)
        · exact h.symm
      subst hdc
      have hFH : F = H := N.face_unique hF hH hc (by simpa using hdH)
      subst hFH
      have hGH : G' ≠ F := by rintro rfl; exact not_both (N.distinct G' hG) hdG (by simpa using hdH)
      refine ⟨fun A C => ?_, Or.inl rfl⟩
      have h1 := ihR (A ++ [c.e]) C
      rw [stretchRed_eq hG hGH hsw hdG] at h1
      simp only [stretchRed, if_true, List.append_nil]
      have h2 : ARed Prod.swap (A ++ [c.e] ++ [c.e.swap] ++ C) (A ++ C) := by
        simpa using ared_mid (inv := Prod.swap) A C c.e
      simpa using h1.trans h2

/-- **Part 5, the edge move.** The rings of the two polygons agree, as words of directed edges, up to rotation. -/
theorem edge_move_rings (N : Net n) {k : ℕ} (hk : 1 ≤ k) {F : Tri n} {A B B' C : List (PEnt n)}
    (hP : IsPoly N k F (A ++ B ++ C)) (hP' : IsPoly N k F (A ++ B' ++ C))
    (hface : lastF (lastF F A) B = lastF (lastF F A) B') {u v : Fin n} (huv : u ≠ v)
    (hB : ∀ e ∈ B ++ B', 0 < e.1 u ∧ 0 < e.1 v) {R R' : List (Cross n)}
    (hR : IsRing (wordP N.faces k F (A ++ B ++ C)) R) (hR' : IsRing (wordP N.faces k F (A ++ B' ++ C)) R') :
    ∃ j, R'.map Cross.e = (R.map Cross.e).rotate j := by
  obtain ⟨-, hc, hok⟩ := stretch_chain N hk hP
  obtain ⟨-, hc', hok'⟩ := stretch_chain N hk hP'
  rw [← hface] at hc'
  have edge : ∀ M : List (PEnt n), (∀ e ∈ M, 0 < e.1 u ∧ 0 < e.1 v) → ∀ G,
      (∀ c ∈ wordP N.faces k G M, c.OK N k) → ∀ c ∈ wordP N.faces k G M, c.e = (u, v) ∨ c.e = (v, u) := by
    intro M hM G hOK c hc
    obtain ⟨e, he, hx⟩ := mem_wordP_x hc
    have ok := hOK c hc
    have hu := ok.supp u (by rw [hx]; exact (hM e he).1)
    have hv := ok.supp v (by rw [hx]; exact (hM e he).2)
    have hne := ok.ne
    rcases c with ⟨⟨a, b⟩, x⟩
    simp only [Prod.mk.injEq] at hu hv hne ⊢
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all
  have r1 := (chain_uv_red N hc (edge B (fun e he => hB e (List.mem_append_left _ he)) _ hok)).1
  have r2 := (chain_uv_red N hc' (edge B' (fun e he => hB e (List.mem_append_right _ he)) _ hok')).1
  have hne : ∀ (P : List (PEnt n)), IsPoly N k F P → ∀ c ∈ wordP N.faces k F P, c.e.1 ≠ c.e.2 :=
    fun P hP c hc => (wordP_OK N hk hP c hc).ne
  refine rings_agree_e (E := (wordP N.faces k F A).map Cross.e ++
    stretchRed (lastF F A) (lastF (lastF F A) B) u v ++
    (wordP N.faces k (lastF (lastF F A) B) C).map Cross.e) (hne _ hP) (hne _ hP') ?_ ?_ hR hR'
  · rw [wordP_stretch, List.map_append, List.map_append]
    exact r1 _ _
  · rw [wordP_stretch, List.map_append, List.map_append, ← hface]
    exact r2 _ _

/-- **Part 5, the rotation step.** -/
theorem rot_rings (N : Net n) {k : ℕ} (hk : 1 ≤ k) {F : Tri n} (e : PEnt n) (P : List (PEnt n))
    (hP : IsPoly N k F (e :: P)) {R R' : List (Cross n)} (hR : IsRing (wordP N.faces k F (e :: P)) R)
    (hR' : IsRing (wordP N.faces k e.2 (P ++ [e])) R') : ∃ j, R'.map Cross.e = (R.map Cross.e).rotate j :=
  ring_unique (fun c hc => (wordP_OK N hk hP c hc).ne) hR
    ⟨(red_wordP_rot N.faces k F e P (by simpa [lastF] using hP.closed)).trans hR'.1, hR'.2⟩

end Chambers.R242O
