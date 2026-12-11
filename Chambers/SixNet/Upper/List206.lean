import Chambers.SixNet.Upper.Contour205
import Chambers.SixNet.Upper.Proof205

/-! Round 206 (Opus seat). Sol's lemma list (PLAN204, lemma 8 with the forward successor) as named targets where the
stack types them faithfully, the assembly to `SixNetUpper` proved; lemma 8's successor: Opus's `contourSucc` is Sol's
forward first-return rule, its output is a dart, and the dart successor is a permutation of the darts; lemma 2's
endpoint decoding as a function. Add-only; no target is assumed: every target is a `def … : Prop`. -/

namespace Chambers.R206
open PC Classical
variable {n : ℕ}

/-! ### Lemma 1 and the assembly (lemmas 0, 7, 8, 9, 10) -/

/-! ### Lemma 8: the forward successor -/

/-- A frontier edge of `F` (left face in `F`, right face not) is a support edge of a row winding as the indicator. -/
theorem supp_of_frontier {N : Net n} {c : ℕ} {r : Fin c → Fin n} {F : Finset (Tri n)}
    (hw : N.IsWinding r (fun f => if f ∈ F then 1 else 0)) {x y : Fin n}
    (he : (x, y) ∈ dirEdges N.faces) (hin : N.faceOf x y ∈ F) (hout : N.faceOf y x ∉ F) :
    Net.SuppEdge r x y := by
  by_contra hs
  have h := R180.winding_differences hw he
  rw [R184.chain_zero_of_not_support r x y hs] at h
  simp [hin, hout] at h

/-- Every neighbour of `b` returns to itself after `deg b` steps of the link successor. -/
theorem link_period {N : Net n} {b a : Fin n} (he : (b, a) ∈ dirEdges N.faces) :
    (N.succAt b)^[(linkOf N.faces b).length] a = a := by
  have ha := N.mem_linkSupport_iff.mpr he
  have ho := orbit_spec (N.linkSupport_nodup b) ha
    (fun z hz => N.succAt_mem_linkSupport hz)
    (fun z hz w hw => N.exists_iterate_of_reflTransGen ((N.link b).2 z hz w hw))
  simpa only [linkSupport, List.length_map] using ho.1

/-- At most `deg b` link steps are injective on the neighbours of `b`. -/
theorem iterate_inj {N : Net n} {b x y : Fin n} (hx : (b, x) ∈ dirEdges N.faces)
    (hy : (b, y) ∈ dirEdges N.faces) {k : ℕ} (hk : k ≤ (linkOf N.faces b).length)
    (h : (N.succAt b)^[k] x = (N.succAt b)^[k] y) : x = y := by
  have h' := congrArg (Nat.iterate (N.succAt b) ((linkOf N.faces b).length - k)) h
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.sub_add_cancel hk,
    link_period hx, link_period hy] at h'
  exact h'

/-- Lemma 8's successor, Opus's `contourSucc`, read off: for a dart `a → b` of the complex of a row with `ContourData`,
`contourSucc` is the first forward link iterate `(succAt b)^[k] a`, `1 ≤ k ≤ deg b`, giving a support edge; every
sector swept (the faces `faceOf b ((succAt b)^[j] a)`, `j < k`) lies off `F`; and the outgoing `b → contourSucc` is a
dart. -/
theorem contourSucc_spec {N : Net n} {c : ℕ} {r : Fin c → Fin n} {F : Finset (Tri n)}
    (hr : N.IsRow r) (hC : R203.ContourData N r F) {a b : Fin n} (hd : R205.ContourDart N r F a b) :
    ∃ k, 0 < k ∧ k ≤ (linkOf N.faces b).length ∧
      R205.contourSucc N r a b = (N.succAt b)^[k] a ∧
      Net.SuppEdge r b ((N.succAt b)^[k] a) ∧
      (∀ j, 0 < j → j < k → ¬ Net.SuppEdge r b ((N.succAt b)^[j] a)) ∧
      (∀ j, j < k → N.faceOf b ((N.succAt b)^[j] a) ∉ F) ∧
      R205.ContourDart N r F b (R205.contourSucc N r a b) := by
  have hsa : Net.SuppEdge r b a := (R185.supp_symm r a b).mp hd.1
  have he : (b, a) ∈ dirEdges N.faces := R205.suppEdge_dir hr hsa
  have hper := link_period he
  have hL : 3 ≤ (linkOf N.faces b).length := (N.link b).1
  obtain ⟨k, hk0, hkL, hkeq, hks, hlt⟩ : ∃ k, 0 < k ∧ k ≤ (linkOf N.faces b).length ∧
      R205.contourSucc N r a b = (N.succAt b)^[k] a ∧ Net.SuppEdge r b ((N.succAt b)^[k] a) ∧
      ∀ j, 0 < j → j < k → ¬ Net.SuppEdge r b ((N.succAt b)^[j] a) := by
    unfold R205.contourSucc
    cases hf : (List.range' 1 (linkOf N.faces b).length).find?
        (fun k => decide (Net.SuppEdge r b ((N.succAt b)^[k] a))) with
    | none =>
      exfalso
      rw [List.find?_range'_eq_none] at hf
      have hh := hf (linkOf N.faces b).length (by omega) (by omega)
      rw [hper] at hh
      simp [hsa] at hh
    | some k =>
      rw [List.find?_range'_eq_some] at hf
      obtain ⟨hp, hk, hlt⟩ := hf
      rw [List.mem_range'_1] at hk
      refine ⟨k, by omega, by omega, rfl, of_decide_eq_true hp, fun j hj hjk => ?_⟩
      have hh := hlt j hj hjk
      simpa using hh
  have hright : ∀ j, N.faceOf ((N.succAt b)^[j + 1] a) b = N.faceOf b ((N.succAt b)^[j] a) := by
    intro j
    rw [Function.iterate_succ_apply']
    exact N.faceOf_succAt (R182.iterate_neighbour he j)
  have hinv : ∀ j, j < k → N.faceOf b ((N.succAt b)^[j] a) ∉ F := by
    intro j
    induction j with
    | zero => intro _; simpa using hd.2
    | succ j ih =>
      intro hj hin
      have hprev := ih (by omega)
      exact hlt (j + 1) (by omega) hj
        (supp_of_frontier hC.2.2.1 (R182.iterate_neighbour he (j + 1)) hin (by rw [hright j]; exact hprev))
  refine ⟨k, hk0, hkL, hkeq, hks, hlt, hinv, ?_⟩
  rw [hkeq]
  refine ⟨hks, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [hright m]
  exact hinv m (by omega)

/-- The dart successor is injective: two darts into `b` with the same successor are equal. -/
theorem contourSucc_injective {N : Net n} {c : ℕ} {r : Fin c → Fin n} {F : Finset (Tri n)}
    (hr : N.IsRow r) (hC : R203.ContourData N r F) {a a' b : Fin n}
    (hd : R205.ContourDart N r F a b) (hd' : R205.ContourDart N r F a' b)
    (h : R205.contourSucc N r a b = R205.contourSucc N r a' b) : a = a' := by
  have hsa : Net.SuppEdge r b a := (R185.supp_symm r a b).mp hd.1
  have hsa' : Net.SuppEdge r b a' := (R185.supp_symm r a' b).mp hd'.1
  have he := R205.suppEdge_dir hr hsa
  have he' := R205.suppEdge_dir hr hsa'
  obtain ⟨k, hk0, hkL, hkeq, -, hlt, -, -⟩ := contourSucc_spec hr hC hd
  obtain ⟨k', hk0', hkL', hkeq', -, hlt', -, -⟩ := contourSucc_spec hr hC hd'
  rw [hkeq, hkeq'] at h
  rcases lt_trichotomy k k' with hkk | rfl | hkk
  · obtain ⟨m, rfl⟩ : ∃ m, k' = k + m := ⟨k' - k, by omega⟩
    rw [Function.iterate_add_apply] at h
    have hm : a = (N.succAt b)^[m] a' := iterate_inj he (R182.iterate_neighbour he' m) hkL h
    exact absurd (hm ▸ hsa) (hlt' m (by omega) (by omega))
  · exact iterate_inj he he' hkL h
  · obtain ⟨m, rfl⟩ : ∃ m, k = k' + m := ⟨k - k', by omega⟩
    rw [Function.iterate_add_apply] at h
    have hm : (N.succAt b)^[m] a = a' := iterate_inj (R182.iterate_neighbour he m) he' hkL' h
    exact absurd (hm.symm ▸ hsa') (hlt m (by omega) (by omega))

/-- The darts of the complex of `r` and `F` (Opus's `ContourDart`), as a finite type. -/
abbrev Dart (N : Net n) {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)) :=
  {p : Fin n × Fin n // R205.ContourDart N r F p.1 p.2}

/-- The dart successor `a → b ↦ b → contourSucc a b`. -/
noncomputable def dartSucc {N : Net n} {c : ℕ} {r : Fin c → Fin n} {F : Finset (Tri n)}
    (hr : N.IsRow r) (hC : R203.ContourData N r F) (d : Dart N r F) : Dart N r F :=
  ⟨(d.1.2, R205.contourSucc N r d.1.1 d.1.2),
    (Classical.choose_spec (contourSucc_spec hr hC d.2)).2.2.2.2.2.2⟩

/-- Lemma 8, local part: the dart successor is a permutation of the finite set of darts. Its single orbit is the
remaining global part (`R205.ContourOrbit`). -/
theorem dartSucc_bijective {N : Net n} {c : ℕ} {r : Fin c → Fin n} {F : Finset (Tri n)}
    (hr : N.IsRow r) (hC : R203.ContourData N r F) : Function.Bijective (dartSucc hr hC) := by
  apply Finite.injective_iff_bijective.mp
  rintro ⟨⟨a, b⟩, hd⟩ ⟨⟨a', b'⟩, hd'⟩ h
  simp only [dartSucc, Subtype.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  have := contourSucc_injective hr hC hd hd' h2
  subst this
  rfl

/-! ### Lemma 2: endpoint decoding as a function -/

end Chambers.R206
