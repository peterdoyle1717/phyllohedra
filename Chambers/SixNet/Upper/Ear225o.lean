import Chambers.SixNet.Upper.Delete225o
import Chambers.SixNet.Upper.Occupied225o

/-! Round 225 (Opus seat). The ear's residual state: `R224o.EarResidual`. Add-only.

Notation: slot `c = next i` is fixed with `k c = 1`, `v = s c`, `b = s (next c)`, `a = s i = succ_v b`; the
removed face is `e = (v, b, a)`; `j = σ⁻¹ (next c)`. Slot `c` is deleted (`skipEmb c` lists the others); slot `i`
now runs `a → b` and loses its first corner, slot `j` loses its last. Every new corner `(y, u)` is the old corner
`(ε y, u + sh y)` with `sh = 1` at `i` and `0` elsewhere. (3'): `k i = 1 ↔ k j = 1`, and then `prev (σ i) = j`
(from (2b), (2d) and the old (3')). (5): the sizes drop by `6`, the cycles by one (`numCycles_restrict`). -/

namespace Chambers.R225o
open PC Classical R223o R224o
variable {n : ℕ} {N : Net n}

theorem ear_basic {d : ℕ} {s : Fin d → Fin n} {G : Finset (Tri n)} {σ : Equiv.Perm (Fin d)} {k : Fin d → ℕ}
    (h : SectorState N s G σ k) (i c : Fin d) (hic : next i = c) (hc : σ c = c) (hk : k c = 1) :
    N.succAt (s c) (s (next c)) = s i ∧ s i ≠ s (next c) ∧ i ≠ c ∧ next c ≠ i ∧ next c ≠ c := by
  obtain ⟨hrow, hmov, -, -, hend, -, -, -, -, -, -, -, -⟩ := h
  have hvb := dart_mem hrow hmov c
  have h1 : N.succAt (s c) (s (next c)) = s i := by
    have := hend c i (by rw [hic, hc]); rwa [hk, Function.iterate_one] at this
  have hdv := deg_ge_three (N := N) (s c)
  have hab : s i ≠ s (next c) := fun e =>
    iter_ne_self hvb (t := 1) (by omega) (by omega) (by rw [Function.iterate_one, h1]; exact e)
  have hic' : i ≠ c := by intro e; rw [e] at hic; exact hmov c (by rw [hic])
  exact ⟨h1, hab, hic', fun e => hab (by rw [e]), fun e => hmov c (by rw [e])⟩

/-- PROVED: the ear's residual state on the other slots. -/
theorem ear_state {d' : ℕ} {s : Fin (d' + 1) → Fin n} {G : Finset (Tri n)} {σ : Equiv.Perm (Fin (d' + 1))}
    {k : Fin (d' + 1) → ℕ} (h : SectorState N s G σ k) (i c : Fin (d' + 1)) (hic : next i = c) (hc : σ c = c)
    (hk : k c = 1) :
    SectorState N (s ∘ skipEmb c) (G.erase (N.faceOf (s c) (s (next c)))) (restrictPerm σ hc)
      (fun y => if skipEmb c y = i then k i - 1 else if skipEmb c y = σ.symm (next c) then
        k (σ.symm (next c)) - 1 else k (skipEmb c y)) := by
  obtain ⟨h1, hab, hic', hnci, hncc⟩ := ear_basic h i c hic hc hk
  have hwind' : N.IsWinding (s ∘ skipEmb c)
      (fun t => if t ∈ G.erase (N.faceOf (s c) (s (next c))) then 1 else 0) := by
    obtain ⟨hrow, hmov, -, -, -, hsec, -, -, -, -, hwind, -, -⟩ := h
    subst hic
    have hg : N.faceOf (s (next i)) (s (next (next i))) ∈ G := by
      have := hsec (next i) 0 (by omega); simpa using this
    obtain ⟨-, -, hS, -, -⟩ :=
      R191.ear_peel_exact_one s i hrow (next_next_ne hmov i) (dart_mem hrow hmov _) h1 G hwind hg
    have hfun : s ∘ skipEmb (next i) = Function.update s (next i) (s (next (next i))) ∘ skipEmb (next i) := by
      funext y; simp [Function.update_of_ne (skipEmb_ne (next i) y)]
    intro e
    rw [hfun, walkChain_skip _ _ (by simp [Function.update_of_ne hncc])]
    exact hS e
  have hbdj := R224.state_bound h (σ.symm (next c))
  have hbdi := R224.state_bound h i
  obtain ⟨hrow, hmov, hGf, hσs, hend, hsec, huniq, hcov, hplan, hinv, hwind, h4, h5⟩ := h
  have hvb := dart_mem hrow hmov c
  have hdv := deg_ge_three (N := N) (s c)
  have hba_d : (s (next c), s i) ∈ dirEdges N.faces := by rw [← h1]; exact dart_rot2 hvb
  have hav_d : (s i, s c) ∈ dirEdges N.faces := by rw [← h1]; exact dart_rot3 hvb
  have heG : N.faceOf (s c) (s (next c)) ∈ G := by have := hsec c 0 (by omega); simpa using this
  set e := N.faceOf (s c) (s (next c)) with hedef
  set j := σ.symm (next c) with hj
  have hninj : ∀ x y : Fin (d' + 1), next x = next y → x = y := fun x y e => SixNetLower.next_injective e
  have hσj : σ j = next c := by simp [hj]
  have hjc : j ≠ c := by intro e; rw [e, hc] at hσj; exact hncc hσj.symm
  have hsj : s j = s (next c) := by rw [← hσs j, hσj]
  have hji : j ≠ i := by intro e; rw [e] at hsj; exact hab hsj
  have he1 : N.faceOf (s (next c)) (s i) = e := by rw [← h1]; exact faceOf_rot2 hvb
  have he2 : N.faceOf (s i) (s c) = e := by rw [← h1]; exact N.faceOf_succAt hvb
  have hav : N.succAt (s i) (s c) = s (next c) :=
    R222.face_spoke_injective _ _ _ (dart_rot2 hav_d) hvb ((faceOf_rot2 hav_d).trans he2)
  have hba : N.succAt (s (next c)) (s i) = s c :=
    R222.face_spoke_injective _ _ _ (dart_rot2 hba_d) hav_d ((faceOf_rot2 hba_d).trans (he1.trans he2.symm))
  have hki : 1 ≤ k i := by
    by_contra h0
    obtain ⟨j', hj'⟩ := exists_prev (σ i)
    obtain ⟨j'', hj''⟩ := exists_prev (σ j')
    have hii := (hinv i (by omega) j' hj').2 j'' hj''
    rw [hii, hic, ← hc] at hj''
    have hjc' : j' = c := σ.injective hj''.symm
    rw [hjc'] at hj'
    apply hab
    rw [← hσs i, ← hj']
  have hkj : 1 ≤ k j := by
    by_contra h0
    have := (hinv j (by omega) c (by rw [hσj])).1
    omega
  have hjend : (N.succAt (s (next c)))^[k j - 1] (s (next j)) = s i := by
    have he := hend j c (by rw [hσj])
    rw [hsj] at he
    have hx : (s (next c), (N.succAt (s (next c)))^[k j - 1] (s (next j))) ∈ dirEdges N.faces := by
      have := R182.iterate_neighbour (dart_mem hrow hmov j) (k j - 1); rwa [hsj] at this
    have hdb := deg_ge_three (N := N) (s (next c))
    apply R206.iterate_inj (N := N) (k := 1) hx hba_d (by omega)
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hkj]
    simpa [hba] using he
  -- the deletion
  set ε := skipEmb c with hεdef
  have hεne : ∀ y, ε y ≠ c := skipEmb_ne c
  have hεinj : ∀ y y', ε y = ε y' → y = y' := fun y y' h => skipEmb_injective c h
  have hεsurj : ∀ x, x ≠ c → ∃ y, ε y = x := skipEmb_surj c
  have hnext' : ∀ y, ε y ≠ i → ε (next y) = next (ε y) := by
    intro y hy
    rw [hεdef, skipEmb_next, if_neg (fun e => hy (hninj _ _ (e.trans hic.symm)))]
  have hnexti : ∀ y, ε y = i → ε (next y) = next c := by
    intro y hy
    rw [hεdef, skipEmb_next, if_pos (by rw [← hεdef, hy, hic])]
  obtain ⟨iy, hiy⟩ := hεsurj i hic'
  obtain ⟨jy, hjy⟩ := hεsurj j hjc
  set s' := s ∘ ε with hs'
  set σ' := restrictPerm σ hc with hσ'def
  have hσ' : ∀ y, ε (σ' y) = σ (ε y) := restrictPerm_spec σ hc
  set k' := fun y => if ε y = i then k i - 1 else if ε y = j then k j - 1 else k (ε y) with hk'
  have hk'i : ∀ y, ε y = i → k' y = k i - 1 := by intro y hy; simp [hk', hy]
  have hk'j : ∀ y, ε y = j → k' y = k j - 1 := by intro y hy; simp [hk', hy, hji]
  have hk'o : ∀ y, ε y ≠ i → ε y ≠ j → k' y = k (ε y) := by intro y h1 h2; simp [hk', h1, h2]
  obtain ⟨sh, hsh⟩ : ∃ sh : Fin d' → ℕ, ∀ y, sh y = if ε y = i then 1 else 0 := ⟨_, fun _ => rfl⟩
  have hshi : ∀ y, ε y = i → sh y = 1 := fun y hy => by rw [hsh, if_pos hy]
  have hsho : ∀ y, ε y ≠ i → sh y = 0 := fun y hy => by rw [hsh, if_neg hy]
  have hs'y : ∀ y, s' y = s (ε y) := fun y => rfl
  have hspoke : ∀ y u, (N.succAt (s' y))^[u] (s' (next y)) =
      (N.succAt (s (ε y)))^[u + sh y] (s (next (ε y))) := by
    intro y u
    rw [hs'y, hs'y]
    by_cases hy : ε y = i
    · rw [hnexti y hy, hshi y hy, hy, hic, Function.iterate_add_apply, Function.iterate_one, hav]
    · rw [hnext' y hy, hsho y hy]; rfl
  have hbound : ∀ y u, u < k' y → u + sh y < k (ε y) := by
    intro y u hu
    by_cases hy : ε y = i
    · rw [hk'i y hy] at hu; rw [hshi y hy, hy]; omega
    · rw [hsho y hy]
      by_cases hyj : ε y = j
      · rw [hk'j y hyj] at hu; rw [hyj]; omega
      · rw [hk'o y hy hyj] at hu; omega
  have hcornere : ∀ x u, u < k x → x ≠ c →
      N.faceOf (s x) ((N.succAt (s x))^[u] (s (next x))) = e → (x = i ∧ u = 0) ∨ (x = j ∧ u = k j - 1) := by
    intro x u hu hx heq
    have hd := R182.iterate_neighbour (dart_mem hrow hmov x) u
    rcases face_dart_cases hvb hd heq with ⟨h1', h2⟩ | ⟨h1', h2⟩ | ⟨h1', h2⟩
    · exact absurd (huniq x c u 0 hu (by omega) h1' (by rw [h2]; rfl)).1 hx
    · right
      exact huniq x j u (k j - 1) hu (by omega) (h1'.trans hsj.symm) (by rw [h2, hsj, hjend, h1])
    · left
      rw [h1] at h1'
      exact huniq x i u 0 hu (by omega) h1' (by rw [h2, hic]; rfl)
  have hmemG' : ∀ t, t ∈ G → t ≠ e → t ∈ G.erase e := fun t h1 h2 => Finset.mem_erase.mpr ⟨h2, h1⟩
  -- (0) the row
  have hrow' : N.IsRow s' := by
    intro y
    rw [hs'y, hs'y]
    by_cases hy : ε y = i
    · rw [hnexti y hy, hy]; exact Or.inr (N.dirEdges_symm _ hba_d)
    · rw [hnext' y hy]; exact hrow (ε y)
  have hmov' : ∀ y, s' y ≠ s' (next y) := by
    intro y
    rw [hs'y, hs'y]
    by_cases hy : ε y = i
    · rw [hnexti y hy, hy]; exact hab
    · rw [hnext' y hy]; exact hmov (ε y)
  have hGf' : ∀ t ∈ G.erase e, t ∈ N.faces := fun t ht => hGf t (Finset.mem_of_mem_erase ht)
  have hσs' : ∀ y, s' (σ' y) = s' y := by intro y; rw [hs'y, hs'y, hσ', hσs]
  -- arrivals: `next z = σ' y` read on the old slots
  have harr : ∀ y z, next z = σ' y → (ε z = i ∧ σ (ε y) = next c) ∨ (ε z ≠ i ∧ next (ε z) = σ (ε y)) := by
    intro y z hz
    have := congrArg ε hz
    rw [hσ'] at this
    by_cases hzi : ε z = i
    · left; rw [hnexti z hzi] at this; exact ⟨hzi, this.symm⟩
    · right; rw [hnext' z hzi] at this; exact ⟨hzi, this⟩
  have hσc : ∀ x, σ x = next c → x = j := fun x hx => by rw [hj, ← hx]; simp
  -- (0) the sector ends
  have hend' : ∀ y z, next z = σ' y → (N.succAt (s' y))^[k' y] (s' (next y)) = s' z := by
    intro y z hz
    rw [hspoke, hs'y z]
    by_cases hy : ε y = i
    · rw [hk'i y hy, hshi y hy, Nat.sub_add_cancel hki, hy]
      rcases harr y z hz with ⟨-, h2⟩ | ⟨-, h2⟩
      · rw [hy] at h2; exact absurd (hσc _ h2) (Ne.symm hji)
      · rw [hy] at h2; exact hend i _ h2
    · rw [hsho y hy, Nat.add_zero]
      by_cases hyj : ε y = j
      · rw [hk'j y hyj, hyj, hsj, hjend]
        rcases harr y z hz with ⟨h1', -⟩ | ⟨-, h2⟩
        · rw [h1']
        · rw [hyj, hσj] at h2; exact absurd (hninj _ _ h2) (hεne z)
      · rw [hk'o y hy hyj]
        rcases harr y z hz with ⟨-, h2⟩ | ⟨-, h2⟩
        · exact absurd (hσc _ h2) hyj
        · exact hend _ _ h2
  -- (2a)
  have hsec' : ∀ y u, u < k' y → N.faceOf (s' y) ((N.succAt (s' y))^[u] (s' (next y))) ∈ G.erase e := by
    intro y u hu
    rw [hspoke, hs'y]
    have hb := hbound y u hu
    apply hmemG' _ (hsec _ _ hb)
    intro he'
    rcases hcornere _ _ hb (hεne y) he' with ⟨h1', h2⟩ | ⟨h1', h2⟩
    · rw [hshi y h1'] at h2; omega
    · rw [hsho y (by rw [h1']; exact hji)] at h2; rw [hk'j y h1'] at hu; omega
  -- (2b)
  have huniq' : ∀ y y' u u', u < k' y → u' < k' y' → s' y = s' y' →
      (N.succAt (s' y))^[u] (s' (next y)) = (N.succAt (s' y'))^[u'] (s' (next y')) → y = y' ∧ u = u' := by
    intro y y' u u' hu hu' hyy heq
    rw [hspoke, hspoke] at heq
    obtain ⟨h1', h2⟩ := huniq _ _ _ _ (hbound y u hu) (hbound y' u' hu') hyy heq
    have := hεinj _ _ h1'
    subst this
    exact ⟨rfl, by omega⟩
  -- (2c)
  have hcov' : ∀ u0 y0, (u0, y0) ∈ dirEdges N.faces → (∃ z, s' z = u0) → N.faceOf u0 y0 ∈ G.erase e →
      ∃ y u, u < k' y ∧ s' y = u0 ∧ (N.succAt u0)^[u] (s' (next y)) = y0 := by
    intro u0 y0 hy hex hG'
    have hGy := Finset.mem_of_mem_erase hG'
    have hne : N.faceOf u0 y0 ≠ e := fun e' => by rw [e'] at hG'; simp at hG'
    obtain ⟨z0, hz0⟩ := hex
    obtain ⟨X, U, hU, hsX, hUy⟩ := hcov u0 y0 hy ⟨ε z0, hz0⟩ hGy
    subst hsX
    have hfind : ∀ y u, u < k' y → ε y = X → u + sh y = U →
        ∃ y u, u < k' y ∧ s' y = s X ∧ (N.succAt (s X))^[u] (s' (next y)) = y0 := by
      intro y u hu hyX hyU
      refine ⟨y, u, hu, by rw [hs'y, hyX], ?_⟩
      have := hspoke y u
      rw [hs'y, hyX, hyU] at this
      rw [this]; exact hUy
    by_cases hX : X = c
    · subst hX
      exact absurd (by rw [← hUy, show U = 0 by omega]; rfl) hne
    · by_cases hXi : X = i
      · subst hXi
        rcases Nat.eq_zero_or_pos U with h0 | h0
        · exact absurd (by rw [← hUy, h0, hic]; exact he2) hne
        · exact hfind iy (U - 1) (by rw [hk'i iy hiy]; omega) hiy (by rw [hshi iy hiy]; omega)
      · obtain ⟨y, hyX⟩ := hεsurj X hX
        by_cases hXj : X = j
        · have hUj : U ≠ k X - 1 := by
            intro e'; apply hne; rw [← hUy, e', hXj, hsj, hjend, he1]
          rw [hXj] at hU hUj
          exact hfind y U (by rw [hk'j y (hyX.trans hXj)]; omega) hyX
            (by rw [hsho y (by rw [hyX, hXj]; exact hji)]; rfl)
        · exact hfind y U (by rw [hk'o y (by rw [hyX]; exact hXi) (by rw [hyX]; exact hXj), hyX]; exact hU) hyX
            (by rw [hsho y (by rw [hyX]; exact hXi)]; rfl)
  -- (2d)
  have hplan' : ∀ y u, 0 < u → u < k' y → ∀ z, s' z = s' y →
      (N.succAt (s' y))^[u] (s' (next y)) ≠ s' (next z) ∧
      ∀ z', next z' = z → (N.succAt (s' y))^[u] (s' (next y)) ≠ s' z' := by
    intro y u hu0 hu z hzy
    have hb := hbound y u hu
    rw [hspoke]
    rw [hs'y, hs'y] at hzy
    have hpos : 0 < u + sh y := by omega
    have hXd := R182.iterate_neighbour (dart_mem hrow hmov (ε y)) (u + sh y - 1)
    have hpred : ∀ w, (s (ε y), w) ∈ dirEdges N.faces →
        (N.succAt (s (ε y)))^[u + sh y] (s (next (ε y))) = N.succAt (s (ε y)) w →
        (N.succAt (s (ε y)))^[u + sh y - 1] (s (next (ε y))) = w := by
      intro w hw e'
      apply R206.iterate_inj (N := N) (k := 1) hXd hw (by have := deg_ge_three (N := N) (s (ε y)); omega)
      rw [show u + sh y = (u + sh y - 1) + 1 by omega, Function.iterate_succ_apply'] at e'
      simpa using e'
    have hold := hplan (ε y) _ hpos hb (ε z) hzy
    refine ⟨fun e' => ?_, fun z' hz' e' => ?_⟩
    · rw [hs'y] at e'
      by_cases hzi : ε z = i
      · rw [hnexti z hzi] at e'
        have hxa : s (ε y) = s i := by rw [← hzy, hzi]
        have hz := hpred (s c) (by rw [hxa]; exact hav_d) (by rw [e', hxa, hav])
        have := huniq (ε y) i (u + sh y - 1) 0 (by omega) (by omega) hxa (by rw [hz, hic]; rfl)
        rw [hshi y this.1] at this; omega
      · rw [hnext' z hzi] at e'; exact hold.1 e'
    · rw [hs'y] at e'
      have hz2 := congrArg ε hz'
      by_cases hzi : ε z' = i
      · rw [hnexti z' hzi] at hz2
        rw [hzi] at e'
        have hsx : s (ε y) = s j := by rw [← hzy, ← hz2, hsj]
        obtain ⟨hyj, hU⟩ := huniq (ε y) j _ (k j - 1) hb (by omega) hsx (by rw [e', hsj, hjend])
        rw [hsho y (by rw [hyj]; exact hji)] at hU
        rw [hk'j y hyj] at hu; omega
      · rw [hnext' z' hzi] at hz2
        exact hold.2 (ε z') hz2 e'
  -- (3')
  have Ej : k j = 1 → k i = 1 := by
    intro h1'
    by_contra hne
    have hsnj : s (next j) = s i := by
      have := hjend; rw [h1', Nat.sub_self, Function.iterate_zero, id] at this; exact this
    have := (hplan i 1 (by omega) (by omega) (next j) hsnj).2 j rfl
    apply this
    rw [Function.iterate_one, hic, hav, hsj]
  have Ei : k i = 1 → (∀ Y, next Y = σ i → Y = j) ∧ k j = 1 := by
    intro h1'
    have hjd : (s j, s (next j)) ∈ dirEdges N.faces := dart_mem hrow hmov j
    have key : ∀ Y, next Y = σ i → Y = j := by
      intro Y hY
      have he := hend i Y hY
      rw [h1', Function.iterate_one, hic, hav] at he
      have hnY : s (next Y) = s i := by rw [hY, hσs]
      by_contra hYj
      rcases Nat.eq_zero_or_pos (k Y) with h0 | h0
      · obtain ⟨y2, hy2⟩ := exists_prev (σ Y)
        obtain ⟨hk2, hback⟩ := hinv Y h0 y2 hy2
        obtain ⟨y3, hy3⟩ := exists_prev (σ y2)
        have hy3y := hback y3 hy3
        rw [hy3y, hY] at hy3
        have : y2 = i := σ.injective hy3.symm
        rw [this] at hk2; omega
      · exact hYj (huniq Y j 0 (k j - 1) h0 (by omega) (by rw [← he, hsj])
          (by rw [Function.iterate_zero, id, hnY, hsj, hjend])).1
    refine ⟨key, ?_⟩
    obtain ⟨Y, hY⟩ := exists_prev (σ i)
    have hYj := key Y hY
    have hnj : s (next j) = s i := by rw [← hYj, hY, hσs]
    have : (N.succAt (s j))^[k j - 1] (s (next j)) = (N.succAt (s j))^[0] (s (next j)) := by
      rw [hsj, hjend, ← hnj]; rfl
    have := iter_inj_lt hjd (by omega) (by have := deg_ge_three (N := N) (s j); omega) this
    omega
  have hinv' : ∀ y, k' y = 0 → ∀ z, next z = σ' y → k' z = 0 ∧ ∀ z', next z' = σ' z → z' = y := by
    intro y hy0 z hz
    by_cases hy : ε y = i
    · rw [hk'i y hy] at hy0
      have hi1 : k i = 1 := by omega
      obtain ⟨key, hj1⟩ := Ei hi1
      rcases harr y z hz with ⟨-, h2⟩ | ⟨-, h2⟩
      · rw [hy] at h2; exact absurd (hσc _ h2) (Ne.symm hji)
      · rw [hy] at h2
        have hzj := key _ h2
        refine ⟨by rw [hk'j z hzj, hj1], fun z' hz' => ?_⟩
        rcases harr z z' hz' with ⟨h3, -⟩ | ⟨-, h3⟩
        · exact hεinj _ _ (h3.trans hy.symm)
        · rw [hzj, hσj] at h3; exact absurd (hninj _ _ h3) (hεne z')
    · by_cases hyj : ε y = j
      · rw [hk'j y hyj] at hy0
        have hi1 := Ej (by omega)
        rcases harr y z hz with ⟨h1', -⟩ | ⟨-, h2⟩
        · refine ⟨by rw [hk'i z h1', hi1], fun z' hz' => ?_⟩
          rcases harr z z' hz' with ⟨-, h3⟩ | ⟨-, h3⟩
          · rw [h1'] at h3; exact absurd (hσc _ h3) (Ne.symm hji)
          · rw [h1'] at h3; exact hεinj _ _ (((Ei hi1).1 _ h3).trans hyj.symm)
        · rw [hyj, hσj] at h2; exact absurd (hninj _ _ h2) (hεne z)
      · rw [hk'o y hy hyj] at hy0
        rcases harr y z hz with ⟨-, h2⟩ | ⟨-, h2⟩
        · exact absurd (hσc _ h2) hyj
        · obtain ⟨hz0, hback⟩ := hinv _ hy0 _ h2
          have hzi : ε z ≠ i := by intro e'; rw [e'] at hz0; omega
          have hzj : ε z ≠ j := by intro e'; rw [e'] at hz0; omega
          refine ⟨by rw [hk'o z hzi hzj]; exact hz0, fun z' hz' => ?_⟩
          rcases harr z z' hz' with ⟨-, h3⟩ | ⟨-, h3⟩
          · exact absurd (hσc _ h3) hzj
          · exact hεinj _ _ (hback _ h3)
  -- (4), (5)
  have hoff : offMass N s' (G.erase e) = offMass N s G := by
    unfold offMass
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hoffu, h', hh'f, hh'G', hu'⟩
      have hh'G0 := Finset.mem_of_mem_erase hh'G'
      have hne' : h' ≠ e := fun e' => by rw [e'] at hh'G'; simp at hh'G'
      have huv : u ≠ s c := by
        intro e'
        obtain ⟨y, hy⟩ := Tri.exists_mem_dirEdges_of_mem_verts hu'
        have hyd := N.mem_dirEdges_of_mem_face hh'f hy
        have hfe := N.faceOf_eq_of_mem hh'f hy
        rw [e'] at hyd hfe
        obtain ⟨x, t, ht, hsx, hty⟩ := hcov (s c) y hyd ⟨c, rfl⟩ (by rw [hfe]; exact hh'G0)
        by_cases hx : x = c
        · rw [hx] at ht hty
          rw [show t = 0 by omega] at hty
          apply hne'; rw [← hfe, ← hty]; rfl
        · obtain ⟨z, hz⟩ := hεsurj x hx
          exact hoffu z (by rw [hs'y, hz, hsx, e'])
      refine ⟨fun x => ?_, h', hh'f, hh'G0, hu'⟩
      by_cases hx : x = c
      · rw [hx]; exact fun e' => huv e'.symm
      · obtain ⟨z, hz⟩ := hεsurj x hx
        rw [← hz]; exact hoffu z
    · rintro ⟨hoffu, h', hh'f, hh'G, hu'⟩
      obtain ⟨y, hy⟩ := Tri.exists_mem_dirEdges_of_mem_verts hu'
      have hyd := N.mem_dirEdges_of_mem_face hh'f hy
      have hfe := N.faceOf_eq_of_mem hh'f hy
      refine ⟨fun z => by rw [hs'y]; exact hoffu _, h', hh'f, hmemG' _ hh'G ?_, hu'⟩
      intro e'
      rcases face_vertex_cases hvb hyd (hfe.trans e') with h1' | h1' | h1'
      · exact hoffu c h1'.symm
      · exact hoffu (next c) h1'.symm
      · rw [h1] at h1'; exact hoffu i h1'.symm
  have hsumk : ∑ y, (3 + (k' y : ℤ)) = ∑ x, (3 + (k x : ℤ)) - 6 := by
    rw [sum_skip c (fun x => (3 + (k x : ℤ))), hk]
    have hpt' : ∀ y, (3 + (k' y : ℤ)) = (3 + (k (ε y) : ℤ)) + ((if y = iy then -1 else 0) +
        (if y = jy then -1 else 0)) := by
      intro y
      by_cases hy : y = iy
      · have hyi : ε y = i := by rw [hy, hiy]
        have hyj : y ≠ jy := by intro e'; apply hji; rw [← hjy, ← e', hyi]
        rw [hk'i y hyi, if_pos hy, if_neg hyj, hyi, Nat.cast_sub hki]; push_cast; ring
      · have hyi : ε y ≠ i := by intro e'; exact hy (hεinj _ _ (e'.trans hiy.symm))
        by_cases hyj : y = jy
        · have hyj' : ε y = j := by rw [hyj, hjy]
          rw [hk'j y hyj', if_neg hy, if_pos hyj, hyj', Nat.cast_sub hkj]; push_cast; ring
        · have hyj' : ε y ≠ j := by intro e'; exact hyj (hεinj _ _ (e'.trans hjy.symm))
          rw [hk'o y hyi hyj', if_neg hy, if_neg hyj]; ring
    rw [Finset.sum_congr rfl (fun y _ => hpt' y)]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    push_cast; ring
  have hcyc := numCycles_restrict σ hc
  have h4' : offMass N s' (G.erase e) ≤ 6 := by rw [hoff]; exact h4
  have h5' : offMass N s' (G.erase e) + 6 * (numCycles σ' : ℤ) = 6 + ∑ y, (3 + (k' y : ℤ)) := by
    rw [hoff, hsumk]
    rw [hcyc] at h5; push_cast at h5; linarith
  exact ⟨hrow', hmov', hGf', hσs', hend', hsec', huniq', hcov', hplan', hinv', hwind', h4', h5'⟩

/-- PROVED: `EarResidual`. -/
theorem earResidual : EarResidual N := by
  intro d s G σ k i h hc hk
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by have := i.pos; omega⟩
  obtain ⟨-, -, hic', hnci, hncc⟩ := ear_basic h i (next i) rfl hc hk
  have hd2 : 2 ≤ d' := by
    by_contra hlt
    apply hnci
    apply Fin.ext
    have hi := i.isLt
    rw [next_val, next_val]
    by_cases h1 : (i : ℕ) + 1 < d' + 1
    · rw [if_pos h1]; split_ifs <;> omega
    · rw [if_neg h1]; split_ifs <;> omega
  refine ⟨d', _, _, _, skipPad (next i) hncc, rfl, hd2, padMap_skipPad hd2 _ hncc, ?_,
    ear_state h i (next i) rfl hc hk⟩
  funext x
  simp only [Function.comp, skipEmb_skipPad]
  by_cases hx : x = next i
  · rw [if_pos hx, hx, Function.update_self]
  · rw [if_neg hx, Function.update_of_ne hx]

end Chambers.R225o
