import Chambers.SixNet.Upper.RingVertex233s

namespace Chambers.R233s
open Classical

theorem short_ring_word_3 {α : Type*} (F : Fin 3 → Bool) (C : Fin 3 → α)
    (h0 : F 0 = false)
    (hXX : ∀ i, F i = false → F (next i) = false → C i = C (next i))
    (hmix : ∃ j, F j = false ∧ C j ≠ C 0) :
    ∃ (i : Fin 3) (k : ℕ), 1 ≤ k ∧ k ≤ 2 ∧ k < 3 ∧
      (∀ j, j < k → F ((next^[j]) i) = true) ∧
      F (R223.prev i) = false ∧ F ((next^[k]) i) = false ∧
      C (R223.prev i) ≠ C ((next^[k]) i) ∧
      ∃ t : Fin 3, t ≠ i ∧ t ≠ (next^[k]) i ∧ F (R223.prev t) ≠ F t := by
  classical
  by_contra hn
  cases h1 : F 1 with
  | false =>
    cases h2 : F 2 with
    | false =>
      have he0 : C 0 = C 1 := hXX 0 h0 h1
      have he1 : C 1 = C 2 := hXX 1 h1 h2
      have he2 : C 2 = C 0 := hXX 2 h2 h0
      obtain ⟨j,hj,hne⟩ := hmix
      fin_cases j
      · exact hne ((rfl : C 0 = C 0)).symm
      · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
      · exact hne (((rfl : C 0 = C 0)).trans (he2.symm)).symm
    | true =>
      have he0 : C 0 = C 1 := hXX 0 h0 h1
      obtain ⟨j,hj,hne⟩ := hmix
      fin_cases j
      · exact hne ((rfl : C 0 = C 0)).symm
      · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
      · exact Bool.noConfusion (h2.symm.trans hj)
  | true =>
    cases h2 : F 2 with
    | false =>
      have he2 : C 2 = C 0 := hXX 2 h2 h0
      obtain ⟨j,hj,hne⟩ := hmix
      fin_cases j
      · exact hne ((rfl : C 0 = C 0)).symm
      · exact Bool.noConfusion (h1.symm.trans hj)
      · exact hne (((rfl : C 0 = C 0)).trans (he2.symm)).symm
    | true =>
      obtain ⟨j,hj,hne⟩ := hmix
      fin_cases j
      · exact hne ((rfl : C 0 = C 0)).symm
      · exact Bool.noConfusion (h1.symm.trans hj)
      · exact Bool.noConfusion (h2.symm.trans hj)

theorem short_ring_word_4 {α : Type*} (F : Fin 4 → Bool) (C : Fin 4 → α)
    (h0 : F 0 = false)
    (hXX : ∀ i, F i = false → F (next i) = false → C i = C (next i))
    (hmix : ∃ j, F j = false ∧ C j ≠ C 0) :
    ∃ (i : Fin 4) (k : ℕ), 1 ≤ k ∧ k ≤ 2 ∧ k < 4 ∧
      (∀ j, j < k → F ((next^[j]) i) = true) ∧
      F (R223.prev i) = false ∧ F ((next^[k]) i) = false ∧
      C (R223.prev i) ≠ C ((next^[k]) i) ∧
      ∃ t : Fin 4, t ≠ i ∧ t ≠ (next^[k]) i ∧ F (R223.prev t) ≠ F t := by
  classical
  by_contra hn
  cases h1 : F 1 with
  | false =>
    cases h2 : F 2 with
    | false =>
      cases h3 : F 3 with
      | false =>
        have he0 : C 0 = C 1 := hXX 0 h0 h1
        have he1 : C 1 = C 2 := hXX 1 h1 h2
        have he2 : C 2 = C 3 := hXX 2 h2 h3
        have he3 : C 3 = C 0 := hXX 3 h3 h0
        obtain ⟨j,hj,hne⟩ := hmix
        fin_cases j
        · exact hne ((rfl : C 0 = C 0)).symm
        · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
        · exact hne ((((rfl : C 0 = C 0)).trans (he0)).trans (he1)).symm
        · exact hne (((rfl : C 0 = C 0)).trans (he3.symm)).symm
      | true =>
        have he0 : C 0 = C 1 := hXX 0 h0 h1
        have he1 : C 1 = C 2 := hXX 1 h1 h2
        obtain ⟨j,hj,hne⟩ := hmix
        fin_cases j
        · exact hne ((rfl : C 0 = C 0)).symm
        · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
        · exact hne ((((rfl : C 0 = C 0)).trans (he0)).trans (he1)).symm
        · exact Bool.noConfusion (h3.symm.trans hj)
    | true =>
      cases h3 : F 3 with
      | false =>
        have he0 : C 0 = C 1 := hXX 0 h0 h1
        have he3 : C 3 = C 0 := hXX 3 h3 h0
        obtain ⟨j,hj,hne⟩ := hmix
        fin_cases j
        · exact hne ((rfl : C 0 = C 0)).symm
        · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
        · exact Bool.noConfusion (h2.symm.trans hj)
        · exact hne (((rfl : C 0 = C 0)).trans (he3.symm)).symm
      | true =>
        have he0 : C 0 = C 1 := hXX 0 h0 h1
        obtain ⟨j,hj,hne⟩ := hmix
        fin_cases j
        · exact hne ((rfl : C 0 = C 0)).symm
        · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
        · exact Bool.noConfusion (h2.symm.trans hj)
        · exact Bool.noConfusion (h3.symm.trans hj)
  | true =>
    cases h2 : F 2 with
    | false =>
      cases h3 : F 3 with
      | false =>
        have he2 : C 2 = C 3 := hXX 2 h2 h3
        have he3 : C 3 = C 0 := hXX 3 h3 h0
        obtain ⟨j,hj,hne⟩ := hmix
        fin_cases j
        · exact hne ((rfl : C 0 = C 0)).symm
        · exact Bool.noConfusion (h1.symm.trans hj)
        · exact hne ((((rfl : C 0 = C 0)).trans (he3.symm)).trans (he2.symm)).symm
        · exact hne (((rfl : C 0 = C 0)).trans (he3.symm)).symm
      | true =>
        have hr1 : C 0 = C 2 := by
          by_contra hne
          apply hn
          refine ⟨1,1,by omega,by omega,by omega,?_,h0,h2,hne,0,by decide,by decide,?_⟩
          · intro j hj
            interval_cases j
            exact h1
          · change F 3 ≠ F 0
            rw [h3,h0]; decide
        have hr3 : C 2 = C 0 := by
          by_contra hne
          apply hn
          refine ⟨3,1,by omega,by omega,by omega,?_,h2,h0,hne,1,by decide,by decide,?_⟩
          · intro j hj
            interval_cases j
            exact h3
          · change F 0 ≠ F 1
            rw [h0,h1]; decide
        obtain ⟨j,hj,hne⟩ := hmix
        fin_cases j
        · exact hne ((rfl : C 0 = C 0)).symm
        · exact Bool.noConfusion (h1.symm.trans hj)
        · exact hne (((rfl : C 0 = C 0)).trans (hr1)).symm
        · exact Bool.noConfusion (h3.symm.trans hj)
    | true =>
      cases h3 : F 3 with
      | false =>
        have he3 : C 3 = C 0 := hXX 3 h3 h0
        obtain ⟨j,hj,hne⟩ := hmix
        fin_cases j
        · exact hne ((rfl : C 0 = C 0)).symm
        · exact Bool.noConfusion (h1.symm.trans hj)
        · exact Bool.noConfusion (h2.symm.trans hj)
        · exact hne (((rfl : C 0 = C 0)).trans (he3.symm)).symm
      | true =>
        obtain ⟨j,hj,hne⟩ := hmix
        fin_cases j
        · exact hne ((rfl : C 0 = C 0)).symm
        · exact Bool.noConfusion (h1.symm.trans hj)
        · exact Bool.noConfusion (h2.symm.trans hj)
        · exact Bool.noConfusion (h3.symm.trans hj)

theorem short_ring_word_5 {α : Type*} (F : Fin 5 → Bool) (C : Fin 5 → α)
    (h0 : F 0 = false)
    (hXX : ∀ i, F i = false → F (next i) = false → C i = C (next i))
    (hmix : ∃ j, F j = false ∧ C j ≠ C 0) :
    ∃ (i : Fin 5) (k : ℕ), 1 ≤ k ∧ k ≤ 2 ∧ k < 5 ∧
      (∀ j, j < k → F ((next^[j]) i) = true) ∧
      F (R223.prev i) = false ∧ F ((next^[k]) i) = false ∧
      C (R223.prev i) ≠ C ((next^[k]) i) ∧
      ∃ t : Fin 5, t ≠ i ∧ t ≠ (next^[k]) i ∧ F (R223.prev t) ≠ F t := by
  classical
  by_contra hn
  cases h1 : F 1 with
  | false =>
    cases h2 : F 2 with
    | false =>
      cases h3 : F 3 with
      | false =>
        cases h4 : F 4 with
        | false =>
          have he0 : C 0 = C 1 := hXX 0 h0 h1
          have he1 : C 1 = C 2 := hXX 1 h1 h2
          have he2 : C 2 = C 3 := hXX 2 h2 h3
          have he3 : C 3 = C 4 := hXX 3 h3 h4
          have he4 : C 4 = C 0 := hXX 4 h4 h0
          obtain ⟨j,hj,hne⟩ := hmix
          fin_cases j
          · exact hne ((rfl : C 0 = C 0)).symm
          · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
          · exact hne ((((rfl : C 0 = C 0)).trans (he0)).trans (he1)).symm
          · exact hne ((((rfl : C 0 = C 0)).trans (he4.symm)).trans (he3.symm)).symm
          · exact hne (((rfl : C 0 = C 0)).trans (he4.symm)).symm
        | true =>
          have he0 : C 0 = C 1 := hXX 0 h0 h1
          have he1 : C 1 = C 2 := hXX 1 h1 h2
          have he2 : C 2 = C 3 := hXX 2 h2 h3
          obtain ⟨j,hj,hne⟩ := hmix
          fin_cases j
          · exact hne ((rfl : C 0 = C 0)).symm
          · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
          · exact hne ((((rfl : C 0 = C 0)).trans (he0)).trans (he1)).symm
          · exact hne (((((rfl : C 0 = C 0)).trans (he0)).trans (he1)).trans (he2)).symm
          · exact Bool.noConfusion (h4.symm.trans hj)
      | true =>
        cases h4 : F 4 with
        | false =>
          have he0 : C 0 = C 1 := hXX 0 h0 h1
          have he1 : C 1 = C 2 := hXX 1 h1 h2
          have he4 : C 4 = C 0 := hXX 4 h4 h0
          obtain ⟨j,hj,hne⟩ := hmix
          fin_cases j
          · exact hne ((rfl : C 0 = C 0)).symm
          · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
          · exact hne ((((rfl : C 0 = C 0)).trans (he0)).trans (he1)).symm
          · exact Bool.noConfusion (h3.symm.trans hj)
          · exact hne (((rfl : C 0 = C 0)).trans (he4.symm)).symm
        | true =>
          have he0 : C 0 = C 1 := hXX 0 h0 h1
          have he1 : C 1 = C 2 := hXX 1 h1 h2
          obtain ⟨j,hj,hne⟩ := hmix
          fin_cases j
          · exact hne ((rfl : C 0 = C 0)).symm
          · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
          · exact hne ((((rfl : C 0 = C 0)).trans (he0)).trans (he1)).symm
          · exact Bool.noConfusion (h3.symm.trans hj)
          · exact Bool.noConfusion (h4.symm.trans hj)
    | true =>
      cases h3 : F 3 with
      | false =>
        cases h4 : F 4 with
        | false =>
          have he0 : C 0 = C 1 := hXX 0 h0 h1
          have he3 : C 3 = C 4 := hXX 3 h3 h4
          have he4 : C 4 = C 0 := hXX 4 h4 h0
          obtain ⟨j,hj,hne⟩ := hmix
          fin_cases j
          · exact hne ((rfl : C 0 = C 0)).symm
          · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
          · exact Bool.noConfusion (h2.symm.trans hj)
          · exact hne ((((rfl : C 0 = C 0)).trans (he4.symm)).trans (he3.symm)).symm
          · exact hne (((rfl : C 0 = C 0)).trans (he4.symm)).symm
        | true =>
          have he0 : C 0 = C 1 := hXX 0 h0 h1
          have hr2 : C 1 = C 3 := by
            by_contra hne
            apply hn
            refine ⟨2,1,by omega,by omega,by omega,?_,h1,h3,hne,0,by decide,by decide,?_⟩
            · intro j hj
              interval_cases j
              exact h2
            · change F 4 ≠ F 0
              rw [h4,h0]; decide
          have hr4 : C 3 = C 0 := by
            by_contra hne
            apply hn
            refine ⟨4,1,by omega,by omega,by omega,?_,h3,h0,hne,2,by decide,by decide,?_⟩
            · intro j hj
              interval_cases j
              exact h4
            · change F 1 ≠ F 2
              rw [h1,h2]; decide
          obtain ⟨j,hj,hne⟩ := hmix
          fin_cases j
          · exact hne ((rfl : C 0 = C 0)).symm
          · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
          · exact Bool.noConfusion (h2.symm.trans hj)
          · exact hne (((rfl : C 0 = C 0)).trans (hr4.symm)).symm
          · exact Bool.noConfusion (h4.symm.trans hj)
      | true =>
        cases h4 : F 4 with
        | false =>
          have he0 : C 0 = C 1 := hXX 0 h0 h1
          have he4 : C 4 = C 0 := hXX 4 h4 h0
          obtain ⟨j,hj,hne⟩ := hmix
          fin_cases j
          · exact hne ((rfl : C 0 = C 0)).symm
          · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
          · exact Bool.noConfusion (h2.symm.trans hj)
          · exact Bool.noConfusion (h3.symm.trans hj)
          · exact hne (((rfl : C 0 = C 0)).trans (he4.symm)).symm
        | true =>
          have he0 : C 0 = C 1 := hXX 0 h0 h1
          obtain ⟨j,hj,hne⟩ := hmix
          fin_cases j
          · exact hne ((rfl : C 0 = C 0)).symm
          · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
          · exact Bool.noConfusion (h2.symm.trans hj)
          · exact Bool.noConfusion (h3.symm.trans hj)
          · exact Bool.noConfusion (h4.symm.trans hj)
  | true =>
    cases h2 : F 2 with
    | false =>
      cases h3 : F 3 with
      | false =>
        cases h4 : F 4 with
        | false =>
          have he2 : C 2 = C 3 := hXX 2 h2 h3
          have he3 : C 3 = C 4 := hXX 3 h3 h4
          have he4 : C 4 = C 0 := hXX 4 h4 h0
          obtain ⟨j,hj,hne⟩ := hmix
          fin_cases j
          · exact hne ((rfl : C 0 = C 0)).symm
          · exact Bool.noConfusion (h1.symm.trans hj)
          · exact hne (((((rfl : C 0 = C 0)).trans (he4.symm)).trans (he3.symm)).trans (he2.symm)).symm
          · exact hne ((((rfl : C 0 = C 0)).trans (he4.symm)).trans (he3.symm)).symm
          · exact hne (((rfl : C 0 = C 0)).trans (he4.symm)).symm
        | true =>
          have he2 : C 2 = C 3 := hXX 2 h2 h3
          have hr1 : C 0 = C 2 := by
            by_contra hne
            apply hn
            refine ⟨1,1,by omega,by omega,by omega,?_,h0,h2,hne,0,by decide,by decide,?_⟩
            · intro j hj
              interval_cases j
              exact h1
            · change F 4 ≠ F 0
              rw [h4,h0]; decide
          have hr4 : C 3 = C 0 := by
            by_contra hne
            apply hn
            refine ⟨4,1,by omega,by omega,by omega,?_,h3,h0,hne,1,by decide,by decide,?_⟩
            · intro j hj
              interval_cases j
              exact h4
            · change F 0 ≠ F 1
              rw [h0,h1]; decide
          obtain ⟨j,hj,hne⟩ := hmix
          fin_cases j
          · exact hne ((rfl : C 0 = C 0)).symm
          · exact Bool.noConfusion (h1.symm.trans hj)
          · exact hne (((rfl : C 0 = C 0)).trans (hr1)).symm
          · exact hne (((rfl : C 0 = C 0)).trans (hr4.symm)).symm
          · exact Bool.noConfusion (h4.symm.trans hj)
      | true =>
        cases h4 : F 4 with
        | false =>
          have he4 : C 4 = C 0 := hXX 4 h4 h0
          have hr1 : C 0 = C 2 := by
            by_contra hne
            apply hn
            refine ⟨1,1,by omega,by omega,by omega,?_,h0,h2,hne,3,by decide,by decide,?_⟩
            · intro j hj
              interval_cases j
              exact h1
            · change F 2 ≠ F 3
              rw [h2,h3]; decide
          have hr3 : C 2 = C 4 := by
            by_contra hne
            apply hn
            refine ⟨3,1,by omega,by omega,by omega,?_,h2,h4,hne,1,by decide,by decide,?_⟩
            · intro j hj
              interval_cases j
              exact h3
            · change F 0 ≠ F 1
              rw [h0,h1]; decide
          obtain ⟨j,hj,hne⟩ := hmix
          fin_cases j
          · exact hne ((rfl : C 0 = C 0)).symm
          · exact Bool.noConfusion (h1.symm.trans hj)
          · exact hne (((rfl : C 0 = C 0)).trans (hr1)).symm
          · exact Bool.noConfusion (h3.symm.trans hj)
          · exact hne (((rfl : C 0 = C 0)).trans (he4.symm)).symm
        | true =>
          have hr1 : C 0 = C 2 := by
            by_contra hne
            apply hn
            refine ⟨1,1,by omega,by omega,by omega,?_,h0,h2,hne,0,by decide,by decide,?_⟩
            · intro j hj
              interval_cases j
              exact h1
            · change F 4 ≠ F 0
              rw [h4,h0]; decide
          have hr3 : C 2 = C 0 := by
            by_contra hne
            apply hn
            refine ⟨3,2,by omega,by omega,by omega,?_,h2,h0,hne,1,by decide,by decide,?_⟩
            · intro j hj
              interval_cases j
              · exact h3
              · exact h4
            · change F 0 ≠ F 1
              rw [h0,h1]; decide
          obtain ⟨j,hj,hne⟩ := hmix
          fin_cases j
          · exact hne ((rfl : C 0 = C 0)).symm
          · exact Bool.noConfusion (h1.symm.trans hj)
          · exact hne (((rfl : C 0 = C 0)).trans (hr1)).symm
          · exact Bool.noConfusion (h3.symm.trans hj)
          · exact Bool.noConfusion (h4.symm.trans hj)
    | true =>
      cases h3 : F 3 with
      | false =>
        cases h4 : F 4 with
        | false =>
          have he3 : C 3 = C 4 := hXX 3 h3 h4
          have he4 : C 4 = C 0 := hXX 4 h4 h0
          obtain ⟨j,hj,hne⟩ := hmix
          fin_cases j
          · exact hne ((rfl : C 0 = C 0)).symm
          · exact Bool.noConfusion (h1.symm.trans hj)
          · exact Bool.noConfusion (h2.symm.trans hj)
          · exact hne ((((rfl : C 0 = C 0)).trans (he4.symm)).trans (he3.symm)).symm
          · exact hne (((rfl : C 0 = C 0)).trans (he4.symm)).symm
        | true =>
          have hr1 : C 0 = C 3 := by
            by_contra hne
            apply hn
            refine ⟨1,2,by omega,by omega,by omega,?_,h0,h3,hne,0,by decide,by decide,?_⟩
            · intro j hj
              interval_cases j
              · exact h1
              · exact h2
            · change F 4 ≠ F 0
              rw [h4,h0]; decide
          have hr4 : C 3 = C 0 := by
            by_contra hne
            apply hn
            refine ⟨4,1,by omega,by omega,by omega,?_,h3,h0,hne,1,by decide,by decide,?_⟩
            · intro j hj
              interval_cases j
              exact h4
            · change F 0 ≠ F 1
              rw [h0,h1]; decide
          obtain ⟨j,hj,hne⟩ := hmix
          fin_cases j
          · exact hne ((rfl : C 0 = C 0)).symm
          · exact Bool.noConfusion (h1.symm.trans hj)
          · exact Bool.noConfusion (h2.symm.trans hj)
          · exact hne (((rfl : C 0 = C 0)).trans (hr1)).symm
          · exact Bool.noConfusion (h4.symm.trans hj)
      | true =>
        cases h4 : F 4 with
        | false =>
          have he4 : C 4 = C 0 := hXX 4 h4 h0
          obtain ⟨j,hj,hne⟩ := hmix
          fin_cases j
          · exact hne ((rfl : C 0 = C 0)).symm
          · exact Bool.noConfusion (h1.symm.trans hj)
          · exact Bool.noConfusion (h2.symm.trans hj)
          · exact Bool.noConfusion (h3.symm.trans hj)
          · exact hne (((rfl : C 0 = C 0)).trans (he4.symm)).symm
        | true =>
          obtain ⟨j,hj,hne⟩ := hmix
          fin_cases j
          · exact hne ((rfl : C 0 = C 0)).symm
          · exact Bool.noConfusion (h1.symm.trans hj)
          · exact Bool.noConfusion (h2.symm.trans hj)
          · exact Bool.noConfusion (h3.symm.trans hj)
          · exact Bool.noConfusion (h4.symm.trans hj)

theorem short_ring_word_6 {α : Type*} (F : Fin 6 → Bool) (C : Fin 6 → α)
    (h0 : F 0 = false)
    (hXX : ∀ i, F i = false → F (next i) = false → C i = C (next i))
    (hmix : ∃ j, F j = false ∧ C j ≠ C 0) :
    ∃ (i : Fin 6) (k : ℕ), 1 ≤ k ∧ k ≤ 2 ∧ k < 6 ∧
      (∀ j, j < k → F ((next^[j]) i) = true) ∧
      F (R223.prev i) = false ∧ F ((next^[k]) i) = false ∧
      C (R223.prev i) ≠ C ((next^[k]) i) ∧
      ∃ t : Fin 6, t ≠ i ∧ t ≠ (next^[k]) i ∧ F (R223.prev t) ≠ F t := by
  classical
  by_contra hn
  cases h1 : F 1 with
  | false =>
    cases h2 : F 2 with
    | false =>
      cases h3 : F 3 with
      | false =>
        cases h4 : F 4 with
        | false =>
          cases h5 : F 5 with
          | false =>
            have he0 : C 0 = C 1 := hXX 0 h0 h1
            have he1 : C 1 = C 2 := hXX 1 h1 h2
            have he2 : C 2 = C 3 := hXX 2 h2 h3
            have he3 : C 3 = C 4 := hXX 3 h3 h4
            have he4 : C 4 = C 5 := hXX 4 h4 h5
            have he5 : C 5 = C 0 := hXX 5 h5 h0
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
            · exact hne ((((rfl : C 0 = C 0)).trans (he0)).trans (he1)).symm
            · exact hne (((((rfl : C 0 = C 0)).trans (he0)).trans (he1)).trans (he2)).symm
            · exact hne ((((rfl : C 0 = C 0)).trans (he5.symm)).trans (he4.symm)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (he5.symm)).symm
          | true =>
            have he0 : C 0 = C 1 := hXX 0 h0 h1
            have he1 : C 1 = C 2 := hXX 1 h1 h2
            have he2 : C 2 = C 3 := hXX 2 h2 h3
            have he3 : C 3 = C 4 := hXX 3 h3 h4
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
            · exact hne ((((rfl : C 0 = C 0)).trans (he0)).trans (he1)).symm
            · exact hne (((((rfl : C 0 = C 0)).trans (he0)).trans (he1)).trans (he2)).symm
            · exact hne ((((((rfl : C 0 = C 0)).trans (he0)).trans (he1)).trans (he2)).trans (he3)).symm
            · exact Bool.noConfusion (h5.symm.trans hj)
        | true =>
          cases h5 : F 5 with
          | false =>
            have he0 : C 0 = C 1 := hXX 0 h0 h1
            have he1 : C 1 = C 2 := hXX 1 h1 h2
            have he2 : C 2 = C 3 := hXX 2 h2 h3
            have he5 : C 5 = C 0 := hXX 5 h5 h0
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
            · exact hne ((((rfl : C 0 = C 0)).trans (he0)).trans (he1)).symm
            · exact hne (((((rfl : C 0 = C 0)).trans (he0)).trans (he1)).trans (he2)).symm
            · exact Bool.noConfusion (h4.symm.trans hj)
            · exact hne (((rfl : C 0 = C 0)).trans (he5.symm)).symm
          | true =>
            have he0 : C 0 = C 1 := hXX 0 h0 h1
            have he1 : C 1 = C 2 := hXX 1 h1 h2
            have he2 : C 2 = C 3 := hXX 2 h2 h3
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
            · exact hne ((((rfl : C 0 = C 0)).trans (he0)).trans (he1)).symm
            · exact hne (((((rfl : C 0 = C 0)).trans (he0)).trans (he1)).trans (he2)).symm
            · exact Bool.noConfusion (h4.symm.trans hj)
            · exact Bool.noConfusion (h5.symm.trans hj)
      | true =>
        cases h4 : F 4 with
        | false =>
          cases h5 : F 5 with
          | false =>
            have he0 : C 0 = C 1 := hXX 0 h0 h1
            have he1 : C 1 = C 2 := hXX 1 h1 h2
            have he4 : C 4 = C 5 := hXX 4 h4 h5
            have he5 : C 5 = C 0 := hXX 5 h5 h0
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
            · exact hne ((((rfl : C 0 = C 0)).trans (he0)).trans (he1)).symm
            · exact Bool.noConfusion (h3.symm.trans hj)
            · exact hne ((((rfl : C 0 = C 0)).trans (he5.symm)).trans (he4.symm)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (he5.symm)).symm
          | true =>
            have he0 : C 0 = C 1 := hXX 0 h0 h1
            have he1 : C 1 = C 2 := hXX 1 h1 h2
            have hr3 : C 2 = C 4 := by
              by_contra hne
              apply hn
              refine ⟨3,1,by omega,by omega,by omega,?_,h2,h4,hne,0,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                exact h3
              · change F 5 ≠ F 0
                rw [h5,h0]; decide
            have hr5 : C 4 = C 0 := by
              by_contra hne
              apply hn
              refine ⟨5,1,by omega,by omega,by omega,?_,h4,h0,hne,3,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                exact h5
              · change F 2 ≠ F 3
                rw [h2,h3]; decide
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
            · exact hne ((((rfl : C 0 = C 0)).trans (he0)).trans (he1)).symm
            · exact Bool.noConfusion (h3.symm.trans hj)
            · exact hne (((rfl : C 0 = C 0)).trans (hr5.symm)).symm
            · exact Bool.noConfusion (h5.symm.trans hj)
        | true =>
          cases h5 : F 5 with
          | false =>
            have he0 : C 0 = C 1 := hXX 0 h0 h1
            have he1 : C 1 = C 2 := hXX 1 h1 h2
            have he5 : C 5 = C 0 := hXX 5 h5 h0
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
            · exact hne ((((rfl : C 0 = C 0)).trans (he0)).trans (he1)).symm
            · exact Bool.noConfusion (h3.symm.trans hj)
            · exact Bool.noConfusion (h4.symm.trans hj)
            · exact hne (((rfl : C 0 = C 0)).trans (he5.symm)).symm
          | true =>
            have he0 : C 0 = C 1 := hXX 0 h0 h1
            have he1 : C 1 = C 2 := hXX 1 h1 h2
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
            · exact hne ((((rfl : C 0 = C 0)).trans (he0)).trans (he1)).symm
            · exact Bool.noConfusion (h3.symm.trans hj)
            · exact Bool.noConfusion (h4.symm.trans hj)
            · exact Bool.noConfusion (h5.symm.trans hj)
    | true =>
      cases h3 : F 3 with
      | false =>
        cases h4 : F 4 with
        | false =>
          cases h5 : F 5 with
          | false =>
            have he0 : C 0 = C 1 := hXX 0 h0 h1
            have he3 : C 3 = C 4 := hXX 3 h3 h4
            have he4 : C 4 = C 5 := hXX 4 h4 h5
            have he5 : C 5 = C 0 := hXX 5 h5 h0
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
            · exact Bool.noConfusion (h2.symm.trans hj)
            · exact hne (((((rfl : C 0 = C 0)).trans (he5.symm)).trans (he4.symm)).trans (he3.symm)).symm
            · exact hne ((((rfl : C 0 = C 0)).trans (he5.symm)).trans (he4.symm)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (he5.symm)).symm
          | true =>
            have he0 : C 0 = C 1 := hXX 0 h0 h1
            have he3 : C 3 = C 4 := hXX 3 h3 h4
            have hr2 : C 1 = C 3 := by
              by_contra hne
              apply hn
              refine ⟨2,1,by omega,by omega,by omega,?_,h1,h3,hne,0,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                exact h2
              · change F 5 ≠ F 0
                rw [h5,h0]; decide
            have hr5 : C 4 = C 0 := by
              by_contra hne
              apply hn
              refine ⟨5,1,by omega,by omega,by omega,?_,h4,h0,hne,2,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                exact h5
              · change F 1 ≠ F 2
                rw [h1,h2]; decide
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
            · exact Bool.noConfusion (h2.symm.trans hj)
            · exact hne ((((rfl : C 0 = C 0)).trans (he0)).trans (hr2)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (hr5.symm)).symm
            · exact Bool.noConfusion (h5.symm.trans hj)
        | true =>
          cases h5 : F 5 with
          | false =>
            have he0 : C 0 = C 1 := hXX 0 h0 h1
            have he5 : C 5 = C 0 := hXX 5 h5 h0
            have hr2 : C 1 = C 3 := by
              by_contra hne
              apply hn
              refine ⟨2,1,by omega,by omega,by omega,?_,h1,h3,hne,4,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                exact h2
              · change F 3 ≠ F 4
                rw [h3,h4]; decide
            have hr4 : C 3 = C 5 := by
              by_contra hne
              apply hn
              refine ⟨4,1,by omega,by omega,by omega,?_,h3,h5,hne,2,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                exact h4
              · change F 1 ≠ F 2
                rw [h1,h2]; decide
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
            · exact Bool.noConfusion (h2.symm.trans hj)
            · exact hne ((((rfl : C 0 = C 0)).trans (he0)).trans (hr2)).symm
            · exact Bool.noConfusion (h4.symm.trans hj)
            · exact hne (((rfl : C 0 = C 0)).trans (he5.symm)).symm
          | true =>
            have he0 : C 0 = C 1 := hXX 0 h0 h1
            have hr2 : C 1 = C 3 := by
              by_contra hne
              apply hn
              refine ⟨2,1,by omega,by omega,by omega,?_,h1,h3,hne,0,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                exact h2
              · change F 5 ≠ F 0
                rw [h5,h0]; decide
            have hr4 : C 3 = C 0 := by
              by_contra hne
              apply hn
              refine ⟨4,2,by omega,by omega,by omega,?_,h3,h0,hne,2,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                · exact h4
                · exact h5
              · change F 1 ≠ F 2
                rw [h1,h2]; decide
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
            · exact Bool.noConfusion (h2.symm.trans hj)
            · exact hne (((rfl : C 0 = C 0)).trans (hr4.symm)).symm
            · exact Bool.noConfusion (h4.symm.trans hj)
            · exact Bool.noConfusion (h5.symm.trans hj)
      | true =>
        cases h4 : F 4 with
        | false =>
          cases h5 : F 5 with
          | false =>
            have he0 : C 0 = C 1 := hXX 0 h0 h1
            have he4 : C 4 = C 5 := hXX 4 h4 h5
            have he5 : C 5 = C 0 := hXX 5 h5 h0
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
            · exact Bool.noConfusion (h2.symm.trans hj)
            · exact Bool.noConfusion (h3.symm.trans hj)
            · exact hne ((((rfl : C 0 = C 0)).trans (he5.symm)).trans (he4.symm)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (he5.symm)).symm
          | true =>
            have he0 : C 0 = C 1 := hXX 0 h0 h1
            have hr2 : C 1 = C 4 := by
              by_contra hne
              apply hn
              refine ⟨2,2,by omega,by omega,by omega,?_,h1,h4,hne,0,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                · exact h2
                · exact h3
              · change F 5 ≠ F 0
                rw [h5,h0]; decide
            have hr5 : C 4 = C 0 := by
              by_contra hne
              apply hn
              refine ⟨5,1,by omega,by omega,by omega,?_,h4,h0,hne,2,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                exact h5
              · change F 1 ≠ F 2
                rw [h1,h2]; decide
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
            · exact Bool.noConfusion (h2.symm.trans hj)
            · exact Bool.noConfusion (h3.symm.trans hj)
            · exact hne (((rfl : C 0 = C 0)).trans (hr5.symm)).symm
            · exact Bool.noConfusion (h5.symm.trans hj)
        | true =>
          cases h5 : F 5 with
          | false =>
            have he0 : C 0 = C 1 := hXX 0 h0 h1
            have he5 : C 5 = C 0 := hXX 5 h5 h0
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
            · exact Bool.noConfusion (h2.symm.trans hj)
            · exact Bool.noConfusion (h3.symm.trans hj)
            · exact Bool.noConfusion (h4.symm.trans hj)
            · exact hne (((rfl : C 0 = C 0)).trans (he5.symm)).symm
          | true =>
            have he0 : C 0 = C 1 := hXX 0 h0 h1
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (he0)).symm
            · exact Bool.noConfusion (h2.symm.trans hj)
            · exact Bool.noConfusion (h3.symm.trans hj)
            · exact Bool.noConfusion (h4.symm.trans hj)
            · exact Bool.noConfusion (h5.symm.trans hj)
  | true =>
    cases h2 : F 2 with
    | false =>
      cases h3 : F 3 with
      | false =>
        cases h4 : F 4 with
        | false =>
          cases h5 : F 5 with
          | false =>
            have he2 : C 2 = C 3 := hXX 2 h2 h3
            have he3 : C 3 = C 4 := hXX 3 h3 h4
            have he4 : C 4 = C 5 := hXX 4 h4 h5
            have he5 : C 5 = C 0 := hXX 5 h5 h0
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact Bool.noConfusion (h1.symm.trans hj)
            · exact hne ((((((rfl : C 0 = C 0)).trans (he5.symm)).trans (he4.symm)).trans (he3.symm)).trans (he2.symm)).symm
            · exact hne (((((rfl : C 0 = C 0)).trans (he5.symm)).trans (he4.symm)).trans (he3.symm)).symm
            · exact hne ((((rfl : C 0 = C 0)).trans (he5.symm)).trans (he4.symm)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (he5.symm)).symm
          | true =>
            have he2 : C 2 = C 3 := hXX 2 h2 h3
            have he3 : C 3 = C 4 := hXX 3 h3 h4
            have hr1 : C 0 = C 2 := by
              by_contra hne
              apply hn
              refine ⟨1,1,by omega,by omega,by omega,?_,h0,h2,hne,0,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                exact h1
              · change F 5 ≠ F 0
                rw [h5,h0]; decide
            have hr5 : C 4 = C 0 := by
              by_contra hne
              apply hn
              refine ⟨5,1,by omega,by omega,by omega,?_,h4,h0,hne,1,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                exact h5
              · change F 0 ≠ F 1
                rw [h0,h1]; decide
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact Bool.noConfusion (h1.symm.trans hj)
            · exact hne (((rfl : C 0 = C 0)).trans (hr1)).symm
            · exact hne ((((rfl : C 0 = C 0)).trans (hr1)).trans (he2)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (hr5.symm)).symm
            · exact Bool.noConfusion (h5.symm.trans hj)
        | true =>
          cases h5 : F 5 with
          | false =>
            have he2 : C 2 = C 3 := hXX 2 h2 h3
            have he5 : C 5 = C 0 := hXX 5 h5 h0
            have hr1 : C 0 = C 2 := by
              by_contra hne
              apply hn
              refine ⟨1,1,by omega,by omega,by omega,?_,h0,h2,hne,4,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                exact h1
              · change F 3 ≠ F 4
                rw [h3,h4]; decide
            have hr4 : C 3 = C 5 := by
              by_contra hne
              apply hn
              refine ⟨4,1,by omega,by omega,by omega,?_,h3,h5,hne,1,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                exact h4
              · change F 0 ≠ F 1
                rw [h0,h1]; decide
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact Bool.noConfusion (h1.symm.trans hj)
            · exact hne (((rfl : C 0 = C 0)).trans (hr1)).symm
            · exact hne ((((rfl : C 0 = C 0)).trans (he5.symm)).trans (hr4.symm)).symm
            · exact Bool.noConfusion (h4.symm.trans hj)
            · exact hne (((rfl : C 0 = C 0)).trans (he5.symm)).symm
          | true =>
            have he2 : C 2 = C 3 := hXX 2 h2 h3
            have hr1 : C 0 = C 2 := by
              by_contra hne
              apply hn
              refine ⟨1,1,by omega,by omega,by omega,?_,h0,h2,hne,0,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                exact h1
              · change F 5 ≠ F 0
                rw [h5,h0]; decide
            have hr4 : C 3 = C 0 := by
              by_contra hne
              apply hn
              refine ⟨4,2,by omega,by omega,by omega,?_,h3,h0,hne,1,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                · exact h4
                · exact h5
              · change F 0 ≠ F 1
                rw [h0,h1]; decide
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact Bool.noConfusion (h1.symm.trans hj)
            · exact hne (((rfl : C 0 = C 0)).trans (hr1)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (hr4.symm)).symm
            · exact Bool.noConfusion (h4.symm.trans hj)
            · exact Bool.noConfusion (h5.symm.trans hj)
      | true =>
        cases h4 : F 4 with
        | false =>
          cases h5 : F 5 with
          | false =>
            have he4 : C 4 = C 5 := hXX 4 h4 h5
            have he5 : C 5 = C 0 := hXX 5 h5 h0
            have hr1 : C 0 = C 2 := by
              by_contra hne
              apply hn
              refine ⟨1,1,by omega,by omega,by omega,?_,h0,h2,hne,3,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                exact h1
              · change F 2 ≠ F 3
                rw [h2,h3]; decide
            have hr3 : C 2 = C 4 := by
              by_contra hne
              apply hn
              refine ⟨3,1,by omega,by omega,by omega,?_,h2,h4,hne,1,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                exact h3
              · change F 0 ≠ F 1
                rw [h0,h1]; decide
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact Bool.noConfusion (h1.symm.trans hj)
            · exact hne (((rfl : C 0 = C 0)).trans (hr1)).symm
            · exact Bool.noConfusion (h3.symm.trans hj)
            · exact hne ((((rfl : C 0 = C 0)).trans (he5.symm)).trans (he4.symm)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (he5.symm)).symm
          | true =>
            have hr1 : C 0 = C 2 := by
              by_contra hne
              apply hn
              refine ⟨1,1,by omega,by omega,by omega,?_,h0,h2,hne,0,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                exact h1
              · change F 5 ≠ F 0
                rw [h5,h0]; decide
            have hr3 : C 2 = C 4 := by
              by_contra hne
              apply hn
              refine ⟨3,1,by omega,by omega,by omega,?_,h2,h4,hne,0,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                exact h3
              · change F 5 ≠ F 0
                rw [h5,h0]; decide
            have hr5 : C 4 = C 0 := by
              by_contra hne
              apply hn
              refine ⟨5,1,by omega,by omega,by omega,?_,h4,h0,hne,1,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                exact h5
              · change F 0 ≠ F 1
                rw [h0,h1]; decide
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact Bool.noConfusion (h1.symm.trans hj)
            · exact hne (((rfl : C 0 = C 0)).trans (hr1)).symm
            · exact Bool.noConfusion (h3.symm.trans hj)
            · exact hne (((rfl : C 0 = C 0)).trans (hr5.symm)).symm
            · exact Bool.noConfusion (h5.symm.trans hj)
        | true =>
          cases h5 : F 5 with
          | false =>
            have he5 : C 5 = C 0 := hXX 5 h5 h0
            have hr1 : C 0 = C 2 := by
              by_contra hne
              apply hn
              refine ⟨1,1,by omega,by omega,by omega,?_,h0,h2,hne,3,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                exact h1
              · change F 2 ≠ F 3
                rw [h2,h3]; decide
            have hr3 : C 2 = C 5 := by
              by_contra hne
              apply hn
              refine ⟨3,2,by omega,by omega,by omega,?_,h2,h5,hne,1,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                · exact h3
                · exact h4
              · change F 0 ≠ F 1
                rw [h0,h1]; decide
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact Bool.noConfusion (h1.symm.trans hj)
            · exact hne (((rfl : C 0 = C 0)).trans (hr1)).symm
            · exact Bool.noConfusion (h3.symm.trans hj)
            · exact Bool.noConfusion (h4.symm.trans hj)
            · exact hne (((rfl : C 0 = C 0)).trans (he5.symm)).symm
          | true =>
            have hr1 : C 0 = C 2 := by
              by_contra hne
              apply hn
              refine ⟨1,1,by omega,by omega,by omega,?_,h0,h2,hne,0,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                exact h1
              · change F 5 ≠ F 0
                rw [h5,h0]; decide
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact Bool.noConfusion (h1.symm.trans hj)
            · exact hne (((rfl : C 0 = C 0)).trans (hr1)).symm
            · exact Bool.noConfusion (h3.symm.trans hj)
            · exact Bool.noConfusion (h4.symm.trans hj)
            · exact Bool.noConfusion (h5.symm.trans hj)
    | true =>
      cases h3 : F 3 with
      | false =>
        cases h4 : F 4 with
        | false =>
          cases h5 : F 5 with
          | false =>
            have he3 : C 3 = C 4 := hXX 3 h3 h4
            have he4 : C 4 = C 5 := hXX 4 h4 h5
            have he5 : C 5 = C 0 := hXX 5 h5 h0
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact Bool.noConfusion (h1.symm.trans hj)
            · exact Bool.noConfusion (h2.symm.trans hj)
            · exact hne (((((rfl : C 0 = C 0)).trans (he5.symm)).trans (he4.symm)).trans (he3.symm)).symm
            · exact hne ((((rfl : C 0 = C 0)).trans (he5.symm)).trans (he4.symm)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (he5.symm)).symm
          | true =>
            have he3 : C 3 = C 4 := hXX 3 h3 h4
            have hr1 : C 0 = C 3 := by
              by_contra hne
              apply hn
              refine ⟨1,2,by omega,by omega,by omega,?_,h0,h3,hne,0,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                · exact h1
                · exact h2
              · change F 5 ≠ F 0
                rw [h5,h0]; decide
            have hr5 : C 4 = C 0 := by
              by_contra hne
              apply hn
              refine ⟨5,1,by omega,by omega,by omega,?_,h4,h0,hne,1,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                exact h5
              · change F 0 ≠ F 1
                rw [h0,h1]; decide
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact Bool.noConfusion (h1.symm.trans hj)
            · exact Bool.noConfusion (h2.symm.trans hj)
            · exact hne (((rfl : C 0 = C 0)).trans (hr1)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (hr5.symm)).symm
            · exact Bool.noConfusion (h5.symm.trans hj)
        | true =>
          cases h5 : F 5 with
          | false =>
            have he5 : C 5 = C 0 := hXX 5 h5 h0
            have hr1 : C 0 = C 3 := by
              by_contra hne
              apply hn
              refine ⟨1,2,by omega,by omega,by omega,?_,h0,h3,hne,4,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                · exact h1
                · exact h2
              · change F 3 ≠ F 4
                rw [h3,h4]; decide
            have hr4 : C 3 = C 5 := by
              by_contra hne
              apply hn
              refine ⟨4,1,by omega,by omega,by omega,?_,h3,h5,hne,1,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                exact h4
              · change F 0 ≠ F 1
                rw [h0,h1]; decide
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact Bool.noConfusion (h1.symm.trans hj)
            · exact Bool.noConfusion (h2.symm.trans hj)
            · exact hne (((rfl : C 0 = C 0)).trans (hr1)).symm
            · exact Bool.noConfusion (h4.symm.trans hj)
            · exact hne (((rfl : C 0 = C 0)).trans (he5.symm)).symm
          | true =>
            have hr1 : C 0 = C 3 := by
              by_contra hne
              apply hn
              refine ⟨1,2,by omega,by omega,by omega,?_,h0,h3,hne,0,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                · exact h1
                · exact h2
              · change F 5 ≠ F 0
                rw [h5,h0]; decide
            have hr4 : C 3 = C 0 := by
              by_contra hne
              apply hn
              refine ⟨4,2,by omega,by omega,by omega,?_,h3,h0,hne,1,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                · exact h4
                · exact h5
              · change F 0 ≠ F 1
                rw [h0,h1]; decide
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact Bool.noConfusion (h1.symm.trans hj)
            · exact Bool.noConfusion (h2.symm.trans hj)
            · exact hne (((rfl : C 0 = C 0)).trans (hr1)).symm
            · exact Bool.noConfusion (h4.symm.trans hj)
            · exact Bool.noConfusion (h5.symm.trans hj)
      | true =>
        cases h4 : F 4 with
        | false =>
          cases h5 : F 5 with
          | false =>
            have he4 : C 4 = C 5 := hXX 4 h4 h5
            have he5 : C 5 = C 0 := hXX 5 h5 h0
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact Bool.noConfusion (h1.symm.trans hj)
            · exact Bool.noConfusion (h2.symm.trans hj)
            · exact Bool.noConfusion (h3.symm.trans hj)
            · exact hne ((((rfl : C 0 = C 0)).trans (he5.symm)).trans (he4.symm)).symm
            · exact hne (((rfl : C 0 = C 0)).trans (he5.symm)).symm
          | true =>
            have hr5 : C 4 = C 0 := by
              by_contra hne
              apply hn
              refine ⟨5,1,by omega,by omega,by omega,?_,h4,h0,hne,1,by decide,by decide,?_⟩
              · intro j hj
                interval_cases j
                exact h5
              · change F 0 ≠ F 1
                rw [h0,h1]; decide
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact Bool.noConfusion (h1.symm.trans hj)
            · exact Bool.noConfusion (h2.symm.trans hj)
            · exact Bool.noConfusion (h3.symm.trans hj)
            · exact hne (((rfl : C 0 = C 0)).trans (hr5.symm)).symm
            · exact Bool.noConfusion (h5.symm.trans hj)
        | true =>
          cases h5 : F 5 with
          | false =>
            have he5 : C 5 = C 0 := hXX 5 h5 h0
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact Bool.noConfusion (h1.symm.trans hj)
            · exact Bool.noConfusion (h2.symm.trans hj)
            · exact Bool.noConfusion (h3.symm.trans hj)
            · exact Bool.noConfusion (h4.symm.trans hj)
            · exact hne (((rfl : C 0 = C 0)).trans (he5.symm)).symm
          | true =>
            obtain ⟨j,hj,hne⟩ := hmix
            fin_cases j
            · exact hne ((rfl : C 0 = C 0)).symm
            · exact Bool.noConfusion (h1.symm.trans hj)
            · exact Bool.noConfusion (h2.symm.trans hj)
            · exact Bool.noConfusion (h3.symm.trans hj)
            · exact Bool.noConfusion (h4.symm.trans hj)
            · exact Bool.noConfusion (h5.symm.trans hj)

end Chambers.R233s
