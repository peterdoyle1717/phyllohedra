import Chambers.SixNet.Upper.NoChord223
import Chambers.SixNet.Upper.Sector223o

namespace Chambers.R224
open PC Classical
open R223 (prev next_prev prev_next firstSpoke secondSpoke succ_spoke_injective)
variable {n d : ℕ} {N : Net n} {s : Fin d → Fin n} {G : Finset (Tri n)}
  {σ : Equiv.Perm (Fin d)} {k : Fin d → ℕ}

theorem state_row (H : R223o.SectorState N s G σ k) : N.IsRow s := H.1

theorem state_moving (H : R223o.SectorState N s G σ k) : ∀ i, s i ≠ s (next i) := H.2.1

theorem state_endpoint (H : R223o.SectorState N s G σ k) (i : Fin d) :
    (N.succAt (s i))^[k i] (s (next i)) = s (prev (σ i)) :=
  H.2.2.2.2.1 i (prev (σ i)) (next_prev _)

theorem state_corner (H : R223o.SectorState N s G σ k) (i : Fin d) (t : ℕ) (ht : t < k i) :
    N.faceOf (s i) ((N.succAt (s i))^[t] (s (next i))) ∈ G :=
  H.2.2.2.2.2.1 i t ht

theorem state_cover (H : R223o.SectorState N s G σ k) (v x : Fin n)
    (he : (v,x) ∈ dirEdges N.faces) (hv : ∃ i, s i = v) (hf : N.faceOf v x ∈ G) :
    ∃ i t, t < k i ∧ s i = v ∧ (N.succAt v)^[t] (s (next i)) = x :=
  H.2.2.2.2.2.2.2.1 v x he hv hf

/-- Clause (2d) excludes both orientations of a support edge directly. -/
theorem inner_spoke_not_support (H : R223o.SectorState N s G σ k)
    (_hσ : σ = 1) (hk : ∀ i, k i = 3)
    (i : Fin d) (a : ℕ) (ha : 0 < a) (ha3 : a < 3) :
    ¬ Net.SuppEdge s (s i) ((N.succAt (s i))^[a] (s (next i))) := by
  have hplan := H.2.2.2.2.2.2.2.2.1 i a ha (by rw [hk]; exact ha3)
  rintro ⟨j,_,h | h⟩
  · exact (hplan j h.1).1 h.2.symm
  · exact (hplan (next j) h.2).2 j rfl h.1.symm

theorem three_compat (H : R223o.SectorState N s G σ k) (hσ : σ=1) (hk : ∀ i,k i=3) (i : Fin d) :
    firstSpoke N s i = secondSpoke N s (next i) := by
  have he : ∀ j, (s j,s (next j)) ∈ dirEdges N.faces :=
    fun j => ((state_row H) j).resolve_left ((state_moving H) j)
  have ht : R182.ThreeSector N s := by
    intro j
    have hh := state_endpoint H (next j)
    simpa only [hk,hσ,Equiv.Perm.one_apply,prev_next] using hh
  exact R182.screw_compat s he ht i

theorem first_rotation (H : R223o.SectorState N s G σ k) (i : Fin d) :
    N.succAt (firstSpoke N s i) (s i) = s (next i) := by
  have he : (s i,s (next i)) ∈ dirEdges N.faces := ((state_row H) i).resolve_left ((state_moving H) i)
  exact N.succAt_eq_of_mem (R182.link_rotate (R182.link_rotate
    (N.mem_linkOf_succAt (N.mem_linkSupport_iff.mpr he))))

/-- A type-one chord gives a type-two chord after advancing its first end. -/
theorem chord_one_step (H : R223o.SectorState N s G σ k) (hσ : σ=1) (hk : ∀ i,k i=3)
    (i j : Fin d) (h1 : firstSpoke N s i=s j) (h2 : firstSpoke N s j=s i) :
    secondSpoke N s (next i)=s j ∧ secondSpoke N s j=s (next i) := by
  refine ⟨(three_compat H hσ hk i).symm.trans h1,?_⟩
  change N.succAt (s j) (firstSpoke N s j)=s (next i)
  rw [h2,← h1]
  exact first_rotation H i

/-- A type-two chord gives a type-one chord after retreating its second end. -/
theorem chord_two_step (H : R223o.SectorState N s G σ k) (hσ : σ=1) (hk : ∀ i,k i=3)
    (i j : Fin d) (h1 : secondSpoke N s i=s j) (h2 : secondSpoke N s j=s i) :
    firstSpoke N s i=s (prev j) ∧ firstSpoke N s (prev j)=s i := by
  have hp : firstSpoke N s (prev j)=s i := by
    simpa only [next_prev] using (three_compat H hσ hk (prev j)).trans (by simpa only [next_prev] using h2)
  refine ⟨?_,hp⟩
  have he : (s (prev j),s (next (prev j))) ∈ dirEdges N.faces :=
    ((state_row H) (prev j)).resolve_left ((state_moving H) (prev j))
  have hi : (s i,s (prev j)) ∈ dirEdges N.faces := by
    have hh := N.dirEdges_symm _ (N.succAt_mem he)
    change (firstSpoke N s (prev j),s (prev j)) ∈ dirEdges N.faces at hh
    simpa only [hp] using hh
  have hx : (s i,firstSpoke N s i) ∈ dirEdges N.faces :=
    N.succAt_mem (((state_row H) i).resolve_left ((state_moving H) i))
  apply succ_spoke_injective hx hi
  change secondSpoke N s i = _
  rw [h1]
  have hh := first_rotation H (prev j)
  simpa only [hp,next_prev] using hh.symm

/-- There are no paired material chords. Induction is on the number of forward
slot steps between their endpoints; the old row may repeat vertex labels. -/
theorem no_paired_chord (H : R223o.SectorState N s G σ k) (hσ : σ=1) (hk : ∀ i,k i=3) :
    ∀ i j, ¬ ((firstSpoke N s i=s j ∧ firstSpoke N s j=s i) ∨
      (secondSpoke N s i=s j ∧ secondSpoke N s j=s i)) := by
  suffices key : ∀ m i, ¬ ((firstSpoke N s i=s (next^[m] i) ∧ firstSpoke N s (next^[m] i)=s i) ∨
      (secondSpoke N s i=s (next^[m] i) ∧ secondSpoke N s (next^[m] i)=s i)) by
    intro i j
    obtain ⟨m,hm⟩ := R194.next_reaches i j
    simpa only [hm] using key m i
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i hch
    by_cases hm0 : m=0
    · subst m
      have he : (s i,s (next i)) ∈ dirEdges N.faces := ((state_row H) i).resolve_left ((state_moving H) i)
      rcases hch with hch | hch
      · have hh := N.dirEdge_ne (N.succAt_mem he)
        exact hh (by simpa [firstSpoke] using hch.1.symm)
      · have hh := N.dirEdge_ne (N.succAt_mem (N.succAt_mem he))
        exact hh (by simpa [secondSpoke,firstSpoke] using hch.1.symm)
    · rcases hch with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · have hp := chord_one_step H hσ hk i (next^[m] i) h1 h2
        have heq : next^[m-1] (next i) = next^[m] i := by
          rw [← Function.iterate_succ_apply]
          congr 1
          omega
        apply ih (m-1) (by omega) (next i)
        exact Or.inr (by simpa only [heq] using hp)
      · have hp := chord_two_step H hσ hk i (next^[m] i) h1 h2
        have heq : prev (next^[m] i)=next^[m-1] i := by
          have hh : m=(m-1)+1 := by omega
          rw [hh,Function.iterate_succ_apply',prev_next]
          congr 1
        apply ih (m-1) (by omega) i
        exact Or.inl (by simpa only [heq] using hp)

/-- Every type-one internal spoke is off the entire row. The far sector is
found by the corner atlas, rather than selected by original vertex label. -/
theorem firstSpoke_off_row (H : R223o.SectorState N s G σ k) (hσ : σ=1) (hk : ∀ i,k i=3)
    (i j : Fin d) : firstSpoke N s i ≠ s j := by
  intro hij
  have he : (s i,s (next i)) ∈ dirEdges N.faces := ((state_row H) i).resolve_left ((state_moving H) i)
  have hx : (s j,s i) ∈ dirEdges N.faces := by
    rw [← hij]
    exact N.dirEdges_symm _ (N.succAt_mem he)
  have hF : N.faceOf (s j) (s i) ∈ G := by
    rw [← hij]
    have hh := N.faceOf_succAt he
    rw [firstSpoke,hh]
    exact state_corner H i 0 (by rw [hk]; omega)
  obtain ⟨l,b,hblt,hl,hb⟩ := state_cover H (s j) (s i) hx ⟨j,rfl⟩ hF
  have hb3 : b<3 := by simpa only [hk] using hblt
  have hn : ¬ Net.SuppEdge s (s i) (s j) := by
    have hh := inner_spoke_not_support H hσ hk i 1 (by omega) (by omega)
    change ¬ Net.SuppEdge s (s i) (firstSpoke N s i) at hh
    simpa only [hij] using hh
  have hbl : (N.succAt (s l))^[b] (s (next l))=s i := by simpa only [hl] using hb
  have hb0 : b≠0 := by
    intro hb0
    have hout : s (next l)=s i := by simpa only [hb0,Function.iterate_zero,Function.id_def] using hbl
    exact hn ⟨l,(state_moving H) l,Or.inr ⟨hl, hout⟩⟩
  have hb2 : b≠2 := by
    intro hb2
    have hlast : s (prev l)=s (next i) := by
      have hh := state_endpoint H l
      have hr := first_rotation H i
      change N.succAt (firstSpoke N s i) (s i)=s (next i) at hr
      have hh' : N.succAt (s l) ((N.succAt (s l))^[2] (s (next l)))=s (prev l) := by
        simpa only [hk,hσ,Equiv.Perm.one_apply,Function.iterate_succ_apply'] using hh
      rw [hij,← hl] at hr
      rw [hb2] at hbl
      rw [hbl] at hh'
      exact hh'.symm.trans hr
    have hs : Net.SuppEdge s (s (next i)) (s j) :=
      ⟨prev l,(state_moving H) (prev l),Or.inl ⟨hlast,by simpa only [next_prev] using hl⟩⟩
    have hh := inner_spoke_not_support H hσ hk (next i) 2 (by omega) (by omega)
    apply hh
    have hc := three_compat H hσ hk i
    have hc' : (N.succAt (s (next i)))^[2] (s (next (next i)))=s j := by
      change secondSpoke N s (next i)=s j
      exact hc.symm.trans hij
    simpa only [hc'] using hs
  have hb1 : b=1 := by omega
  have hpair : firstSpoke N s l=s i := by
    simpa only [hb1,Function.iterate_one,firstSpoke] using hbl
  exact no_paired_chord H hσ hk i l (Or.inl ⟨hij.trans hl.symm,hpair⟩)

/-- The full no-chord conclusion: both interior spokes of every all-three
sector are off all old material slots. -/
theorem no_chord (H : R223o.SectorState N s G σ k) (hσ : σ=1) (hk : ∀ i,k i=3)
    (i j : Fin d) : firstSpoke N s i ≠ s j ∧ secondSpoke N s i ≠ s j := by
  refine ⟨firstSpoke_off_row H hσ hk i j,?_⟩
  have hh := firstSpoke_off_row H hσ hk (prev i) j
  have hc := three_compat H hσ hk (prev i)
  rw [next_prev] at hc
  rw [← hc]
  exact hh

end Chambers.R224
