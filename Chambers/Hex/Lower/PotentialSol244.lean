import Chambers.Hex.Lower.LocalHSol244
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R244Sol
open Lat R237 R238 R239 R240Sol R242O R243O R243Sol
variable {n : ℕ} {N : Net n}

/-- The crossing flux of a cyclic dual word sums to zero round every coarse face. -/
theorem cyc_flux {X : List (Cross n)} (ha : CycAdj N X) {f : Tri n} (hf : f∈N.faces) :
    (f.dirEdges.map (netX X)).sum=0 := by
  let R := crossingWordOf X ha
  let x : Fin X.length→Bool := fun _=>true
  have hn (u v : Fin n) : CW.net R u v=netX X (u,v) := by
    rw [netOf_bridge]
    unfold netOf netX xsgn edgeVec
    simp only [Prod.mk.injEq]
    congr 2
    funext c
    rcases c with ⟨⟨a,b⟩,y⟩
    simp [eq_comm,and_comm]
  have hd {u v : Fin n} (he : (u,v)∈f.dirEdges) :
      CrossingWord.passageSum R x f v-CrossingWord.passageSum R x f u=netX X (u,v) := by
    rw [CrossingWord.passageSum_flux R x hf he,CW.flux_net R hf he,hn]
  rcases f with ⟨a,b,c⟩
  have h1 := hd (u:=a) (v:=b) (by simp [Tri.dirEdges])
  have h2 := hd (u:=b) (v:=c) (by simp [Tri.dirEdges])
  have h3 := hd (u:=c) (v:=a) (by simp [Tri.dirEdges])
  simp only [Tri.dirEdges,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem netX_off_star (S : List (Cross n)) (z : Fin n)
    (hs : ∀ p∈S, z=p.e.1 ∨ z=p.e.2) (d : Fin n×Fin n) (h1 : d.1≠z) (h2 : d.2≠z) : netX S d=0 := by
  unfold netX
  apply List.sum_eq_zero
  intro t ht
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  have hn : p.e≠d := by
    intro he
    rcases hs p hp with hz|hz <;> rw [he] at hz
    exacts [h1 hz.symm,h2 hz.symm]
  have hn' : p.e≠d.swap := by
    intro he
    rcases hs p hp with hz|hz <;> rw [he] at hz
    exacts [h2 hz.symm,h1 hz.symm]
  simp [xsgn,hn,hn']

/-- The literal vertex constructor transports potentials off its marked vertex.
This includes the empty common word and empty window words. -/
theorem star_potential {C S S' : List (Cross n)}
    (ha : CycAdj N (C++S)) (ha' : CycAdj N (C++S')) (z : Fin n)
    (hs : ∀ p∈S++S', z=p.e.1 ∨ z=p.e.2) {lam : Fin n→ℤ}
    (hp : IsPot N (C++S) lam) :
    ∃ lam', IsPot N (C++S') lam' ∧ ∀ u, u≠z → lam' u=lam u := by
  let D : Fin n×Fin n→ℤ := fun d=>netX (C++S) d-netX (C++S') d
  have hD0 (d : Fin n×Fin n) (h1 : d.1≠z) (h2 : d.2≠z) : D d=0 := by
    simp only [D,netX_append,
      netX_off_star S z (fun p hp=>hs p (List.mem_append_left _ hp)) d h1 h2,
      netX_off_star S' z (fun p hp=>hs p (List.mem_append_right _ hp)) d h1 h2]
    ring
  have hswap (d : Fin n×Fin n) : D d.swap= -D d := by
    simp only [D,netX_swap]
    ring
  have hflux {f : Tri n} (hf : f∈N.faces) : (f.dirEdges.map D).sum=0 := by
    rw [show D=(fun d=>netX (C++S) d-netX (C++S') d) from rfl,sum_map_sub',cyc_flux ha hf,cyc_flux ha' hf]
    rfl
  obtain ⟨a0,ha0⟩ : ∃ a0, a0∈linkSupport N.faces z := by
    have h3 := (N.link z).1
    unfold linkSupport
    obtain ⟨p,hp⟩ := List.exists_mem_of_length_pos (by omega : 0<(linkOf N.faces z).length)
    exact ⟨p.1,List.mem_map.mpr ⟨p,hp,rfl⟩⟩
  have hstep (x y : Fin n) (hxy : LinkRel N.faces z x y) : D (z,x)=D (z,y) := by
    obtain ⟨g,hg,hl⟩ := List.mem_filterMap.mp hxy
    have hf := hflux hg
    rw [sum_link hl] at hf
    obtain ⟨s1,s2,s3⟩ := linkAt_spec3 hl
    have n1 := dart_ne (N.distinct g hg) s1
    have n3 := dart_ne (N.distinct g hg) s3
    have hz := hD0 (x,y) (Ne.symm n1) n3
    have hsw := hswap (z,y)
    simp only [Prod.swap_prod_mk] at hsw
    omega
  have hconst (a : Fin n) (ha : a∈linkSupport N.faces z) : D (z,a)=D (z,a0) := by
    have hh := (N.link z).2 a ha a0 ha0
    clear ha ha0
    induction hh with
    | refl => rfl
    | tail _ hxy ih => exact ih.trans (hstep _ _ hxy)
  refine ⟨fun u=>if u=z then lam z+D (z,a0) else lam u,?_,fun u hu=>by simp [hu]⟩
  intro d hd
  have hdist : d.1≠d.2 := by
    obtain ⟨g,hg,hdg⟩ := List.mem_flatMap.mp hd
    exact dart_ne (N.distinct g hg) hdg
  have hpd := hp d hd
  rcases d with ⟨x,y⟩
  dsimp only at hdist hpd ⊢
  by_cases hx : x=z
  · subst x
    have hh := hconst y (spoke_mem_support N hd)
    dsimp only [D] at hh
    rw [if_pos rfl,if_neg (Ne.symm hdist)]
    dsimp only [D]
    omega
  · by_cases hy : y=z
    · subst y
      have hh := hconst x (spoke_mem_support N (N.dirEdges_symm _ hd))
      have hsw := hswap (z,x)
      simp only [Prod.swap_prod_mk] at hsw
      rw [if_neg hx,if_pos rfl]
      dsimp only [D] at hh hsw ⊢
      omega
    · have hh := hD0 (x,y) hx hy
      rw [if_neg hx,if_neg hy]
      dsimp only [D] at hh
      omega

end Chambers.R244Sol
