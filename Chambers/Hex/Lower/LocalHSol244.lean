import Chambers.Hex.Lower.ZeroSol244
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R244Sol
open Lat R237 R238 R239 R240Sol R242O R243O R243Sol
variable {n : ℕ} {N : Net n}

theorem decorated_rotate {X : List (Cross n)} {E : List (Fin n)} (hc : Carried X E) (j : ℕ) :
    decorated (X.rotate j) (E.rotate j) = (decorated X E).rotate j := by
  simp only [decorated,List.map_rotate,List.zip_eq_zipWith]
  exact (List.zipWith_rotate_distrib _ _ _ j (by simpa using hc.length_eq)).symm

theorem H_rotate {X : List (Cross n)} {E : List (Fin n)} (hc : Carried X E) (j : ℕ) (f : Tri n) (u : Fin n) :
    H N (X.rotate j) (E.rotate j) f u = H N X E f u := by
  simp only [H,decorated_rotate hc,cycSum_rotate]

theorem decorated_append {A B : List (Cross n)} {EA EB : List (Fin n)} (hc : Carried A EA) :
    decorated (A++B) (EA++EB) = decorated A EA ++ decorated B EB := by
  simp only [decorated,List.map_append]
  exact List.zip_append (by simpa using hc.length_eq)

theorem decorated_adj {X : List (Cross n)} {E : List (Fin n)} (ha : CycAdj N X) (hc : Carried X E)
    {p : Letter n × Letter n} (hp : p∈cyc (decorated X E)) :
    ∃ F∈N.faces, p.1.1.swap∈F.dirEdges ∧ p.2.1∈F.dirEdges := by
  have he : (decorated X E).map Prod.fst = X.map Cross.e := by
    exact List.map_fst_zip (by simp [hc.length_eq])
  have hm : (p.1.1,p.2.1)∈cyc (X.map Cross.e) := by
    rw [← he,cyc_map]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  rw [cyc_map] at hm
  obtain ⟨p',hp',he'⟩ := List.mem_map.mp hm
  obtain ⟨F,hF,h1,h2⟩ := ha p' hp'
  have h1' := congrArg Prod.fst he'
  have h2' := congrArg Prod.snd he'
  change p'.1.e = p.1.1 at h1'
  change p'.2.e = p.2.1 at h2'
  exact ⟨F,hF,by rw [← h1']; exact h1,by rw [← h2']; exact h2⟩

theorem decorated_edge {X : List (Cross n)} {E : List (Fin n)} (ha : CycAdj N X) (hc : Carried X E)
    {a : Letter n} (hm : a∈decorated X E) : a.1∈dirEdges N.faces := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
  have h := decorated_adj ha hc (get_pair_mem_cyc (decorated X E) i)
  rw [hi] at h
  obtain ⟨F,hF,h1,_⟩ := h
  exact N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hF h1)

theorem faceOf_off_end {e : Fin n × Fin n} (he : e∈dirEdges N.faces) {z : Fin n}
    (hz : z=e.1 ∨ z=e.2) {f : Tri n} (hoff : z∉f.verts) : N.faceOf e.2 e.1 ≠ f := by
  intro h
  have hc := Tri.mem_verts_of_mem_dirEdges ((N.faceOf_spec (N.dirEdges_symm _ he)).2)
  rw [h] at hc
  rcases hz with rfl|rfl
  · exact hoff hc.2
  · exact hoff hc.1

theorem pairH_zero {a : Letter n} {f : Tri n} (hz : N.faceOf a.1.2 a.1.1 ≠ f) (u : Fin n) (b : Letter n) :
    pairH N f u a b=0 := by simp [pairH,hz]

theorem cycSum_zero_first {α : Type*} (h : α→α→ℤ) (L : List α)
    (hz : ∀ a∈L, ∀ b, h a b=0) : cycSum h L=0 := by
  unfold cycSum
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact hz p.1 (fst_mem_of_mem_cyc hp) p.2

theorem ps_skip_zero {α : Type*} (h : α→α→ℤ) (S : List α)
    (hz : ∀ a∈S, ∀ b, h a b=0) (a t : α) (ha : ∀ b, h a b=0) : ps h a S t=0 := by
  induction S generalizing a with
  | nil => exact ha t
  | cons b S ih =>
    simpa only [ps,ha,zero_add] using ih (fun x hx => hz x (List.mem_cons_of_mem _ hx)) b (hz b List.mem_cons_self)

theorem ps_append_zero {α : Type*} (h : α→α→ℤ) (S : List α)
    (hz : ∀ a∈S, ∀ b, h a b=0) (D : List α) (a t : α)
    (hlast : ∀ b, h ((a::D).getLast (by simp)) b=0) : ps h a (D++S) t=ps h a D t := by
  induction D generalizing a with
  | nil =>
    have ha : ∀ b, h a b=0 := hlast
    simpa only [List.nil_append,ps,ha] using ps_skip_zero h S hz a t ha
  | cons b D ih =>
    simp only [List.cons_append,ps]
    rw [ih b (by simpa using hlast)]

theorem cycSum_append_zero {α : Type*} (h : α→α→ℤ) (D S : List α)
    (hz : ∀ a∈S, ∀ b, h a b=0)
    (hlast : ∀ hn : D≠[], ∀ b, h (D.getLast hn) b=0) : cycSum h (D++S)=cycSum h D := by
  cases D with
  | nil => exact cycSum_zero_first h S hz
  | cons a D =>
    simp only [List.cons_append,cycSum_cons]
    exact ps_append_zero h S hz D a a (hlast (by simp))

theorem last_first_mem {α : Type*} {D S : List α} (hD : D≠[]) (hS : S≠[]) :
    (D.getLast hD,S.head hS)∈cyc (D++S) := by
  obtain ⟨D',a,hDa⟩ := List.eq_nil_or_concat D |>.resolve_left hD
  obtain ⟨b,S',hSb⟩ := List.exists_cons_of_ne_nil hS
  subst D S
  have hrot : ((D'++[a])++(b::S')).rotate D'.length = a::b::(S'++D') := by
    rw [List.append_assoc,List.rotate_append_length_eq]
    rfl
  have hm := mem_cyc_front a b (S'++D')
  rw [← hrot] at hm
  simpa using (mem_cyc_rotate.1 hm)

/-- Removing crossings incident to z leaves H unchanged on a face away from z.
The two letters adjacent to the removed block are included in the check. -/
theorem H_skip_star {C S : List (Cross n)} {EC ES : List (Fin n)}
    (hA : CycAdj N (C++S)) (hC : Carried C EC) (hS : Carried S ES)
    {z : Fin n} (hs : ∀ p∈S, z=p.e.1 ∨ z=p.e.2)
    {f : Tri n} (hoff : z∉f.verts) (u : Fin n) :
    H N (C++S) (EC++ES) f u = H N C EC f u := by
  have hfull : Carried (C++S) (EC++ES) := List.rel_append hC hS
  have hd := decorated_append (B:=S) (EB:=ES) hC
  let D := decorated C EC
  let V := decorated S ES
  have hstar : ∀ a∈V, z=a.1.1 ∨ z=a.1.2 := by
    intro a ha
    have he : a.1∈S.map Cross.e := by
      have hh := List.map_fst_zip (show (S.map Cross.e).length≤ES.length by simp [hS.length_eq])
      rw [← hh]
      exact List.mem_map_of_mem ha
    obtain ⟨p,hp,he⟩ := List.mem_map.mp he
    exact he ▸ hs p hp
  have hzero : ∀ a∈V, ∀ b, pairH N f u a b=0 := by
    intro a ha b
    apply pairH_zero _ u b
    apply faceOf_off_end (decorated_edge hA hfull (by rw [hd]; exact List.mem_append_right D ha))
      (hstar a ha) hoff
  by_cases hV : V=[]
  · unfold H
    rw [hd]
    change cycSum (pairH N f u) (D++V)=cycSum (pairH N f u) D
    rw [hV,List.append_nil]
  have hlast : ∀ hn : D≠[], ∀ b, pairH N f u (D.getLast hn) b=0 := by
    intro hn b
    have hp := last_first_mem hn hV
    rw [← hd] at hp
    obtain ⟨F,hF,h1,h2⟩ := decorated_adj hA hfull hp
    have hz := hstar (V.head hV) (List.head_mem hV)
    have hFne : F≠f := by
      intro he
      have hh := Tri.mem_verts_of_mem_dirEdges h2
      rw [he] at hh
      rcases hz with hz|hz <;> rw [hz] at hoff
      exacts [hoff hh.1,hoff hh.2]
    apply pairH_zero _ u b
    rw [N.faceOf_eq_of_mem hF h1]
    exact hFne
  unfold H
  rw [hd]
  exact cycSum_append_zero _ D V hzero hlast

end Chambers.R244Sol
