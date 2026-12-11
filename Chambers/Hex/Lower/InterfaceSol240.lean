import Chambers.Hex.Lower.LevelP239
import Chambers.Hex.Lower.Levels239
import Chambers.Hex.Lower.Track239

namespace Chambers.R240Sol
open Lat R237 R238 R239
variable {n : ℕ}

/-- An entry and a label in its positive support. -/
structure LEnt (n : ℕ) where
  ent : PEnt n
  label : Fin n
  positive : 0 < ent.1 label

def entries (P : List (LEnt n)) : List (PEnt n) := P.map LEnt.ent

def labels (P : List (LEnt n)) : List (Fin n) := P.map LEnt.label

def labelRow (P : List (LEnt n)) : Fin (labels P).length → Fin n := (labels P).get

/-- Item 395(b)'s labelled state, with exactly its polygon and winding requirements. -/
structure LState (N : Net n) (k : ℕ) where
  F : Tri n
  P : List (LEnt n)
  Q : Tri n → ℤ
  poly : IsPoly N k F (entries P)
  winding : N.IsWinding (labelRow P) Q

/-- Only the labelled interface in item 395(b); no track field is assumed. -/
inductive LStep {N : Net n} (k ρ : ℕ) : Option (Fin n) → LState N k → LState N k → Prop
  | rot (a b : LState N k) (e : LEnt n) (P : List (LEnt n))
      (ha : a.P = e :: P) (hb : b.P = P ++ [e]) (hF : b.F = e.ent.2)
      (hQ : b.Q = a.Q) : LStep k ρ none a b
  | edge (a b : LState N k) (A B B' C : List (LEnt n)) (u v : Fin n)
      (hF : a.F = b.F) (ha : a.P = A ++ B ++ C) (hb : b.P = A ++ B' ++ C)
      (hface : lastF (lastF a.F (entries A)) (entries B) =
        lastF (lastF a.F (entries A)) (entries B')) (huv : u ≠ v)
      (hB : ∀ e ∈ B ++ B', 0 < e.ent.1 u ∧ 0 < e.ent.1 v)
      (hQ : ∀ f ∈ N.faces, ¬(u ∈ f.verts ∧ v ∈ f.verts) → b.Q f = a.Q f) : LStep k ρ none a b
  | vertex (a b : LState N k) (A B B' C : List (LEnt n)) (z : Fin n)
      (hF : a.F = b.F) (ha : a.P = A ++ B ++ C) (hb : b.P = A ++ B' ++ C)
      (hface : lastF (lastF a.F (entries A)) (entries B) =
        lastF (lastF a.F (entries A)) (entries B'))
      (hB : ∀ e ∈ B ++ B', k - ρ ≤ e.ent.1 z)
      (hQ : ∀ f ∈ N.faces, z ∉ f.verts → b.Q f = a.Q f) : LStep k ρ (some z) a b

structure LMovie (N : Net n) (k ρ : ℕ) where
  T : ℕ
  state : ℕ → LState N k
  kind : ℕ → Option (Fin n)
  step : ∀ t < T, LStep k ρ (kind t) (state t) (state (t+1))
  start : wordP N.faces k (state 0).F (entries (state 0).P) = []
  stop : wordP N.faces k (state T).F (entries (state T).P) = []
  start_labels : ∃ r, ∀ e ∈ (state 0).P, e.label = r
  stop_labels : ∃ r, ∀ e ∈ (state T).P, e.label = r
  start_Q : (state 0).Q = 0
  sign : ℤ
  sign_eq : sign = 1 ∨ sign = -1
  stop_Q : ∀ f ∈ N.faces, (state T).Q f = sign

theorem LStep.erase {N : Net n} {k ρ : ℕ} {κ : Option (Fin n)} {a b : LState N k}
    (h : LStep k ρ κ a b) :
    PStep k ρ κ (a.F, entries a.P) (b.F, entries b.P) := by
  cases h with
  | rot a b e P ha hb hF hQ =>
    simp only [ha,hb,entries,List.map_cons,List.map_append,hF]
    exact PStep.rot a.F e.ent (entries P)
  | edge a b A B B' C u v hF ha hb hface huv hB hQ =>
    simp only [ha,hb,entries,List.map_append,← hF]
    apply PStep.edge a.F (entries A) (entries B) (entries B') (entries C) u v hface huv
    intro e he
    rw [entries,entries,← List.map_append] at he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    exact hB d hd
  | vertex a b A B B' C z hF ha hb hface hB hQ =>
    simp only [ha,hb,entries,List.map_append,← hF]
    apply PStep.vertex a.F (entries A) (entries B) (entries B') (entries C) z hface
    intro e he
    rw [entries,entries,← List.map_append] at he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    exact hB d hd

def LMovie.erase {N : Net n} {k ρ : ℕ} (M : LMovie N k ρ) : PMovie N k ρ where
  T := M.T
  w t := ((M.state t).F, entries (M.state t).P)
  kind := M.kind
  poly t _ := (M.state t).poly
  step t ht := (M.step t ht).erase
  start := M.start
  stop := M.stop

theorem row_cast {a b : ℕ} (N : Net n) (h : a = b) (r : Fin b → Fin n) :
    N.IsRow (fun i => r (Fin.cast h i)) ↔ N.IsRow r := by
  subst b
  rfl

theorem winding_cast {a b : ℕ} (N : Net n) (h : a = b) (r : Fin b → Fin n) (Q : Tri n → ℤ) :
    N.IsWinding (fun i => r (Fin.cast h i)) Q ↔ N.IsWinding r Q := by
  subst b
  rfl

/-- Compose the positive list theorem with Opus's list-endpoint interface. -/
theorem part3 (N : Net n) (k : ℕ) : Part3 N k := by
  intro X hA _ lam hp E hE
  have hlen := List.Forall₂.length_eq hE
  let r : Fin X.length → Fin n := fun i => E.get (Fin.cast hlen i)
  have hr : ∀ i, r i = (X.get i).e.1 ∨ r i = (X.get i).e.2 := by
    intro i
    have h := (List.forall₂_iff_get.mp hE).2 i.val i.isLt (by omega)
    simpa [r, List.get_eq_getElem] using h
  have hnet (u v : Fin n) : netOf X u v = netX X (u,v) := by
    unfold netOf netX xsgn edgeVec
    simp only [Prod.mk.injEq]
    congr 2
    funext c
    rcases c with ⟨⟨a,b⟩,x⟩
    simp [Prod.mk.injEq,eq_comm,and_comm]
  have hl : ∀ u v, (u,v) ∈ dirEdges N.faces → lam u - lam v = -netOf X u v := by
    intro u v huv
    rw [hnet]
    have h := hp (u,v) huv
    dsimp at h
    omega
  obtain ⟨_, hQ, hlev⟩ := levels_of_list_positive X hA r hr lam hl
  have hrow : N.IsRow r := by
    have h := (crossingWordOf X hA).row_valid (endChoice X r)
    rwa [endChoice_row X hA r hr] at h
  refine ⟨(row_cast N hlen E.get).mp hrow, _, (winding_cast N hlen E.get _).mp hQ, ?_⟩
  intro v hv f hf hvf
  have h := hlev v (by intro i hi; exact hv (hi ▸ E.get_mem (Fin.cast hlen i)))
  exact (Finset.mem_filter.mp h).2.2 f hf hvf

end Chambers.R240Sol
