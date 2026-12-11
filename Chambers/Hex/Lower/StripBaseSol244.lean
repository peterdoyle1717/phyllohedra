import Chambers.Hex.Lower.SupportCalSol244
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R244Sol
open Lat R237 R238 R239 R240Sol R242Sol R242O R243O R243Sol
variable {n : ℕ} {N : Net n}

/-- Empty words stand for all constant rows. -/
def Represents {c d : ℕ} (L : CarriedLoop N c) (r : Fin d→Fin n) : Prop :=
  if L.E=[] then ∃ a, ∀ i, r i=a else Carries L.E r

theorem constant_carries {c : ℕ} (hc : 0<c) (a : Fin n) : Carries [a] (fun _ : Fin c => a) := by
  have hne : List.ofFn (fun _ : Fin c => a)≠[] := by intro he; have := congrArg List.length he; simp at this; omega
  obtain ⟨z,L,hL⟩ := List.exists_cons_of_ne_nil hne
  have hz : z=a := by
    have hm : z∈List.ofFn (fun _ : Fin c => a) := hL.symm ▸ List.mem_cons_self
    exact (List.mem_ofFn.mp hm).choose_spec.symm
  refine ⟨0,?_⟩
  simp only [List.rotate_zero]
  rw [hL,hz]
  rw [show red [a]=[a] by simp [red,keepAux]]
  apply red_const
  intro z hz
  have hm : z∈List.ofFn (fun _ : Fin c => a) := hL.symm ▸ List.mem_cons_of_mem _ hz
  exact (List.mem_ofFn.mp hm).choose_spec.symm

theorem represents_winding {c d : ℕ} (L : CarriedLoop N c) {lam : Fin n→ℤ}
    (hp : IsPot N L.X lam) {r : Fin d→Fin n} (hr : Represents L r) :
    N.IsWinding r (fun f => -q L lam f) := by
  by_cases he : L.E=[]
  · obtain ⟨a,ha⟩ := (if_pos he).mp hr
    have hh := q_winding L hp
    rw [he] at hh
    intro e
    have hq := hh e
    simp only [Track.listChain,cycSum,cyc,List.map_nil,List.sum_nil,neg_zero] at hq
    simp only [neg_mul,Finset.sum_neg_distrib,hq,neg_zero]
    unfold Net.walkChain
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro i _
    rw [ha i,ha (next i),SixNetLower.edgeVec_self]
  · exact negativeWinding_carries ((if_neg he).mp hr) (q_winding L hp)

def constantStrip {c : ℕ} (a b : Fin n) (hab : N.Near a b) : Strip N c where
  sweep := twoRows N (fun _ => a) (fun _ => b) (fun _ => false)
  rows := by
    intro t
    change N.IsRow (if t.val=0 then (fun _=>a) else (fun _=>b))
    split_ifs <;> exact fun _=>Or.inl rfl
  vertical := by intro t i; simpa [twoRows] using hab
  spans := by
    intro x hx
    simp only [EdgeSweep.triangles,List.mem_flatMap,List.mem_finRange,true_and,twoRows_square,
      squareTriangles, Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hx
    obtain ⟨t,i,rfl|rfl⟩ := hx
    · exact Or.inl ⟨rfl,hab⟩
    · exact Or.inr (Or.inl ⟨rfl,Net.near_symm hab⟩)

theorem constantStrip_count {c : ℕ} (a b : Fin n) (hab : N.Near a b) {f : Tri n} (hf : f∈N.faces) :
    (constantStrip (c:=c) a b hab).sweep.signedCount f=0 := by
  rw [show (constantStrip (c:=c) a b hab).sweep=twoRows N (fun _=>a) (fun _=>b) (fun _=>false) from rfl,
    twoRows_count]
  apply Finset.sum_eq_zero
  intro i _
  simp [squareCount,squareTriangles,fm_zero hf]

theorem constants_join {c : ℕ} (a b : Fin n) :
    ZeroJoin (N:=N) (fun _ : Fin c=>a) (fun _=>b) := by
  have hr := (SimpleGraph.reachable_iff_reflTransGen a b).1 (N.connected.preconnected a b)
  induction hr with
  | refl => exact ZeroJoin.refl _ (fun _=>Or.inl rfl)
  | tail _ hab ih =>
    have hh : ZeroJoin (N:=N) (fun _ : Fin c=>_) (fun _=>_) :=
      ⟨constantStrip _ _ (near_of_adj N hab),rfl,rfl,fun _ hf=>constantStrip_count _ _ _ hf⟩
    exact ih.trans hh

/-- A row carrying `[a]` represents any carried loop with an empty list of ends. -/
theorem represents_empty_of_singleton {c d : ℕ} (L : CarriedLoop N c) (hE : L.E=[])
    {r : Fin d→Fin n} {a : Fin n} (hr : Carries [a] r) : Represents L r := by
  simp only [Represents,hE,if_pos]
  exact ⟨a,carries_singleton hr⟩

end Chambers.R244Sol
