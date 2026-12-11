import Chambers.Hex.Lower.BaseB238

namespace Chambers.R238
open R237
variable {n : ℕ} {N : Net n}

/-- The difference between two corner contributions is exactly the signed
flux through their directed boundary edge: exits minus entries. -/
theorem passage_flux {f : Tri n} (hf : f ∈ N.faces)
    {a b c d u v : Fin n} (he : (a,b) ∈ f.dirEdges)
    (he' : (d,c) ∈ f.dirEdges) (huv : (u,v) ∈ f.dirEdges) (r r' : Fin n) :
    passage a b c d r r' v - passage a b c d r r' u =
      (if (d,c) = (u,v) then 1 else 0) - (if (a,b) = (u,v) then 1 else 0) := by
  have hd := N.distinct f hf
  rcases f with ⟨p,q,t⟩
  obtain ⟨hpq,hqt,htp⟩ := hd
  have hqp := Ne.symm hpq
  have htq := Ne.symm hqt
  have hpt := Ne.symm htp
  simp only [Tri.dirEdges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he he' huv
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases he' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases huv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp_all [passage,Prod.mk.injEq]
  all_goals omega

namespace CrossingWord
variable {m : ℕ} (R : R237.CrossingWord N m)

def edgeFlux (f : Tri n) (u v : Fin n) : ℤ := ∑ i : Fin m,
  if R.face i = f then
    (if (R.right (next i),R.left (next i)) = (u,v) then 1 else 0) -
    (if (R.left i,R.right i) = (u,v) then 1 else 0)
  else 0

theorem passageSum_flux (x : Fin m → Bool) {f : Tri n} (hf : f ∈ N.faces)
    {u v : Fin n} (huv : (u,v) ∈ f.dirEdges) :
    passageSum R x f v - passageSum R x f u = edgeFlux R f u v := by
  unfold passageSum edgeFlux
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : R.face i = f
  · simp only [hi,if_true,passageAt]
    exact passage_flux hf (hi ▸ R.enter i) (hi ▸ R.leave i) huv _ _
  · simp only [hi,if_false,sub_self]
end CrossingWord
end Chambers.R238
