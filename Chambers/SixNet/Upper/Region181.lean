import Chambers.SixNet.Upper.Audit180

/-! Face and edge incidence counts for a disc with a simple boundary. All data
are finite subsets of the original net. The local link equations and Euler
characteristic are explicit hypotheses; existence and preservation of these
properties during a peel are not assumed or proved by this file. -/
namespace Chambers.R181
variable {n : ℕ}

/-- Number of faces of the supplied finite face set incident with `v`, as an
integer. No choice of a sector or winding level is made. -/
def faceFan (F : Finset (Tri n)) (v : Fin n) : ℤ :=
  ∑ f ∈ F, if v ∈ f.verts then 1 else 0

/-- Counting face corners in the actual face set: three per genuine face. -/
theorem sum_faceFan (N : Net n) (F : Finset (Tri n)) (V : Finset (Fin n))
    (hF : ∀ f ∈ F, f ∈ N.faces) (hV : ∀ f ∈ F, f.verts ⊆ V) :
    ∑ v ∈ V, faceFan F v = 3*(F.card : ℤ) := by
  unfold faceFan
  rw [Finset.sum_comm]
  calc
    _ = ∑ f ∈ F, (3 : ℤ) := by
      apply Finset.sum_congr rfl
      intro f hf
      have he : V.filter (fun v => v ∈ f.verts) = f.verts := by
        ext v
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2,fun h => ⟨hV f hf h,h⟩⟩
      rw [Finset.sum_boole,he,R179.card_verts (N.distinct f (hF f hf))]
      norm_num
    _ = _ := by simp; ring

end Chambers.R181
