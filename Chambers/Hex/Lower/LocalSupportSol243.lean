import Chambers.Hex.Lower.GeometryCountSol243
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R243Sol
open Lat R237 R238 R239 R240Sol R241Sol R242Sol
variable {n : ℕ} {N : Net n}

/-- A one-entry change always has an untouched face: both triangles contain a. -/
theorem change_untouched (p a b q : Fin n)
    (hp : R242O.InFace N p a b) (hq : R242O.InFace N a q b) :
    ∃ g ∈ N.faces, faceMatch (p,a,b) g + faceMatch (a,q,b) g = 0 := by
  obtain ⟨F,hF,hpF,haF,hbF⟩ := inFace_corners hp
  obtain ⟨G,hG,haG,hqG,hbG⟩ := inFace_corners hq
  obtain ⟨g,hg,hag⟩ := exists_face_off N a
  have hFg : F ≠ g := by
    intro he
    subst F
    apply hag
    simpa [Corner,Tri.verts] using haF
  have hGg : G ≠ g := by
    intro he
    subst G
    apply hag
    simpa [Corner,Tri.verts] using haG
  exact ⟨g,hg,change_off_faces hF hG hg hpF haF hbF haG hqG hbG hFg hGg⟩

/-- A return contraction counts only on its outer face. -/
theorem return_off_face {f g : Tri n} (hf : f∈N.faces) (hg : g∈N.faces) (hfg : f≠g)
    {r₀ ra rb r₁ : Fin n} (h₀ : Corner f r₀) (ha : Corner f ra)
    (hb : Corner f rb) (h₁ : Corner f r₁) :
    faceMatch (r₀,ra,rb) g + faceMatch (r₀,rb,r₁) g = 0 := by
  rw [match_off_face hf hg hfg h₀ ha hb,match_off_face hf hg hfg h₀ hb h₁]
  rfl

/-- For an endpoint change of one crossing, q changes by its two triangles on every face. -/
theorem crossing_change_q {m : ℕ} (R : CrossingWord N m) (lam : Fin n → ℤ)
    (x y : Fin m → Bool) (j : Fin m) (b : Fin n)
    (hy : R.row y=replaceSlot (R.row x) j b) {f : Tri n} (hf : f∈N.faces) :
    CW.q R lam y f-CW.q R lam x f =
      faceMatch (R.row x (previous j),R.row x j,b) f +
        faceMatch (R.row x j,R.row x (next j),b) f := by
  rw [crossing_change_count R x y j b hy hf f.1,CW.q,CW.q]
  ring

/-- Any other negative winding agrees globally after this explicit local check. -/
theorem counted_change_one_face {c : ℕ} {E E' D W W'}
    (h : CountedJ N c E E' D)
    (hW : Track.NegativeWinding (N := N) E W)
    (hW' : Track.NegativeWinding (N := N) E' W')
    {f : Tri n} (hf : f∈N.faces) (hD : D f=0) (hunchanged : W f=W' f) :
    ∀ g∈N.faces, D g=W' g-W g := by
  have hh := h.identify hW hW' E'.get (List.ofFn_get E') hf (by rw [hD,add_zero,hunchanged])
  intro g hg
  have := hh g hg
  omega
end Chambers.R243Sol
