import Chambers.Hex.Lower.LocalitySol240

set_option maxHeartbeats 4000000
namespace Chambers.R240Sol
open Lat R237 R238 R239
variable {n : ℕ} {N : Net n}

def TracksState {k : ℕ} (a : LState N k) (lam : Fin n → ℤ) : Prop :=
  ∀ f ∈ N.faces, ∀ u, Corner f u → a.Q f = lam u - correction (N := N) k a.P f u

theorem LStep.tracks {k ρ : ℕ} (hk : 1 ≤ k) (hρk : ρ < k)
    {κ : Option (Fin n)} {a b : LState N k} (hs : LStep k ρ κ a b)
    {lam lam' : Fin n → ℤ} (hp' : IsPot N (wordP N.faces k b.F (entries b.P)) lam')
    (hoff : ∀ u, κ ≠ some u → lam' u = lam u) (ha : TracksState a lam) : TracksState b lam' := by
  cases hs with
  | rot a b e P hPa hPb hF hQ =>
    intro f hf u hu
    rw [hQ,ha f hf u hu,hoff u (by simp)]
    congr 1
    have hc := correction_rotate (N := N) k (e :: P) 1 f u
    simpa only [hPa,hPb,List.rotate_cons_succ,List.rotate_zero] using hc.symm
  | edge a b A B B' C u v hF hPa hPb hface huv hB hQ =>
    obtain ⟨c,hc⟩ := state_normalization hk b lam' hp'
    obtain ⟨f,hf,huf⟩ := exists_face_off N u
    have hpA : IsPoly N k a.F (entries (A ++ B ++ C)) := by simpa only [hPa] using a.poly
    have hpB : IsPoly N k a.F (entries (A ++ B' ++ C)) := by simpa only [hPb,← hF] using b.poly
    have he := correction_replace hk hpA hpB hface (fun e he => (hB e he).1) hf huf f.1
    have hQa := ha f hf f.1 (Or.inl rfl)
    have hQb := hc f hf f.1 (Or.inl rfl)
    have hQeq := hQ f hf (fun h => huf h.1)
    have hlam := hoff f.1 (by simp)
    rw [← hPa,← hPb] at he
    have hc0 : c = 0 := by omega
    intro g hg w hw
    simpa only [hc0,add_zero] using hc g hg w hw
  | vertex a b A B B' C z hF hPa hPb hface hB hQ =>
    obtain ⟨c,hc⟩ := state_normalization hk b lam' hp'
    obtain ⟨f,hf,hzf⟩ := exists_face_off N z
    have hpA : IsPoly N k a.F (entries (A ++ B ++ C)) := by simpa only [hPa] using a.poly
    have hpB : IsPoly N k a.F (entries (A ++ B' ++ C)) := by simpa only [hPb,← hF] using b.poly
    have hpos : ∀ e ∈ B ++ B', 0 < e.ent.1 z := by
      intro e he
      have h := hB e he
      omega
    have he := correction_replace hk hpA hpB hface hpos hf hzf f.1
    have hQa := ha f hf f.1 (Or.inl rfl)
    have hQb := hc f hf f.1 (Or.inl rfl)
    have hQeq := hQ f hf hzf
    have hz : some z ≠ some f.1 := by
      intro heq
      have heq' : z = f.1 := Option.some.inj heq
      exact hzf (by simp [heq',Tri.verts])
    have hlam := hoff f.1 hz
    rw [← hPa,← hPb] at he
    have hc0 : c = 0 := by omega
    intro g hg w hw
    simpa only [hc0,add_zero] using hc g hg w hw

theorem LMovie.track_potential {k ρ : ℕ} (M : LMovie N k ρ) {lam : ℕ → Fin n → ℤ}
    (ht : M.erase.Track lam) {t : ℕ} (htT : t ≤ M.T) :
    IsPot N (wordP N.faces k (M.state t).F (entries (M.state t).P)) (lam t) := by
  cases t with
  | zero =>
    rw [ht.1,M.start]
    intro d hd
    simp [netX]
  | succ t => exact (ht.2 t (by change t < M.T; omega)).1

/-- The corrected track throughout the labelled movie. -/
theorem LMovie.tracks {k ρ : ℕ} (hk : 1 ≤ k) (hρk : ρ < k) (M : LMovie N k ρ)
    {lam : ℕ → Fin n → ℤ} (ht : M.erase.Track lam) :
    ∀ t ≤ M.T, TracksState (M.state t) (lam t) := by
  intro t
  induction t with
  | zero =>
    intro ht0 f hf u hu
    rw [M.start_Q,ht.1]
    have hc := correction_constant_empty (M.state 0).poly.closed M.start M.start_labels hf u
    simp only [Pi.zero_apply,hc,sub_self]
  | succ t ih =>
    intro hT
    apply (M.step t (by omega)).tracks hk hρk (M.track_potential ht hT)
      (ht.2 t (by change t < M.T; omega)).2 (ih (by omega))

/-- **P′, the end of every tracked potential.** -/
theorem theoremP'_hend {k ρ : ℕ} (hk : 1 ≤ k) (hρk : ρ < k) (M : LMovie N k ρ)
    (lam : ℕ → Fin n → ℤ) (ht : M.erase.Track lam) : ∀ u, lam M.T u = M.sign := by
  intro u
  obtain ⟨f,hf,hu⟩ := N.exists_face_of_vertex u
  have h := M.tracks hk hρk ht M.T le_rfl f hf u (by simpa [Corner,Tri.verts] using hu)
  have hc := correction_constant_empty (M.state M.T).poly.closed M.stop M.stop_labels hf u
  rw [M.stop_Q f hf,hc,sub_zero] at h
  exact h.symm

/-- **P′ combined with Theorem P**, with Part3 and hend discharged. -/
theorem theoremP' (N : Net n) (h6 : N.SixNet) {k ρ m : ℕ}
    (hk : 1 ≤ k) (hρ : 1 ≤ ρ) (hρk : 2 * ρ < k) (M : LMovie N k ρ)
    (hlen : ∀ t ≤ M.T, lenP (entries (M.state t).P) < 2 * ((k - 2 * ρ : ℕ) : ℤ) * m) :
    ¬ ((m : ℕ∞) ≤ N.balLen) := by
  apply Lat.theoremP N h6 hk hρ hρk (part3 N k) M.erase hlen
  intro lam ht
  refine ⟨M.sign,?_,theoremP'_hend hk (by omega) M lam ht⟩
  rcases M.sign_eq with h | h <;> omega

end Chambers.R240Sol
