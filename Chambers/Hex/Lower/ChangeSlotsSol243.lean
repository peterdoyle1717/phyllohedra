import Chambers.Hex.Lower.WindowSol243
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R243Sol
open Lat R237 R238 R239 R240Sol R241Sol R242Sol
variable {n : ℕ} {N : Net n}

theorem change_slots {c : ℕ} (p a b q : Fin n) (C : List (Fin n))
    (hp : R242O.InFace N p a b) (hq : R242O.InFace N a q b)
    (hEnv : (q::(C++[p])).IsChain N.Near)
    (hLa : loopLen (p::a::q::C) ≤ c) (hLb : loopLen (p::b::q::C) ≤ c)
    (r : Fin c → Fin n) (hr : N.IsRow r) (hcarr : Carries (p::a::q::C) r) :
    ∃ P : Strip N c, P.sweep.row 0 = r ∧ Carries (p::b::q::C) (P.sweep.row (Fin.last P.sweep.T)) ∧
      ∀ f ∈ N.faces, P.sweep.signedCount f = faceMatch (p,a,b) f + faceMatch (a,q,b) f := by
  let env := List.destutter' (· ≠ ·) q (C++[p])
  obtain ⟨L,hL⟩ := compress_head q (C++[p])
  have hlast : (q::L).getLast (by simp) = p := by
    have hh := compress_last q (C++[p])
    simpa [hL] using hh
  have hchain : (q::L).IsChain (· ≠ ·) := by
    rw [← hL]; exact List.isChain_destutter' _ _ _
  have hnear : (q::L).IsChain N.Near := by
    rw [← hL]; exact compress_near q (C++[p]) hEnv
  have hword (v : Fin n) : Orbit (p::v::q::C) (v::q::L) := by
    have hh := red_rotate_many (p::v::q::C) 1
    have he : (p::v::q::C).rotate 1 = v::q::(C++[p]) := by simp
    rw [he] at hh
    have hc := compress_red [v] [] q (C++[p])
    simp only [List.singleton_append,List.append_nil] at hc
    rw [hL] at hc
    obtain ⟨k,hk⟩ := hh
    exact ⟨k,hc.trans hk⟩
  have hlen (v : Fin n) : loopLen (v::q::L) = loopLen (p::v::q::C) := by
    have hh := compress_loopLen [v] [] q (C++[p])
    simp only [List.singleton_append,List.append_nil] at hh
    rw [hL] at hh
    have he := R242O.loopLen_rotate' (p::v::q::C) 1
    simpa using hh.trans he
  have hLaa : loopLen (a::q::L) ≤ c := by rw [hlen]; exact hLa
  have hLbb : loopLen (b::q::L) ≤ c := by rw [hlen]; exact hLb
  by_cases hcap : (q::L).length+1 ≤ c
  · let old := snocRow (q::L) a
    let new := snocRow (q::L) b
    let j := Fin.last (q::L).length
    obtain ⟨F,hF,hpF,haF,hbF⟩ := inFace_corners hp
    obtain ⟨G,hG,haG,hqG,hbG⟩ := inFace_corners hq
    have hold : N.IsRow old := snocRow_valid q L a hnear
      (hlast ▸ near_corners242 hF hpF haF) (near_corners242 hG haG hqG)
    have hjp : old (previous j) = p := (snocRow_prev (by simp) a).trans hlast
    have hja : old j = a := snocRow_last _ _
    have hjq : old (next j) = q := snocRow_next_last _ _ _
    have hp' : R242O.InFace N (old (previous j)) (old j) b := by rw [hjp,hja]; exact hp
    have hq' : R242O.InFace N (old j) (old (next j)) b := by rw [hja,hjq]; exact hq
    let P := twoFaceStrip old hold j b hp' hq'
    have hP0 : Carries (p::a::q::C) (P.sweep.row 0) := by
      change Orbit (p::a::q::C) (List.ofFn old)
      rw [ofFn_snocRow]
      have hh := (hword a).trans (red_rotate_many (a::q::L) 1)
      simpa using hh
    have hPT : Carries (p::b::q::C) (P.sweep.row (Fin.last P.sweep.T)) := by
      change Orbit (p::b::q::C) (List.ofFn (replaceSlot old j b))
      rw [snocRow_replace,ofFn_snocRow]
      have hh := (hword b).trans (red_rotate_many (b::q::L) 1)
      simpa using hh
    apply lift_small_strip (by simp) hcap P _ _ _ hP0 hPT _ r hr hcarr
    intro f hf
    exact (twoFaceStrip_count old hold j b hp' hq' hf).trans (by rw [hjp,hja,hjq])
  · have ha : a=q ∨ a=p := by
      by_contra hh
      push Not at hh
      have he := environment_bound q a p L hchain hlast hh.1 (Ne.symm hh.2)
      omega
    have hb : b=q ∨ b=p := by
      by_contra hh
      push Not at hh
      have he := environment_bound q b p L hchain hlast hh.1 (Ne.symm hh.2)
      omega
    have hor : Orbit (p::a::q::C) (p::b::q::C) :=
      (hword a).trans ((prepend_endpoint_orbit q p a L hlast ha).trans
        ((prepend_endpoint_orbit q p b L hlast hb).symm.trans (hword b).symm))
    have hc' : Carries (p::b::q::C) r := hor.symm.trans hcarr
    refine ⟨idleStrip r hr,rfl,hc',?_⟩
    intro f hf
    have hz : faceMatch (p,a,b) f + faceMatch (a,q,b) f = 0 := by
      rcases ha with ha|ha <;> rcases hb with hb|hb <;> rw [ha,hb]
      all_goals simp [fm_zero hf]
    simpa [idleStrip,EdgeSweep.signedCount,EdgeSweep.triangles] using hz.symm
end Chambers.R243Sol
