import Chambers.Hex.Lower.FlipSol244
set_option maxHeartbeats 4000000
noncomputable section
namespace Chambers.R244Sol
open Lat R237 R238 R239 R240Sol R242Sol R242O R243O R243Sol
variable {n : ℕ} {N : Net n}

theorem red_idem244 (E : List (Fin n)) : red (red E)=red E := by
  cases E with
  | nil => rfl
  | cons a E =>
    have hlen := red_length a E
    have hloop : loopLen (red (a::E))=loopLen (a::E) := by
      have hh := cycSum_red ind (fun a=>by simp [ind]) (a::E)
      rw [← loopLen_eq,← loopLen_eq] at hh
      exact_mod_cast hh
    have hne : red (a::E)≠[] := by intro he; rw [he] at hlen; simp only [List.length_nil] at hlen; omega
    by_cases h0 : loopLen (a::E)=0
    · have h1 : (red (a::E)).length=1 := by rw [hlen,h0]; rfl
      obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp h1
      rw [hb]
      simp [red,keepAux]
    · apply red_eq_self_of_loopLen hne
      rw [hloop,hlen,Nat.max_eq_right (by omega)]

theorem represents_exists {c d : ℕ} (hd : 0<d) (hcd : c≤d) (L : CarriedLoop N c) :
    ∃ r : Fin d→Fin n, N.IsRow r ∧ Represents L r := by
  by_cases hE : L.E=[]
  · obtain ⟨a⟩ := N.connected.nonempty
    exact ⟨fun _=>a,fun _=>Or.inl rfl,by simp only [Represents,hE,if_pos]; exact ⟨a,fun _=>rfl⟩⟩
  · obtain ⟨a,E,he⟩ := List.exists_cons_of_ne_nil hE
    have hlen : 0<(red L.E).length ∧ (red L.E).length≤d := by
      rw [he,red_length]
      constructor <;> have hh := L.bound.trans hcd <;> rw [he] at hh <;> omega
    have hr0 : N.IsRow L.E.get := by
      obtain ⟨r,hr,hends⟩ := R243O.carried_iff.mp L.ends
      have hh := (crossingWordOf L.X L.adj).row_valid (endChoice L.X r)
      rw [endChoice_row L.X L.adj r hends] at hh
      have hc : Carries L.E r := ⟨0,by simp [hr]⟩
      intro i
      exact carried_loop_near hh hc _ (get_pair_mem_cyc L.E i)
    have hred : N.IsRow (red L.E).get := by
      have hh := nearDefect_of_row L.E.get hr0
      rw [List.ofFn_get] at hh
      have hz : cycSum (nearDefect N) (red L.E)=0 := by rw [cycSum_red _ nearDefect_self,hh]
      intro i
      exact sum_defect_zero _ hz _ (get_pair_mem_cyc (red L.E) i)
    obtain ⟨P,h0,_,_,_⟩ := padStrip_to hlen.1 hlen.2 (idleStrip _ hred)
    refine ⟨P.sweep.row 0,P.rows 0,?_⟩
    rw [Represents,if_neg hE]
    refine ⟨0,?_⟩
    simpa only [idleStrip,List.ofFn_get,List.rotate_zero,red_idem244] using h0

theorem represents_same {c d : ℕ} (L : CarriedLoop N c) (r s : Fin d→Fin n)
    (hr : N.IsRow r) (hs : N.IsRow s) (hR : Represents L r) (hS : Represents L s) : ZeroJoin (N:=N) r s := by
  by_cases hE : L.E=[]
  · obtain ⟨a,ha⟩ := (if_pos hE).mp hR
    obtain ⟨b,hb⟩ := (if_pos hE).mp hS
    have hrr : r=fun _=>a := funext ha
    have hss : s=fun _=>b := funext hb
    rw [hrr,hss]
    exact constants_join a b
  · exact sameSlots L.E r s hr hs ((if_neg hE).mp hR) ((if_neg hE).mp hS)

/-- A calibrated joining, stated as an existence theorem rather than a new structure field. -/
def QJoin {c : ℕ} (d : ℕ) (L L' : CarriedLoop N c) (lam lam' : Fin n→ℤ) : Prop :=
  ∃ P : Strip N d, Represents L (P.sweep.row 0) ∧
    Represents L' (P.sweep.row (Fin.last P.sweep.T)) ∧
    ∀ f∈N.faces, P.sweep.signedCount f=q L' lam' f-q L lam f

theorem QJoin.symm {c d : ℕ} {L L' : CarriedLoop N c} {lam lam' : Fin n→ℤ}
    (h : QJoin d L L' lam lam') : QJoin d L' L lam' lam := by
  obtain ⟨P,h0,hT,hc⟩ := h
  refine ⟨reverseStrip P,by simpa [reverseStrip] using hT,by simpa [reverseStrip,reverseSweep] using h0,?_⟩
  intro f hf
  rw [reverseStrip_count P hf,hc f hf]
  ring

theorem QJoin.trans {c d : ℕ} {L L' L'' : CarriedLoop N c} {lam lam' lam'' : Fin n→ℤ}
    (h : QJoin d L L' lam lam') (h' : QJoin d L' L'' lam' lam'') : QJoin d L L'' lam lam'' := by
  obtain ⟨P,hP0,hPT,hPc⟩ := h
  obtain ⟨Q,hQ0,hQT,hQc⟩ := h'
  obtain ⟨B,hB0,hBT,hBc⟩ := represents_same L' _ _ (P.rows _) (Q.rows _) hPT hQ0
  let PB := pasteStrip P B hB0.symm
  have hPB : PB.sweep.row (Fin.last PB.sweep.T)=Q.sweep.row 0 := by simpa [PB] using hBT
  refine ⟨pasteStrip PB Q hPB,by simpa [PB] using hP0,by simpa using hQT,?_⟩
  intro f hf
  rw [show (pasteStrip PB Q hPB).sweep=pasteSweep PB.sweep Q.sweep from rfl,
    pasteSweep_count _ _ hPB]
  have hcPB : PB.sweep.signedCount f=P.sweep.signedCount f+B.sweep.signedCount f :=
    pasteSweep_count _ _ hB0.symm f
  rw [hcPB,hBc f hf,hPc f hf,hQc f hf]
  ring

theorem qjoin_of_zero {c d : ℕ} (L L' : CarriedLoop N c) (lam lam' : Fin n→ℤ)
    (hp : IsPot N L.X lam) (hp' : IsPot N L'.X lam')
    (P : Strip N d) (h0 : Represents L (P.sweep.row 0))
    (hT : Represents L' (P.sweep.row (Fin.last P.sweep.T)))
    {f : Tri n} (hf : f∈N.faces) (hz : P.sweep.signedCount f=0) (he : q L lam f=q L' lam' f) :
    QJoin d L L' lam lam' := by
  refine ⟨P,h0,hT,?_⟩
  apply strip_identify P (represents_winding L hp h0) (represents_winding L' hp' hT) hf
  rw [hz,add_zero,he]

end Chambers.R244Sol
