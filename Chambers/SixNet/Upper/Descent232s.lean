import Chambers.SixNet.Upper.Descent231s
import Chambers.SixNet.Upper.FanRealize232s

namespace Chambers.R232s
open Classical R205 R206 R229s R230s R231s
variable {n c d : ℕ} {N : Net n}

theorem balanced_same_pair_image (r : Fin c → Fin n) (s : Fin d → Fin n)
    (F : Finset (Tri n)) (hr : R229o.PairRow N r F) (hs : R229o.PairRow N s F)
    (hvis : ∀ v, (∃ i, s i = v) ↔ ∃ i, r i = v) (hb : N.Balanced r) : N.Balanced s := by
  apply R196.balanced_of_chain_image r s hs.1 ?_ ?_ hb
  · funext e
    exact (hs.2.2.2.1 e).symm.trans (hr.2.2.2.1 e)
  · ext v
    simpa only [Finset.mem_image,Finset.mem_univ,true_and] using hvis v

theorem shortest_pair_no_distinct_FF (r : Fin c → Fin n) (F : Finset (Tri n))
    (hr : R229o.PairRow N r F) (hb : N.Balanced r)
    (hl : (Net.rowLen r : ℕ∞) = N.balLen) (a b : Fin n) (hab : Net.SuppEdge r a b)
    (hF : N.faceOf a b ∈ F) (hF' : N.faceOf b a ∈ F) :
    R188.regionFaces N r (N.faceOf a b) = R188.regionFaces N r (N.faceOf b a) := by
  by_contra hn
  obtain ⟨d,s,hs,hlen,hvis,_⟩ := edgeDrop N r F hr a b hab hF hF' hn
  have hbs := balanced_same_pair_image r s F hr hs hvis hb
  have hh := R180.balLen_le_rowLen hbs
  rw [← hl] at hh
  have hh' : Net.rowLen r ≤ Net.rowLen s := by exact_mod_cast hh
  omega

theorem shortest_pair_good (h6 : N.SixNet) (hns : R229o.NoSuccess N)
    (r : Fin c → Fin n) (F : Finset (Tri n)) (hr : R229o.PairRow N r F)
    (hb : N.Balanced r) (hl : (Net.rowLen r : ℕ∞) = N.balLen) : R229o.GoodPair N r F := by
  refine ⟨hr,?_,?_,hl.le⟩
  · intro g hg
    exact regionLight N h6 hns r hb hl hr.2.1 g (hr.2.2.1 g hg)
  · exact ((R180.balanced_iff_given_winding hr.2.2.2.1).mp hb).2 0

theorem pair_balanced_after_push (h6 : N.SixNet) (r : Fin c → Fin n)
    (s : Fin d → Fin n) (F F' : Finset (Tri n)) (hr : R229o.PairRow N r F)
    (hb : N.Balanced r) (hs : R229o.PairRow N s F') (hsub : F' ⊆ F)
    (hkeep : ∀ v, (∃ i, r i = v) → ∃ i, s i = v)
    (hremoved : ∀ f ∈ F \ F', ∀ v ∈ f.verts, ∃ i, s i = v) : N.Balanced s := by
  have hbudget := ((R180.balanced_iff_given_winding hr.2.2.2.1).mp hb).2
  apply pair_balanced_of_open s F' hs
  · exact (Finset.sum_le_sum_of_subset_of_nonneg
      (push_openX_subset r s F F' hkeep hremoved)
      (fun v _ _ => N.deficit_nonneg h6 v)).trans (hbudget 0)
  · exact (Finset.sum_le_sum_of_subset_of_nonneg
      (push_openF_subset r s F F' hsub hkeep)
      (fun v _ _ => N.deficit_nonneg h6 v)).trans (hbudget 1)

/-- Concrete local data sought in the global bridge/ring selection arguments. -/
def PushSite (N : Net n) (r : Fin c → Fin n) (F : Finset (Tri n)) : Prop :=
  ∃ x y, Net.SuppEdge r x y ∧ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧
    k < (linkOf N.faces x).length ∧ Net.SuppEdge r x ((N.succAt x)^[k] y) ∧
    (∀ j, 0 < j → j < k → ¬ Net.SuppEdge r x ((N.succAt x)^[j] y)) ∧
    pushFan N x y k ⊆ F ∧
    (∃ z, Net.SuppEdge r x z ∧ z ≠ y ∧ z ≠ (N.succAt x)^[k] y) ∧
    (∀ e ∈ pushEdges N r F x y k, ∀ e' ∈ pushEdges N r F x y k,
      Relation.ReflTransGen (fun a b => (a,b) ∈ pushEdges N r F x y k) e.1 e'.1)

theorem balanced_push_of_site (h6 : N.SixNet) (r : Fin c → Fin n)
    (F : Finset (Tri n)) (hr : R229o.PairRow N r F) (hb : N.Balanced r)
    (hsite : PushSite N r F) :
    ∃ (d : ℕ) (s : Fin d → Fin n) (F' : Finset (Tri n)),
      R229o.PairRow N s F' ∧ N.Balanced s ∧ F'.card < F.card ∧ Net.rowLen s ≤ Net.rowLen r := by
  obtain ⟨x,y,hxy,k,hk,hk2,hkD,hxt,hinner,hfan,hkeep,hconn⟩ := hsite
  obtain ⟨d,s,hs,hsup,hlen⟩ := fanPushRealization N r F hr x y hxy k hk hk2 hkD hxt hinner hfan hkeep hconn
  have hv := push_keeps_old r hr.1 hr.2.1 s F x y k hk hxy hkeep hsup
  have hrem : ∀ f ∈ F \ (F \ pushFan N x y k), ∀ v ∈ f.verts, ∃ i, s i = v := by
    intro f hf v hv
    have hfA : f ∈ pushFan N x y k := by
      by_contra hn
      exact (Finset.mem_sdiff.mp hf).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hf).1,hn⟩)
    exact push_visits_removed r hr.1 s F x y k hxy hkeep hsup f hfA v hv
  exact ⟨d,s,F \ pushFan N x y k,hs,
    pair_balanced_after_push h6 r s F _ hr hb hs Finset.sdiff_subset hv hrem,
    push_faces_lt F x y k hk hfan,hlen⟩

theorem pair_terminal_contour (r : Fin c → Fin n) (F : Finset (Tri n))
    (hr : R229o.PairRow N r F) (hm : ∃ i, r i ≠ r (next i))
    (hnoFF : ∀ a b, Net.SuppEdge r a b → N.faceOf a b ∉ F ∨ N.faceOf b a ∉ F)
    (hX : ∀ f ∈ N.faces, ∀ g ∈ N.faces, f ∉ F → g ∉ F →
      Relation.ReflTransGen (N.RegionAdj r) f g) : R203.ContourData N r F := by
  obtain ⟨i,hi⟩ := hm
  have he : Net.SuppEdge r (r i) (r (next i)) := ⟨i,hi,Or.inl ⟨rfl,rfl⟩⟩
  have hedge := suppEdge_dir hr.1 he
  refine ⟨hr.2.2.1,?_,hr.2.2.2.1,hX,hnoFF⟩
  rcases hnoFF _ _ he with h | h
  · exact ⟨_,(N.faceOf_spec hedge).1,h⟩
  · exact ⟨_,(N.faceOf_spec (N.dirEdges_symm _ hedge)).1,h⟩

/-- Global selection at a same-piece F bridge, including exclusion of
the leaf case and connectivity after the push. -/
def BridgePushSite (N : Net n) : Prop :=
  N.SixNet → R229o.NoSuccess N → ∀ {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)),
    R229o.GoodPair N r F → ¬ R229o.NoFBridge N r F → PushSite N r F

/-- The incidence-cycle/ring selection in 386(b)(4). -/
def RingPushSite (N : Net n) : Prop :=
  N.SixNet → R229o.NoSuccess N → ∀ {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)),
    R229o.PairRow N r F → N.Balanced r → (Net.rowLen r : ℕ∞) = N.balLen →
    (∀ a b, Net.SuppEdge r a b → N.faceOf a b ∉ F ∨ N.faceOf b a ∉ F) →
    (∃ f ∈ N.faces, ∃ g ∈ N.faces, f ∉ F ∧ g ∉ F ∧
      ¬ Relation.ReflTransGen (N.RegionAdj r) f g) → PushSite N r F

theorem bridgeDescent_of_site (hsite : BridgePushSite N) : BridgeDescent N := by
  intro h6 hns c r F hg hn
  obtain ⟨x,y,hxy,k,hk,hk2,hkD,hxt,hinner,hfan,hkeep,hconn⟩ := hsite h6 hns r F hg hn
  obtain ⟨d,s,hs,_,hkeep',hopen,hcard⟩ := goodPair_fanPush (fanPushRealization N)
    h6 r F hg x y hxy k hk hk2 hkD hxt hinner hfan hkeep hconn
  exact ⟨d,s,_,hs,hcard,hkeep',hopen⟩

theorem noShortestPairRow_of_bridge_and_ring (hB : BridgeDescent N)
    (hR : RingPushSite N) : NoShortestPairRow N := by
  intro h6 hns
  have go : ∀ m, ∀ {c : ℕ} (r : Fin c → Fin n) (F : Finset (Tri n)), F.card = m →
      R229o.PairRow N r F → N.Balanced r → (Net.rowLen r : ℕ∞) = N.balLen → False := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro c r F hcard hr hb hl
      have hgood := shortest_pair_good h6 hns r F hr hb hl
      by_cases hbridge : R229o.NoFBridge N r F
      · have hnoFF : ∀ a b, Net.SuppEdge r a b → N.faceOf a b ∉ F ∨ N.faceOf b a ∉ F := by
          intro a b hab
          by_contra hn
          simp only [not_or,not_not] at hn
          exact hbridge a b hab hn.1 hn.2 (shortest_pair_no_distinct_FF r F hr hb hl a b hab hn.1 hn.2)
        have hX : ∃ f ∈ N.faces, ∃ g ∈ N.faces, f ∉ F ∧ g ∉ F ∧
            ¬ Relation.ReflTransGen (N.RegionAdj r) f g := by
          by_contra hn
          have hconn : ∀ f ∈ N.faces, ∀ g ∈ N.faces, f ∉ F → g ∉ F →
              Relation.ReflTransGen (N.RegionAdj r) f g := by
            intro f hf g hg hfF hgF
            by_contra hfg
            exact hn ⟨f,hf,g,hg,hfF,hgF,hfg⟩
          exact hns ⟨c,r,F,hb,hl,hr.2.1,pair_terminal_contour r F hr (exists_move_of_balanced hb) hnoFF hconn⟩
        obtain ⟨d,s,F',hs,hbs,hlt,hlen⟩ := balanced_push_of_site h6 r F hr hb
          (hR h6 hns r F hr hb hl hnoFF hX)
        have hls : (Net.rowLen s : ℕ∞) = N.balLen := by
          apply le_antisymm _ (R180.balLen_le_rowLen hbs)
          calc
            (Net.rowLen s : ℕ∞) ≤ (Net.rowLen r : ℕ∞) := by exact_mod_cast hlen
            _ = N.balLen := hl
        exact ih F'.card (by omega) s F' rfl hs hbs hls
      · obtain ⟨d,s,F',hs,hlt,_,hopen⟩ := hB h6 hns r F hgood hbridge
        have hF : R230o.openMass N r F ≤ 6 :=
          ((R180.balanced_iff_given_winding hr.2.2.2.1).mp hb).2 1
        have hbs := pair_balanced_of_open s F' hs.1 hs.2.2.1 (hopen.trans hF)
        have hls : (Net.rowLen s : ℕ∞) = N.balLen :=
          le_antisymm hs.2.2.2 (R180.balLen_le_rowLen hbs)
        exact ih F'.card (by omega) s F' rfl hs.1 hbs hls
  intro c r F hr hb hl
  exact go F.card r F rfl hr hb hl

end Chambers.R232s
