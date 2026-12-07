import Chambers.OrderTheorem
import Chambers.Homology

/-!
# A sweepout on every Net

Every Net has an order whose nonempty proper prefixes are all good (each prefix and its complement induce connected
subgraphs). Such an order is good at `c = N.faces.length`, since `mu ≤ steps ≤ faces.length`; the committed order
theorem then gives a sweepout with no retreat of that length, and `cDisc N ≤ cFF N ≤ cNR N ≤ N.faces.length < ⊤`.

The existence of the order: a Net minus one vertex is connected (its link is one cycle), and a good set `X` with at
least two vertices outside extends by one vertex `w` adjacent to `X` with `Xᶜ - w` connected (a least component
argument, using only that a Net minus one vertex is connected).
-/

namespace Chambers

variable {n : ℕ}

namespace Net

variable (N : Net n)

/-- One step inside `S`: both ends in `S`, joined by an edge of the net. -/
def StepIn (S : Finset (Fin n)) (a b : Fin n) : Prop := a ∈ S ∧ b ∈ S ∧ N.graph.Adj a b

/-- `S` is connected through its own edges: any two vertices of `S` are joined by steps inside `S`
(vacuous for `S = ∅`). -/
def ConnIn (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (N.StepIn S) u v

/-- The vertices of `S` joined to `u` by steps inside `S` (empty when `u ∉ S`; contains `u` when `u ∈ S`). -/
noncomputable def compOf (S : Finset (Fin n)) (u : Fin n) : Finset (Fin n) := by
  classical exact S.filter fun a => Relation.ReflTransGen (N.StepIn S) u a

variable {N}

theorem mem_compOf {S : Finset (Fin n)} {u a : Fin n} :
    a ∈ N.compOf S u ↔ a ∈ S ∧ Relation.ReflTransGen (N.StepIn S) u a := by
  classical
  unfold compOf
  simp only [Finset.mem_filter]

theorem stepIn_symm {S : Finset (Fin n)} {a b : Fin n} (h : N.StepIn S a b) : N.StepIn S b a :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem reach_symm {S : Finset (Fin n)} {a b : Fin n} (h : Relation.ReflTransGen (N.StepIn S) a b) :
    Relation.ReflTransGen (N.StepIn S) b a :=
  Relation.ReflTransGen.symmetric (fun _ _ h => stepIn_symm h) h

theorem reach_mono {S T : Finset (Fin n)} (hST : S ⊆ T) {a b : Fin n}
    (h : Relation.ReflTransGen (N.StepIn S) a b) : Relation.ReflTransGen (N.StepIn T) a b :=
  Relation.ReflTransGen.mono (fun _ _ hxy => ⟨hST hxy.1, hST hxy.2.1, hxy.2.2⟩) h

theorem reachable_induce {S : Finset (Fin n)} {u w : Fin n} (h : Relation.ReflTransGen (N.StepIn S) u w)
    (hu : u ∈ S) : ∀ hw : w ∈ S,
      (N.graph.induce (S : Set (Fin n))).Reachable ⟨u, Finset.mem_coe.mpr hu⟩ ⟨w, Finset.mem_coe.mpr hw⟩ := by
  induction h with
  | refl => intro _; exact SimpleGraph.Reachable.refl _
  | @tail b c _ hbc ih =>
    intro _
    have hadj : (N.graph.induce (S : Set (Fin n))).Adj ⟨b, Finset.mem_coe.mpr hbc.1⟩
        ⟨c, Finset.mem_coe.mpr hbc.2.1⟩ := hbc.2.2
    exact (ih hbc.1).trans hadj.reachable

/-- Connectedness of an induced subgraph, as steps inside the set. -/
theorem induce_connected_iff (S : Finset (Fin n)) :
    (N.graph.induce (S : Set (Fin n))).Connected ↔ S.Nonempty ∧ N.ConnIn S := by
  constructor
  · intro h
    obtain ⟨⟨v, hv⟩⟩ := h.nonempty
    refine ⟨⟨v, Finset.mem_coe.mp hv⟩, fun u hu w hw => ?_⟩
    have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).mp
      (h.preconnected ⟨u, Finset.mem_coe.mpr hu⟩ ⟨w, Finset.mem_coe.mpr hw⟩)
    exact Relation.ReflTransGen.lift Subtype.val
      (fun a b hab => ⟨Finset.mem_coe.mp a.2, Finset.mem_coe.mp b.2, hab⟩) hr
  · rintro ⟨⟨v, hv⟩, hc⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨⟨v, Finset.mem_coe.mpr hv⟩, fun ⟨w, hw⟩ =>
      reachable_induce (hc v hv w (Finset.mem_coe.mp hw)) hv (Finset.mem_coe.mp hw)⟩

theorem mem_compl_singleton {v a : Fin n} : a ∈ ({v}ᶜ : Finset (Fin n)) ↔ a ≠ v := by simp

/-- Induction from the head of a path to `b`, for a property of its start. -/
theorem head_ind {α : Type*} {r : α → α → Prop} {b : α} {P : α → Prop} (hb : P b)
    (hstep : ∀ a c, r a c → Relation.ReflTransGen r c b → P c → P a) {a : α}
    (h : Relation.ReflTransGen r a b) : P a :=
  Relation.ReflTransGen.head_induction_on h hb (fun hac hcb ih => hstep _ _ hac hcb ih)

/-- A Net minus one vertex is connected. -/
theorem connIn_compl_singleton (N : Net n) (v : Fin n) : N.ConnIn ({v}ᶜ) := by
  have hlink : ∀ x y, Relation.ReflTransGen (LinkRel N.faces v) x y →
      Relation.ReflTransGen (N.StepIn {v}ᶜ) x y := by
    intro x y h
    refine Relation.ReflTransGen.mono (fun a b hab => ?_) h
    obtain ⟨f, hf, h1, h2, h3⟩ := N.exists_face_of_mem_linkOf (hab : (a, b) ∈ linkOf N.faces v)
    have hd := N.distinct f hf
    have ha : a ≠ v := (Tri.ne_of_mem_dirEdges hd h1).symm
    have hb : b ≠ v := Tri.ne_of_mem_dirEdges hd h3
    have hab' : a ≠ b := Tri.ne_of_mem_dirEdges hd h2
    exact ⟨mem_compl_singleton.mpr ha, mem_compl_singleton.mpr hb,
      ⟨hab', Or.inl (N.mem_dirEdges_of_mem_face hf h2)⟩⟩
  have hreach : ∀ u, u ≠ v → ∃ x, (v, x) ∈ dirEdges N.faces ∧
      Relation.ReflTransGen (N.StepIn {v}ᶜ) u x := by
    intro u hu
    have hr := (SimpleGraph.reachable_iff_reflTransGen u v).mp (N.connected u v)
    refine head_ind (P := fun a => a ≠ v → ∃ x, (v, x) ∈ dirEdges N.faces ∧
      Relation.ReflTransGen (N.StepIn {v}ᶜ) a x) (fun h => absurd rfl h) ?_ hr hu
    intro a c hac _ ih ha
    by_cases hc : c = v
    · rw [hc] at hac
      exact ⟨a, N.mem_dirEdges_of_adj hac.symm, .refl⟩
    · obtain ⟨x, hx, hcx⟩ := ih hc
      exact ⟨x, hx, hcx.head ⟨mem_compl_singleton.mpr ha, mem_compl_singleton.mpr hc, hac⟩⟩
  intro u hu w hw
  obtain ⟨x, hx, hux⟩ := hreach u (mem_compl_singleton.mp hu)
  obtain ⟨y, hy, hwy⟩ := hreach w (mem_compl_singleton.mp hw)
  have hxy := hlink x y ((N.link v).2 x (N.mem_linkSupport_iff.mpr hx) y (N.mem_linkSupport_iff.mpr hy))
  exact hux.trans (hxy.trans (reach_symm hwy))

/-- One descent step of the least component argument. -/
theorem descend {Y : Finset (Fin n)} (hY : N.ConnIn Y) (h2 : ∀ w, N.ConnIn ({w}ᶜ)) (hX : (Yᶜ).Nonempty)
    (H : ∀ w ∈ Y, (∃ x ∉ Y, N.graph.Adj w x) → ¬ N.ConnIn (Y.erase w))
    {w u : Fin n} (hw : w ∈ Y) (hu : u ∈ Y.erase w) :
    ∃ w' ∈ Y, ∃ u' ∈ Y.erase w', (N.compOf (Y.erase w') u').card < (N.compOf (Y.erase w) u).card := by
  classical
  obtain ⟨x0, hx0⟩ := hX
  have hx0Y : x0 ∉ Y := Finset.mem_compl.mp hx0
  -- a vertex of the component of `u` in `Y - w` adjacent to the outside of `Y`
  have hw' : ∃ w' ∈ N.compOf (Y.erase w) u, ∃ x ∉ Y, N.graph.Adj w' x := by
    by_contra hcon
    push Not at hcon
    have hux0 := h2 w u (mem_compl_singleton.mpr (Finset.mem_erase.mp hu).1) x0
      (mem_compl_singleton.mpr (fun e => hx0Y (e ▸ hw)))
    have hin := reflTransGen_closed (s := fun a => a ∈ N.compOf (Y.erase w) u) (fun a b hab ha => by
      obtain ⟨haS, hua⟩ := mem_compOf.mp ha
      have hbY : b ∈ Y := by
        by_contra hb
        exact hcon a ha b hb hab.2.2
      have hbS : b ∈ Y.erase w := Finset.mem_erase.mpr ⟨mem_compl_singleton.mp hab.2.1, hbY⟩
      exact mem_compOf.mpr ⟨hbS, hua.tail ⟨haS, hbS, hab.2.2⟩⟩) hux0 (mem_compOf.mpr ⟨hu, .refl⟩)
    exact hx0Y (Finset.mem_erase.mp (mem_compOf.mp hin).1).2
  obtain ⟨w', hw'C, hw'X⟩ := hw'
  obtain ⟨hw'S, huw'⟩ := mem_compOf.mp hw'C
  have hw'w : w' ≠ w := (Finset.mem_erase.mp hw'S).1
  have hw'Y : w' ∈ Y := (Finset.mem_erase.mp hw'S).2
  have hwS' : w ∈ Y.erase w' := Finset.mem_erase.mpr ⟨hw'w.symm, hw⟩
  -- a vertex of `Y - w'` not joined to `w` in `Y - w'`
  have hnc := H w' hw'Y hw'X
  obtain ⟨u', hu'S, hu'⟩ : ∃ u' ∈ Y.erase w', ¬ Relation.ReflTransGen (N.StepIn (Y.erase w')) w u' := by
    by_contra hcon
    push Not at hcon
    exact hnc fun p hp q hq => (reach_symm (hcon p hp)).trans (hcon q hq)
  have hu'w : u' ≠ w := fun e => hu' (e ▸ .refl)
  -- a vertex of `Y - w` outside the component of `u` is joined to `w` in `Y - w'`
  have hA : ∀ a, Relation.ReflTransGen (N.StepIn Y) a w → a ≠ w →
      ¬ Relation.ReflTransGen (N.StepIn (Y.erase w)) u a →
      Relation.ReflTransGen (N.StepIn (Y.erase w')) a w := by
    intro a haw
    refine head_ind (P := fun a => a ≠ w →
      ¬ Relation.ReflTransGen (N.StepIn (Y.erase w)) u a →
      Relation.ReflTransGen (N.StepIn (Y.erase w')) a w) (fun h => absurd rfl h) ?_ haw
    intro a c hac _ ih ha hna
    have haw' : a ≠ w' := fun e => hna (e ▸ huw')
    have haS' : a ∈ Y.erase w' := Finset.mem_erase.mpr ⟨haw', hac.1⟩
    by_cases hc : c = w
    · rw [hc] at hac
      exact .single ⟨haS', hwS', hac.2.2⟩
    · have hnc' : ¬ Relation.ReflTransGen (N.StepIn (Y.erase w)) u c := fun huc =>
        hna (huc.tail ⟨Finset.mem_erase.mpr ⟨hc, hac.2.1⟩, Finset.mem_erase.mpr ⟨ha, hac.1⟩, hac.2.2.symm⟩)
      have hcw' : c ≠ w' := fun e => hnc' (e ▸ huw')
      exact (ih hc hnc').head ⟨haS', Finset.mem_erase.mpr ⟨hcw', hac.2.1⟩, hac.2.2⟩
  -- so `u'` lies in the component of `u` in `Y - w`
  have hu'Y : u' ∈ Y := (Finset.mem_erase.mp hu'S).2
  have huu' : Relation.ReflTransGen (N.StepIn (Y.erase w)) u u' := by
    by_contra hcon
    exact hu' (reach_symm (hA u' (hY u' hu'Y w hw) hu'w hcon))
  -- and the component of `u'` in `Y - w'` lies in it, without `w'`
  have hB : ∀ a, Relation.ReflTransGen (N.StepIn (Y.erase w')) u' a →
      Relation.ReflTransGen (N.StepIn (Y.erase w)) u a := by
    intro a h
    induction h with
    | refl => exact huu'
    | @tail b c hb hbc ih =>
      have hbw : b ≠ w := fun e => hu' (reach_symm (e ▸ hb))
      have hcw : c ≠ w := fun e => hu' (reach_symm (e ▸ hb.tail hbc))
      exact ih.tail ⟨Finset.mem_erase.mpr ⟨hbw, (Finset.mem_erase.mp hbc.1).2⟩,
        Finset.mem_erase.mpr ⟨hcw, (Finset.mem_erase.mp hbc.2.1).2⟩, hbc.2.2⟩
  have hsub : N.compOf (Y.erase w') u' ⊆ N.compOf (Y.erase w) u := by
    intro a ha
    obtain ⟨haS, hua⟩ := mem_compOf.mp ha
    have haw : a ≠ w := fun e => hu' (reach_symm (e ▸ hua))
    exact mem_compOf.mpr ⟨Finset.mem_erase.mpr ⟨haw, (Finset.mem_erase.mp haS).2⟩, hB a hua⟩
  have hnot : w' ∉ N.compOf (Y.erase w') u' := fun h =>
    (Finset.mem_erase.mp (mem_compOf.mp h).1).1 rfl
  refine ⟨w', hw'Y, u', hu'S, Finset.card_lt_card ?_⟩
  exact (Finset.ssubset_iff_of_subset hsub).mpr ⟨w', hw'C, hnot⟩

/-- In a connected `Y` with at least two vertices, outside of which lies a vertex, some vertex of `Y` adjacent to
the outside leaves `Y` connected when removed. -/
theorem exists_removable (N : Net n) {Y : Finset (Fin n)} (hY : N.ConnIn Y) (hX : (Yᶜ).Nonempty)
    (hY2 : 2 ≤ Y.card) : ∃ w ∈ Y, (∃ x ∉ Y, N.graph.Adj w x) ∧ N.ConnIn (Y.erase w) := by
  classical
  by_contra H
  push Not at H
  have key : ∀ m, ∀ w ∈ Y, ∀ u ∈ Y.erase w, (N.compOf (Y.erase w) u).card = m → False := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro w hw u hu hm
      obtain ⟨w', hw', u', hu', hlt⟩ := descend hY N.connIn_compl_singleton hX H hw hu
      exact ih _ (hm ▸ hlt) w' hw' u' hu' rfl
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hw]; omega : 0 < (Y.erase w).card)
  exact key _ w hw u hu rfl

/-- A single vertex is good. -/
theorem good_singleton (N : Net n) (v : Fin n) : N.Good {v} := by
  have h4 := N.four_le
  have hne : ({v}ᶜ : Finset (Fin n)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]; omega)
  refine ⟨⟨v, Finset.mem_singleton_self v⟩, hne, ?_, ?_⟩
  · rw [induce_connected_iff]
    refine ⟨⟨v, Finset.mem_singleton_self v⟩, fun a ha b hb => ?_⟩
    rw [Finset.mem_singleton] at ha hb
    rw [ha, hb]
  · rw [← Finset.coe_compl, induce_connected_iff]
    exact ⟨hne, N.connIn_compl_singleton v⟩

/-- A good set with at least two vertices outside extends to a good set by one vertex. -/
theorem good_extend (N : Net n) {X : Finset (Fin n)} (hX : N.Good X) (h2 : 2 ≤ Xᶜ.card) :
    ∃ w ∉ X, N.Good (insert w X) := by
  obtain ⟨hXn, -, hXc, hYc⟩ := hX
  rw [induce_connected_iff] at hXc
  rw [← Finset.coe_compl, induce_connected_iff] at hYc
  obtain ⟨w, hwY, ⟨x, hxY, hwx⟩, hrem⟩ := N.exists_removable hYc.2 (by rwa [compl_compl]) h2
  have hwX : w ∉ X := Finset.mem_compl.mp hwY
  have hxX : x ∈ X := by simpa using hxY
  refine ⟨w, hwX, ⟨w, Finset.mem_insert_self w X⟩, ?_, ?_, ?_⟩
  · rw [Finset.compl_insert]
    exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hwY]; omega)
  · rw [induce_connected_iff]
    refine ⟨⟨w, Finset.mem_insert_self w X⟩, ?_⟩
    have hsub : X ⊆ insert w X := Finset.subset_insert w X
    have hto : ∀ a ∈ insert w X, Relation.ReflTransGen (N.StepIn (insert w X)) a x := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact .single ⟨Finset.mem_insert_self _ X, hsub hxX, hwx⟩
      · exact reach_mono hsub (hXc.2 a ha x hxX)
    exact fun a ha b hb => (hto a ha).trans (reach_symm (hto b hb))
  · rw [← Finset.coe_compl, induce_connected_iff, Finset.compl_insert]
    exact ⟨Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hwY]; omega), hrem⟩

/-- Lists of `k` distinct vertices whose nonempty prefixes of fewer than `n` vertices are all good. -/
theorem exists_good_list (N : Net n) : ∀ k, 1 ≤ k → k ≤ n → ∃ l : List (Fin n), l.Nodup ∧ l.length = k ∧
    ∀ j, 1 ≤ j → j ≤ k → j < n → N.Good (l.take j).toFinset := by
  intro k hk1 hkn
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h4 := N.four_le
      refine ⟨[⟨0, by omega⟩], List.nodup_singleton _, rfl, fun j hj1 hj2 _ => ?_⟩
      obtain rfl : j = 1 := by omega
      simpa using N.good_singleton ⟨0, by omega⟩
    · obtain ⟨l, hnd, hlen, hgood⟩ := ih hk (by omega)
      have hcard : l.toFinset.card = k := by rw [List.toFinset_card_of_nodup hnd, hlen]
      have hext : ∀ w, w ∉ l → (∀ j, 1 ≤ j → j ≤ k + 1 → j < n → j ≤ k → N.Good ((l ++ [w]).take j).toFinset)
          ∧ (l ++ [w]).Nodup := by
        intro w hw
        refine ⟨fun j hj1 _ hjn hjk => ?_, ?_⟩
        · rw [List.take_append_of_le_length (by omega)]
          exact hgood j hj1 hjk hjn
        · rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton w, ?_⟩
          intro a ha b hb
          rw [List.mem_singleton] at hb
          rintro rfl
          exact hw (hb ▸ ha)
      rcases Nat.lt_or_ge (k + 1) n with hlt | hge
      · have hX : N.Good l.toFinset := by
          have := hgood k hk le_rfl (by omega)
          rwa [List.take_of_length_le (by omega)] at this
        obtain ⟨w, hwX, hgw⟩ := N.good_extend hX
          (by rw [Finset.card_compl, hcard, Fintype.card_fin]; omega)
        have hwl : w ∉ l := fun h => hwX (List.mem_toFinset.mpr h)
        obtain ⟨hpre, hnd'⟩ := hext w hwl
        refine ⟨l ++ [w], hnd', by simp [hlen], fun j hj1 hj2 hjn => ?_⟩
        rcases Nat.lt_or_ge j (k + 1) with hj | hj
        · exact hpre j hj1 hj2 hjn (by omega)
        · obtain rfl : j = k + 1 := by omega
          rw [List.take_of_length_le (by simp [hlen])]
          have e : (l ++ [w]).toFinset = insert w l.toFinset := by
            ext a
            simp
          rw [e]
          exact hgw
      · obtain ⟨w, hwl⟩ : ∃ w, w ∉ l := by
          by_contra hcon
          push Not at hcon
          have : l.toFinset = Finset.univ := Finset.eq_univ_of_forall fun a => List.mem_toFinset.mpr (hcon a)
          rw [this, Finset.card_univ, Fintype.card_fin] at hcard
          omega
        obtain ⟨hpre, hnd'⟩ := hext w hwl
        exact ⟨l ++ [w], hnd', by simp [hlen], fun j hj1 hj2 hjn => hpre j hj1 hj2 hjn (by omega)⟩

/-- Every Net has an order whose nonempty proper prefixes are all good. -/
theorem exists_good_order (N : Net n) : ∃ σ : Order n, ∀ j, 1 ≤ j → j < n → N.Good (σ.X j) := by
  have h4 := N.four_le
  obtain ⟨l, hnd, hlen, hg⟩ := N.exists_good_list n (by omega) le_rfl
  have hall : ∀ a, a ∈ l := by
    intro a
    have hc : l.toFinset = Finset.univ := Finset.eq_univ_of_card _
      (by rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_fin])
    have : a ∈ l.toFinset := hc ▸ Finset.mem_univ a
    exact List.mem_toFinset.mp this
  have hperm : l.Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange n)).mpr fun a => by simp [hall a]
  exact ⟨⟨l, hperm⟩, fun j h1 h2 => hg j h1 h2.le h2⟩

/-- `mu` is at most the number of faces. -/
theorem mu_le_length (N : Net n) (X : Finset (Fin n)) (w : Fin n) : N.mu X w ≤ N.faces.length :=
  (N.mu_le_steps (ch := fun _ _ => true) fun _ _ _ => rfl).trans (N.steps_le_length _ _)

/-- Every Net has an order good at the number of its faces. -/
theorem exists_goodAt (N : Net n) : ∃ σ : Order n, N.GoodAt σ N.faces.length := by
  obtain ⟨σ, hσ⟩ := N.exists_good_order
  exact ⟨σ, hσ, fun _ _ => N.mu_le_length _ _⟩

end Net

/-- The least length of a sweepout with no retreat is at most the number of faces. -/
theorem cNR_le_faces_length (N : Net n) : cNR N ≤ (N.faces.length : ℕ∞) := by
  obtain ⟨σ, hσ⟩ := N.exists_goodAt
  obtain ⟨S, hS⟩ := N.orderTheorem _ σ hσ
  exact iInf₂_le _ ⟨S, hS⟩

/-- Some sweepout by edge loops exists on every Net. -/
theorem cDisc_ne_top (N : Net n) : cDisc N ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.coe_ne_top _) (((cDisc_le_cFF N).trans (cFF_le_cNR N)).trans (cNR_le_faces_length N))

end Chambers
