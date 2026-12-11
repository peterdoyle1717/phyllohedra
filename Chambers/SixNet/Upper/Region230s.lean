import Chambers.SixNet.Upper.Cost230s

namespace Chambers.R230s
open Classical R205 R206 R229s
variable {n c : ℕ} {N : Net n}

/-- The two contradiction hypotheses agree on a six-net. -/
theorem noSuccess_iff (h6 : N.SixNet) : R229s.NoSuccess N ↔ R229o.NoSuccess N := by
  rw [R229s.noSuccess_iff h6]
  simp only [R203.RouteContour, R229o.NoSuccess, h6, true_implies]

/-- The actual successor's single-orbit target implies the weaker incidence target. -/
theorem regionDartsConnected_of_orbit (hO : RegionSuccessorOrbit N) : RegionDartsConnected N := by
  intro c r hr hm f hf a b
  let D := Dart N r (N.faces.toFinset \ R188.regionFaces N r f)
  let step : D → D := fun e => ⟨(e.val.2, contourSucc N r e.val.1 e.val.2),
    region_successor r hr f _ _ e.property⟩
  have hit (k : ℕ) : (step^[k] a).val =
      (fun e : Fin n × Fin n => (e.2, contourSucc N r e.1 e.2))^[k] a.val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simpa only [Function.iterate_succ_apply',step] using
        (congrArg (fun e : Fin n × Fin n => (e.2, contourSucc N r e.1 e.2)) ih)
  obtain ⟨k,hk⟩ := hO r hr hm f hf a b
  have hab : step^[k] a = b := Subtype.ext ((hit k).trans hk)
  rw [← hab]
  have hreach (k : ℕ) : Relation.EqvGen (fun x y : D => x.val.2 = y.val.1) a (step^[k] a) := by
    induction k with
    | zero => exact Relation.EqvGen.refl _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ rfl)
  exact hreach k

/-- A finite single successor cycle can be enumerated while preserving that successor. -/
theorem enumerate_cycle {α : Type*} [Fintype α] [DecidableEq α]
    (f : Equiv.Perm α) (seed : α) (hcycle : ∀ a, f.SameCycle seed a) :
    ∃ (d : ℕ) (e : Fin d ≃ α), 0 < d ∧ ∀ i, e (next i) = f (e i) := by
  let d := Function.minimalPeriod (f : α → α) seed
  have hd : 0 < d := Function.minimalPeriod_pos_of_mem_periodicPts (f.injective.mem_periodicPts seed)
  let T : Fin d → α := fun i => (f : α → α)^[i.val] seed
  have hnext : ∀ i, T (next i) = f (T i) := by
    intro i
    change (f : α → α)^[(i.val+1)%d] seed = f ((f : α → α)^[i.val] seed)
    by_cases hi : i.val+1 < d
    · rw [Nat.mod_eq_of_lt hi, Function.iterate_succ_apply']
    · have hi' : i.val+1 = d := by omega
      rw [hi', Nat.mod_self, ← Function.iterate_succ_apply' (f := (f : α → α)), show i.val.succ = d by omega]
      exact (Function.iterate_minimalPeriod (f := (f : α → α)) (x := seed)).symm
  have hinj : Function.Injective T := fun i j h =>
    Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt h)
  have hsur : Function.Surjective T := by
    intro a
    obtain ⟨m, hm⟩ := (hcycle a).exists_nat_pow_eq
    refine ⟨⟨m % d, Nat.mod_lt _ hd⟩, ?_⟩
    change (f : α → α)^[m%d] seed = a
    rw [Function.iterate_mod_minimalPeriod_eq]
    exact (congrFun (Equiv.Perm.coe_pow f m) seed).symm.trans hm
  exact ⟨d, Equiv.ofBijective T ⟨hinj,hsur⟩, hd, hnext⟩

/-- From the single prescribed orbit, build an exact actual regional contour. -/
theorem actual_region_of_orbit (hO : RegionSuccessorOrbit N)
    (r : Fin c → Fin n) (hr : N.IsRow r) (hm : ∃ i, r i ≠ r (next i))
    (f : Tri n) (hf : f ∈ N.faces) :
    ∃ (d : ℕ) (s : Fin d → Fin n), 0 < d ∧ N.IsRow s ∧
      ActualContour N r (N.faces.toFinset \ R188.regionFaces N r f) s := by
  let D := Dart N r (N.faces.toFinset \ R188.regionFaces N r f)
  obtain ⟨seed⟩ := region_darts_nonempty r hr hm f hf
  let step : D → D := fun e => ⟨(e.val.2, contourSucc N r e.val.1 e.val.2),
    region_successor r hr f _ _ e.property⟩
  have hinj : Function.Injective step := by
    intro a b h
    apply Subtype.ext
    exact support_successor_injective r hr _ _ _ _ a.property.1 b.property.1 (congrArg Subtype.val h)
  let p : Equiv.Perm D := Equiv.ofBijective step ⟨hinj, Finite.surjective_of_injective hinj⟩
  have hit (k : ℕ) (a : D) : ((p : D → D)^[k] a).val =
      (fun e : Fin n × Fin n => (e.2, contourSucc N r e.1 e.2))^[k] a.val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simpa only [Function.iterate_succ_apply',p,step,Equiv.ofBijective_apply] using
        (congrArg (fun e : Fin n × Fin n => (e.2, contourSucc N r e.1 e.2)) ih)
  have hcycle : ∀ a, p.SameCycle seed a := by
    intro a
    obtain ⟨k,hk⟩ := hO r hr hm f hf seed a
    have h : (p : D → D)^[k] seed = a := Subtype.ext ((hit k seed).trans hk)
    exact ⟨(k : ℤ), by simpa only [zpow_natCast, Equiv.Perm.coe_pow] using h⟩
  obtain ⟨d,e,hd,he⟩ := enumerate_cycle p seed hcycle
  let s : Fin d → Fin n := fun i => (e i).val.1
  have hp (i : Fin d) : (s i, s (next i)) = (e i).val := by
    refine Prod.ext (show s i = (e i).val.1 from rfl) ?_
    change (e (next i)).val.1 = (e i).val.2
    rw [he]
    rfl
  have hm' : ∀ i, s i ≠ s (next i) := by
    intro i h
    have hed := suppEdge_dir hr (e i).property.1
    rw [← hp i] at hed
    exact N.not_mem_dirEdges_self _ (h ▸ hed)
  have hi : Function.Injective (fun i => (s i,s (next i))) := by
    intro i j h
    exact e.injective (Subtype.ext ((hp i).symm.trans (h.trans (hp j))))
  have hD : DartCounts N r (N.faces.toFinset \ R188.regionFaces N r f) s := by
    apply dartCounts_of_enumeration r _ s hm' hi
    intro a b
    constructor
    · intro hab
      let x : D := ⟨(a,b),hab⟩
      exact ⟨e.symm x, (hp _).trans (congrArg Subtype.val (e.apply_symm_apply x))⟩
    · rintro ⟨i,hi⟩
      have h := (e i).property
      rw [(hp i).symm.trans hi] at h
      exact h
  refine ⟨d,s,hd,?_,hD,?_⟩
  · intro i
    have h := suppEdge_dir hr (e i).property.1
    rw [← hp i] at h
    exact Or.inr h
  · intro i
    calc
      s (next (next i)) = (e (next i)).val.2 := congrArg Prod.snd (hp (next i))
      _ = contourSucc N r (e i).val.1 (e i).val.2 := congrArg (fun a : D => a.val.2) (he i)
      _ = contourSucc N r (s i) (s (next i)) := by rw [← hp i]

/-- The strengthened regional target, with its zero-slot case. -/
theorem regionContour_of_orbit (hO : RegionSuccessorOrbit N) : RegionContour N := by
  intro c r hr hmov f hf
  by_cases hm : ∃ i, r i ≠ r (next i)
  · obtain ⟨d,s,hd,hs,hA⟩ := actual_region_of_orbit hO r hr hm f hf
    refine ⟨d,s,hs,hA,region_dart_contourData r hr f hf s hA.1,
      region_dart_length r hr f s hA.1, R221o.sub_support (fun i => dart_of_count hA.1 i), ?_⟩
    intro v
    have hI := region_dart_image r hr hm f hf s hA.1
    have hh := Finset.ext_iff.mp hI v
    simpa only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_inter, and_comm] using hh
  · letI : IsEmpty (Fin c) := ⟨fun i => hm ⟨i,hmov i⟩⟩
    let s : Fin 0 → Fin n := Fin.elim0
    have hn : ∀ a b, ¬ Net.SuppEdge r a b := by
      rintro a b ⟨i,-,-⟩
      exact isEmptyElim i
    have hD : DartCounts N r (N.faces.toFinset \ R188.regionFaces N r f) s := by
      refine ⟨fun i => Fin.elim0 i, fun a b => ?_⟩
      simp [ContourDart,hn]
    refine ⟨0,s,(fun i => Fin.elim0 i),⟨hD,fun i => Fin.elim0 i⟩,
      region_dart_contourData r hr f hf s hD,?_,?_,?_⟩
    · simp [Net.rowLen,s]
    · rintro a b ⟨i,-,-⟩
      exact Fin.elim0 i
    · intro v
      simp

/-- The weaker step-(1) parity target is now conditional only on regional connectivity. -/
theorem parityPair_of_connected (hC : RegionDartsConnected N) : ParityPair N :=
  parityPair_of_frontiers hC (by exact Chambers.R230s.parityCost)

end Chambers.R230s
