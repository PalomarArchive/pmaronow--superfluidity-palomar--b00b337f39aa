module

public import SFLean.W.F2LTO014.Geometry
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.F2LTO014
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

def joinedLift (b c : C(Time, R3)) : C(Time, R3) :=
  ⟨fun s => b (minusTime s) + c (plusTime s) - c zeroTime,
    by unfold minusTime plusTime; fun_prop⟩

def joined (p : SlabParams) (bc : C(Time, R3) × C(Time, R3)) : RowPath p :=
  ⟨fun s => project (side p) (joinedLift bc.1 bc.2 s), by unfold project; fun_prop⟩

theorem joined_continuous (p : SlabParams) : Continuous (joined p) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : (C(Time, R3) × C(Time, R3)) × Time =>
    project (side p) (q.1.1 (minusTime q.2) + q.1.2 (plusTime q.2) - q.1.2 zeroTime))
  unfold project minusTime plusTime
  fun_prop

theorem joinedLift_minus (b c : C(Time, R3)) (s : Time) (hs : s.val ≤ 1/2) :
    joinedLift b c s = b (minusTime s) := by
  have he : plusTime s = zeroTime := Subtype.ext (max_eq_left (by linarith))
  simp [joinedLift, he]

theorem joinedLift_plus (b c : C(Time, R3)) (hbc : b oneTime = c zeroTime)
    (s : Time) (hs : 1/2 ≤ s.val) : joinedLift b c s = c (plusTime s) := by
  have he : minusTime s = oneTime := Subtype.ext (min_eq_left (by linarith))
  simp only [joinedLift, ContinuousMap.coe_mk, he, hbc]
  abel

theorem glueTrial_eq_joined (p : SlabParams) (b c : C(Time, R3))
    (hbc : b oneTime = c zeroTime) : glueTrial p b c = joined p (b,c) := by
  have hj : ∀ s : Time, joined p (b,c) s =
      if s.val ≤ 1/2 then project (side p) (b (minusTime s))
      else project (side p) (c (plusTime s)) := by
    intro s
    by_cases hs : s.val ≤ 1/2
    · rw [if_pos hs]
      exact congrArg (project (side p)) (joinedLift_minus b c s hs)
    · rw [if_neg hs]
      exact congrArg (project (side p)) (joinedLift_plus b c hbc s (by linarith))
  have hg : ∀ s : Time, glueTrial p b c s =
      if s.val ≤ 1/2 then project (side p) (b (minusTime s))
      else project (side p) (c (plusTime s)) := by
    unfold glueTrial
    exact Classical.epsilon_spec (p := fun ω : RowPath p => ∀ s : Time, ω s =
      if s.val ≤ 1/2 then project (side p) (b (minusTime s))
      else project (side p) (c (plusTime s))) ⟨joined p (b,c), hj⟩
  ext s j
  exact congrFun ((hg s).trans (hj s).symm) j

def pinnedPairs (x u y : R3) : Set (C(Time, R3) × C(Time, R3)) :=
  {bc | bc.1 zeroTime = x ∧ bc.1 oneTime = u ∧ bc.2 zeroTime = u ∧ bc.2 oneTime = y}

theorem pinnedPairs_closed (x u y : R3) : IsClosed (pinnedPairs x u y) :=
  (isClosed_eq (by fun_prop) continuous_const).inter
    ((isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const)))

theorem joined_injOn (p : SlabParams) (x u y : R3) :
    InjOn (joined p) (pinnedPairs x u y) := by
  intro bc hbc de hde he
  have hz0 (a : C(Time, R3) × C(Time, R3)) : joinedLift a.1 a.2 zeroTime = a.1 zeroTime := by
    rw [joinedLift_minus _ _ _ (by norm_num [zeroTime])]
    have ht : minusTime zeroTime = zeroTime := by ext; norm_num [minusTime, zeroTime]
    rw [ht]
  have hs (s : Time) : joinedLift bc.1 bc.2 s = joinedLift de.1 de.2 s := by
    have hinc := lift_sub_eq (side p) (joined p bc) (joinedLift bc.1 bc.2)
      (joinedLift de.1 de.2) (fun _ _ => rfl)
      (fun t j => congrFun (congrArg (fun f : RowPath p => f t) he.symm) j) s zeroTime
    rw [hz0 bc, hz0 de, hbc.1, hde.1] at hinc
    exact sub_left_injective hinc
  apply Prod.ext
  · ext t j
    let s : Time := ⟨t.val/2, div_nonneg t.property.1 (by norm_num),
      by linarith [t.property.2]⟩
    have hsm : s.val ≤ 1/2 := by dsimp [s]; linarith [t.property.2]
    have htime : minusTime s = t := by
      apply Subtype.ext
      change min 1 (2*(t.val/2)) = t.val
      rw [show 2*(t.val/2) = t.val by ring, min_eq_right t.property.2]
    have hh := hs s
    rw [joinedLift_minus _ _ s hsm, joinedLift_minus _ _ s hsm, htime] at hh
    exact congrArg (fun q : R3 => q j) hh
  · ext t j
    let s : Time := ⟨(t.val+1)/2, by linarith [t.property.1], by linarith [t.property.2]⟩
    have hsm : 1/2 ≤ s.val := by dsimp [s]; linarith [t.property.1]
    have htime : plusTime s = t := by
      apply Subtype.ext
      change max 0 (2*((t.val+1)/2)-1) = t.val
      rw [show 2*((t.val+1)/2)-1 = t.val by ring, max_eq_right t.property.1]
    have hh := hs s
    rw [joinedLift_plus _ _ (hbc.2.1.trans hbc.2.2.1.symm) s hsm,
      joinedLift_plus _ _ (hde.2.1.trans hde.2.2.1.symm) s hsm, htime] at hh
    exact congrArg (fun q : R3 => q j) hh

theorem map_apply_on_support {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (g : A → B) (hg : Measurable g) (S : Set A)
    (hS : MeasurableSet S) (hmem : ∀ᵐ a ∂μ, a ∈ S)
    (hemb : MeasurableEmbedding (S.domRestrict g)) (T : Set B) :
    μ.map g T = μ (g ⁻¹' T) := by
  let ν : Measure S := μ.comap Subtype.val
  have hν : ν.map ((↑) : S → A) = μ :=
    (map_comap_subtype_coe hS μ).trans (Measure.restrict_eq_self_of_ae_mem hmem)
  calc
    μ.map g T = ν.map (S.domRestrict g) T := by
      rw [← hν, Measure.map_map hg measurable_subtype_coe]
      rfl
    _ = ν ((S.domRestrict g) ⁻¹' T) := hemb.map_apply _ _
    _ = μ ((g ⁻¹' T) ∩ S) := by
      rw [comap_subtype_coe_apply hS]
      congr 1
      ext a
      simp
    _ = μ (g ⁻¹' T) := measure_congr (by
      filter_upwards [hmem] with a ha
      simp only [mem_inter_iff, ha, and_true])

theorem halfBridge_endpoints (p : SlabParams) (x y : R3) :
    IsProbabilityMeasure (normalizedHalfBridge p x y) ∧
    ∀ᵐ b ∂normalizedHalfBridge p x y, b zeroTime = x ∧ b oneTime = y := by
  have he := OAIBridge.euclidean_endpoint 1 p.t (fun _ => x) (fun _ => y)
  let := he.1
  have hm : Measurable (fun z : ContainerPath 1 => containerParticlePath 1 z 0) := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : ContainerPath 1 × Time => q.1 q.2 0)
    fun_prop
  refine ⟨by unfold normalizedHalfBridge; infer_instance, ?_⟩
  apply (ae_map_iff hm.aemeasurable ?_).2
  · filter_upwards [he.2] with z hz
    exact ⟨congrFun hz.1 0, congrFun hz.2 0⟩
  · exact (measurableSet_eq_fun (ContinuousMap.measurable_eval zeroTime) measurable_const).inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval oneTime) measurable_const)

theorem pair_endpoints (p : SlabParams) (x u y : R3) :
    ∀ᵐ bc ∂(normalizedHalfBridge p x u).prod (normalizedHalfBridge p u y),
      bc ∈ pinnedPairs x u y := by
  let := (halfBridge_endpoints p x u).1
  let := (halfBridge_endpoints p u y).1
  apply (Measure.ae_prod_iff_ae_ae (pinnedPairs_closed x u y).measurableSet).mpr
  filter_upwards [(halfBridge_endpoints p x u).2] with b hb
  filter_upwards [(halfBridge_endpoints p u y).2] with c hc
  exact ⟨hb.1, hb.2, hc.1, hc.2⟩

theorem joinedLift_zero (b c : C(Time, R3)) : joinedLift b c zeroTime = b zeroTime := by
  rw [joinedLift_minus _ _ _ (by norm_num [zeroTime])]
  congr 1
  ext
  norm_num [minusTime, zeroTime]

theorem joinedLift_one (b c : C(Time, R3)) (hbc : b oneTime = c zeroTime) :
    joinedLift b c oneTime = c oneTime := by
  rw [joinedLift_plus b c hbc _ (by norm_num [oneTime])]
  congr 1
  ext
  norm_num [plusTime, oneTime]

theorem joined_endpoint_close (p : SlabParams) (hp : standing p)
    (hh : RegularToHalfStatement) (v : Cell p) (x u y : R3)
    (bc : C(Time,R3) × C(Time,R3)) (hbc : bc ∈ pinnedPairs x u y)
    (hs : cutoffSuccess p v (joined p bc)) : ‖y-u‖ ≤ 20 := by
  let mid : Time := ⟨1/2, by norm_num, by norm_num⟩
  have hb := (hh p hp v (joined p bc) hs.1 hs.2).2.2.1 mid (by norm_num [mid])
  have hl := lift_sub_eq (side p) (joined p bc) (lift p (joined p bc))
    (joinedLift bc.1 bc.2) (lift_isLift p _) (fun _ _ => rfl) mid oneTime
  have hmid : joinedLift bc.1 bc.2 mid = u := by
    rw [joinedLift_minus _ _ _ (by norm_num [mid])]
    have ht : minusTime mid = oneTime := by ext; norm_num [minusTime, mid, oneTime]
    exact ht ▸ hbc.2.1
  rw [hl, hmid, joinedLift_one _ _ (hbc.2.1.trans hbc.2.2.1.symm), hbc.2.2.2] at hb
  simpa only [norm_sub_rev] using hb

theorem trialLaw_apply (p : SlabParams) (s : SlabSample p) (v : Cell p)
    (i : Row p) (u : R3) (A : Set (RowPath p)) :
    trialLawV2 p s v i u A =
      ((normalizedHalfBridge p (nearestLift p (cellCenter p v) (s.1.1 i)) u).prod
        (normalizedHalfBridge p u (nearestLift p (cellCenter p v) (s.1.2 (s.2.1.val i)))))
      ((joined p) ⁻¹' A) := by
  let x := nearestLift p (cellCenter p v) (s.1.1 i)
  let y := nearestLift p (cellCenter p v) (s.1.2 (s.2.1.val i))
  let μ := (normalizedHalfBridge p x u).prod (normalizedHalfBridge p u y)
  have he : (fun bc : C(Time,R3) × C(Time,R3) => glueTrial p bc.1 bc.2) =ᵐ[μ] joined p := by
    filter_upwards [pair_endpoints p x u y] with bc hbc
    exact glueTrial_eq_joined p bc.1 bc.2 (hbc.2.1.trans hbc.2.2.1.symm)
  change μ.map (fun bc => glueTrial p bc.1 bc.2) A = μ ((joined p) ⁻¹' A)
  rw [Measure.map_congr he]
  exact map_apply_on_support μ (joined p) (joined_continuous p).measurable
    (pinnedPairs x u y) (pinnedPairs_closed x u y).measurableSet (pair_endpoints p x u y)
    (ContinuousOn.measurableEmbedding (pinnedPairs_closed x u y).measurableSet
      (joined_continuous p).continuousOn (joined_injOn p x u y)) A

end SFLean.Full.W.F2LTO014
