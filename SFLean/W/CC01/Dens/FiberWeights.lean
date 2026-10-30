module

public import SFLean.W.CC01.Dens.FiniteIntegral
public import SFLean.W.CC01.Dens.AllocationWeights
public import SFLean.W.LTX020.MatchingSupport
public import SFLean.W.LTX021.Matching

@[expose] public section

set_option maxHeartbeats 800000

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.CC01.Dens
open SFLean.Full.Defs.Paths SFLean.Full.Torus

def fiberWeight (p : SlabParams) (L : Allocation p) (E : Exposed p) (z : Marked p) : ℝ≥0∞ :=
  if selected p z ∧ expose p z = E then allocationWeight p z.1 L else 0

def exposedWeight (p : SlabParams) (L : Allocation p) (E : Exposed p) : ℝ≥0∞ :=
  (Xi p E)⁻¹ * ∫⁻ z, fiberWeight p L E z ∂matchingRaw p E

theorem measurable_fiberWeight (hx : ExposureBorelStatement) (p : SlabParams)
    (hs : standing p) (L : Allocation p) :
    Measurable (fun q : Exposed p × Marked p => fiberWeight p L q.1 q.2) := by
  letI := SFLean.Full.W.LTX021.labelList_countable p
  letI : Fact (0 < (side p).val) := ⟨(side p).property⟩
  let code : Unit ⊕ (Row p × RowPath p) → Bool × (Row p × RowPath p) :=
    Sum.elim (fun _ => (false,(⟨0,hs.2.1⟩,ContinuousMap.const _ 0))) (fun a => (true,a))
  have hcode : Measurable code := measurable_const.sumElim (measurable_const.prodMk measurable_id)
  have hinj : Function.Injective code := by
    intro x y h
    cases x with
    | inl u =>
      cases y with
      | inl v => exact congrArg Sum.inl (Subsingleton.elim u v)
      | inr a => exact False.elim (Bool.noConfusion (congrArg Prod.fst h))
    | inr a =>
      cases y with
      | inl u => exact False.elim (Bool.noConfusion (congrArg Prod.fst h))
      | inr b => exact congrArg Sum.inr (congrArg Prod.snd h)
  have hF : Measurable (fun q : Exposed p × Marked p => expose p q.2) :=
    (hx p hs).1.comp measurable_snd
  have h1 := measurableSet_eq_fun hF.fst measurable_fst.fst
  have h2 := measurableSet_eq_fun hF.snd.fst measurable_fst.snd.fst
  have h3 := measurableSet_eq_fun hF.snd.snd.fst measurable_fst.snd.snd.fst
  have h4 : MeasurableSet {q : Exposed p × Marked p | (expose p q.2).2.2.2 = q.1.2.2.2} := by
    have hi (i : Row p) : MeasurableSet {q : Exposed p × Marked p |
        code ((expose p q.2).2.2.2 i) = code (q.1.2.2.2 i)} :=
      measurableSet_eq_fun (hcode.comp ((measurable_pi_apply i).comp hF.snd.snd.snd))
        (hcode.comp ((measurable_pi_apply i).comp measurable_fst.snd.snd.snd))
    convert MeasurableSet.iInter hi using 1
    ext q
    simp only [mem_iInter, mem_ofPred_eq, hinj.eq_iff, funext_iff]
  have he : MeasurableSet {q : Exposed p × Marked p | expose p q.2 = q.1} := by
    convert h1.inter (h2.inter (h3.inter h4)) using 1
    ext q
    simp only [mem_inter_iff, mem_ofPred_eq, Prod.ext_iff]
  exact Measurable.ite (((hx p hs).2.preimage measurable_snd).inter he)
    ((measurable_allocationWeight p L).comp measurable_snd.fst) measurable_const

theorem measurable_matchingRaw (hb : HalfEventsBorelStatement) (hx : ExposureBorelStatement)
    (p : SlabParams) (hs : standing p) : Measurable (matchingRaw p) := by
  apply Measure.measurable_of_measurable_coe
  exact SFLean.Full.W.LTX021.MatchingKernelBorelStatement_holds hb hx p hs

theorem measurable_exposedWeight (hb : HalfEventsBorelStatement) (hx : ExposureBorelStatement)
    (p : SlabParams) (hs : standing p) (L : Allocation p) : Measurable (exposedWeight p L) := by
  have hR := measurable_matchingRaw hb hx p hs
  have hmass : Measurable (Xi p) := (Measure.measurable_coe MeasurableSet.univ).comp hR
  exact hmass.inv.mul (measurable_finite_lintegral (matchingRaw p) hR
    (SFLean.Full.W.LTX020.matchingRaw_finite p) _ (measurable_fiberWeight hx p hs L))

theorem matchingRaw_allocationWeight (hb : HalfEventsBorelStatement)
    (hw : AllocationWeightsInvariant) (p : SlabParams) (hs : standing p)
    (z : Marked p) (hz : selected p z) (L : Allocation p) :
    ∀ᵐ z' ∂matchingRaw p (expose p z), allocationWeight p z'.1 L = allocationWeight p z.1 L := by
  apply Measure.ae_sum_iff.mpr
  intro π
  unfold matchingMeasure
  split_ifs with hπ
  · have he : MeasurableSet {z' : Marked p |
        allocationWeight p z'.1 L = allocationWeight p z.1 L} :=
      measurableSet_eq_fun ((measurable_allocationWeight p L).comp measurable_fst) measurable_const
    apply (ae_map_iff (SFLean.Full.W.LTX020.measurable_reconstruct p (expose p z) π).aemeasurable he).2
    filter_upwards [ae_restrict_of_ae
      (SFLean.Full.W.LTX020.referenceRows_supported hb p hs (expose p z) π)] with ω hω
    exact allocationWeight_reconstruct hw p hs z hz π hπ ω hω.1 hω.2 L
  · simp

theorem fiberWeight_constant (hb : HalfEventsBorelStatement) (hx : ExposureBorelStatement)
    (hw : AllocationWeightsInvariant) (hv : SurvivalFactorizationStatement)
    (p : SlabParams) (hs : standing p) (L : Allocation p) (E : Exposed p) :
    ∃ c : ℝ≥0∞, ∀ᵐ z ∂matchingRaw p E, fiberWeight p L E z = c := by
  by_cases hE : attained p E
  · obtain ⟨z, hz, rfl⟩ := hE
    refine ⟨allocationWeight p z.1 L, ?_⟩
    filter_upwards [SFLean.Full.W.LTX020.matchingRaw_supported hb hx hw hv p hs
      (expose p z) ⟨z,hz,rfl⟩, matchingRaw_allocationWeight hb hw p hs z hz L] with z' hz' hw'
    simp only [fiberWeight, ite_eq_left hz', hw']
  · refine ⟨0, ae_of_all _ fun z => ?_⟩
    exact ite_eq_right (fun hz => hE ⟨z,hz.1,hz.2⟩)

theorem weighted_matchingRaw (hb : HalfEventsBorelStatement) (hx : ExposureBorelStatement)
    (hw : AllocationWeightsInvariant) (hv : SurvivalFactorizationStatement)
    (p : SlabParams) (hs : standing p) (L : Allocation p) (E : Exposed p) :
    (matchingRaw p E).withDensity (fiberWeight p L E) =
      exposedWeight p L E • matchingRaw p E := by
  haveI := SFLean.Full.W.LTX020.matchingRaw_finite p E
  by_cases hzero : Xi p E = 0
  · have hR : matchingRaw p E = 0 := Measure.measure_univ_eq_zero.mp hzero
    simp [hR]
  · obtain ⟨c,hc⟩ := fiberWeight_constant hb hx hw hv p hs L E
    have hint : (∫⁻ z, fiberWeight p L E z ∂matchingRaw p E) = c * Xi p E := by
      rw [lintegral_congr_ae hc, lintegral_const]
      rfl
    have hwgt : exposedWeight p L E = c := by
      rw [exposedWeight, hint, mul_left_comm,
        ENNReal.inv_mul_cancel hzero (SFLean.Full.W.LTX020.Xi_lt_top p E).ne, mul_one]
    rw [withDensity_congr_ae hc, withDensity_const, hwgt]

theorem weighted_matchingRaw_test (hb : HalfEventsBorelStatement) (hx : ExposureBorelStatement)
    (hw : AllocationWeightsInvariant) (hv : SurvivalFactorizationStatement)
    (p : SlabParams) (hs : standing p) (L : Allocation p) (E : Exposed p)
    (f : Marked p → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z * fiberWeight p L E z ∂matchingRaw p E) =
      exposedWeight p L E * ∫⁻ z, f z ∂matchingRaw p E := by
  have hpair : Measurable (fun z : Marked p => (E,z)) :=
    measurable_const.prodMk measurable_id
  have hwmeas : Measurable (fiberWeight p L E) := by
    simpa only [Function.comp_def] using (measurable_fiberWeight hx p hs L).comp hpair
  calc
    _ = ∫⁻ z, fiberWeight p L E z * f z ∂matchingRaw p E :=
      lintegral_congr fun z => mul_comm _ _
    _ = ∫⁻ z, f z ∂((matchingRaw p E).withDensity (fiberWeight p L E)) :=
      (lintegral_withDensity_eq_lintegral_mul _ hwmeas hf).symm
    _ = _ := by
      rw [weighted_matchingRaw hb hx hw hv p hs L E, lintegral_smul_measure, smul_eq_mul]

end SFLean.Full.W.CC01.Dens
