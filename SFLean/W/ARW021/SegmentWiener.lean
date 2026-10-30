module

public import SFLean.Full.Area.PartitionNodes
public import OAI.Analysis.HardSphere.Bridges.NormalizedPrefix

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace SFLean.Full.W.ARW021

open SFLean.Full.Defs.Paths SFLean.Full.Area

def scalarSegment (u v : Time) : C(Time, ℝ) →L[ℝ] C(Time, ℝ) :=
  (Real.sqrt (v.val - u.val))⁻¹ •
    (ContinuousMap.compCLM ℝ ℝ
      ⟨segmentTime u v, by unfold segmentTime; fun_prop⟩ -
      (ContinuousLinearMap.const ℝ Time).comp (ContinuousMap.evalCLM ℝ u))

theorem scalarSegment_apply (u v : Time) (f : C(Time, ℝ)) (s : Time) :
    scalarSegment u v f s =
      (Real.sqrt (v.val - u.val))⁻¹ * (f (segmentTime u v s) - f u) := rfl

theorem normalizedPrefix_preserving (v : Time) (hv : 0 < v.val) :
    MeasurePreserving (OAI.HardSphere.Wiener.normalizedPrefix v)
      OAI.HardSphere.Wiener.wiener OAI.HardSphere.Wiener.wiener := by
  have heq : OAI.HardSphere.Wiener.wiener.map
      (OAI.HardSphere.Wiener.prefixMap v) =
      OAI.HardSphere.Wiener.wiener.map
        (fun f : C(Time, ℝ) => Real.sqrt v.val • f) := by
    rw [OAI.HardSphere.Wiener.wiener,
      Measure.map_map (by fun_prop) OAI.HardSphere.Wiener.measurable_path,
      Measure.map_map (by fun_prop) OAI.HardSphere.Wiener.measurable_path]
    exact OAI.HardSphere.Wiener.prefix_law v
  have hh := congrArg (fun μ : Measure C(Time, ℝ) =>
    μ.map (fun f => (Real.sqrt v.val)⁻¹ • f)) heq
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at hh
  refine ⟨by fun_prop, ?_⟩
  change OAI.HardSphere.Wiener.wiener.map
    (fun f : C(Time, ℝ) => (Real.sqrt v.val)⁻¹ •
      OAI.HardSphere.Wiener.prefixMap v f) = _
  simpa only [Function.comp_def, smul_smul,
    inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hv)), one_smul,
    Measure.map_id'] using hh

theorem normalizedSuffix_preserving (u : Time) (hu : u.val < 1) :
    MeasurePreserving (OAI.HardSphere.Wiener.normalizedSuffix u)
      OAI.HardSphere.Wiener.wiener OAI.HardSphere.Wiener.wiener := by
  have heq : OAI.HardSphere.Wiener.wiener.map
      (OAI.HardSphere.Wiener.suffixMap u) =
      OAI.HardSphere.Wiener.wiener.map
        (fun f : C(Time, ℝ) => Real.sqrt (1 - u.val) • f) := by
    rw [OAI.HardSphere.Wiener.wiener,
      Measure.map_map (by fun_prop) OAI.HardSphere.Wiener.measurable_path,
      Measure.map_map (by fun_prop) OAI.HardSphere.Wiener.measurable_path]
    exact OAI.HardSphere.Wiener.suffix_law u
  have hh := congrArg (fun μ : Measure C(Time, ℝ) =>
    μ.map (fun f => (Real.sqrt (1 - u.val))⁻¹ • f)) heq
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at hh
  refine ⟨by fun_prop, ?_⟩
  change OAI.HardSphere.Wiener.wiener.map
    (fun f : C(Time, ℝ) => (Real.sqrt (1 - u.val))⁻¹ •
      OAI.HardSphere.Wiener.suffixMap u f) = _
  simpa only [Function.comp_def, smul_smul,
    inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr hu))), one_smul,
    Measure.map_id'] using hh

def relativeCut (u v : Time) (h : u.val < v.val) : Time :=
  ⟨u.val / v.val, div_nonneg u.property.1 v.property.1,
    (div_le_one (lt_of_le_of_lt u.property.1 h)).mpr h.le⟩

theorem relativeCut_lt_one (u v : Time) (h : u.val < v.val) :
    (relativeCut u v h).val < 1 :=
  (div_lt_one (lt_of_le_of_lt u.property.1 h)).mpr h

theorem scalarSegment_factorization (u v : Time) (h : u.val < v.val) :
    scalarSegment u v =
      (OAI.HardSphere.Wiener.normalizedSuffix (relativeCut u v h)).comp
        (OAI.HardSphere.Wiener.normalizedPrefix v) := by
  have hv : 0 < v.val := lt_of_le_of_lt u.property.1 h
  have htime (s : Time) :
      OAI.HardSphere.Wiener.prefixTime v
        (OAI.HardSphere.Wiener.suffixTime (relativeCut u v h) s) =
        segmentTime u v s := by
    apply Subtype.ext
    change v.val * (u.val / v.val + (1 - u.val / v.val) * s.val) =
      (1 - s.val) * u.val + s.val * v.val
    field_simp
    ring
  have hstart : OAI.HardSphere.Wiener.prefixTime v (relativeCut u v h) = u := by
    apply Subtype.ext
    change v.val * (u.val / v.val) = u.val
    exact mul_div_cancel₀ _ (ne_of_gt hv)
  have hscale :
      (Real.sqrt (v.val - u.val))⁻¹ =
        (Real.sqrt (1 - (relativeCut u v h).val))⁻¹ * (Real.sqrt v.val)⁻¹ := by
    rw [← mul_inv_rev, ← Real.sqrt_mul (by positivity)]
    congr 2
    change v.val - u.val = v.val * (1 - u.val / v.val)
    field_simp
  ext f s
  simp only [scalarSegment_apply, ContinuousLinearMap.comp_apply,
    OAI.HardSphere.Wiener.normalizedPrefix, OAI.HardSphere.Wiener.normalizedSuffix,
    smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
    OAI.HardSphere.Wiener.suffixMap_apply, OAI.HardSphere.Wiener.prefixMap_apply,
    htime, hstart, hscale]
  ring

theorem scalarSegment_preserving (u v : Time) (h : u.val < v.val) :
    MeasurePreserving (scalarSegment u v)
      OAI.HardSphere.Wiener.wiener OAI.HardSphere.Wiener.wiener := by
  rw [scalarSegment_factorization u v h]
  exact (normalizedSuffix_preserving _ (relativeCut_lt_one u v h)).comp
    (normalizedPrefix_preserving v (lt_of_le_of_lt u.property.1 h))

def collectPaths (f : Fin 3 → C(Time, ℝ)) : Path :=
  ⟨fun s => WithLp.toLp 2 (fun i => f i s), by fun_prop⟩

theorem continuous_collectPaths : Continuous collectPaths := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (Fin 3 → C(Time, ℝ)) × Time =>
    WithLp.toLp 2 (fun i => p.1 i p.2))
  fun_prop

theorem wiener3_eq_collectPaths :
    wiener3 = (Measure.pi (fun _ : Fin 3 => OAI.HardSphere.Wiener.wiener)).map
      collectPaths := by
  have hp : MeasurePreserving
      (fun ξ : Noise3 => fun i => OAI.HardSphere.Wiener.path (ξ i))
      noise3Law (Measure.pi (fun _ : Fin 3 => OAI.HardSphere.Wiener.wiener)) :=
    measurePreserving_pi _ _ (fun _ => ⟨OAI.HardSphere.Wiener.measurable_path, rfl⟩)
  unfold wiener3
  change noise3Law.map
    (collectPaths ∘ (fun ξ : Noise3 => fun i => OAI.HardSphere.Wiener.path (ξ i))) = _
  rw [← Measure.map_map continuous_collectPaths.measurable hp.measurable, hp.map_eq]

theorem continuous_normalizedSegment (u v : Time) : Continuous (normalizedSegment u v) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Path × Time =>
    (Real.sqrt (v.val - u.val))⁻¹ • p.1 (segmentTime u v p.2) +
      (-(Real.sqrt (v.val - u.val))⁻¹) • p.1 u)
  unfold segmentTime
  fun_prop

theorem normalizedSegment_collectPaths (u v : Time) (f : Fin 3 → C(Time, ℝ)) :
    normalizedSegment u v (collectPaths f) =
      collectPaths (fun i => scalarSegment u v (f i)) := by
  ext s i
  change (Real.sqrt (v.val - u.val))⁻¹ * f i (segmentTime u v s) +
      (-(Real.sqrt (v.val - u.val))⁻¹) * f i u =
    (Real.sqrt (v.val - u.val))⁻¹ * (f i (segmentTime u v s) - f i u)
  ring

theorem SegmentWienerLawStatement_holds : SFLean.Full.Area.SegmentWienerLawStatement := by
  intro u v h
  have hp := measurePreserving_pi
    (fun _ : Fin 3 => OAI.HardSphere.Wiener.wiener)
    (fun _ : Fin 3 => OAI.HardSphere.Wiener.wiener)
    (fun _ => scalarSegment_preserving u v h)
  refine ⟨(continuous_normalizedSegment u v).measurable, ?_⟩
  rw [wiener3_eq_collectPaths,
    Measure.map_map (continuous_normalizedSegment u v).measurable
      continuous_collectPaths.measurable]
  have heq : normalizedSegment u v ∘ collectPaths =
      collectPaths ∘ (fun f : Fin 3 → C(Time, ℝ) => fun i => scalarSegment u v (f i)) :=
    funext (normalizedSegment_collectPaths u v)
  rw [heq, ← Measure.map_map continuous_collectPaths.measurable hp.measurable, hp.map_eq]

end SFLean.Full.W.ARW021
