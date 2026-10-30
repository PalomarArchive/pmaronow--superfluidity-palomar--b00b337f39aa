module

public import SFLean.Full.Contrib.CC01.Model.Row.IntensityTransport
public import SFLean.Full.Contrib.CC01.Model.Row.CurrentBounds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Row
open SFLean.Full.NCRI

theorem bridgeTest_lintegral (δ : Duration) (J : Measure ((R3 × R3) × Path)) [IsFiniteMeasure J]
    (f : (R3 × R3) × Path → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, bridgeTest δ f z ∂J) = ∫⁻ z, f z ∂J.fst.compProd (boundedRowKernel δ) := by
  letI := boundedRowKernel_finite δ
  rw [Measure.lintegral_compProd hf]
  exact (lintegral_map (hf.lintegral_kernel_prod_right' (κ := boundedRowKernel δ)) measurable_fst).symm

theorem joint_domination_holds : JointDominationStatement := by
  intro hLocal d hd side
  let J := Concrete.rowIntensity (Concrete.F d).moves side
  letI := concrete_intensity_finite hLocal d hd side
  apply Measure.le_iff.mpr
  intro B hB
  let f : (R3 × R3) × Path → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hB
  have hle := coded_intensity_bound hLocal d hd side f hf
  rw [← actual_intensity_eq_coded hLocal d hd side f hf,
    ← actual_intensity_eq_coded hLocal d hd side (bridgeTest d.duration f)
      (measurable_bridgeTest d.duration f hf)] at hle
  have he := bridgeTest_lintegral d.duration J f hf
  change ENNReal.ofReal (lowerRowMass d.choices.t.val/2) * (∫⁻ z, f z ∂J) ≤
    ∫⁻ z, bridgeTest d.duration f z ∂J at hle
  rw [he, lintegral_indicator_const hB, lintegral_indicator_const hB,
    one_mul, one_mul] at hle
  exact hle

theorem row_bounds : Concrete.RowBoundsStatement :=
  row_bounds_of_joint_domination joint_domination_holds

end SFLean.Full.Contrib.CC01.Model.Row
