module

public import SFLean.Full.Area.RotationNodes
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

namespace SFLean.Full.W.ARW034

open MeasureTheory ProbabilityTheory
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem standardVectorLaw_eq_stdGaussian : standardVectorLaw = stdGaussian R3 := by
  exact map_pi_eq_stdGaussian

theorem GaussianVectorProjectionStatement_holds :
    SFLean.Full.Area.GaussianVectorProjectionStatement := by
  intro v
  rw [standardVectorLaw_eq_stdGaussian]
  refine ⟨(innerSL ℝ v).continuous.measurable.aemeasurable, ?_⟩
  change (stdGaussian R3).map (innerSL ℝ v) = _
  rw [IsGaussian.map_eq_gaussianReal]
  simp only [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm]

end SFLean.Full.W.ARW034
