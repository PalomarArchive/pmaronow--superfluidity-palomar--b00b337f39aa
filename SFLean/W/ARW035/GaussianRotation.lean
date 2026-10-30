module

public import SFLean.Full.Area.RotationNodes
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

noncomputable section

namespace SFLean.Full.W.ARW035

open MeasureTheory
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem standardVectorLaw_eq_stdGaussian :
    standardVectorLaw = ProbabilityTheory.stdGaussian R3 := by
  exact ProbabilityTheory.map_pi_eq_stdGaussian

theorem GaussianVectorRotationTransferStatement_holds :
    SFLean.Full.Area.GaussianVectorRotationTransferStatement := by
  intro _ Q
  refine ⟨Q.continuous.measurable, ?_⟩
  rw [standardVectorLaw_eq_stdGaussian]
  exact ProbabilityTheory.stdGaussian_map Q

end SFLean.Full.W.ARW035
