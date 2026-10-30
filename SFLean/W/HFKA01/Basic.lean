module

public import SFLean.Full.Contrib.HFKA.Nodes
public import SFLean.W.FKW1.WeightedJensen
public import OAI.Analysis.HardSphere.Geometry.AllowedProjection
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open SFLean.Full.Operators SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.HFKA01

abbrev Jet (ι : Type) [Fintype ι] [DecidableEq ι] := FormJet (EuclideanL2 ι) ι

def gaussianIncrementEnergy (ι : Type) [Fintype ι] [DecidableEq ι]
    (t : ℝ) (f : Euclidean ι → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ z, ENNReal.ofReal (‖f (x + Real.sqrt (2*t) • z) - f x‖^2)
    ∂ProbabilityTheory.stdGaussian (Euclidean ι) ∂euclideanLaw ι

theorem bufferTime_pos (n : ℕ) : 0 < bufferTime n := by
  unfold bufferTime
  positivity

theorem bufferTime_tendsto : Tendsto bufferTime atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)
  simpa only [one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))

end SFLean.Full.W.HFKA01
