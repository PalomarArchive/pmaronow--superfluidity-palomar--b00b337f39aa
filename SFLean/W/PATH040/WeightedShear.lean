module

public import SFLean.Full.Winding.ShearNodes
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.PATH040

open SFLean.Full.Defs.Paths SFLean.Full.Winding

/-- The one-particle square identity multiplied over the endpoint factors. -/
theorem shear_endpoint_weight (hsquare : GaussianSquareStatement)
    (N : ℕ) (L : Length) (β : Duration) (X Y : Start N) (t : R3) :
    shearWeight N L X Y t * endpointWeight N β X Y =
      gaussianBound N L β t *
        endpointWeight N β X (fun i => Y i - shearVector L β t) := by
  classical
  have hsingle (i : Fin N) :
      ENNReal.ofReal (Real.exp (inner ℝ t (Y i - X i) / L.val)) *
          ENNReal.ofReal (heatDensity β (Y i - X i)) =
        ENNReal.ofReal (Real.exp (β.val * ‖t‖ ^ 2 / L.val ^ 2)) *
          ENNReal.ofReal (heatDensity β (Y i - shearVector L β t - X i)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
      mul_comm (Real.exp _) (heatDensity _ _), hsquare L β t (Y i - X i),
      ENNReal.ofReal_mul (Real.exp_nonneg _), sub_right_comm (Y i) (X i)]
  have hfactor :
      (∏ _i : Fin N, ENNReal.ofReal (Real.exp (β.val * ‖t‖ ^ 2 / L.val ^ 2))) =
        gaussianBound N L β t := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
    unfold gaussianBound
    congr 2
    ring
  unfold shearWeight endpointWeight
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
    ← Finset.prod_mul_distrib]
  simp_rw [hsingle]
  rw [Finset.prod_mul_distrib, hfactor]

/-- The weighted bridge shear with the exact finite-particle Gaussian factor. -/
theorem WeightedShearStatement_holds : SFLean.Full.Winding.WeightedShearStatement := by
  intro hnormalized hsquare N L β X Y t
  have hs : Continuous (shearEuclidean N (shearVector L β t)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ContainerPath N × Time =>
      fun i => p.1 p.2 i - p.2.val • shearVector L β t)
    fun_prop
  simp only [euclideanBridge, smul_smul]
  rw [Measure.map_smul _ hs.measurable.aemeasurable,
    hnormalized N β X Y (shearVector L β t), shear_endpoint_weight hsquare]

end SFLean.Full.W.PATH040
