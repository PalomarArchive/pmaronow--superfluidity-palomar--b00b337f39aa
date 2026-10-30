module

public import SFLean.W.RESID406S.Product
public import SFLean.W.RESID406S.CoordinateWeights
public import SFLean.Full.Contrib.RESID406.Transport

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID406S
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib
open SFLean.Full.Contrib.SUPT

theorem EuclideanWeightedKernelStatement_holds : RESID406.EuclideanWeightedKernelStatement := by
  intro a ha U hgeo W hW σ t X Y
  have hm : CMM.mixedFieldKernel a W t.val σ X Y =
      ENNReal.ofReal (BHYP.gaussianDensity (Direction a.q.N) (WSFK.flatRates σ) t
        (WSFK.flatStart X) (WSFK.flatStart Y) * ∫ w, pathWeight a W σ t
          (mixedPaths a.q.N t (colorCoefficients σ) X Y w) ∂independentNoise a.q.N) := by
    simpa only [CMM.mixedFieldKernel, hgeo, Thermal.Slab.freeBridge, productSurvival] using
      product_weight a ha W hW σ t X Y
  have he : BHYP.euclideanKernel (Direction a.q.N) (WSFK.flatRates σ)
      (RESID310.flatAllowed a σ) (RESID406.euclideanPotential a W σ) t
      (RESID310.flatten a.q.N X) (RESID310.flatten a.q.N Y) =
      ((BHYP.gaussianDensity (Direction a.q.N) (WSFK.flatRates σ) t
        (WSFK.flatStart X) (WSFK.flatStart Y) * ∫ w, pathWeight a W σ t
          (mixedPaths a.q.N t (colorCoefficients σ) X Y w) ∂independentNoise a.q.N : ℝ) : ℂ) := by
    unfold BHYP.euclideanKernel
    simp_rw [euclidean_pathWeight a U hgeo W hW σ t X Y]
    rfl
  rw [he]
  unfold RESID313.weightedSectorKernel
  rw [hm, ENNReal.toReal_ofReal (mul_nonneg (WSFK.gaussianDensity_nonneg σ t X Y)
    (integral_nonneg fun w => pathWeight_nonneg a W σ t _))]

end SFLean.Full.W.RESID406S
