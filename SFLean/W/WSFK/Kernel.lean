module

public import SFLean.W.WSFK.Gaussian
public import SFLean.W.WSFK.Weights

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal BigOperators Topology Classical

namespace SFLean.Full.W.WSFK
open SFLean.Full.Challenge.V2.Stiffness
open Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.SUPT

theorem colorPathKernel_weight {N C : ℕ} {L : Length}
    (B : ColorGeometry (Torus L) N C)
    (hgeometry : Fix2.SAND.GeometricRealization B (torusCharts L))
    (σ : Assignment N C) (V : Configuration N L → ℝ) (t : Duration)
    (X Y : Configuration N L) :
    colorPathKernel L B σ V t X Y =
      ∫⁻ x, ENNReal.ofReal (pathWeight B σ V t x)
        ∂mixedTorusBridge N L t (colorCoefficients σ) (colorCoefficients_pos σ) X Y := by
  have hs : MeasurableSet {x : ConfigurationPath N L | ∀ s, x s ∈ colorAllowed B σ} := by
    simpa only [range_subset_iff] using
      (ContinuousMap.isOpen_setOfPred_range_subset (X := Time)
        (colorAllowed_open B hgeometry σ)).measurableSet
  unfold colorPathKernel
  rw [← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases hx : ∀ s, x s ∈ colorAllowed B σ <;>
    simp only [pathWeight, Set.indicator_apply, mem_ofPred_eq, hx, forall_const, ite_true, ite_false,
      ENNReal.ofReal_zero]

theorem colorPathKernel_tsum {N C : ℕ} {L : Length}
    (B : ColorGeometry (Torus L) N C)
    (hgeometry : Fix2.SAND.GeometricRealization B (torusCharts L))
    (σ : Assignment N C) (V : Configuration N L → ℝ) (hV : Measurable V)
    (t : Duration) (X Y : Configuration N L) :
    colorPathKernel L B σ V t X Y = ∑' k : Sector N,
      (∏ i, ENNReal.ofReal (heatDensity ⟨t.val * colorCoefficients σ i,
        mul_pos t.property (colorCoefficients_pos σ i)⟩
        (liftedEndpoint N L (Paths.representative N L Y) k i - Paths.representative N L X i))) *
      ∫⁻ w, ENNReal.ofReal (pathWeight B σ V t
        (projectedPath N L (mixedPaths N t (colorCoefficients σ) (Paths.representative N L X)
          (liftedEndpoint N L (Paths.representative N L Y) k) w))) ∂independentNoise N := by
  rw [colorPathKernel_weight B hgeometry, mixedTorusBridge, lintegral_sum_measure]
  apply tsum_congr
  intro k
  rw [lintegral_map (pathWeight_measurable B hgeometry σ V hV t).ennreal_ofReal
    (measurable_projectedPath N L), mixedEuclideanBridge, lintegral_smul_measure]
  have hm : Measurable (fun a => ENNReal.ofReal (pathWeight B σ V t (projectedPath N L a))) :=
    (pathWeight_measurable B hgeometry σ V hV t).ennreal_ofReal.comp
      (measurable_projectedPath N L)
  rw [lintegral_map hm (measurable_mixedPaths N t (colorCoefficients σ)
    (Paths.representative N L X) (liftedEndpoint N L (Paths.representative N L Y) k))]
  rfl

theorem periodicMass_eq_colorPathKernel {N C : ℕ} {L : Length}
    (B : ColorGeometry (Torus L) N C)
    (hgeometry : Fix2.SAND.GeometricRealization B (torusCharts L))
    (σ : Assignment N C) (V : Configuration N L → ℝ) (hV : Measurable V)
    (M : ℝ) (hM : ∀ x, |V x| ≤ M) (t : Duration) (X Y : Configuration N L) :
    Contrib.BHYP.periodicMass (Direction N) L (flatRates σ) (flatAllowed B σ)
      (flatPotential B σ V) t (flatten N L X) (flatten N L Y) =
      colorPathKernel L B σ V t X Y := by
  rw [colorPathKernel_tsum B hgeometry σ V hV]
  unfold Contrib.BHYP.periodicMass
  rw [← (flatSector N).tsum_eq]
  apply tsum_congr
  intro k
  dsimp only
  rw [flat_representative X, flat_endpoint Y k]
  have he : (fun w => Contrib.BHYP.pathWeight (flatAllowed B σ) (flatPotential B σ V) t
      (fun s => Contrib.BHYP.periodicProject (Direction N) L
        (fun p => Contrib.BHYP.bridgePoint (Direction N) (flatRates σ) t
          (flatStart (Paths.representative N L X))
          (flatStart (liftedEndpoint N L (Paths.representative N L Y) k)) w s p))) =
      (fun w => pathWeight B σ V t
        (projectedPath N L (mixedPaths N t (colorCoefficients σ) (Paths.representative N L X)
          (liftedEndpoint N L (Paths.representative N L Y) k) w))) := by
    funext w
    rw [← pathWeight_flat B σ V hV M hM]
    congr 1
    funext s
    exact (flatten N L).symm.injective (projected_mixed_bridgePoint σ t _ _ w s)
  rw [he, bridgeNoiseLaw_eq, ENNReal.ofReal_mul (gaussianDensity_nonneg σ t _ _),
    gaussianDensity_ofReal]
  congr 1
  exact ofReal_integral_eq_lintegral_ofReal
    (pathWeight_integrable B hgeometry σ V hV M hM t _ _)
    (Filter.Eventually.of_forall fun _ => pathWeight_nonneg B σ V t _)

theorem colorPathKernel_ne_top (h : Contrib.BHYP.FeynmanKacStatement)
    {N C : ℕ} {L : Length} (B : ColorGeometry (Torus L) N C)
    (hgeometry : Fix2.SAND.GeometricRealization B (torusCharts L))
    (σ : Assignment N C) (V : Configuration N L → ℝ) (hV : Measurable V)
    (M : ℝ) (hM : ∀ x, |V x| ≤ M) (t : Duration) (X Y : Configuration N L) :
    colorPathKernel L B σ V t X Y ≠ ⊤ := by
  rw [← periodicMass_eq_colorPathKernel B hgeometry σ V hV M hM]
  exact (periodic_instance h B hgeometry σ V hV M hM).1 t _ _

theorem periodicKernel_eq_colorPathKernel (h : Contrib.BHYP.FeynmanKacStatement)
    {N C : ℕ} {L : Length} (B : ColorGeometry (Torus L) N C)
    (hgeometry : Fix2.SAND.GeometricRealization B (torusCharts L))
    (σ : Assignment N C) (V : Configuration N L → ℝ) (hV : Measurable V)
    (M : ℝ) (hM : ∀ x, |V x| ≤ M) (t : Duration) (X Y : Configuration N L) :
    Contrib.BHYP.periodicKernel (Direction N) L (flatRates σ) (flatAllowed B σ)
      (flatPotential B σ V) t (flatten N L X) (flatten N L Y) =
      ((colorPathKernel L B σ V t X Y).toReal : ℂ) := by
  rw [Contrib.BHYP.periodicKernel, periodicMass_eq_colorPathKernel B hgeometry σ V hV M hM,
    ite_eq_right (colorPathKernel_ne_top h B hgeometry σ V hV M hM t X Y)]

end SFLean.Full.W.WSFK
