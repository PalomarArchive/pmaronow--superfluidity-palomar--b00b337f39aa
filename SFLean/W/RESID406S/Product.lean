module

public import SFLean.W.RESID406S.Weights
public import SFLean.W.CMM24.Measurable

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID406S
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib
open SFLean.Full.Contrib.SUPT

def productSurvival (a : CMM.Application)
    (σ : Assignment a.q.N (a.nstar + 1)) : Set (Fin a.q.N → ContainerPath 1) :=
  {w | ∀ u : Time, (fun i => Thermal.Slab.canonical a.q.geometry (w i u 0)) ∈
    colorAllowed a.geometry σ}

def productField (a : CMM.Application) (W : R3 → ℝ)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration)
    (w : Fin a.q.N → ContainerPath 1) : ℝ≥0∞ :=
  (productSurvival a σ).indicator (fun w => ENNReal.ofReal
    (Real.exp (t.val * Thermal.Slab.timePotential W (F2SAN005.assemblePaths a.q.N w)))) w

theorem productField_measurable (a : CMM.Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : Thermal.Slab.boundedField a.q.geometry W)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration) :
    Measurable (productField a W σ t) :=
  (((CMM24.measurable_timePotential a.q.N W hW.1 hW.2.1).const_mul t.val).exp.ennreal_ofReal).indicator
    (F2SAN005.measurable_colorSurvival a ha σ)

theorem productField_split (a : CMM.Application) (W : R3 → ℝ)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration) (x : ContainerPath a.q.N) :
    ENNReal.ofReal (Real.exp (-t.val * sectorGap a.geometry σ)) *
      productField a W σ t (F2SAN005.splitPaths a.q.N x) =
        ENNReal.ofReal (pathWeight a W σ t x) := by
  have hs : F2SAN005.splitPaths a.q.N x ∈ productSurvival a σ ↔
      x ∈ survivingPaths a σ := Iff.rfl
  unfold productField pathWeight
  by_cases hx : x ∈ survivingPaths a σ
  · rw [indicator_of_mem (hs.mpr hx), indicator_of_mem hx, F2SAN005.assemble_splitPaths,
      Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  · rw [indicator_of_notMem (fun h => hx (hs.mp h)), indicator_of_notMem hx,
      ENNReal.ofReal_zero, mul_zero]

theorem product_weight (a : CMM.Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : Thermal.Slab.boundedField a.q.geometry W)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration) (X Y : Start a.q.N) :
    ENNReal.ofReal (Real.exp (-t.val * sectorGap a.geometry σ)) *
      (∫⁻ w in productSurvival a σ, ENNReal.ofReal (Real.exp
        (t.val * Thermal.Slab.timePotential W (F2SAN005.assemblePaths a.q.N w)))
        ∂Measure.pi (fun i : Fin a.q.N => euclideanBridge 1
          (Thermal.Slab.duration (kineticCoefficient 3 σ i * t.val))
          (fun _ => X i) (fun _ => Y i))) =
      ENNReal.ofReal (BHYP.gaussianDensity (Direction a.q.N) (WSFK.flatRates σ) t
        (WSFK.flatStart X) (WSFK.flatStart Y) * ∫ w, pathWeight a W σ t
          (mixedPaths a.q.N t (colorCoefficients σ) X Y w) ∂independentNoise a.q.N) := by
  let F := productField a W σ t
  let P := mixedPaths a.q.N t (colorCoefficients σ) X Y
  let c := ENNReal.ofReal (Real.exp (-t.val * sectorGap a.geometry σ))
  let b := ENNReal.ofReal (BHYP.gaussianDensity (Direction a.q.N) (WSFK.flatRates σ) t
    (WSFK.flatStart X) (WSFK.flatStart Y))
  have hF : Measurable F := productField_measurable a ha W hW σ t
  have hS : MeasurableSet (productSurvival a σ) := F2SAN005.measurable_colorSurvival a ha σ
  rw [← lintegral_indicator hS, product_euclidean_bridge a σ t X Y]
  change c * (∫⁻ w, F w ∂(mixedEuclideanBridge a.q.N t (colorCoefficients σ)
    (colorCoefficients_pos σ) X Y).map (F2SAN005.splitPaths a.q.N)) = _
  rw [lintegral_map hF (F2SAN005.continuous_splitPaths a.q.N).measurable,
    mixedEuclideanBridge, lintegral_smul_measure]
  have he : (∫⁻ x, F (F2SAN005.splitPaths a.q.N x) ∂(independentNoise a.q.N).map P) =
      ∫⁻ w, F (F2SAN005.splitPaths a.q.N (P w)) ∂independentNoise a.q.N :=
    lintegral_map (hF.comp (F2SAN005.continuous_splitPaths a.q.N).measurable)
      (WSFK.measurable_mixedPaths a.q.N t (colorCoefficients σ) X Y)
  change c * ((∏ i, ENNReal.ofReal (Challenge.V2.Stiffness.Paths.heatDensity
    ⟨t.val * colorCoefficients σ i, mul_pos t.property (colorCoefficients_pos σ i)⟩ (Y i-X i))) *
    ∫⁻ x, F (F2SAN005.splitPaths a.q.N x) ∂(independentNoise a.q.N).map P) = _
  rw [he]
  rw [← WSFK.gaussianDensity_ofReal σ t X Y]
  rw [ENNReal.ofReal_mul (WSFK.gaussianDensity_nonneg σ t X Y),
    ofReal_integral_eq_lintegral_ofReal (noiseWeight_integrable a ha W hW σ t X Y)
      (Filter.Eventually.of_forall fun w => pathWeight_nonneg a W σ t _)]
  change c * (b * ∫⁻ w, F (F2SAN005.splitPaths a.q.N (P w)) ∂independentNoise a.q.N) =
    b * ∫⁻ w, ENNReal.ofReal (pathWeight a W σ t (P w)) ∂independentNoise a.q.N
  calc
    _ = b * (c * ∫⁻ w, F (F2SAN005.splitPaths a.q.N (P w)) ∂independentNoise a.q.N) := by ac_rfl
    _ = b * ∫⁻ w, c * F (F2SAN005.splitPaths a.q.N (P w)) ∂independentNoise a.q.N := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = _ := congrArg (fun z => b * z) (lintegral_congr fun w => productField_split a W σ t (P w))

end SFLean.Full.W.RESID406S
