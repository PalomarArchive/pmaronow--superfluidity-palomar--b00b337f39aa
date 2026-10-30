module

public import SFLean.Full.Contrib.UFK12S.BridgeModel
public import SFLean.W.HFKA03.Kernels
public import SFLean.W.PATH018.Split
public import SFLean.W.PATH012.Splitting

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK12S
open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.UFK12S SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem euclideanBridgeMeasure_finite (κ : ι → ℝ) (t : Duration)
    (x y : Euclidean ι) : IsFiniteMeasure (euclideanBridgeMeasure ι κ t x y) := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw noiseLaw
    infer_instance
  unfold euclideanBridgeMeasure
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem measurable_euclideanBridgeMeasure (κ : ι → ℝ) (t : Duration) :
    Measurable (fun q : Euclidean ι × Euclidean ι =>
      euclideanBridgeMeasure ι κ t q.1 q.2) := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw noiseLaw
    infer_instance
  exact PATH018.measurable_weighted_measure
    (HFKA03.gaussianDensity_continuous κ t).measurable.ennreal_ofReal
    (PATH018.measurable_parameter_map (bridgeNoiseLaw ι)
      (HFKA03.measurable_jointBridge κ t))

theorem euclideanKernel_measurable (κ : ι → ℝ) {G : Set (Euclidean ι)}
    (hG : IsOpen G) (V : Euclidean ι → ℝ) (hV : Measurable V)
    (M : ℝ) (hbound : ∀ x, |V x| ≤ M) (t : Duration) :
    Measurable (fun q : Euclidean ι × Euclidean ι =>
      euclideanKernel ι κ G V t q.1 q.2) := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw noiseLaw
    infer_instance
  have hW := (HFKA.measurable_pathWeight G hG V hV M hbound t).comp
    (HFKA03.measurable_jointBridge κ t)
  have hI := (hW.stronglyMeasurable.integral_prod_right'
    (ν := bridgeNoiseLaw ι)).measurable
  exact Complex.measurable_ofReal.comp
    ((HFKA03.gaussianDensity_continuous κ t).measurable.mul hI)

theorem euclideanKernel_re_nonneg (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) (V : Euclidean ι → ℝ) (t : Duration)
    (x y : Euclidean ι) : 0 ≤ (euclideanKernel ι κ G V t x y).re :=
  mul_nonneg (HFKA.gaussianDensity_nonneg ι κ hκ t x y)
    (integral_nonneg fun _ => HFKA.pathWeight_nonneg G V t _)

omit [DecidableEq ι] in
theorem euclideanKernel_eq_ofReal_re (κ : ι → ℝ) (G : Set (Euclidean ι))
    (V : Euclidean ι → ℝ) (t : Duration) (x y : Euclidean ι) :
    euclideanKernel ι κ G V t x y = ((euclideanKernel ι κ G V t x y).re : ℂ) := rfl

def weightedBridgeMass (κ : ι → ℝ) (G : Set (Euclidean ι)) (V : Euclidean ι → ℝ)
    (t : Duration) (x y : Euclidean ι) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (pathWeight G V t p) ∂euclideanBridgeMeasure ι κ t x y

theorem weightedBridgeMass_eq (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    {G : Set (Euclidean ι)} (hG : IsOpen G) (V : Euclidean ι → ℝ)
    (hV : Measurable V) (M : ℝ) (hbound : ∀ x, |V x| ≤ M)
    (t : Duration) (x y : Euclidean ι) :
    weightedBridgeMass κ G V t x y =
      ENNReal.ofReal (euclideanKernel ι κ G V t x y).re := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw noiseLaw
    infer_instance
  have hp := HFKA.measurable_euclideanBridgePath ι κ t x y
  have hw := HFKA.measurable_pathWeight G hG V hV M hbound t
  rw [weightedBridgeMass, euclideanBridgeMeasure, lintegral_smul_measure,
    lintegral_map hw.ennreal_ofReal hp,
    ← ofReal_integral_eq_lintegral_ofReal
      (HFKA.bridgeWeight_integrable (bridgeNoiseLaw ι) G hG V hV M hbound t _ hp)
      (ae_of_all _ fun _ => HFKA.pathWeight_nonneg G V t _)]
  rw [smul_eq_mul, ← ENNReal.ofReal_mul (HFKA.gaussianDensity_nonneg ι κ hκ t x y)]
  rfl

end SFLean.Full.W.UFK12S
