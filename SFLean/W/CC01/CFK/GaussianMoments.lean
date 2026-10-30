module

public import SFLean.W.CC01.CFK.InteriorTail
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter ProbabilityTheory
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.CFK

def endpointNoise (N : ℕ) (w : OAI.HardSphere.CoordinatePaths N) : Ambient N :=
  WithLp.toLp 2 (fun p => w p 1)

theorem wiener_endpoint_preserving :
    MeasurePreserving (fun w : C(Paths.Time, ℝ) => w 1) OAI.HardSphere.Wiener.wiener
      (gaussianReal 0 1) := by
  refine ⟨(continuous_eval_const (1 : Paths.Time)).measurable, ?_⟩
  rw [OAI.HardSphere.Wiener.wiener, Measure.map_map
    (continuous_eval_const (1 : Paths.Time)).measurable OAI.HardSphere.Wiener.measurable_path]
  simpa only [Function.comp_def, Set.Icc.coe_one, Real.toNNReal_one] using
    (OAI.HardSphere.Wiener.path_eval_law 1).map_eq

theorem endpointNoise_preserving (N : ℕ) :
    MeasurePreserving (endpointNoise N) (OAI.HardSphere.coordinateWiener N)
      (stdGaussian (Ambient N)) := by
  have hp := measurePreserving_pi (fun _ : Direction N => OAI.HardSphere.Wiener.wiener)
    (fun _ : Direction N => gaussianReal 0 1) (fun _ => wiener_endpoint_preserving)
  have hLp : MeasurePreserving (WithLp.toLp 2 : (Direction N → ℝ) → Ambient N)
      (Measure.pi fun _ : Direction N => gaussianReal 0 1) (stdGaussian (Ambient N)) :=
    ⟨(PiLp.continuous_toLp 2 _).measurable, map_pi_eq_stdGaussian⟩
  exact hLp.comp hp

theorem ambientMotion_endpoint (N : ℕ) (t : ℝ) (w : OAI.HardSphere.CoordinatePaths N)
    (X : Ambient N) : ambientMotion N t w X 1 = X + Real.sqrt (2 * t) • endpointNoise N w := by
  ext p
  rfl

theorem freeAverage_eq_gaussian (N : ℕ) (t : ℝ) (g : Ambient N → ℂ) (hg : Measurable g)
    (X : Ambient N) :
    freeAverage N t g X = ∫ Z, g (X + Real.sqrt (2 * t) • Z) ∂stdGaussian (Ambient N) := by
  have hc : Continuous (fun Z : Ambient N => X + Real.sqrt (2 * t) • Z) := by fun_prop
  have hm : Measurable (fun Z : Ambient N => g (X + Real.sqrt (2 * t) • Z)) := hg.comp hc.measurable
  rw [freeAverage, ← (endpointNoise_preserving N).map_eq,
    integral_map (endpointNoise_preserving N).measurable.aemeasurable
      hm.aestronglyMeasurable]
  simp only [ambientMotion_endpoint]

theorem freeAverage_measurable (N : ℕ) (t : ℝ) (g : Ambient N → ℂ) (hg : Measurable g) :
    Measurable (freeAverage N t g) := by
  have hm : StronglyMeasurable (fun p : Ambient N × OAI.HardSphere.CoordinatePaths N =>
      g (ambientMotion N t p.2 p.1 1)) := by
    apply Measurable.stronglyMeasurable
    apply hg.comp
    exact ((F2OP008.continuous_assembleConfiguration N).comp
      ((continuous_eval_const (1 : Paths.Time)).comp ((motion_continuous N t).comp
        ((F2OP008.continuous_configurationStart N).comp continuous_fst |>.prodMk continuous_snd)))).measurable
  exact hm.integral_prod_right'.measurable

theorem gaussian_norm_sq_integrable (N : ℕ) :
    Integrable (fun Z : Ambient N => ‖Z‖ ^ 2) (stdGaussian (Ambient N)) :=
  (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp IsGaussian.memLp_two_id

theorem gaussian_coordinate_memLp (N : ℕ) (p : Direction N) :
    MemLp (fun Z : Ambient N => Z p) 2 (stdGaussian (Ambient N)) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian (Ambient N))).mono
    (by fun_prop : Continuous (fun Z : Ambient N => Z p)).aestronglyMeasurable
    (Eventually.of_forall fun Z => PiLp.norm_apply_le (p := 2) Z p)

theorem gaussian_coordinate_product (N : ℕ) (p q : Direction N) :
    (∫ Z : Ambient N, Z p * Z q ∂stdGaussian (Ambient N)) = if p = q then 1 else 0 := by
  have h := covarianceBilin_apply (μ := stdGaussian (Ambient N)) IsGaussian.memLp_two_id
    (EuclideanSpace.basisFun (Direction N) ℝ p) (EuclideanSpace.basisFun (Direction N) ℝ q)
  rw [covarianceBilin_stdGaussian] at h
  have hm : (∫ Z : Ambient N, id Z ∂stdGaussian (Ambient N)) = 0 := integral_id_stdGaussian
  rw [hm] at h
  have hcoord (p : Direction N) (Z : Ambient N) :
      inner ℝ (EuclideanSpace.basisFun (Direction N) ℝ p) Z = Z p :=
    EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := Direction N) Z p
  calc
    _ = ∫ Z : Ambient N, inner ℝ (EuclideanSpace.basisFun (Direction N) ℝ p) Z *
        inner ℝ (EuclideanSpace.basisFun (Direction N) ℝ q) Z ∂stdGaussian (Ambient N) := by
      simp only [hcoord]
    _ = (innerSL ℝ) (EuclideanSpace.basisFun (Direction N) ℝ p)
        (EuclideanSpace.basisFun (Direction N) ℝ q) := by
      simpa only [sub_zero] using h.symm
    _ = _ := by
      change inner ℝ (EuclideanSpace.basisFun (Direction N) ℝ p)
        (EuclideanSpace.basisFun (Direction N) ℝ q) = _
      rw [hcoord]
      simp [EuclideanSpace.basisFun_apply]

theorem gaussian_linear_mean (N : ℕ) (A : Ambient N →L[ℝ] ℂ) :
    (∫ Z, A Z ∂stdGaussian (Ambient N)) = 0 := by
  rw [A.integral_comp_id_comm IsGaussian.integrable_id, integral_id_stdGaussian, map_zero]

theorem gaussian_bilinear_trace (N : ℕ) (B : Ambient N →L[ℝ] Ambient N →L[ℝ] ℂ) :
    (∫ Z, B Z Z ∂stdGaussian (Ambient N)) =
      ∑ p : Direction N, B (EuclideanSpace.basisFun (Direction N) ℝ p)
        (EuclideanSpace.basisFun (Direction N) ℝ p) := by
  classical
  let e := EuclideanSpace.basisFun (Direction N) ℝ
  have he (Z : Ambient N) : B Z Z =
      ∑ p : Direction N, ∑ q : Direction N, (Z p * Z q) • B (e p) (e q) := by
    calc
      _ = B (∑ p : Direction N, Z p • e p) (∑ p : Direction N, Z p • e p) := by
        simpa only [e, EuclideanSpace.basisFun_repr] using
          congrArg (fun Z : Ambient N => B Z Z) (e.sum_repr Z).symm
      _ = _ := by
        simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [mul_comm]
  have hi (p q : Direction N) : Integrable
      (fun Z : Ambient N => (Z p * Z q) • B (e p) (e q)) (stdGaussian (Ambient N)) :=
    ((gaussian_coordinate_memLp N p).integrable_mul (gaussian_coordinate_memLp N q)).smul_const _
  conv_lhs => rw [show (fun Z : Ambient N => B Z Z) = _ from funext he]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ => hi p q)]
  simp_rw [integral_finsetSum _ (fun q _ => hi _ q), integral_smul_const,
    gaussian_coordinate_product]
  simp [e]

end SFLean.Full.W.CC01.CFK
