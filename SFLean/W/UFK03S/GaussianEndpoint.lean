module

public import SFLean.W.UFK03S.PrefixLaw
public import SFLean.W.PATH018.Density
public import SFLean.W.CCAL67.KernelBounds

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK03S

open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def gaussianCoordinates (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

def gaussianEndpoint (t : Duration) (x : Euclidean ι) (z : ι → ℝ) : Euclidean ι :=
  x + Real.sqrt (2 * t.val) • WithLp.toLp 2 z

theorem gaussianDensity_continuous (t : Duration) (x : Euclidean ι) :
    Continuous (gaussianDensity ι (fun _ => 1) t x) := by
  unfold gaussianDensity
  fun_prop

theorem gaussianPDF_heat (t : Duration) (x y : ℝ) :
    gaussianPDFReal x (Real.toNNReal (2 * t.val)) y =
      (4 * Real.pi * t.val) ^ (-1 / 2 : ℝ) *
        Real.exp (-(y - x) ^ 2 / (4 * t.val)) := by
  have ht := t.property
  rw [gaussianPDFReal, Real.coe_toNNReal _ (by positivity)]
  have hc : 2 * Real.pi * (2 * t.val) = 4 * Real.pi * t.val := by ring
  have hd : 2 * (2 * t.val) = 4 * t.val := by ring
  rw [hc, hd, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
  norm_num

theorem scalarGaussianEndpoint_law (t : Duration) (x : ℝ) :
    (gaussianReal 0 1).map (fun z : ℝ => x + Real.sqrt (2 * t.val) * z) =
      gaussianReal x (Real.toNNReal (2 * t.val)) := by
  have ht := t.property
  have hsq : NNReal.mk (Real.sqrt (2 * t.val) ^ 2) (sq_nonneg _) =
      Real.toNNReal (2 * t.val) := by
    apply NNReal.coe_injective
    change Real.sqrt (2 * t.val) ^ 2 = (Real.toNNReal (2 * t.val) : ℝ)
    rw [Real.sq_sqrt (by positivity), Real.coe_toNNReal _ (by positivity)]
  have hi : HasLaw id (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  simpa only [mul_zero, add_zero, zero_add, mul_one, id_eq, hsq] using
    (gaussianReal_const_add (gaussianReal_const_mul hi (Real.sqrt (2 * t.val))) x).map_eq

theorem gaussianCoordinate_law (t : Duration) (x : Euclidean ι) :
    (gaussianCoordinates ι).map
      (fun z : ι → ℝ => fun i => x i + Real.sqrt (2 * t.val) * z i) =
      Measure.pi (fun i => gaussianReal (x i) (Real.toNNReal (2 * t.val))) := by
  unfold gaussianCoordinates
  rw [Measure.pi_map_pi (fun i => (by fun_prop : Measurable
    (fun z : ℝ => x i + Real.sqrt (2 * t.val) * z)).aemeasurable)]
  exact congrArg Measure.pi (funext fun i => scalarGaussianEndpoint_law t (x i))

theorem gaussianPi_density (t : Duration) (x : Euclidean ι) :
    Measure.pi (fun i => gaussianReal (x i) (Real.toNNReal (2 * t.val))) =
      (Measure.pi (fun _ : ι => (MeasureTheory.volume : Measure ℝ))).withDensity
        (fun y => ENNReal.ofReal (gaussianDensity ι (fun _ => 1) t x (WithLp.toLp 2 y))) := by
  have hv : Real.toNNReal (2 * t.val) ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr (by have := t.property; positivity))
  have h := PATH018.pi_density_real (fun _ : ι => (MeasureTheory.volume : Measure ℝ))
    (fun i => gaussianReal (x i) (Real.toNNReal (2 * t.val)))
    (fun i => gaussianPDFReal (x i) (Real.toNNReal (2 * t.val)))
    (fun i => integrable_gaussianPDFReal _ _) (fun i => gaussianPDFReal_nonneg _ _)
    (fun i => gaussianReal_of_var_ne_zero _ hv)
  rw [h]
  congr 1
  funext y
  congr 1
  unfold gaussianDensity
  apply Finset.prod_congr rfl
  intro i hi
  simpa only [mul_one, Real.rpow_eq_pow] using gaussianPDF_heat t (x i) (y i)

theorem gaussianPack_preserving :
    MeasurePreserving (WithLp.toLp 2 : (ι → ℝ) → Euclidean ι)
      (Measure.pi (fun _ : ι => (MeasureTheory.volume : Measure ℝ))) (euclideanLaw ι) := by
  unfold euclideanLaw
  rw [(EuclideanSpace.basisFun ι ℝ).addHaar_eq_volume]
  exact PiLp.volume_preserving_toLp _

theorem packedGaussian_law (t : Duration) (x : Euclidean ι) :
    (Measure.pi (fun i => ProbabilityTheory.gaussianReal (x i)
      (Real.toNNReal (2 * t.val)))).map (WithLp.toLp 2) =
      (euclideanLaw ι).withDensity
        (fun y => ENNReal.ofReal (gaussianDensity ι (fun _ => 1) t x y)) := by
  rw [gaussianPi_density]
  apply PATH018.map_density (f := fun y : Euclidean ι =>
    ENNReal.ofReal (gaussianDensity ι (fun _ => 1) t x y))
    (gaussianPack_preserving (ι := ι))
  exact (gaussianDensity_continuous t x).measurable.ennreal_ofReal

theorem gaussianEndpoint_law (t : Duration) (x : Euclidean ι) :
    (gaussianCoordinates ι).map (gaussianEndpoint t x) =
      (euclideanLaw ι).withDensity
        (fun y => ENNReal.ofReal (gaussianDensity ι (fun _ => 1) t x y)) := by
  have heq : gaussianEndpoint t x = (WithLp.toLp 2) ∘
      (fun z : ι → ℝ => fun i => x i + Real.sqrt (2 * t.val) * z i) := by
    funext z
    ext i
    rfl
  have harg : Measurable (fun z : ι → ℝ => fun i => x i + Real.sqrt (2 * t.val) * z i) := by
    fun_prop
  rw [heq, ← Measure.map_map (PiLp.continuous_toLp 2 _).measurable harg,
    gaussianCoordinate_law, packedGaussian_law]

def reconstructCoordinates (p : (ι → ℝ) × Coordinates ι) : Coordinates ι :=
  fun i => p.1 i • OAI.HardSphere.Wiener.linearPath + p.2 i

theorem reconstructCoordinates_preserving :
    MeasurePreserving (reconstructCoordinates (ι := ι))
      ((gaussianCoordinates ι).prod (UFK04.bridgeCoordinateLaw ι)) (coordinateLaw ι) := by
  have hp := measurePreserving_arrowProdEquivProdArrow ℝ C(Time, ℝ) ι
    (fun _ => gaussianReal 0 1) (fun _ => OAI.HardSphere.Wiener.bridgeLaw)
  refine ⟨by unfold reconstructCoordinates; fun_prop, ?_⟩
  change (Measure.prod (Measure.pi (fun _ : ι => gaussianReal 0 1))
    (Measure.pi (fun _ : ι => OAI.HardSphere.Wiener.bridgeLaw))).map _ = _
  rw [← hp.map_eq, Measure.map_map (by unfold reconstructCoordinates; fun_prop) hp.measurable]
  change (Measure.pi (fun _ : ι => (gaussianReal 0 1).prod OAI.HardSphere.Wiener.bridgeLaw)).map
    (fun p i => (p i).1 • OAI.HardSphere.Wiener.linearPath + (p i).2) = _
  rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable
    (fun p : ℝ × C(Time, ℝ) => p.1 • OAI.HardSphere.Wiener.linearPath + p.2)).aemeasurable)]
  simp only [← OAI.HardSphere.Wiener.wiener_disintegration, coordinateLaw]

theorem motion_bridge_law (t : Duration) (x : Euclidean ι) :
    (coordinateLaw ι).map (fun w => motion t.val (x, w)) =
      (((euclideanLaw ι).withDensity (fun y =>
        ENNReal.ofReal (gaussianDensity ι (fun _ => 1) t x y))).prod
          (UFK04.bridgeCoordinateLaw ι)).map
        (fun p => UFK04.affineBridgePath t x p.1 p.2) := by
  let : IsProbabilityMeasure (gaussianCoordinates ι) := by unfold gaussianCoordinates; infer_instance
  let : IsProbabilityMeasure (UFK04.bridgeCoordinateLaw ι) := by
    unfold UFK04.bridgeCoordinateLaw; infer_instance
  have he : Measurable (gaussianEndpoint t x) := by unfold gaussianEndpoint; fun_prop
  have ha : Measurable (fun p : Euclidean ι × Coordinates ι =>
      UFK04.affineBridgePath t x p.1 p.2) := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (Euclidean ι × Coordinates ι) × Time =>
      WithLp.toLp 2 (fun i => x i + p.2.val * (p.1.1 i - x i) +
        Real.sqrt (2 * t.val) * p.1.2 i p.2))
    fun_prop
  have hm : Measurable (fun w : Coordinates ι => motion t.val (x, w)) :=
    (motion_continuous t.val).measurable.comp (measurable_const.prodMk measurable_id)
  have hprod : ((gaussianCoordinates ι).map (gaussianEndpoint t x)).prod
      (UFK04.bridgeCoordinateLaw ι) =
      ((gaussianCoordinates ι).prod (UFK04.bridgeCoordinateLaw ι)).map
        (Prod.map (gaussianEndpoint t x) id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map
      (gaussianCoordinates ι) (UFK04.bridgeCoordinateLaw ι) he measurable_id
  rw [← reconstructCoordinates_preserving.map_eq,
    Measure.map_map hm reconstructCoordinates_preserving.measurable,
    ← gaussianEndpoint_law, hprod, Measure.map_map ha (he.prodMap measurable_id)]
  congr 1
  funext p
  ext s i
  change x i + Real.sqrt (2 * t.val) *
      (p.1 i * s.val + p.2 i s) =
    x i + s.val * ((x i + Real.sqrt (2 * t.val) * p.1 i) - x i) +
      Real.sqrt (2 * t.val) * p.2 i s
  ring

end SFLean.Full.W.UFK03S
