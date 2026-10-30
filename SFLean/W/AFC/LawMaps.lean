module

public import SFLean.W.AFC.Basic
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.W.AFC
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AFC

@[fun_prop] theorem pin_continuous (y z : R3) : Continuous (pin y z) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : SinglePath × Time =>
    (1-p.2.val) • y + p.2.val • z + p.1 p.2 -
      ((1-p.2.val) • p.1 zeroTime + p.2.val • p.1 oneTime))
  fun_prop

@[fun_prop] theorem increment_continuous (a b : ℝ) : Continuous (increment a b) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : SinglePath × Time =>
    p.1 (intervalTime a b p.2)-p.1 (clampTime a))
  unfold intervalTime clampTime
  fun_prop

theorem concatenate_measurable : ConcatenationMeasurableStatement := by
  let : Fact ((0 : ℝ) ≤ 1/2) := ⟨by norm_num⟩
  let : Fact ((1/2 : ℝ) ≤ 1) := ⟨by norm_num⟩
  let l (p : SinglePath × SinglePath) : C(Icc (0 : ℝ) (1/2), R3) :=
    ⟨fun a => p.1 (clampTime (2*a.val)), by unfold clampTime; fun_prop⟩
  let r (p : SinglePath × SinglePath) : C(Icc (1/2 : ℝ) 1, R3) :=
    ⟨fun a => p.2 (clampTime (2*a.val-1)), by unfold clampTime; fun_prop⟩
  have hl : Continuous l := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    dsimp [l]
    unfold clampTime
    fun_prop
  have hr : Continuous r := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    dsimp [r]
    unfold clampTime
    fun_prop
  let S : Set (SinglePath × SinglePath) := {p | l p ⊤ = r p ⊥}
  have hS : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
  apply measurable_of_restrict_of_restrict_compl hS.measurableSet
  · exact (ContinuousMap.concatCM.continuous.comp
      (((hl.comp continuous_subtype_val).prodMk (hr.comp continuous_subtype_val)).subtype_mk
        (fun p => p.property))).measurable
  · have he : (fun p : ↑(Sᶜ) => concatenate p.val.1 p.val.2) =
        fun p : ↑(Sᶜ) => ContinuousMap.const Time (l p.val ⊥) := by
      funext p
      exact dite_eq_right p.property
    change Measurable (fun p : ↑(Sᶜ) => concatenate p.val.1 p.val.2)
    rw [he]
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ↑(Sᶜ) × Time => l p.1.val ⊥)
    fun_prop

theorem twoPin_measurable (y u z : R3) : Measurable (twoPin y u z) := by
  exact concatenate_measurable.comp
    (((pin_continuous y u).comp (increment_continuous 0 (1/2))).measurable.prodMk
      ((pin_continuous u z).comp (increment_continuous (1/2) 1)).measurable)

theorem noise_expand_law :
    (Measure.pi (fun _ : Fin 3 => noiseLaw)).map
      (fun w (d : Direction 1) => w d.2) = independentNoise 1 := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  have h := Measure.pi_map_piCongrLeft (Equiv.uniqueProd (Fin 3) (Fin 1)).symm
    (fun _ : Direction 1 => noiseLaw)
  change _ = Measure.pi (fun _ : Direction 1 => noiseLaw)
  convert h using 1
  congr 1
  funext w d
  rcases d with ⟨i,j⟩
  fin_cases i
  rfl

theorem PinMotionLawStatement_holds : PinMotionLawStatement := by
  intro u hu y z
  have hm : Measurable (motionPath u 0) := by
    exact (assemble_continuous u 0).measurable.comp
      (Measurable.of_eval fun j => measurable_wienerPath.comp (measurable_pi_apply j))
  have hp : Measurable (fun x : Path 1 => particle x 0) := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : Path 1 × Time => p.1 p.2 0)
    fun_prop
  unfold SFLean.Full.Thermal.Slab.bridge normalizedEuclideanBridge
  rw [Measure.map_map hp (measurable_euclideanPaths _ _ _ _), ← noise_expand_law,
    Measure.map_map (hp.comp (measurable_euclideanPaths _ _ _ _))
      (Measurable.of_eval fun d => measurable_pi_apply d.2)]
  rw [motion, Measure.map_map (pin_continuous y z).measurable hm]
  congr 1
  funext w
  ext a j
  have h0 : wienerPath (w j) zeroTime = 0 :=
    OAI.HardSphere.Wiener.path_at_zero (w j)
  simp only [Function.comp_apply, pin, motionPath, particle, euclideanPaths,
    ContinuousMap.coe_mk, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
    WithLp.ofLp_toLp, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, zero_add, duration, ite_eq_left hu,
    SFLean.Full.Defs.Paths.bridge, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    timeMap, ContinuousMap.coe_mk]
  rw [h0]
  ring

theorem twoPin_motion_law (hh : HalfMotionLawStatement) (t : ℝ) (ht : 0 < t)
    (y u z : R3) : (motion (2*t) 0).map (twoPin y u z) = twoLegs t y u z := by
  let : IsProbabilityMeasure (motion t 0) := motion_probability t 0
  have hm : Measurable halfPair :=
    (increment_continuous 0 (1/2)).measurable.prodMk
      (increment_continuous (1/2) 1).measurable
  rw [twoLegs, ← PinMotionLawStatement_holds t ht y u,
    ← PinMotionLawStatement_holds t ht u z,
    Measure.map_prod_map _ _ (pin_continuous y u).measurable (pin_continuous u z).measurable,
    Measure.map_map concatenate_measurable
      ((pin_continuous y u).measurable.prodMap (pin_continuous u z).measurable),
    ← hh t ht, Measure.map_map
      (concatenate_measurable.comp
        ((pin_continuous y u).measurable.prodMap (pin_continuous u z).measurable))
      hm]
  rfl

theorem ConcatenationMeasurableStatement_holds : ConcatenationMeasurableStatement :=
  concatenate_measurable

theorem bridge_probability (t : ℝ) (ht : 0 < t) (y z : R3) :
    IsProbabilityMeasure (SFLean.Full.Thermal.Slab.bridge t y z) := by
  rw [← PinMotionLawStatement_holds t ht y z]
  let : IsProbabilityMeasure (motion t 0) := motion_probability t 0
  exact (Measure.isProbabilityMeasure_map_iff (pin_continuous y z).measurable.aemeasurable).mpr
    inferInstance

theorem FreeLawProbabilityStatement_holds : FreeLawProbabilityStatement := by
  intro t ht y
  refine ⟨motion_probability t y, fun z => bridge_probability t ht y z, ?_⟩
  intro u z
  let : IsProbabilityMeasure (SFLean.Full.Thermal.Slab.bridge t y u) := bridge_probability t ht y u
  let : IsProbabilityMeasure (SFLean.Full.Thermal.Slab.bridge t u z) := bridge_probability t ht u z
  unfold twoLegs
  exact (Measure.isProbabilityMeasure_map_iff concatenate_measurable.aemeasurable).mpr inferInstance

end SFLean.Full.W.AFC
