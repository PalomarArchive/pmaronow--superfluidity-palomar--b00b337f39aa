module

public import SFLean.Full.Contrib.AFC.Mesh
public import SFLean.Full.Contrib.SUPT.Model
public import OAI.Analysis.HardSphere.Bridges.WienerGaussian

@[expose] public section

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.W.AFC
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AFC

@[simp] theorem clampTime_coe (a : Time) : clampTime a.val = a := by
  apply Subtype.ext
  simp [clampTime, max_eq_right a.property.1, min_eq_right a.property.2]

@[simp] theorem intervalTime_full (a : Time) : intervalTime 0 1 a = a := by
  simp [intervalTime]

@[fun_prop] theorem diameterOn_continuous (a b : ℝ) : Continuous (diameterOn a b) := by
  apply Continuous.norm
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : SinglePath × (Time × Time) =>
    ‖p.1 (intervalTime a b p.2.1)-p.1 (intervalTime a b p.2.2)‖)
  unfold intervalTime clampTime
  fun_prop

@[fun_prop] theorem pathDiameter_continuous : Continuous pathDiameter :=
  diameterOn_continuous 0 1

@[fun_prop] theorem meshOscillation_continuous (q : Parameters) (j : Fin (meshCount q)) :
    Continuous (meshOscillation q j) := by
  unfold meshOscillation
  fun_prop

theorem regular_measurable (s : Spatial) (q : Parameters) : MeasurableSet {w | regular s q w} := by
  have h1 : IsClosed {w | ∀ j, meshOscillation q j w ≤ density q^(1/12 : ℝ)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {w : SinglePath | (meshCount q : ℝ)⁻¹ *
      ∑ j, (1+meshOscillation q j w)^3 ≤ s.Creg} :=
    isClosed_le (by fun_prop) continuous_const
  have h3 : IsClosed {w : SinglePath |
      diameterOn 0 ((density q)⁻¹/delta q) w ≤ closeScale s q/8} :=
    isClosed_le (by fun_prop) continuous_const
  have h4 : IsClosed {w : SinglePath |
      diameterOn (1-(density q)⁻¹/delta q) 1 w ≤ closeScale s q/8} :=
    isClosed_le (by fun_prop) continuous_const
  exact (h1.inter (h2.inter (h3.inter h4))).measurableSet

theorem diameterOn_le (a b : ℝ) (w : SinglePath) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ s t : Time, ‖w s-w t‖ ≤ R) : diameterOn a b w ≤ R := by
  apply (ContinuousMap.norm_le _ hR).mpr
  intro p
  simpa only [ContinuousMap.coe_mk, Real.norm_eq_abs, abs_norm] using
    h (intervalTime a b p.1) (intervalTime a b p.2)

theorem norm_sub_le_diameter (w : SinglePath) (a b : Time) :
    ‖w a-w b‖ ≤ pathDiameter w := by
  have h := (⟨fun p : Time × Time =>
    ‖w (intervalTime 0 1 p.1)-w (intervalTime 0 1 p.2)‖, by
      unfold intervalTime clampTime; fun_prop⟩ :
      C(Time × Time, ℝ)).norm_coe_le_norm (a,b)
  change |‖w (intervalTime 0 1 a)-w (intervalTime 0 1 b)‖| ≤ pathDiameter w at h
  simpa only [intervalTime_full, abs_norm] using h

def coordinateLaw : Measure (Fin 3 → C(Time, ℝ)) :=
  Measure.pi fun _ => wiener
def assemble (u : ℝ) (y : R3) (f : Fin 3 → C(Time, ℝ)) : SinglePath :=
  ⟨fun a => y + Real.sqrt (2*u) • WithLp.toLp 2 (fun j => f j a), by fun_prop⟩

@[fun_prop] theorem assemble_continuous (u : ℝ) (y : R3) : Continuous (assemble u y) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (Fin 3 → C(Time, ℝ)) × Time =>
    y + Real.sqrt (2*u) • WithLp.toLp 2 (fun j => p.1 j p.2))
  fun_prop

theorem motion_coordinate (u : ℝ) (y : R3) :
    motion u y = coordinateLaw.map (assemble u y) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  have hm : Measurable (fun w : Fin 3 → Noise => fun j => wienerPath (w j)) :=
    Measurable.of_eval fun j => measurable_wienerPath.comp (measurable_pi_apply j)
  unfold coordinateLaw wiener
  rw [← Measure.pi_map_pi (fun _ : Fin 3 => measurable_wienerPath.aemeasurable),
    Measure.map_map (assemble_continuous u y).measurable hm]
  rfl

theorem motion_probability (u : ℝ) (y : R3) : IsProbabilityMeasure (motion u y) := by
  rw [motion_coordinate]
  let : IsProbabilityMeasure wiener := by
    change IsProbabilityMeasure OAI.HardSphere.Wiener.wiener
    infer_instance
  let : IsProbabilityMeasure coordinateLaw := by unfold coordinateLaw; infer_instance
  exact Measure.isProbabilityMeasure_map_iff
    (assemble_continuous u y).measurable.aemeasurable |>.mpr inferInstance

theorem norm_coordinate_le (x : R3) {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ j, |x j| ≤ B) : ‖x‖ ≤ 3*B := by
  have hs : ‖x‖^2 ≤ 3*B^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _j : Fin 3, B^2 := Finset.sum_le_sum fun j _ => by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).mpr (hx j)
      _ = _ := by simp
  nlinarith [norm_nonneg x]

theorem assemble_diameter (u : ℝ) (y : R3) (f : Fin 3 → C(Time, ℝ))
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ j, ‖f j‖ ≤ R) :
    pathDiameter (assemble u y f) ≤ 6*Real.sqrt (2*u)*R := by
  apply diameterOn_le _ _ _ (by positivity)
  intro a b
  have hcoord (j : Fin 3) : |(assemble u y f a-assemble u y f b) j| ≤
      2*Real.sqrt (2*u)*R := by
    have h1 := (f j).norm_coe_le_norm a
    have h2 := (f j).norm_coe_le_norm b
    simp only [Real.norm_eq_abs] at h1 h2
    have h3 := abs_sub (f j a) (f j b)
    change |(y j+Real.sqrt (2*u)*f j a)-(y j+Real.sqrt (2*u)*f j b)| ≤ _
    rw [show (y j+Real.sqrt (2*u)*f j a)-(y j+Real.sqrt (2*u)*f j b) =
      Real.sqrt (2*u)*(f j a-f j b) by ring, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hb : |f j a-f j b| ≤ 2*R := by
      exact h3.trans (by linarith [hf j])
    nlinarith [mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg (2*u))]
  have h := norm_coordinate_le _ (by positivity) hcoord
  linarith

theorem MotionPowerStatement_holds : MotionPowerStatement := by
  intro p
  let : IsProbabilityMeasure wiener := by
    change IsProbabilityMeasure OAI.HardSphere.Wiener.wiener
    infer_instance
  let : IsProbabilityMeasure coordinateLaw := by unfold coordinateLaw; infer_instance
  let : IsGaussian wiener := by
    change IsGaussian OAI.HardSphere.Wiener.wiener
    infer_instance
  rw [motion_coordinate]
  apply (integrable_map_measure (by fun_prop) (assemble_continuous 2 0).measurable.aemeasurable).mpr
  by_cases hp : p = 0
  · subst p
    simp only [pow_zero]
    exact integrable_const 1
  let S (f : Fin 3 → C(Time, ℝ)) : ℝ := ∑ j, ‖f j‖
  have hS : MemLp S (p : ℝ≥0∞) coordinateLaw := by
    apply memLp_finsetSum
    intro j _
    exact ((IsGaussian.memLp_id wiener p (by simp)).norm).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin 3 => wiener) j)
  have hSi : Integrable (fun f => (1+12*S f)^p) coordinateLaw := by
    have hm := ((memLp_const 1 : MemLp (fun _ : Fin 3 → C(Time, ℝ) => (1:ℝ))
      (p : ℝ≥0∞) coordinateLaw).add (hS.const_mul 12)).integrable_norm_pow hp
    have hpos (f) : 0 ≤ 1+12*S f := by dsimp [S]; positivity
    simpa only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_of_nonneg (hpos _)] using hm
  apply hSi.mono' (by fun_prop)
  filter_upwards [] with f
  have hSf : 0 ≤ S f := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hd := assemble_diameter 2 0 f hSf (fun j =>
    Finset.single_le_sum (fun i _ => norm_nonneg (f i)) (Finset.mem_univ j))
  norm_num at hd
  change |(1+pathDiameter (assemble 2 0 f))^p| ≤ (1+12*S f)^p
  have hd0 : 0 ≤ pathDiameter (assemble 2 0 f) := norm_nonneg _
  rw [abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ 1+pathDiameter (assemble 2 0 f)) p)]
  exact pow_le_pow_left₀ (by linarith)
    (by linarith) p

theorem CubicIntegrabilityStatement_holds : CubicIntegrabilityStatement :=
  MotionPowerStatement_holds 3

theorem baseSpatial_ranges {s : SFLean.Full.Challenge.V2.Stiffness.SpatialData}
    (hs : SFLean.Full.Contrib.SUPT.BaseSpatial s) :
    spatialRanges (SFLean.Full.Contrib.SUPT.spatial s) :=
  ⟨hs.1.1, hs.1.2.1, hs.1.2.2.2.1, hs.1.2.2.2.2.1,
    hs.1.2.2.2.2.2.1, hs.1.2.2.2.2.2.2.1, hs.2.2⟩

end SFLean.Full.W.AFC
