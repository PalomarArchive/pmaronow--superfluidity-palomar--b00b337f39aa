module

public import SFLean.W.AFC.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.W.AFC04
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab
open SFLean.Full.W.AFC

theorem diameterOn_smul (a b c : ℝ) (z : SinglePath) :
    diameterOn a b (c • z) = |c| * diameterOn a b z := by
  have he : (⟨fun p : Time × Time =>
      ‖(c • z) (intervalTime a b p.1) - (c • z) (intervalTime a b p.2)‖,
      by unfold intervalTime clampTime; fun_prop⟩ : C(Time × Time, ℝ)) =
      |c| • (⟨fun p : Time × Time =>
      ‖z (intervalTime a b p.1) - z (intervalTime a b p.2)‖,
      by unfold intervalTime clampTime; fun_prop⟩ : C(Time × Time, ℝ)) := by
    ext p
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, ← smul_sub,
      norm_smul, Real.norm_eq_abs, smul_eq_mul]
  unfold diameterOn
  rw [he, norm_smul, Real.norm_eq_abs, abs_abs]

theorem assemble_scale (u : ℝ) (f : Fin 3 → C(Time, ℝ)) :
    assemble u 0 f = (Real.sqrt (2*u)/2) • assemble 2 0 f := by
  ext a j
  simp only [assemble, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
    WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  norm_num
  ring

theorem assemble_diameter_scale (u : ℝ) (f : Fin 3 → C(Time, ℝ)) :
    pathDiameter (assemble u 0 f) =
      (Real.sqrt (2*u)/2) * pathDiameter (assemble 2 0 f) := by
  rw [assemble_scale]
  simpa only [pathDiameter, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (2*u)/2)]
    using diameterOn_smul 0 1 (Real.sqrt (2*u)/2) (assemble 2 0 f)

theorem scaled_cubic_domination (u r : ℝ) (hu : 0 ≤ u) (hur : u ≤ r^2)
    (hr : r ≠ 0) (f : Fin 3 → C(Time, ℝ)) :
    |(1 + pathDiameter (assemble u 0 f) / r)^3| ≤
      (1 + pathDiameter (assemble 2 0 f))^3 := by
  have hs : Real.sqrt (2*u)/2 ≤ |r| := by
    have hs0 := Real.sqrt_nonneg (2*u)
    have hs2 := Real.sq_sqrt (show 0 ≤ 2*u by positivity)
    nlinarith [sq_abs r, abs_nonneg r, sq_nonneg r]
  have hd : |pathDiameter (assemble u 0 f) / r| ≤
      pathDiameter (assemble 2 0 f) := by
    rw [abs_div, abs_of_nonneg (show 0 ≤ pathDiameter (assemble u 0 f)
      from norm_nonneg _), assemble_diameter_scale]
    apply (div_le_iff₀ (abs_pos.mpr hr)).mpr
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hs
      (show 0 ≤ pathDiameter (assemble 2 0 f) from norm_nonneg _)
  rw [abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  calc
    |1 + pathDiameter (assemble u 0 f) / r| ≤
        |(1 : ℝ)| + |pathDiameter (assemble u 0 f) / r| := abs_add_le _ _
    _ ≤ 1 + pathDiameter (assemble 2 0 f) := by simpa using add_le_add_left hd 1

theorem motion_cubic_div (hi : CubicIntegrabilityStatement) (u r : ℝ)
    (hu : 0 ≤ u) (hur : u ≤ r^2) (hr : r ≠ 0) :
    Integrable (fun z => (1 + pathDiameter z / r)^3) (motion u 0) ∧
      (∫ z, (1 + pathDiameter z / r)^3 ∂motion u 0) ≤ cubicMean := by
  have hi' : Integrable (fun f => (1 + pathDiameter (assemble 2 0 f))^3)
      coordinateLaw := by
    have h := hi
    rw [CubicIntegrabilityStatement, motion_coordinate] at h
    exact h.comp_measurable (assemble_continuous 2 0).measurable
  have hdom := scaled_cubic_domination u r hu hur hr
  have hiu : Integrable (fun f => (1 + pathDiameter (assemble u 0 f) / r)^3)
      coordinateLaw := by
    apply hi'.mono' (by fun_prop)
    filter_upwards [] with f
    simpa only [Real.norm_eq_abs] using hdom f
  constructor
  · rw [motion_coordinate]
    exact (integrable_map_measure (by fun_prop)
      (assemble_continuous u 0).measurable.aemeasurable).mpr hiu
  · unfold cubicMean
    rw [motion_coordinate, motion_coordinate]
    rw [integral_map (assemble_continuous u 0).measurable.aemeasurable (by fun_prop),
      integral_map (assemble_continuous 2 0).measurable.aemeasurable (by fun_prop)]
    apply integral_mono hiu hi'
    intro f
    exact (le_abs_self _).trans (hdom f)

end SFLean.Full.W.AFC04
