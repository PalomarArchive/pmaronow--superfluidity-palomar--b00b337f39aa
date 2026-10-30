module

public import SFLean.W.WSFK.BridgeCoordinates
public import Mathlib.MeasureTheory.Integral.Prod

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

def pathWeight {N C : ℕ} {L : Length}
    (B : ColorGeometry (Torus L) N C) (σ : Assignment N C)
    (V : Configuration N L → ℝ) (t : Duration) (x : ConfigurationPath N L) : ℝ :=
  if ∀ s, x s ∈ colorAllowed B σ then
    Real.exp (-t.val * (sectorGap B σ + pathPotential V x)) else 0

theorem pathPotential_measurable {N : ℕ} {L : Length}
    (V : Configuration N L → ℝ) (hV : Measurable V) : Measurable (pathPotential V) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  let : BorelSpace (Torus L) := inferInstance
  let := unitTimeLaw_finite
  have hc : Continuous (fun z : ConfigurationPath N L × ℝ =>
      z.1 (Thermal.clampTime z.2)) := by
    unfold Thermal.clampTime
    fun_prop
  exact (hV.comp hc.measurable).stronglyMeasurable.integral_prod_right'.measurable

theorem pathPotential_bound {N : ℕ} {L : Length}
    (V : Configuration N L → ℝ) (M : ℝ) (hM : ∀ x, |V x| ≤ M)
    (x : ConfigurationPath N L) : |pathPotential V x| ≤ M := by
  let := unitTimeLaw_finite
  have he := norm_integral_le_of_norm_le_const (μ := unitTimeLaw)
    (f := fun s => V (x (Thermal.clampTime s)))
    (Filter.Eventually.of_forall fun s => by simpa only [Real.norm_eq_abs] using hM _)
  simpa only [pathPotential, Real.norm_eq_abs, measureReal_def, unitTimeLaw_univ, ENNReal.toReal_one,
    mul_one] using he

theorem pathWeight_measurable {N C : ℕ} {L : Length}
    (B : ColorGeometry (Torus L) N C)
    (hgeometry : Fix2.SAND.GeometricRealization B (torusCharts L))
    (σ : Assignment N C) (V : Configuration N L → ℝ) (hV : Measurable V)
    (t : Duration) : Measurable (pathWeight B σ V t) := by
  have hs : MeasurableSet {x : ConfigurationPath N L | ∀ s, x s ∈ colorAllowed B σ} := by
    simpa only [range_subset_iff] using
      (ContinuousMap.isOpen_setOfPred_range_subset (X := Time)
        (colorAllowed_open B hgeometry σ)).measurableSet
  exact Measurable.ite hs
    ((measurable_const.mul (measurable_const.add (pathPotential_measurable V hV))).exp)
    measurable_const

theorem pathWeight_nonneg {N C : ℕ} {L : Length}
    (B : ColorGeometry (Torus L) N C) (σ : Assignment N C)
    (V : Configuration N L → ℝ) (t : Duration) (x : ConfigurationPath N L) :
    0 ≤ pathWeight B σ V t x := by
  unfold pathWeight
  split <;> positivity

theorem pathWeight_bound {N C : ℕ} {L : Length}
    (B : ColorGeometry (Torus L) N C) (σ : Assignment N C)
    (V : Configuration N L → ℝ) (M : ℝ) (hM : ∀ x, |V x| ≤ M)
    (t : Duration) (x : ConfigurationPath N L) :
    ‖pathWeight B σ V t x‖ ≤ Real.exp (t.val * (|sectorGap B σ| + max 0 M)) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (pathWeight_nonneg B σ V t x)]
  unfold pathWeight
  split
  · apply Real.exp_le_exp.mpr
    have hb := (neg_le_abs (pathPotential V x)).trans
      ((pathPotential_bound V M hM x).trans (le_max_right 0 M))
    have hg := neg_le_abs (sectorGap B σ)
    nlinarith [t.property]
  · positivity

theorem pathWeight_flat {N C : ℕ} {L : Length}
    (B : ColorGeometry (Torus L) N C) (σ : Assignment N C)
    (V : Configuration N L → ℝ) (hV : Measurable V) (M : ℝ)
    (hM : ∀ x, |V x| ≤ M) (t : Duration) (x : ConfigurationPath N L) :
    Contrib.BHYP.pathWeight (flatAllowed B σ) (flatPotential B σ V) t
      (fun s => flatten N L (x s)) = pathWeight B σ V t x := by
  simp only [Contrib.BHYP.pathWeight, flatAllowed, mem_preimage,
    Homeomorph.symm_apply_apply, flat_path_integral B σ V hV M hM x, pathWeight]

theorem measurable_mixedPaths (N : ℕ) (t : Duration) (a : Fin N → ℝ)
    (X Y : Start N) : Measurable (mixedPaths N t a X Y) := by
  let F (b : Direction N → C(Time, ℝ)) : ContainerPath N :=
    ⟨fun s i => WithLp.toLp 2 (fun c => X i c + s.val*(Y i c-X i c) +
      Real.sqrt (2*t.val*a i)*b (i,c) s), by fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (Direction N → C(Time, ℝ)) × Time =>
      fun i => WithLp.toLp 2 (fun c => X i c + p.2.val*(Y i c-X i c) +
        Real.sqrt (2*t.val*a i)*p.1 (i,c) p.2))
    fun_prop
  exact hF.measurable.comp
    (Measurable.of_eval fun d => Defs.Paths.measurable_bridge.comp (measurable_pi_apply d))

theorem measurable_projectedPath (N : ℕ) (L : Length) :
    Measurable (projectedPath N L) := by
  have hc : Continuous (projectedPath N L) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ContainerPath N × Time => projectConfiguration N L (p.1 p.2))
    unfold projectConfiguration project
    fun_prop
  exact hc.measurable

theorem noise_probability (N : ℕ) : IsProbabilityMeasure (independentNoise N) := by
  unfold independentNoise noiseLaw
  infer_instance

theorem pathWeight_integrable {N C : ℕ} {L : Length}
    (B : ColorGeometry (Torus L) N C)
    (hgeometry : Fix2.SAND.GeometricRealization B (torusCharts L))
    (σ : Assignment N C) (V : Configuration N L → ℝ) (hV : Measurable V)
    (M : ℝ) (hM : ∀ x, |V x| ≤ M) (t : Duration) (X Y : Start N) :
    Integrable (fun w => pathWeight B σ V t
      (projectedPath N L (mixedPaths N t (colorCoefficients σ) X Y w))) (independentNoise N) := by
  let := noise_probability N
  exact Integrable.of_bound
    ((pathWeight_measurable B hgeometry σ V hV t).comp
      ((measurable_projectedPath N L).comp (measurable_mixedPaths N t _ X Y))).aestronglyMeasurable
    _ (Filter.Eventually.of_forall fun w => pathWeight_bound B σ V M hM t _)

end SFLean.Full.W.WSFK
