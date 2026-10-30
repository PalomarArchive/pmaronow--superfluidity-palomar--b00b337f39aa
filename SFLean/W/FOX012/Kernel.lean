module

public import SFLean.Full.Operators.Fix.PhaseSplits
public import SFLean.W.PATH005.Kernel
public import SFLean.W.PATH007.AreaBorel
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FOX012
open SFLean.Full.Operators SFLean.Full.Operators.Fix
open SFLean.Full.Defs

theorem containerPhaseBridge_finite (N : ℕ) (U : Set R3) (a : ℝ) (T : Temperature)
    (X Y : Ambient N) (σ : Equiv.Perm (Fin N)) :
    IsFiniteMeasure (containerPhaseBridge N U a T X Y σ) := by
  let : IsProbabilityMeasure (Paths.normalizedEuclideanBridge N (duration T)
      (configurationStart X) (fun i => configurationStart Y (σ i))) :=
    PATH005.normalized_bridge_probability _ _ _ _
  have hw : Paths.endpointWeight N (duration T) (configurationStart X)
      (fun i => configurationStart Y (σ i)) ≠ ⊤ := PATH005.endpoint_weight_ne_top _ _ _ _
  let : IsFiniteMeasure (Paths.euclideanBridge N (duration T)
      (configurationStart X) (fun i => configurationStart Y (σ i))) :=
    (Paths.normalizedEuclideanBridge N (duration T) (configurationStart X)
      (fun i => configurationStart Y (σ i))).smul_finite hw
  unfold containerPhaseBridge
  infer_instance

theorem containerKernelMass_ne_top (N : ℕ) (U : Set R3) (a : ℝ)
    (β : Paths.Duration) (X Y : Ambient N) : containerKernelMass N U a β X Y ≠ ⊤ := by
  unfold containerKernelMass
  apply ENNReal.mul_ne_top
  · exact ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.factorial_ne_zero N)
  · apply ENNReal.sum_ne_top.mpr
    intro σ _
    exact ne_top_of_le_ne_top (PATH005.endpoint_weight_ne_top N β 0 0)
      (PATH005.euclidean_bridge_le _ _ _ _ _)

theorem containerPhaseIntegrand_zero (N : ℕ) (T : Temperature) (n center : R3)
    (σ : Equiv.Perm (Fin N)) (x : Paths.ContainerPath N) :
    containerPhaseIntegrand N T n center σ 0 x = 1 := by
  simp [containerPhaseIntegrand, rotationPhase]

theorem containerPhaseKernel_zero (N : ℕ) (U : Set R3) (a : ℝ) (T : Temperature)
    (n center : R3) (X Y : Ambient N) :
    containerPhaseKernel N U a T n center 0 X Y =
      ((containerKernelMass N U a (duration T) X Y).toReal : ℂ) := by
  have hf (σ : Equiv.Perm (Fin N)) : Paths.euclideanBridge N (duration T)
      (configurationStart X) (fun i => configurationStart Y (σ i))
      (Paths.containerSurvives N unitLength a U) ≠ ⊤ :=
    ne_top_of_le_ne_top (PATH005.endpoint_weight_ne_top _ _ 0 0)
      (PATH005.euclidean_bridge_le _ _ _ _ _)
  simp only [containerPhaseKernel, containerPhaseIntegrand_zero, integral_const,
    containerPhaseBridge, measureReal_def, Measure.restrict_apply_univ,
    containerKernelMass, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum (fun σ _ => hf σ)]
  push_cast
  simp only [Complex.real_smul, mul_one]

theorem measurable_euclidean_bridge_integral (N : ℕ) (β : Paths.Duration)
    (f : Paths.ContainerPath N → ℂ) (hf : Measurable f) :
    Measurable (fun p : Paths.Start N × Paths.Start N =>
      ∫ x, f x ∂Paths.euclideanBridge N β p.1 p.2) := by
  let : IsProbabilityMeasure Paths.noiseLaw := by unfold Paths.noiseLaw; infer_instance
  let : IsProbabilityMeasure (Paths.independentNoise N) := by
    unfold Paths.independentNoise
    infer_instance
  have hi := (hf.comp (PATH005.measurable_joint_paths N β)).stronglyMeasurable
    |>.integral_prod_right' (ν := Paths.independentNoise N)
  have he (p : Paths.Start N × Paths.Start N) :
      (∫ x, f x ∂Paths.euclideanBridge N β p.1 p.2) =
        (Paths.endpointWeight N β p.1 p.2).toReal •
          ∫ z, f (Paths.euclideanPaths N β p.1 p.2 z) ∂Paths.independentNoise N := by
    rw [Paths.euclideanBridge, integral_smul_measure, Paths.normalizedEuclideanBridge,
      integral_map_of_stronglyMeasurable (Paths.measurable_euclideanPaths N β p.1 p.2)
        hf.stronglyMeasurable]
  simp_rw [he]
  exact (PATH005.measurable_endpoint_weight N β).ennreal_toReal.smul hi.measurable

theorem measurable_killed_bridge_integral (N : ℕ) (β : Paths.Duration)
    (S : Set (Paths.ContainerPath N)) (hS : MeasurableSet S)
    (f : Paths.ContainerPath N → ℂ) (hf : Measurable f) :
    Measurable (fun p : Paths.Start N × Paths.Start N =>
      ∫ x, f x ∂(Paths.euclideanBridge N β p.1 p.2).restrict S) := by
  simp_rw [← integral_indicator hS]
  exact measurable_euclidean_bridge_integral N β (S.indicator f) (hf.indicator hS)

end SFLean.Full.W.FOX012
