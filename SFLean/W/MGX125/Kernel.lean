module

public import SFLean.Full.Magnetic.WeightedTraceNodes
public import SFLean.W.SLW041.Composition
public import SFLean.W.PATH019.Finite
public import SFLean.W.PATH005.Geometry
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX125

open SFLean.Full.Defs SFLean.Full.Magnetic

attribute [local irreducible] Paths.euclideanBridge

def kernelMass (g : Gas) (t : Duration) (X Y : Paths.Start g.N) : ℝ≥0∞ :=
  (g.N.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin g.N),
    Paths.euclideanBridge g.N t X (fun i => Y (σ i))
      (Paths.containerSurvives g.N g.L g.exclusion g.shape)

theorem bridge_finite (g : Gas) (t : Duration) (X Y : Paths.Start g.N) :
    IsFiniteMeasure (Paths.euclideanBridge g.N t X Y) :=
  SFLean.Full.W.PATH019.euclidean_finite g.N t X Y

theorem survival_measurable (g : Gas) (hg : ValidGas g) :
    MeasurableSet (Paths.containerSurvives g.N g.L g.exclusion g.shape) :=
  (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2
    g.N g.L g.exclusion g.shape hg.2.2.1).2.measurableSet

theorem containerKernel_zero (g : Gas) (hg : ValidGas g) (t : Duration)
    (X Y : Paths.Start g.N) :
    containerKernel g 0 0 false t X Y =
      ((Paths.euclideanBridge g.N t X Y
        (Paths.containerSurvives g.N g.L g.exclusion g.shape)).toReal : ℂ) := by
  letI := bridge_finite g t X Y
  simp only [containerKernel, inner_zero_left, Complex.ofReal_zero, mul_zero,
    neg_zero, Bool.false_eq_true, ↓reduceIte, integral_zero, sub_zero,
    Complex.exp_zero]
  rw [integral_indicator (survival_measurable g hg)]
  simp [Measure.real]

theorem bridge_survival_ne_top (g : Gas) (t : Duration) (X Y : Paths.Start g.N) :
    Paths.euclideanBridge g.N t X Y
      (Paths.containerSurvives g.N g.L g.exclusion g.shape) ≠ ⊤ := by
  letI := bridge_finite g t X Y
  exact measure_ne_top _ _

theorem kernelMass_ne_top (g : Gas) (t : Duration) (X Y : Paths.Start g.N) :
    kernelMass g t X Y ≠ ⊤ := by
  unfold kernelMass
  exact ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.factorial_ne_zero g.N))
    (ENNReal.sum_ne_top.mpr fun σ _ => bridge_survival_ne_top g t X (fun i => Y (σ i)))

theorem containerSymKernel_zero (g : Gas) (hg : ValidGas g) (t : Duration)
    (X Y : Paths.Start g.N) :
    containerSymKernel g 0 0 false t X Y = (kernelMass g t X Y).toReal := by
  unfold containerSymKernel kernelMass
  simp_rw [containerKernel_zero g hg]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_sum (fun σ _ => bridge_survival_ne_top g t X (fun i => Y (σ i)))]
  simp

set_option maxHeartbeats 1000000 in
theorem kernelMass_measurable (g : Gas) (hg : ValidGas g) (t : Duration) :
    Measurable (fun p : Paths.Start g.N × Paths.Start g.N => kernelMass g t p.1 p.2) := by
  unfold kernelMass
  refine (Finset.measurable_sum _ fun σ _ => ?_).const_mul _
  have hp : Measurable (fun p : Paths.Start g.N × Paths.Start g.N =>
      (p.1, fun i => p.2 (σ i))) :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply (σ i)).comp measurable_snd)
  exact ((Measure.measurable_coe (survival_measurable g hg)).comp
    (SFLean.Full.W.PATH024.measurable_euclideanBridge g.N t)).comp hp

theorem kernelMass_le (g : Gas) (t : Duration) (X Y : Paths.Start g.N) :
    kernelMass g t X Y ≤ Paths.endpointWeight g.N t (0 : Paths.Start g.N) 0 := by
  unfold kernelMass
  calc
    _ ≤ (g.N.factorial : ℝ≥0∞)⁻¹ *
        ∑ _σ : Equiv.Perm (Fin g.N), Paths.endpointWeight g.N t (0 : Paths.Start g.N) 0 := by
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro σ _
      exact (measure_mono (subset_univ _)).trans
        ((SFLean.Full.W.PATH019.euclidean_mass g.N t X (fun i => Y (σ i))) ▸
          SFLean.Full.W.PATH019.endpointWeight_le_diagonal g.N t X (fun i => Y (σ i)) 0)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, ENNReal.inv_mul_cancel
        (by exact_mod_cast Nat.factorial_ne_zero g.N) (by simp), one_mul]

theorem allowed_finite (g : Gas) (hg : ValidGas g) :
    IsFiniteMeasure ((Paths.configurationLebesgue g.N).restrict
      (Paths.containerAllowed g.N g.L g.exclusion g.shape)) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact SFLean.Full.W.PATH005.container_allowed_measure_lt_top
      g.N g.L g.exclusion g.shape hg.2.2.2.1⟩

theorem weighted_diagonal_integrable (g : Gas) (hg : ValidGas g)
    (b : Operators.Ambient g.N → ℝ) (hb : Measurable b)
    (hbound : ∃ C : ℝ, ∀ X, |b X| ≤ C) (t : Duration) :
    IntegrableOn (fun X => b (startAmbient X) * (containerSymKernel g 0 0 false t X X).re)
      (Paths.containerAllowed g.N g.L g.exclusion g.shape) (Paths.configurationLebesgue g.N) := by
  letI := allowed_finite g hg
  obtain ⟨C, hC⟩ := hbound
  have hb' : Measurable (fun X : Paths.Start g.N => b (startAmbient X)) :=
    hb.comp (by unfold startAmbient; fun_prop)
  have hk : Measurable (fun X : Paths.Start g.N => (kernelMass g t X X).toReal) :=
    ((kernelMass_measurable g hg t).comp (measurable_id.prodMk measurable_id)).ennreal_toReal
  simp_rw [containerSymKernel_zero g hg, Complex.ofReal_re]
  apply Integrable.of_bound (hb'.mul hk).aestronglyMeasurable
    (C * (Paths.endpointWeight g.N t (0 : Paths.Start g.N) 0).toReal)
  filter_upwards [] with X
  simp only [Pi.mul_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul (hC _) (ENNReal.toReal_mono
    (SFLean.Full.W.PATH019.endpointWeight_ne_top _ _ _ _) (kernelMass_le g t X X))
      ENNReal.toReal_nonneg ((abs_nonneg (b (startAmbient X))).trans (hC (startAmbient X)))

theorem kernelMass_composition (g : Gas) (hg : ValidGas g) (s t : Duration)
    (X Z : Paths.Start g.N) :
    (∫⁻ Y in Paths.containerAllowed g.N g.L g.exclusion g.shape,
      kernelMass g s X Y * kernelMass g t Y Z ∂Paths.configurationLebesgue g.N) =
      kernelMass g (Paths.addDuration s t) X Z := by
  simpa only [SFLean.Full.W.SLW041.kernelMass_eq, kernelMass,
    Slabs.cutMeasure, Slabs.containerGas] using
    SFLean.Full.W.SLW041.container_kernel_composition
      g.N g.L g.exclusion g.shape 0 hg.2.2.1 s t X Z

end SFLean.Full.W.MGX125
