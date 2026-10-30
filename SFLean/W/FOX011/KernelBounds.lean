module

public import SFLean.Full.Operators.Fix.PhaseSplits
public import SFLean.Full.Defs.Paths.LiftNodes
public import SFLean.W.PATH013.Winding
public import SFLean.W.PATH013.Domains
public import SFLean.W.SLW018.BridgeMeasurable
public import SFLean.W.SLW019.FreeBridgeBound
public import SFLean.W.OPW009.Tests
public import Mathlib.Probability.Kernel.MeasurableIntegral

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FOX011

open SFLean.Full.Operators SFLean.Full.Operators.Fix

theorem measurable_firstWinding (N : ℕ) (L : Length) :
    Measurable (firstWinding N L) := by
  exact (by fun_prop : Measurable (fun z : SFLean.Full.Defs.Paths.R3 => z 0)).comp
    (SFLean.Full.W.PATH013.measurable_winding
      SFLean.Full.Defs.Paths.lift_exists SFLean.Full.Defs.Paths.lift_displacement_unique N L)

theorem measurable_torusPhaseIntegrand (N : ℕ) (L : Length)
    (σ : Equiv.Perm (Fin N)) (θ : ℝ) :
    Measurable (torusPhaseIntegrand N L σ θ) := by
  have hm : Measurable (fun x : SFLean.Full.Defs.Paths.ConfigurationPath N L =>
      firstWinding N L (⟨σ, σ.bijective⟩, x)) :=
    (measurable_firstWinding N L).comp (measurable_const.prodMk measurable_id)
  exact (measurable_const.mul
    (Complex.measurable_ofReal.comp (measurable_const.mul hm))).cexp

theorem norm_torusPhaseIntegrand (N : ℕ) (L : Length)
    (σ : Equiv.Perm (Fin N)) (θ : ℝ)
    (x : SFLean.Full.Defs.Paths.ConfigurationPath N L) :
    ‖torusPhaseIntegrand N L σ θ x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem torusBridge_uniform_bound (N : ℕ) (L : Length)
    (β : SFLean.Full.Defs.Paths.Duration) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y,
      SFLean.Full.Defs.Paths.torusBridge N L β X Y univ ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hb⟩ := SFLean.Full.W.PATH009.GaussianLatticeBoundStatement_holds L β
  refine ⟨C ^ N, pow_pos hC N, fun X Y => ?_⟩
  rw [SFLean.Full.W.SLW019.torus_bridge_univ]
  calc
    _ ≤ ∏ _ : Fin N, ENNReal.ofReal C := Finset.prod_le_prod fun i _ => hb _
    _ = ENNReal.ofReal (C ^ N) := by simp [ENNReal.ofReal_pow hC.le]

theorem torusBridge_finite (N : ℕ) (L : Length)
    (β : SFLean.Full.Defs.Paths.Duration) (X Y : SFLean.Full.Defs.Paths.Start N) :
    IsFiniteMeasure (SFLean.Full.Defs.Paths.torusBridge N L β X Y) := by
  obtain ⟨C, _, hb⟩ := torusBridge_uniform_bound N L β
  exact ⟨(hb X Y).trans_lt ENNReal.ofReal_lt_top⟩

theorem torusPhaseBridge_finite (N : ℕ) (L : Length) (a : ℝ) (T : Temperature)
    (X Y : Configuration N L) (σ : Equiv.Perm (Fin N)) :
    IsFiniteMeasure (torusPhaseBridge N L a T X Y σ) := by
  let := torusBridge_finite N L (duration T)
    (SFLean.Full.Defs.Paths.representative N L X)
    (SFLean.Full.Defs.Paths.representative N L (fun i => Y (σ i)))
  unfold torusPhaseBridge
  infer_instance

theorem torusPhaseIntegrand_integrable (N : ℕ) (L : Length) (a : ℝ) (T : Temperature)
    (X Y : Configuration N L) (σ : Equiv.Perm (Fin N)) (θ : ℝ) :
    Integrable (torusPhaseIntegrand N L σ θ) (torusPhaseBridge N L a T X Y σ) := by
  let := torusPhaseBridge_finite N L a T X Y σ
  apply (integrable_const (1 : ℝ)).mono'
    (measurable_torusPhaseIntegrand N L σ θ).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => (norm_torusPhaseIntegrand N L σ θ x).le

theorem TorusPhaseKernelIntegrabilityStatementV2_holds :
    SFLean.Full.Operators.Fix.TorusPhaseKernelIntegrabilityStatementV2 := by
  intro N _ L a T _ _ θ X Y σ
  exact torusPhaseIntegrand_integrable N L a T X Y σ θ

theorem measurable_torusPhaseBridge (N : ℕ) (L : Length) (a : ℝ) (T : Temperature)
    (σ : Equiv.Perm (Fin N)) :
    Measurable (fun p : Configuration N L × Configuration N L =>
      torusPhaseBridge N L a T p.1 p.2 σ) := by
  have hp : Measurable (fun p : Configuration N L × Configuration N L =>
      (SFLean.Full.Defs.Paths.representative N L p.1,
        SFLean.Full.Defs.Paths.representative N L (fun i => p.2 (σ i)))) :=
    ((SFLean.Full.W.SLW018.measurable_representative N L).comp measurable_fst).prodMk
      ((SFLean.Full.W.SLW018.measurable_representative N L).comp
        (Measurable.of_eval fun i => (measurable_pi_apply (σ i)).comp measurable_snd))
  have hb := (SFLean.Full.W.SLW018.measurable_torusBridge_family N L (duration T)).comp hp
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [torusPhaseBridge, Measure.restrict_apply hs]
  exact (Measure.measurable_coe (hs.inter
    (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.1 N L a).2.measurableSet)).comp hb

theorem measurable_torusPhaseKernel (N : ℕ) (L : Length) (a : ℝ) (T : Temperature)
    (θ : ℝ) :
    Measurable (fun p : Configuration N L × Configuration N L =>
      torusPhaseKernel N L a T θ p.1 p.2) := by
  have hm (σ : Equiv.Perm (Fin N)) : Measurable
      (fun p : Configuration N L × Configuration N L =>
        ∫ x, torusPhaseIntegrand N L σ θ x ∂torusPhaseBridge N L a T p.1 p.2 σ) := by
    let κ : ProbabilityTheory.Kernel (Configuration N L × Configuration N L)
        (SFLean.Full.Defs.Paths.ConfigurationPath N L) :=
      ⟨fun p => torusPhaseBridge N L a T p.1 p.2 σ,
        measurable_torusPhaseBridge N L a T σ⟩
    exact ((measurable_torusPhaseIntegrand N L σ θ).stronglyMeasurable.integral_kernel
      (κ := κ)).measurable
  exact measurable_const.mul (Finset.measurable_sum _ fun σ _ => hm σ)

theorem torusPhaseKernel_uniform_bound (N : ℕ) (L : Length) (a : ℝ)
    (T : Temperature) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ X Y, ‖torusPhaseKernel N L a T θ X Y‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := torusBridge_uniform_bound N L (duration T)
  refine ⟨C, hC, fun θ X Y => ?_⟩
  have hi (σ : Equiv.Perm (Fin N)) :
      ‖∫ x, torusPhaseIntegrand N L σ θ x ∂torusPhaseBridge N L a T X Y σ‖ ≤ C := by
    let := torusPhaseBridge_finite N L a T X Y σ
    have hmass : torusPhaseBridge N L a T X Y σ univ ≤ ENNReal.ofReal C := by
      rw [torusPhaseBridge, Measure.restrict_apply_univ]
      exact (measure_mono (subset_univ _)).trans (hb _ _)
    have hreal : (torusPhaseBridge N L a T X Y σ).real univ ≤ C := by
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass).trans_eq
        (ENNReal.toReal_ofReal hC.le)
    exact (norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall fun x => (norm_torusPhaseIntegrand N L σ θ x).le)).trans
      (by simpa using hreal)
  calc
    ‖torusPhaseKernel N L a T θ X Y‖ ≤ ‖(N.factorial : ℂ)⁻¹‖ *
        ∑ σ : Equiv.Perm (Fin N),
          ‖∫ x, torusPhaseIntegrand N L σ θ x ∂torusPhaseBridge N L a T X Y σ‖ := by
      rw [torusPhaseKernel, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ ‖(N.factorial : ℂ)⁻¹‖ * ∑ _ : Equiv.Perm (Fin N), C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hi σ) (norm_nonneg _)
    _ = C := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm,
        Fintype.card_fin, norm_inv, Complex.norm_natCast]
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)),
        one_mul]

theorem torusPhaseKernel_diagonal_integrable (N : ℕ) (L : Length) (a : ℝ)
    (T : Temperature) (θ : ℝ) :
    Integrable (fun X => torusPhaseKernel N L a T θ X X) (torusLaw N L) := by
  let := SFLean.Full.W.OPW009.torusLaw_finite N L
  obtain ⟨C, _, hb⟩ := torusPhaseKernel_uniform_bound N L a T
  apply (integrable_const C).mono'
    ((measurable_torusPhaseKernel N L a T θ).comp
      (measurable_id.prodMk measurable_id)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun X => hb θ X X

theorem killedKernel_ne_top (N : ℕ) (L : Length) (a : ℝ)
    (β : SFLean.Full.Defs.Paths.Duration) (X Y : Configuration N L) :
    SFLean.Full.Defs.Paths.killedKernel N L a β X Y ≠ ⊤ := by
  let := torusBridge_finite N L β
    (SFLean.Full.Defs.Paths.representative N L X)
    (SFLean.Full.Defs.Paths.representative N L Y)
  exact measure_ne_top _ _

theorem symmetrizedKernel_toReal (N : ℕ) (L : Length) (a : ℝ)
    (β : SFLean.Full.Defs.Paths.Duration) (X Y : Configuration N L) :
    (SFLean.Full.Defs.Paths.symmetrizedKernel N L a β X Y).toReal =
      (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        (SFLean.Full.Defs.Paths.killedKernel N L a β X (fun i => Y (σ i))).toReal := by
  rw [SFLean.Full.Defs.Paths.symmetrizedKernel, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum (fun σ _ => killedKernel_ne_top N L a β _ _)]

theorem torusPhaseKernel_zero (N : ℕ) (L : Length) (a : ℝ) (T : Temperature)
    (X Y : Configuration N L) :
    torusPhaseKernel N L a T 0 X Y =
      ((SFLean.Full.Defs.Paths.symmetrizedKernel N L a (duration T) X Y).toReal : ℂ) := by
  rw [symmetrizedKernel_toReal]
  simp only [torusPhaseKernel, torusPhaseIntegrand, twistPhase, zero_mul,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, integral_const, Complex.real_smul, mul_one,
    measureReal_def, torusPhaseBridge, Measure.restrict_apply_univ,
    SFLean.Full.Defs.Paths.killedKernel, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_sum]

theorem norm_torusPhaseKernel_le (N : ℕ) (L : Length) (a : ℝ) (T : Temperature)
    (θ : ℝ) (X Y : Configuration N L) :
    ‖torusPhaseKernel N L a T θ X Y‖ ≤
      (SFLean.Full.Defs.Paths.symmetrizedKernel N L a (duration T) X Y).toReal := by
  rw [symmetrizedKernel_toReal]
  have hi (σ : Equiv.Perm (Fin N)) :
      ‖∫ x, torusPhaseIntegrand N L σ θ x ∂torusPhaseBridge N L a T X Y σ‖ ≤
        (SFLean.Full.Defs.Paths.killedKernel N L a (duration T) X
          (fun i => Y (σ i))).toReal := by
    let := torusPhaseBridge_finite N L a T X Y σ
    simpa only [one_mul, measureReal_def, torusPhaseBridge, Measure.restrict_apply_univ,
      SFLean.Full.Defs.Paths.killedKernel] using
      norm_integral_le_of_norm_le_const (μ := torusPhaseBridge N L a T X Y σ)
        (f := torusPhaseIntegrand N L σ θ)
        (Filter.Eventually.of_forall fun x => (norm_torusPhaseIntegrand N L σ θ x).le)
  calc
    _ ≤ ‖(N.factorial : ℂ)⁻¹‖ * ∑ σ : Equiv.Perm (Fin N),
        ‖∫ x, torusPhaseIntegrand N L σ θ x ∂torusPhaseBridge N L a T X Y σ‖ := by
      rw [torusPhaseKernel, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ ‖(N.factorial : ℂ)⁻¹‖ * ∑ σ : Equiv.Perm (Fin N),
        (SFLean.Full.Defs.Paths.killedKernel N L a (duration T) X
          (fun i => Y (σ i))).toReal :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hi σ) (norm_nonneg _)
    _ = _ := by rw [norm_inv, Complex.norm_natCast]

end SFLean.Full.W.FOX011
