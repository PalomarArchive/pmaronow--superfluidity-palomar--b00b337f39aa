module

public import SFLean.Full.Operators.Foundation
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.Operators.Fix.Reuse.OPW008

open SFLean.Full.Operators

lemma integrable_real_test {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (g : E → ℝ) (hg : MemLp (fun x => (g x : ℂ)) 2 μ) (u : Lp ℂ 2 μ) :
    Integrable (fun x => g x • u x) μ := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hg.toLp (fun x => (g x : ℂ))) u).congr
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]
  simp [RCLike.inner_apply, Complex.real_smul, mul_comm]

lemma inner_real_test {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (g : E → ℝ) (hg : MemLp (fun x => (g x : ℂ)) 2 μ) (u : Lp ℂ 2 μ) :
    inner ℂ (hg.toLp (fun x => (g x : ℂ))) u = ∫ x, g x • u x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]
  simp [RCLike.inner_apply, Complex.real_smul, mul_comm]

lemma inner_real_test_toLp {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (g : E → ℝ) (hg : MemLp (fun x => (g x : ℂ)) 2 μ)
    (f : E → ℂ) (hf : MemLp f 2 μ) :
    inner ℂ (hg.toLp (fun x => (g x : ℂ))) (hf.toLp f) =
      ∫ x, g x • f x ∂μ := by
  rw [inner_real_test]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

section Integration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

lemma smooth_directional_integration_by_parts
    (f : E → ℂ) (hf : ContDiff ℝ ∞ f)
    (g : E → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (v : E) :
    ∫ x, g x • fderiv ℝ f x v ∂μ =
      - ∫ x, fderiv ℝ g x v • f x ∂μ := by
  have hfd : Continuous (fun x => fderiv ℝ f x v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hgd : Continuous (fun x => fderiv ℝ g x v) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (hf.continuous.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      hgd (hc.fderiv_apply ℝ v))
    (hfd.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hg.continuous hc)
    (hf.continuous.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      hg.continuous hc)
    (fun x _ => (hg.differentiable (by simp)).differentiableAt)
    (fun x _ => (hf.differentiable (by simp)).differentiableAt)

end Integration

lemma lp_eq_of_test_integrals {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsLocallyFiniteMeasure μ] (u v : Lp ℂ 2 μ)
    (h : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ x, g x • u x ∂μ = ∫ x, g x • v x ∂μ) : u = v := by
  apply Lp.ext
  exact ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp u).locallyIntegrable (by norm_num))
    ((Lp.memLp v).locallyIntegrable (by norm_num)) h

/-- The weak derivative identity survives closure in the Hilbert jet norm. -/
lemma container_weak_derivative (N : ℕ) (U : Set R3) (a : ℝ)
    (u : ContainerJet N) (hu : u ∈ containerFormDomain N U a)
    (p : Direction N) (g : Ambient N → ℝ)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Integrable (fun X => g X • gradient u p X) (ambientLaw N) ∧
    Integrable (fun X => fderiv ℝ g X (EuclideanSpace.basisFun (Direction N) ℝ p) •
      scalar u X) (ambientLaw N) ∧
    (∫ X, g X • gradient u p X ∂ambientLaw N) =
      - ∫ X, fderiv ℝ g X (EuclideanSpace.basisFun (Direction N) ℝ p) •
          scalar u X ∂ambientLaw N := by
  let μ := (EuclideanSpace.basisFun (Direction N) ℝ).toBasis.addHaar
  let v := EuclideanSpace.basisFun (Direction N) ℝ p
  have hgm : MemLp (fun X => (g X : ℂ)) 2 (ambientLaw N) := by
    change MemLp _ _ μ
    exact (Complex.continuous_ofReal.comp hg.continuous).memLp_of_hasCompactSupport
      (hc.comp_left rfl)
  have hdm : MemLp (fun X => (fderiv ℝ g X v : ℂ)) 2 (ambientLaw N) := by
    change MemLp _ _ μ
    exact (Complex.continuous_ofReal.comp
      ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).memLp_of_hasCompactSupport
        ((hc.fderiv_apply ℝ v).comp_left rfl)
  refine ⟨integrable_real_test (ambientLaw N) g hgm (gradient u p),
    integrable_real_test (ambientLaw N) (fun X => fderiv ℝ g X v) hdm (scalar u), ?_⟩
  have hgrad : Continuous (fun w : ContainerJet N => gradient w p) :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction N) => ContainerL2 N) (some p)).continuous
  have hscalar : Continuous (fun w : ContainerJet N => scalar w) :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction N) => ContainerL2 N) none).continuous
  have hclosed : IsClosed {w : ContainerJet N |
      inner ℂ (hgm.toLp (fun X => (g X : ℂ))) (gradient w p) =
        -inner ℂ (hdm.toLp (fun X => (fderiv ℝ g X v : ℂ))) (scalar w)} :=
    isClosed_eq (continuous_const.inner hgrad) (continuous_const.inner hscalar).neg
  have hw : inner ℂ (hgm.toLp (fun X => (g X : ℂ))) (gradient u p) =
      -inner ℂ (hdm.toLp (fun X => (fderiv ℝ g X v : ℂ))) (scalar u) := by
    apply closure_minimal ?_ hclosed hu
    rintro _ ⟨f, hf, _, _, _, hfm, hdf, rfl⟩
    change inner ℂ (hgm.toLp (fun X => (g X : ℂ)))
        ((hdf p).toLp (ambientDerivative N f p)) =
      -inner ℂ (hdm.toLp (fun X => (fderiv ℝ g X v : ℂ))) (hfm.toLp f)
    rw [inner_real_test_toLp, inner_real_test_toLp]
    exact smooth_directional_integration_by_parts μ f hf g hg hc v
  simpa only [inner_real_test] using hw

theorem ContainerScalarInjectiveStatement_holds :
    SFLean.Full.Operators.ContainerScalarInjectiveStatement := by
  intro N U a u hu v hv he
  have hgrad : ∀ p, gradient u p = gradient v p := by
    intro p
    apply lp_eq_of_test_integrals
      ((EuclideanSpace.basisFun (Direction N) ℝ).toBasis.addHaar)
    intro g hg hc
    change (∫ X, g X • gradient u p X ∂ambientLaw N) =
      ∫ X, g X • gradient v p X ∂ambientLaw N
    rw [(container_weak_derivative N U a u hu p g hg hc).2.2,
      (container_weak_derivative N U a v hv p g hg hc).2.2, he]
  apply PiLp.ext
  intro i
  cases i with
  | none => exact he
  | some p => exact hgrad p

end SFLean.Full.Operators.Fix.Reuse.OPW008
