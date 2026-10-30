module

public import SFLean.W.HFKA01.JetMultiplier

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter ProbabilityTheory
open SFLean.Full.Defs SFLean.Full.Operators
open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.HFKA01

theorem exists_unit_cutoff (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ (f : Euclidean ι → ℝ) (M : ℝ), ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ X, 0 ≤ f X ∧ f X ≤ 1) ∧
      (∀ X, ‖X‖ ≤ 1 → f X = 1) ∧ 0 ≤ M ∧ ∀ X, ‖fderiv ℝ f X‖ ≤ M := by
  let f : ContDiffBump (0 : Euclidean ι) := ⟨1, 2, by norm_num, by norm_num⟩
  have hf : ContDiff ℝ ∞ (f : Euclidean ι → ℝ) := f.contDiff
  obtain ⟨M, hM⟩ := (f.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hf.continuous_fderiv (by simp))
  refine ⟨f, max M 0, hf, f.hasCompactSupport,
    fun _ => ⟨f.nonneg, f.le_one⟩, ?_, le_max_right _ _, ?_⟩
  · intro X hX
    exact f.one_of_mem_closedBall (by simpa only [Metric.mem_closedBall, dist_zero_right] using hX)
  · intro X
    exact (hM X).trans (le_max_left _ _)

theorem scaled_cutoff_derivative {ι : Type} [Fintype ι] [DecidableEq ι] {f : Euclidean ι → ℝ}
    (hf : ContDiff ℝ ∞ f) (r : ℝ) (X : Euclidean ι) :
    fderiv ℝ (fun Y => f (r • Y)) X =
      (fderiv ℝ f (r • X)).comp (r • ContinuousLinearMap.id ℝ (Euclidean ι)) := by
  exact ((hf.differentiable (by simp) (r • X)).hasFDerivAt.comp X
    ((hasFDerivAt_id X).const_smul r)).fderiv

/-- Expanding compact cutoffs converge to one and their first derivatives tend uniformly to zero. -/
theorem exists_free_cutoffs (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ (χ : ℕ → JetMultiplier ι) (M : ℝ),
      (∀ n, HasCompactSupport (χ n).toFun) ∧
      (∀ n X, ‖(χ n).toFun X‖ ≤ 1) ∧
      (∀ X, Tendsto (fun n => (χ n).toFun X) atTop (𝓝 1)) ∧
      0 ≤ M ∧ ∀ n p X,
        ‖euclideanDerivative ι (χ n).toFun p X‖ ≤ M * bufferTime n := by
  obtain ⟨f, M, hf, hc, hb, h1, hM, hd⟩ := exists_unit_cutoff ι
  let k (n : ℕ) (X : Euclidean ι) : ℝ := f (bufferTime n • X)
  have hk (n : ℕ) : ContDiff ℝ ∞ (k n) := by
    apply hf.comp
    fun_prop
  have hkc (n : ℕ) : HasCompactSupport (k n) := hc.comp_smul (bufferTime_pos n).ne'
  let χ (n : ℕ) : JetMultiplier ι := cutoffMultiplier (k n) (hk n) (hkc n)
  refine ⟨χ, M, ?_, ?_, ?_, hM, ?_⟩
  · intro n
    exact (hkc n).comp_left (g := Complex.ofReal) rfl
  · intro n X
    change ‖(k n X : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb _).1]
    exact (hb _).2
  · intro X
    have ht : Tendsto (fun n => bufferTime n • X) atTop (𝓝 (0 : Euclidean ι)) := by
      have H := (((ContinuousLinearMap.id ℝ ℝ).smulRight X).continuous.tendsto 0).comp
        bufferTime_tendsto
      simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        zero_smul, Function.comp_def] using H
    have he : ∀ᶠ n in atTop, k n X = 1 := by
      have hn : Tendsto (fun n => ‖bufferTime n • X‖) atTop (𝓝 0) := by
        simpa only [norm_zero] using ht.norm
      filter_upwards [hn.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
      exact h1 _ (by simpa using hn.le)
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    change (1 : ℂ) = (k n X : ℂ)
    rw [hn, Complex.ofReal_one]
  · intro n p X
    have hder : fderiv ℝ (χ n).toFun X =
        Complex.ofRealCLM.comp (fderiv ℝ (k n) X) := by
      exact (Complex.ofRealCLM.hasFDerivAt.comp X
        ((hk n).differentiable (by simp) X).hasFDerivAt).fderiv
    rw [euclideanDerivative, hder, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs]
    rw [scaled_cutoff_derivative hf, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, map_smul]
    rw [smul_eq_mul, abs_mul, abs_of_pos (bufferTime_pos n)]
    have hb' := (fderiv ℝ f (bufferTime n • X)).le_opNorm
      (EuclideanSpace.basisFun (ι) ℝ p)
    rw [Real.norm_eq_abs, (EuclideanSpace.basisFun (ι) ℝ).norm_eq_one, mul_one] at hb'
    calc
      _ ≤ bufferTime n * M := mul_le_mul_of_nonneg_left (hb'.trans (hd _))
        (bufferTime_pos n).le
      _ = _ := mul_comm _ _


end SFLean.Full.W.HFKA01
