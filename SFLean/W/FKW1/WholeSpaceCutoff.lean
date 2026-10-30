module

public import SFLean.Full.Contrib.FKW1.Approximation
public import SFLean.W.CC01.CFK.BufferedScalar

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.FKW1

open SFLean.Full.W.CC01.CFK

theorem free_allowed_eq_univ (N : ℕ) :
    containerAllowed N Set.univ (-1) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro X
  exact ⟨fun _ => mem_univ _, fun i j _ =>
    lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) dist_nonneg⟩

/-- A fixed compact symmetric cutoff, with an operator bound on its differential. -/
theorem exists_unit_cutoff (N : ℕ) :
    ∃ (f : Ambient N → ℝ) (M : ℝ), ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ (σ : Equiv.Perm (Fin N)) X, f (ambientPermute σ X) = f X) ∧
      (∀ X, 0 ≤ f X ∧ f X ≤ 1) ∧
      (∀ X, ‖X‖ ≤ 1 → f X = 1) ∧ 0 ≤ M ∧ ∀ X, ‖fderiv ℝ f X‖ ≤ M := by
  obtain ⟨f, hf, hc, _, hi, hb, h1⟩ := compact_symmetric_cutoff (N := N)
    (U := Set.univ) (a := -1) isOpen_univ (isCompact_closedBall (0 : Ambient N) 1)
    (by rw [free_allowed_eq_univ]; exact subset_univ _)
    (by
      intro σ X hX
      simp only [Metric.mem_closedBall, dist_zero_right] at hX ⊢
      change ‖OPW010.permutation σ X‖ ≤ 1
      simpa only [(OPW010.permutation σ).norm_map] using hX)
  obtain ⟨M, hM⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hf.continuous_fderiv (by simp))
  refine ⟨f, max M 0, hf, hc, hi, hb, ?_, le_max_right _ _, ?_⟩
  · intro X hX
    exact h1 X (by simpa only [Metric.mem_closedBall, dist_zero_right] using hX)
  · intro X
    exact (hM X).trans (le_max_left _ _)

theorem scaled_cutoff_derivative {N : ℕ} {f : Ambient N → ℝ}
    (hf : ContDiff ℝ ∞ f) (r : ℝ) (X : Ambient N) :
    fderiv ℝ (fun Y => f (r • Y)) X =
      (fderiv ℝ f (r • X)).comp (r • ContinuousLinearMap.id ℝ (Ambient N)) := by
  exact ((hf.differentiable (by simp) (r • X)).hasFDerivAt.comp X
    ((hasFDerivAt_id X).const_smul r)).fderiv

/-- Expanding compact cutoffs converge to one and their first derivatives tend uniformly to zero. -/
theorem exists_free_cutoffs (N : ℕ) :
    ∃ (χ : ℕ → JetMultiplier N) (M : ℝ),
      (∀ n, HasCompactSupport (χ n).toFun) ∧
      (∀ n X, ‖(χ n).toFun X‖ ≤ 1) ∧
      (∀ X, Tendsto (fun n => (χ n).toFun X) atTop (𝓝 1)) ∧
      0 ≤ M ∧ ∀ n p X,
        ‖ambientDerivative N (χ n).toFun p X‖ ≤ M * generatorTime n := by
  obtain ⟨f, M, hf, hc, hi, hb, h1, hM, hd⟩ := exists_unit_cutoff N
  let k (n : ℕ) (X : Ambient N) : ℝ := f (generatorTime n • X)
  have hk (n : ℕ) : ContDiff ℝ ∞ (k n) := by
    apply hf.comp
    fun_prop
  have hkc (n : ℕ) : HasCompactSupport (k n) := hc.comp_smul (generatorTime_pos n).ne'
  have hki (n : ℕ) (σ : Equiv.Perm (Fin N)) (X : Ambient N) :
      k n (ambientPermute σ X) = k n X := by
    change f (ambientPermute σ (generatorTime n • X)) = f (generatorTime n • X)
    exact hi σ _
  let χ (n : ℕ) : JetMultiplier N := cutoffMultiplier (k n) (hk n) (hkc n) (hki n)
  refine ⟨χ, M, ?_, ?_, ?_, hM, ?_⟩
  · intro n
    exact (hkc n).comp_left (g := Complex.ofReal) rfl
  · intro n X
    change ‖(k n X : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb _).1]
    exact (hb _).2
  · intro X
    have ht : Tendsto (fun n => generatorTime n • X) atTop (𝓝 (0 : Ambient N)) := by
      have H := (((ContinuousLinearMap.id ℝ ℝ).smulRight X).continuous.tendsto 0).comp
        generatorTime_tendsto
      simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        zero_smul, Function.comp_def] using H
    have he : ∀ᶠ n in atTop, k n X = 1 := by
      have hn : Tendsto (fun n => ‖generatorTime n • X‖) atTop (𝓝 0) := by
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
    rw [ambientDerivative, hder, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs]
    rw [scaled_cutoff_derivative hf, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, map_smul]
    rw [smul_eq_mul, abs_mul, abs_of_pos (generatorTime_pos n)]
    have hb' := (fderiv ℝ f (generatorTime n • X)).le_opNorm
      (EuclideanSpace.basisFun (Direction N) ℝ p)
    rw [Real.norm_eq_abs, (EuclideanSpace.basisFun (Direction N) ℝ).norm_eq_one, mul_one] at hb'
    calc
      _ ≤ generatorTime n * M := mul_le_mul_of_nonneg_left (hb'.trans (hd _))
        (generatorTime_pos n).le
      _ = _ := mul_comm _ _

end SFLean.Full.W.FKW1
