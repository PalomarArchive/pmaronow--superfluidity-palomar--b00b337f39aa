module

public import SFLean.W.CMM20.Approximation
public import SFLean.W.ACAL40.Limits

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology ContDiff

namespace SFLean.Full.W.CMM20

open SFLean.Full.Contrib SFLean.Full.Contrib.CMM SFLean.Full.Contrib.CMM20
open SFLean.Full.Thermal.Sandwich SFLean.Full.Fix2.SAND
open SFLean.Full.Defs.Paths (R3 Start)

def smoothTotal (a : Application) (n : ℕ) (X : Start a.q.N) : ℝ :=
  ∑ i, smoothLog a n (X i)

def smoothFactor (a : Application) (t : ℝ) (n : ℕ) (X : Start a.q.N) : ℂ :=
  (Real.exp (t * smoothTotal a n X) : ℂ)

def smoothDLog (a : Application) (n : ℕ) (p : Fin a.q.N × Fin 3)
    (X : Start a.q.N) : ℂ :=
  (fderiv ℝ (smoothLog a n) (X p.1) (EuclideanSpace.basisFun (Fin 3) ℝ p.2) : ℝ)

theorem smoothTotal_smooth (a : Application) (ha : a.Valid) (n : ℕ) :
    ContDiff ℝ ∞ (smoothTotal a n) := by
  apply ContDiff.sum
  intro i _
  exact (smoothLog_smooth a ha n).comp (contDiff_apply ℝ R3 i)

theorem smoothFactor_smooth (a : Application) (ha : a.Valid) (t : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (smoothFactor a t n) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (smoothTotal_smooth a ha n)).exp

theorem smoothFactor_canonical (a : Application) (t : ℝ) (n : ℕ) :
    (fun X : Start a.q.N =>
      smoothFactor a t n (fun i => (pathCharts a).project (X i))) = smoothFactor a t n := by
  funext X
  simp only [smoothFactor, smoothTotal, smoothLog_canonical]

theorem smoothTotal_fderiv (a : Application) (ha : a.Valid) (n : ℕ)
    (X : Start a.q.N) (p : Fin a.q.N × Fin 3) :
    fderiv ℝ (smoothTotal a n) X
      (Pi.single p.1 (EuclideanSpace.basisFun (Fin 3) ℝ p.2)) =
      fderiv ℝ (smoothLog a n) (X p.1) (EuclideanSpace.basisFun (Fin 3) ℝ p.2) := by
  have hs : HasFDerivAt (smoothTotal a n)
      (∑ i : Fin a.q.N, (fderiv ℝ (smoothLog a n) (X i)).comp (ContinuousLinearMap.proj i)) X := by
    apply HasFDerivAt.fun_sum
    intro i _
    exact ((smoothLog_smooth a ha n).differentiable (by simp) (X i)).hasFDerivAt.comp X
      (hasFDerivAt_apply i X)
  rw [show fderiv ℝ (smoothTotal a n) X = _ from hs.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi]
    exact map_zero _
  · simp

theorem smoothTotal_bound (a : Application) (ha : a.Valid) {M : ℝ}
    (hM : ∀ x, |colorLog a.geometry x| ≤ M) (n : ℕ) (X : Start a.q.N) :
    |smoothTotal a n X| ≤ (a.q.N : ℝ) * M := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => smoothLog_bound a ha hM n (X i)).trans_eq (by simp))

theorem smoothFactor_bound (a : Application) (ha : a.Valid) {M : ℝ}
    (hM : ∀ x, |colorLog a.geometry x| ≤ M) (t : ℝ) (n : ℕ) (X : Start a.q.N) :
    ‖smoothFactor a t n X‖ ≤ Real.exp (|t| * ((a.q.N : ℝ) * M)) := by
  rw [smoothFactor, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (smoothTotal_bound a ha hM n X) (abs_nonneg t))

theorem smoothFactor_memLp (a : Application) (ha : a.Valid) (t : ℝ)
    (σ : Assignment a.q.N (a.nstar + 1)) (n : ℕ) :
    MemLp (smoothFactor a t n) ∞
      (a.geometry.law.restrict (colorAllowed a.geometry σ)) := by
  obtain ⟨M, _, hM⟩ := colorLog_bounded a ha
  exact memLp_top_of_bound (smoothFactor_smooth a ha t n).continuous.measurable.aestronglyMeasurable
    _ (.of_forall (smoothFactor_bound a ha hM t n))

theorem smoothDLog_memLp (a : Application) (ha : a.Valid)
    (σ : Assignment a.q.N (a.nstar + 1)) (n : ℕ) (p : Fin a.q.N × Fin 3) :
    MemLp (smoothDLog a n p) ∞
      (a.geometry.law.restrict (colorAllowed a.geometry σ)) := by
  obtain ⟨L, hL⟩ := CMM20.colorLog_lipschitz a ha
  apply memLp_top_of_bound
    (((measurable_fderiv_apply_const ℝ _ _).comp (measurable_pi_apply p.1)).complex_ofReal.aestronglyMeasurable) L
  exact .of_forall fun X => by
    simpa only [smoothDLog, Complex.norm_real, Real.norm_eq_abs, Function.comp_def] using
      smoothLog_derivative_bound a hL n p.2 (X p.1)

theorem smoothFactor_tendsto (a : Application) (ha : a.Valid) (t : ℝ) (X : Start a.q.N) :
    Tendsto (fun n => smoothFactor a t n X) atTop
      (𝓝 (Real.exp (t * totalColorLog a.geometry X) : ℂ)) := by
  apply Complex.continuous_ofReal.continuousAt.tendsto.comp
  apply Real.continuous_exp.continuousAt.tendsto.comp
  apply Tendsto.const_mul
  exact tendsto_finsetSum _ fun i _ => smoothLog_tendsto a ha (X i)

theorem dominated_Lp_tendsto {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (v : ℕ → Lp ℂ 2 μ) (w : Lp ℂ 2 μ) {f : ℕ → Y → ℂ}
    (hf : ∀ n, MemLp (f n) 2 μ) {b : Y → ℂ} (hb : MemLp b 2 μ)
    (hv : ∀ n, v n =ᵐ[μ] f n)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ ‖b x‖)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (w x))) :
    Tendsto v atTop (𝓝 w) := by
  have he (n : ℕ) : v n = (hf n).toLp (f n) :=
    Lp.ext ((hv n).trans (hf n).coeFn_toLp.symm)
  simpa only [← he, Lp.toLp_coeFn] using
    THW039.dominated_toLp_tendsto hf (Lp.memLp w) hb hbound hl

theorem smoothFactor_Lp_tendsto (a : Application) (ha : a.Valid) (t : ℝ)
    (σ : Assignment a.q.N (a.nstar + 1))
    (u : SectorSpace a.geometry σ) :
    Tendsto (fun n => SDX005.l2Multiplier
      (a.geometry.law.restrict (colorAllowed a.geometry σ))
      (smoothFactor a t n) (smoothFactor_memLp a ha t σ n) u)
      atTop (𝓝 (multiplier (CMM20.sectorLog a ha σ) t u)) := by
  obtain ⟨M, _, hM⟩ := colorLog_bounded a ha
  apply dominated_Lp_tendsto
    (hf := fun n => (smoothFactor_memLp a ha t σ n).mul (Lp.memLp u))
    (hb := (Lp.memLp u).const_smul (Real.exp (|t| * ((a.q.N : ℝ) * M))))
    (hv := fun n => SDX005.l2Multiplier_formula _ _ _ _)
  · intro n
    exact .of_forall fun X => by
      simp only [Pi.mul_apply, Pi.smul_apply, norm_mul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (smoothFactor_bound a ha hM t n X) (norm_nonneg _)
  · filter_upwards [CMM20.sectorExponential_formula a ha σ t u] with X hX
    rw [hX]
    exact (smoothFactor_tendsto a ha t X).mul_const (u X)

end SFLean.Full.W.CMM20
