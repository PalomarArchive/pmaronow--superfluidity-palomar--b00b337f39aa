module

public import SFLean.W.AMM18.Reindex
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators Topology ContDiff

namespace SFLean.Full.W.AMM18

variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype D] (μ : Measure E) [IsLocallyFiniteMeasure μ]

theorem real_test_memLp (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    MemLp (fun x => (φ x : ℂ)) 2 μ :=
  (Complex.continuous_ofReal.comp hφ.continuous).memLp_of_hasCompactSupport
    (hc.comp_left (by simp))

theorem real_deriv_memLp (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (v : E) :
    MemLp (fun x => (fderiv ℝ φ x v : ℂ)) 2 μ :=
  (Complex.continuous_ofReal.comp
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const))
    |>.memLp_of_hasCompactSupport ((hc.fderiv_apply ℝ v).comp_left (by simp))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [IsLocallyFiniteMeasure μ] in
theorem real_test_inner (φ : E → ℝ) (hφ : MemLp (fun x => (φ x : ℂ)) 2 μ)
    (w : Lp ℂ 2 μ) :
    Integrable (fun x => φ x • w x) μ ∧
      (∫ x, φ x • w x ∂μ) = inner ℂ (hφ.toLp (fun x => (φ x : ℂ))) w := by
  have he : (fun x => inner ℂ ((hφ.toLp (fun y => (φ y : ℂ))) x) (w x)) =ᵐ[μ]
      (fun x => φ x • w x) := by
    filter_upwards [hφ.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, Complex.conj_ofReal]
    simp [Algebra.smul_def, mul_comm]
  exact ⟨(L2.integrable_inner _ _).congr he, (integral_congr_ae he).symm.trans
    (L2.inner_def _ _).symm⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [IsLocallyFiniteMeasure μ] in
theorem real_test_toLp_inner (φ : E → ℝ) (hφ : MemLp (fun x => (φ x : ℂ)) 2 μ)
    (g : E → ℂ) (hg : MemLp g 2 μ) :
    inner ℂ (hφ.toLp (fun x => (φ x : ℂ))) (hg.toLp g) = ∫ x, φ x • g x ∂μ := by
  rw [← (real_test_inner μ φ hφ (hg.toLp g)).2]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

omit [Fintype D] in
theorem weak_jets_scalar_injective (U : Set E) (hU : IsOpen U) (hae : ∀ᵐ x ∂μ, x ∈ U)
    (v : D → E) (core : Set (PiLp 2 (fun _ : Option D => Lp ℂ 2 μ)))
    (hweak : ∀ (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ),
      tsupport φ ⊆ U → ∀ p : D, ∀ z ∈ core,
        inner ℂ ((real_test_memLp μ φ hφ hc).toLp _) (z (some p)) +
          inner ℂ ((real_deriv_memLp μ φ hφ hc (v p)).toLp _) (z none) = 0)
    {u w : PiLp 2 (fun _ : Option D => Lp ℂ 2 μ)}
    (hu : u ∈ closure core) (hw : w ∈ closure core) (hs : u none = w none) : u = w := by
  have hcl (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (hsub : tsupport φ ⊆ U) (p : D)
      {z : PiLp 2 (fun _ : Option D => Lp ℂ 2 μ)} (hz : z ∈ closure core) :
      inner ℂ ((real_test_memLp μ φ hφ hc).toLp _) (z (some p)) +
        inner ℂ ((real_deriv_memLp μ φ hφ hc (v p)).toLp _) (z none) = 0 := by
    apply closure_minimal (hweak φ hφ hc hsub p) ?_ hz
    exact isClosed_eq ((continuous_const.inner (PiLp.continuous_apply 2 _ (some p))).add
      (continuous_const.inner (PiLp.continuous_apply 2 _ none))) continuous_const
  apply PiLp.ext
  intro p
  cases p with
  | none => exact hs
  | some p =>
    apply sub_eq_zero.mp
    apply Lp.ext
    have hz := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp (u (some p) - w (some p))).locallyIntegrable (by norm_num)).locallyIntegrableOn U)
      (fun φ hφ hc hsub => ?_)
    · filter_upwards [hz, hae, (Lp.coeFn_zero ℂ 2 μ)] with x hx hxU hx0
      exact (hx hxU).trans hx0.symm
    · rw [(real_test_inner μ φ (real_test_memLp μ φ hφ hc) _).2, inner_sub_right]
      have hu' := hcl φ hφ hc hsub p hu
      have hw' := hcl φ hφ hc hsub p hw
      rw [hs] at hu'
      linear_combination hu' - hw'

end SFLean.Full.W.AMM18
