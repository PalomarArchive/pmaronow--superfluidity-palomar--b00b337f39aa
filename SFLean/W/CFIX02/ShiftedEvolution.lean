module

public import SFLean.W.CFIX02.EnergyPolarization

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical MeasureTheory Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.CFIX02
open SFLean.Full.Contrib.HFKA05

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def shiftedEvolution (P : ℝ → H →L[ℂ] H) (M : ℝ) (t : ℝ) : H →L[ℂ] H :=
  (Real.exp (-M*t) : ℂ) • P t

theorem shiftedEvolution_zero (P : ℝ → H →L[ℂ] H) (M : ℝ) (hP : HeatEvolutionStatement P M) :
    shiftedEvolution P M 0 = 1 := by
  simp only [shiftedEvolution, mul_zero, Real.exp_zero, Complex.ofReal_one, one_smul, hP.1]

theorem shiftedEvolution_add (P : ℝ → H →L[ℂ] H) (M : ℝ) (hP : HeatEvolutionStatement P M)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    shiftedEvolution P M (s+t) = (shiftedEvolution P M s).comp (shiftedEvolution P M t) := by
  ext f
  simp only [shiftedEvolution, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    map_smul, smul_smul, hP.2.1 s t hs ht]
  rw [← Complex.ofReal_mul, ← Real.exp_add, mul_add]
  rw [add_comm (-M*s) (-M*t)]

theorem shiftedEvolution_continuous (P : ℝ → H →L[ℂ] H) (M : ℝ)
    (hP : HeatEvolutionStatement P M) (f : H) :
    Continuous (fun t : ℝ => shiftedEvolution P M (max 0 t) f) := by
  exact (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.max continuous_id)))).smul
    (hP.2.2.1 f)

theorem shiftedEvolution_selfAdjoint (P : ℝ → H →L[ℂ] H) (M : ℝ)
    (hP : HeatEvolutionStatement P M) (t : ℝ) (ht : 0 ≤ t) :
    IsSelfAdjoint (shiftedEvolution P M t) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change inner ℂ ((Real.exp (-M*t) : ℂ) • P t u) v =
    inner ℂ u ((Real.exp (-M*t) : ℂ) • P t v)
  simp only [shiftedEvolution, ContinuousLinearMap.smul_apply, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hP.2.2.2.1 t ht) u v
  change inner ℂ (P t u) v = inner ℂ u (P t v) at hs
  exact congrArg (fun z : ℂ => (Real.exp (-M*t) : ℂ) * z) hs

theorem shiftedEvolution_contraction (P : ℝ → H →L[ℂ] H) (M : ℝ)
    (hP : HeatEvolutionStatement P M) (t : ℝ) (ht : 0 ≤ t) (f : H) :
    ‖shiftedEvolution P M t f‖ ≤ ‖f‖ := by
  simp only [shiftedEvolution, ContinuousLinearMap.smul_apply, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-M*t) * (Real.exp (M*t) * ‖f‖) :=
      mul_le_mul_of_nonneg_left (hP.2.2.2.2 t ht f) (Real.exp_nonneg _)
    _ = ‖f‖ := by rw [← mul_assoc, ← Real.exp_add]; simp

theorem shiftedEvolution_energy (P : ℝ → H →L[ℂ] H) (M : ℝ)
    (hP : HeatEvolutionStatement P M) (f : H) (q : ℝ)
    (hd : Tendsto (fun t : ℝ => t⁻¹ * quadraticDefect (P t) f)
      (𝓝[>] 0) (𝓝 q)) :
    Tendsto (fun t : ℝ => t⁻¹ * quadraticDefect (shiftedEvolution P M t) f)
      (𝓝[>] 0) (𝓝 (q + M * ‖f‖ ^ 2)) := by
  have he := HFKA05.shifted_difference_tendsto (fun _ => ‖f‖^2)
    (fun t => (inner ℂ f (P t f)).re) M q (‖f‖^2) hd
    (HFKA05.pairing_tendsto_zero hP f)
  simpa only [quadraticDefect, shiftedEvolution, ContinuousLinearMap.smul_apply,
    inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] using he

end SFLean.Full.W.CFIX02
