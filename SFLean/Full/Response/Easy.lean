module

public import SFLean.Full.Response.DerivativeNodes
public import SFLean.Full.Response.Challenge
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Logarithmic curvature, zero means, variance, and the physical normalization. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Response
open SFLean.Full.Operators SFLean.Full.Defs

theorem finiteMomentumSquarePositive : FiniteMomentumSquarePositiveStatement := by
  intro d P hP
  have heq : P ^ 2 = P.conjTranspose * P := by rw [hP, pow_two]
  rw [heq, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_nonneg _

theorem axialTwistC2 : ContDiff ℝ 2 axialTwist := by
  have heq : axialTwist = (fun θ : ℝ => θ • axialTwist 1) := by
    funext θ
    ext c
    change (if c = 0 then θ else 0) = θ * (if c = 0 then 1 else 0)
    split_ifs <;> simp
  rw [heq]
  exact contDiff_id.smul contDiff_const

theorem scalarFreeEnergyC2 (N : ℕ) (L : Length) (a : ℝ) (T : Temperature)
    (h : ContDiff ℝ 2 (torusFreeEnergyVector N L a T)) :
    ContDiff ℝ 2 (torusFreeEnergy N L a T) := h.comp axialTwistC2

theorem realImaginaryMeans (T : Temperature) (L : Length) (m p : ℝ)
    (h : (m : ℂ) = Complex.I * ((2 * T.val⁻¹ / L.val * p : ℝ) : ℂ)) :
    m = 0 ∧ p = 0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  have hc : 0 < 2 * T.val⁻¹ / L.val :=
    div_pos (mul_pos (by norm_num) (inv_pos.mpr T.property)) L.property
  constructor
  · simpa using hr
  · have hh : 2 * T.val⁻¹ / L.val * p = 0 := by simpa using hi.symm
    exact (mul_eq_zero.mp hh).resolve_left (ne_of_gt hc)

theorem variance_from_square (N : ℕ) (L : Length) (a : ℝ) (T : Temperature)
    (hp : IsProbabilityMeasure (Paths.bose N L a (inverseTemperature T)))
    (hLp : MemLp (firstWinding N L) 2 (Paths.bose N L a (inverseTemperature T)))
    (hm : (∫ x, firstWinding N L x ∂Paths.bose N L a (inverseTemperature T)) = 0)
    (v : ℝ) (hv : (∫ x, firstWinding N L x ^ 2 ∂Paths.bose N L a (inverseTemperature T)) = v) :
    windingVariance N L a T = v := by
  let := hp
  rw [windingVariance, ProbabilityTheory.variance_eq_sub hLp]
  simpa only [Pi.pow_apply, hm, zero_pow (by decide : 2 ≠ 0), sub_zero] using hv

theorem momentumMoment_nonneg (hsquare : FiniteMomentumSquarePositiveStatement)
    {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a) (T : Temperature)
    (hH : HermitianMomenta B) (hZ : 0 < (torusPartition N L a T 0).toReal) :
    0 ≤ momentumMoment B T 2 := by
  apply div_nonneg _ hZ.le
  apply tsum_nonneg
  intro k
  exact mul_nonneg (Real.exp_pos _).le (hsquare _ _ (hH.1 k 0))

theorem freeEnergyCurvature : FreeEnergyCurvatureStatement := by
  intro T Z q hpos hC hfirst hsecond
  have hderiv : deriv (fun s => -T.val * Real.log (Z s)) =
      (fun s => -T.val * (deriv Z s / Z s)) := by
    funext s
    exact (((hC.differentiable (by norm_num) s).hasDerivAt.log (hpos s).ne').const_mul
      (-T.val)).deriv
  rw [hderiv]
  have h := (hsecond.div hfirst (hpos 0).ne').const_mul (-T.val)
  convert h using 1
  field_simp [(hpos 0).ne']
  ring

theorem responseAlgebra (N : ℕ) (hN : 0 < N) (L : Length) (a : ℝ) (T : Temperature)
    (p : ℝ) (hp : 0 ≤ p)
    (hv : windingVariance N L a T =
      2 * T.val⁻¹ * N / L.val ^ 2 - 4 * (T.val⁻¹) ^ 2 / L.val ^ 2 * p)
    (hcurv : HasDerivAt (deriv (torusFreeEnergy N L a T)) (T.val * windingVariance N L a T) 0) :
    superfluidFraction N hN L a T = L.val ^ 2 * windingVariance N L a T / (2 * T.val⁻¹ * N) ∧
    superfluidFraction N hN L a T = 1 - 2 / (N * T.val) * p ∧
    0 ≤ superfluidFraction N hN L a T ∧ superfluidFraction N hN L a T ≤ 1 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hL := L.property
  have hT := T.property
  have heq : superfluidFraction N hN L a T =
      L.val ^ 2 / (2 * N) * (T.val * windingVariance N L a T) := by
    simp only [superfluidFraction, hcurv.deriv]
  have hpc : superfluidFraction N hN L a T =
      L.val ^ 2 * windingVariance N L a T / (2 * T.val⁻¹ * N) := by
    rw [heq]
    field_simp [hNr.ne', hT.ne']
  have hmoment : superfluidFraction N hN L a T = 1 - 2 / (N * T.val) * p := by
    rw [heq, hv]
    field_simp [hNr.ne', hT.ne', hL.ne']
    ring
  refine ⟨hpc, hmoment, ?_, ?_⟩
  · rw [heq]
    exact mul_nonneg (by positivity) (mul_nonneg hT.le
      (ProbabilityTheory.variance_nonneg _ _))
  · rw [hmoment]
    exact sub_le_self _ (mul_nonneg (by positivity) hp)

end SFLean.Full.Response
