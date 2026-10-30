module

public import SFLean.Full.Magnetic.CompletionNodes
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators
namespace SFLean.Full.W.MGX026
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem magnetic_term_identity (s z : ℂ) (a : ℝ) :
    (star (-Complex.I * z - (a : ℂ) * s) *
      (-Complex.I * z - (a : ℂ) * s)).re =
    ‖z‖^2 - (star s * ((2*a : ℝ) : ℂ) * (-Complex.I * z)).re + a^2 * ‖s‖^2 := by
  simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im]
  ring

theorem centrifugal_coefficient_sum {N : ℕ} (center field : R3)
    (X : Operators.Ambient N) :
    centrifugalPotential center field X =
      - ∑ d : Paths.Direction N, (containerCoefficient center field X d)^2 := by
  simp only [centrifugalPotential, containerCoefficient, mul_pow,
    EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, ← Finset.mul_sum]
  ring

theorem lp_norm_sq_integral {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (f : Lp ℂ 2 μ) : (∫ x, ‖f x‖^2 ∂μ) = ‖f‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  congr 1
  funext x
  simp [← Complex.ofReal_pow]

theorem magnetic_completion_pointwise {N : ℕ} (center field : R3)
    (u : Operators.ContainerJet N) (X : Operators.Ambient N) :
    (containerMagneticIntegrand center field u u X).re +
      centrifugalPotential center field X * ‖Operators.scalar u X‖^2 =
    (∑ d : Paths.Direction N, ‖Operators.gradient u d X‖^2) -
      (Operators.angularIntegrand field center u u X).re := by
  have hc (d : Paths.Direction N) :
      2 * containerCoefficient center field X d =
        Paths.cross3 field (Operators.position X d.1 - center) d.2 := by
    simp [containerCoefficient]
  rw [centrifugal_coefficient_sum]
  simp only [containerMagneticIntegrand, Complex.re_sum, magnetic_term_identity,
    hc, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Operators.angularIntegrand, Finset.mul_sum, Complex.re_sum,
    mul_assoc, Operators.cross3, Paths.cross3]
  rw [← Finset.sum_mul]
  ring

theorem kinetic_density_integrable {N : ℕ} (u : Operators.ContainerJet N) :
    Integrable (fun X => ∑ d : Paths.Direction N, ‖Operators.gradient u d X‖^2)
      (Operators.ambientLaw N) := by
  apply integrable_finsetSum
  intro d hd
  exact (Lp.memLp (Operators.gradient u d)).integrable_norm_pow (by decide)

theorem kinetic_density_integral {N : ℕ} (u : Operators.ContainerJet N) :
    (∫ X, ∑ d : Paths.Direction N, ‖Operators.gradient u d X‖^2
      ∂Operators.ambientLaw N) = Operators.kinetic u := by
  rw [integral_finsetSum]
  · simp only [lp_norm_sq_integral, Operators.kinetic]
  · intro d hd
    exact (Lp.memLp (Operators.gradient u d)).integrable_norm_pow (by decide)

theorem N20CompletionStatement_holds :
    SFLean.Full.Magnetic.N20CompletionStatement := by
  intro h g hg center field u hu
  obtain ⟨ha, hm⟩ := h g hg center field u hu u hu
  have hk := kinetic_density_integrable u
  have har := ha.re
  have hmr := hm.re
  simp only [RCLike.re_eq_complex_re] at har hmr
  have hp : Integrable
      (fun X => centrifugalPotential center field X * ‖Operators.scalar u X‖^2)
      (Operators.ambientLaw g.N) := by
    refine ((hk.sub har).sub hmr).congr ?_
    exact Filter.Eventually.of_forall fun X => by
      change (∑ d : Paths.Direction g.N, ‖Operators.gradient u d X‖^2) -
        (Operators.angularIntegrand field center u u X).re -
        (containerMagneticIntegrand center field u u X).re = _
      have he := magnetic_completion_pointwise center field u X
      linarith
  refine ⟨hp, ?_⟩
  have he :
      (∫ X, (containerMagneticIntegrand center field u u X).re ∂Operators.ambientLaw g.N) +
      (∫ X, centrifugalPotential center field X * ‖Operators.scalar u X‖^2
        ∂Operators.ambientLaw g.N) =
      Operators.kinetic u -
      (∫ X, (Operators.angularIntegrand field center u u X).re ∂Operators.ambientLaw g.N) := by
    rw [← integral_add hmr hp, ← kinetic_density_integral u,
      ← integral_sub hk har]
    exact integral_congr_ae (Filter.Eventually.of_forall
      (magnetic_completion_pointwise center field u))
  have hmi := integral_re hm
  have hai := integral_re ha
  simp only [RCLike.re_eq_complex_re] at hmi hai
  simp only [containerMagneticEnergy, containerMagneticPair, rotatingVectorEnergy,
    Operators.multiplicationMoment, ite_eq_left hp, Operators.angularPair, ite_eq_left ha]
  rw [← hmi, ← hai]
  exact he

end SFLean.Full.W.MGX026
