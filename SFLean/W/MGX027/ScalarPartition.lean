module

public import SFLean.Full.Magnetic.CompletionNodes

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped BigOperators

namespace SFLean.Full.W.MGX027

open SFLean.Full.Defs Operators

theorem angularPair_integral {N : ℕ} (n center : R3)
    (v u : Operators.ContainerJet N) :
    Operators.angularPair n center v u =
      ∫ X, Operators.angularIntegrand n center v u X ∂Operators.ambientLaw N := by
  classical
  by_cases h : Integrable (Operators.angularIntegrand n center v u)
      (Operators.ambientLaw N)
  · simp [Operators.angularPair, h]
  · simp [Operators.angularPair, h, integral_undef h]

theorem angularIntegrand_field_smul {N : ℕ} (n center : R3) (r : ℝ)
    (v u : Operators.ContainerJet N) (X : Operators.Ambient N) :
    Operators.angularIntegrand (r • n) center v u X =
      (r : ℂ) * Operators.angularIntegrand n center v u X := by
  unfold Operators.angularIntegrand Operators.cross3
  simp only [WithLp.ofLp_smul, map_smul, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
  ring

theorem angularPair_field_smul {N : ℕ} (n center : R3) (r : ℝ)
    (v u : Operators.ContainerJet N) :
    Operators.angularPair (r • n) center v u =
      (r : ℂ) * Operators.angularPair n center v u := by
  simp_rw [angularPair_integral, angularIntegrand_field_smul, integral_const_mul]

theorem rotatingVectorEnergy_scalar {N : ℕ} (n center : R3) (r : ℝ)
    (u : Operators.ContainerJet N) :
    Magnetic.rotatingVectorEnergy center (r • n) u = Operators.rotating n center r u := by
  simp [Magnetic.rotatingVectorEnergy, Operators.rotating, angularPair_field_smul]

theorem N20ScalarPartitionStatement_holds : Magnetic.N20ScalarPartitionStatement := by
  intro _ g _ center n r
  unfold Magnetic.rotatingPartition Operators.containerPartition
  congr 1
  funext u
  exact rotatingVectorEnergy_scalar n center r u

end SFLean.Full.W.MGX027
