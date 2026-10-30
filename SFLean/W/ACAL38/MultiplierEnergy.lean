module

public import SFLean.W.ACAL38.Integrability

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL38

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem expOnJet_kinetic_le {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (u : Jet g j) :
    kinetic (THW076.expOnJet hG u) ≤
      2 * ‖THW076.expOnScalar hG‖^2 * kinetic u +
        2 * (∑ q : Direction j, ‖THW076.expDerivativeScalar hG q‖^2) * ‖u.1‖^2 := by
  have hn (x y : Scalar g j) : ‖x+y‖^2 ≤ 2*‖x‖^2 + 2*‖y‖^2 := by
    have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_add_le x y)
    nlinarith [sq_nonneg (‖x‖-‖y‖)]
  calc
    kinetic (THW076.expOnJet hG u) ≤
        ∑ q : Direction j, (2*(‖THW076.expOnScalar hG‖*‖u.2 q‖)^2 +
          2*(‖THW076.expDerivativeScalar hG q‖*‖u.1‖)^2) := by
      apply Finset.sum_le_sum
      intro q _
      calc
        ‖(THW076.expOnJet hG u).2 q‖^2 ≤
            2*‖THW076.expOnScalar hG (u.2 q)‖^2 +
              2*‖THW076.expDerivativeScalar hG q u.1‖^2 := hn _ _
        _ ≤ _ := by
          gcongr
          · exact (THW076.expOnScalar hG).le_opNorm _
          · exact (THW076.expDerivativeScalar hG q).le_opNorm _
    _ = _ := by
      simp only [mul_pow, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, kinetic]
      ring

theorem weighted_expOnJet_kinetic_le {g : Geometry} {j : ℕ} {r : ℝ}
    {O : Set Point} {ρ : State g j} (hρ : stateValid r O ρ)
    {G : Config j → ℝ} (hG : multiplierValid g j G) (k : ℕ) :
    ρ.weight k * kinetic (THW076.expOnJet hG (ρ.vector k)) ≤
      2 * ‖THW076.expOnScalar hG‖^2 * (ρ.weight k * kinetic (ρ.vector k)) +
        (2 * ∑ q : Direction j, ‖THW076.expDerivativeScalar hG q‖^2) * ρ.weight k := by
  by_cases hk : 0 < ρ.weight k
  · have h := mul_le_mul_of_nonneg_left (expOnJet_kinetic_le hG (ρ.vector k)) (hρ.1 k)
    rw [(hρ.2.2.1 k hk).2, one_pow, mul_one] at h
    convert h using 1
    ring
  · have hz : ρ.weight k = 0 := le_antisymm (le_of_not_gt hk) (hρ.1 k)
    simp only [hz, zero_mul, mul_zero, add_zero, le_refl]

theorem expOnJet_energy_summable {g : Geometry} {j : ℕ} {r : ℝ}
    {O : Set Point} {ρ : State g j} (hρ : stateValid r O ρ) (hk : finiteKinetic ρ)
    {G : Config j → ℝ} (hG : multiplierValid g j G) :
    Summable (fun k => ρ.weight k * kinetic (THW076.expOnJet hG (ρ.vector k))) := by
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (hρ.1 k) (kinetic_nonneg _))
    (weighted_expOnJet_kinetic_le hρ hG)
  exact (hk.mul_left _).add (hρ.2.1.summable.mul_left _)

theorem expOnJet_energy_tsum_le {g : Geometry} {j : ℕ} {r : ℝ}
    {O : Set Point} {ρ : State g j} (hρ : stateValid r O ρ) (hk : finiteKinetic ρ)
    {G : Config j → ℝ} (hG : multiplierValid g j G) :
    (∑' k, ρ.weight k * kinetic (THW076.expOnJet hG (ρ.vector k))) ≤
      2 * ‖THW076.expOnScalar hG‖^2 * stateKinetic ρ +
        2 * ∑ q : Direction j, ‖THW076.expDerivativeScalar hG q‖^2 := by
  have h := (expOnJet_energy_summable hρ hk hG).tsum_le_tsum
    (weighted_expOnJet_kinetic_le hρ hG)
    ((hk.mul_left _).add (hρ.2.1.summable.mul_left _))
  simpa only [Summable.tsum_add (hk.mul_left _) (hρ.2.1.summable.mul_left _),
    tsum_mul_left, hρ.2.1.tsum_eq, mul_one, stateKinetic] using h

end SFLean.Full.W.ACAL38
