module

public import SFLean.W.WSFK.BridgeCoordinates

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.WSFK
open SFLean.Full.Challenge.V2.Stiffness
open Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.SUPT

theorem heatDensity_product (t : Duration) (a : ℝ) (ha : 0 < a) (d : R3) :
    heatDensity ⟨t.val * a, mul_pos t.property ha⟩ d =
      ∏ c : Fin 3, Real.rpow (4 * Real.pi * a * t.val) (-1 / 2 : ℝ) *
        Real.exp (-(d c)^2 / (4 * a * t.val)) := by
  have ht := t.property
  have hb : 0 ≤ 4 * Real.pi * a * t.val := by positivity
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  have hpow : (Real.rpow (4 * Real.pi * a * t.val) (-1 / 2 : ℝ)) ^ 3 =
      Real.rpow (4 * Real.pi * a * t.val) (-3 / 2 : ℝ) := by
    convert (Real.rpow_mul_natCast hb (-1 / 2 : ℝ) 3).symm using 1; norm_num
  rw [hpow]
  unfold heatDensity
  congr 1
  · congr 1; ring
  · congr 1
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib, ← Finset.sum_div]
    congr 1
    ring

theorem gaussianDensity_eq {N C : ℕ} (σ : Assignment N C) (t : Duration)
    (X Y : Start N) :
    Contrib.BHYP.gaussianDensity (Direction N) (flatRates σ) t (flatStart X) (flatStart Y) =
      ∏ i, heatDensity ⟨t.val * colorCoefficients σ i,
        mul_pos t.property (colorCoefficients_pos σ i)⟩ (Y i - X i) := by
  unfold Contrib.BHYP.gaussianDensity
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [heatDensity_product t _ (colorCoefficients_pos σ i)]
  apply Finset.prod_congr rfl
  intro c _
  rfl

theorem gaussianDensity_nonneg {N C : ℕ} (σ : Assignment N C) (t : Duration)
    (X Y : Start N) :
    0 ≤ Contrib.BHYP.gaussianDensity (Direction N) (flatRates σ) t
      (flatStart X) (flatStart Y) := by
  have ht := t.property
  unfold Contrib.BHYP.gaussianDensity
  apply Finset.prod_nonneg
  intro p _
  have ha := flatRates_pos σ p
  exact mul_nonneg
    (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)

theorem gaussianDensity_ofReal {N C : ℕ} (σ : Assignment N C) (t : Duration)
    (X Y : Start N) :
    ENNReal.ofReal (Contrib.BHYP.gaussianDensity (Direction N) (flatRates σ) t
      (flatStart X) (flatStart Y)) =
      ∏ i, ENNReal.ofReal (heatDensity ⟨t.val * colorCoefficients σ i,
        mul_pos t.property (colorCoefficients_pos σ i)⟩ (Y i - X i)) := by
  rw [gaussianDensity_eq, ENNReal.ofReal_prod_of_nonneg]
  intro i _
  have ht := t.property
  have ha := colorCoefficients_pos σ i
  unfold heatDensity
  exact mul_nonneg (Real.rpow_nonneg (by dsimp; positivity) _) (Real.exp_nonneg _)

end SFLean.Full.W.WSFK
