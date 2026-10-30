module

public import SFLean.W.CRM07.Coordinates

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CRM07
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CRM

theorem heatDensity_nonneg (t : SFLean.Full.Defs.Paths.Duration)
    (d : SFLean.Full.Defs.Paths.R3) : 0 ≤ SFLean.Full.Defs.Paths.heatDensity t d := by
  have ht := t.property
  unfold SFLean.Full.Defs.Paths.heatDensity
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)

theorem heatDensity_eq_prod (t : SFLean.Full.Defs.Paths.Duration)
    (d : SFLean.Full.Defs.Paths.R3) :
    SFLean.Full.Defs.Paths.heatDensity t d =
      ∏ c : Fin 3, Real.rpow (4 * Real.pi * t.val) (-1 / 2 : ℝ) *
        Real.exp (-(d c)^2 / (4 * t.val)) := by
  have ht : 0 < 4 * Real.pi * t.val :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) t.property
  have hp : Real.rpow (4 * Real.pi * t.val) (-1 / 2 : ℝ) ^ 3 =
      Real.rpow (4 * Real.pi * t.val) (-3 / 2 : ℝ) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_mul_natCast ht.le]
    norm_num
  unfold SFLean.Full.Defs.Paths.heatDensity
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, hp, ← Real.exp_sum, EuclideanSpace.real_norm_sq_eq,
    ← Finset.sum_div, ← Finset.sum_neg_distrib]

theorem endpointWeight_toReal (j : ℕ) (t : SFLean.Full.Defs.Paths.Duration)
    (X Y : Config j) :
    (SFLean.Full.Defs.Paths.endpointWeight j t
      (SFLean.Full.Contrib.ARM.toStart X) (SFLean.Full.Contrib.ARM.toStart Y)).toReal =
      SFLean.Full.Contrib.BHYP.gaussianDensity (Direction j) (fun _ => 1) t
        (flatten j X) (flatten j Y) := by
  rw [SFLean.Full.Defs.Paths.endpointWeight, ENNReal.toReal_prod]
  simp_rw [ENNReal.toReal_ofReal (heatDensity_nonneg t _), heatDensity_eq_prod]
  simp only [SFLean.Full.Contrib.BHYP.gaussianDensity, mul_one, flatten,
    SFLean.Full.Contrib.ARM.toStart, PiLp.sub_apply, Fintype.prod_prod_type]

end SFLean.Full.W.CRM07
