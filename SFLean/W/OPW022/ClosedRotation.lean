module

public import SFLean.Full.Operators.Foundation
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

noncomputable section
set_option autoImplicit false

open Set SFLean.Full.Operators

namespace SFLean.Full.W.OPW022

/-- A relative bound of one half gives explicit shifted norm bounds. -/
theorem shifted_energy_bounds (k s z C : ℝ) (hk : 0 ≤ k) (hs : 0 ≤ s)
    (hC : 0 ≤ C) (hz : |z| ≤ k / 2 + C * s) :
    0 ≤ k - z + (C + 1) * s ∧
    k + s ≤ 2 * (k - z + (C + 1) * s) ∧
    k - z + (C + 1) * s ≤ (2 * C + 2) * (k + s) := by
  rcases abs_le.mp hz with ⟨hl, hu⟩
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith [mul_nonneg hC hk]

/-- Infinitesimal angular bounds preserve closedness at every real velocity. -/
theorem ContainerClosedRotationTransferStatement_holds :
    SFLean.Full.Operators.ContainerClosedRotationTransferStatement := by
  intro hAngular N U a _hOpen hBounded hK n center hn ω
  obtain ⟨R, hR, hUR⟩ := hBounded.subset_closedBall_lt 0 center
  have hRadius : ∀ x ∈ U, ‖x - center‖ ≤ R := by
    intro x hx
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hUR hx
  let ε : ℝ := 1 / (2 * (|ω| + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : |ω| * ε ≤ 1 / 2 := by
    have hp : 0 < 2 * (|ω| + 1) := by positivity
    dsimp [ε]
    rw [mul_one_div, div_le_iff₀ hp]
    linarith [abs_nonneg ω]
  let C : ℝ := |ω| * ((N : ℝ) * R ^ 2 / (4 * ε))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨hK.1, hK.2.1, hK.2.2.1, C + 1, 2, 2 * C + 2,
    by norm_num, by positivity, ?_⟩
  intro u hu
  have hk : 0 ≤ kinetic u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : 0 ≤ ‖scalar u‖ ^ 2 := sq_nonneg _
  have hrel : |ω * (angularPair n center u u).re| ≤
      kinetic u / 2 + C * ‖scalar u‖ ^ 2 := by
    calc
      |ω * (angularPair n center u u).re| =
          |ω| * |(angularPair n center u u).re| := abs_mul _ _
      _ ≤ |ω| * (ε * kinetic u +
          (N : ℝ) * R ^ 2 / (4 * ε) * ‖scalar u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (hAngular N U a n center R hR.le hn hRadius u hu ε hε) (abs_nonneg ω)
      _ = (|ω| * ε) * kinetic u + C * ‖scalar u‖ ^ 2 := by dsimp [C]; ring
      _ ≤ kinetic u / 2 + C * ‖scalar u‖ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hsmall hk]
  have hb := shifted_energy_bounds (kinetic u) (‖scalar u‖ ^ 2)
    (ω * (angularPair n center u u).re) C hk hs hC hrel
  have hnorm := jetNorm (H := ContainerL2 N) (ι := Direction N) u
  simpa only [rotating, hnorm, add_comm (‖scalar u‖ ^ 2) (kinetic u)] using hb

end SFLean.Full.W.OPW022
