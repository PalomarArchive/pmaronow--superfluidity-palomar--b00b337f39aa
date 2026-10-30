module

public import SFLean.W.AFC13.Transfer
public import SFLean.Full.Contrib.AFC.Drift

@[expose] public section

noncomputable section
open Set
open scoped BigOperators Topology
namespace SFLean.Full.W.AFC13
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AFC

theorem TwoPinRegularStatement_holds : SFLean.Full.Contrib.AFC.TwoPinRegularStatement := by
  intro s q L hs hD hr ht hL hscale hsmall y u z v w hy hu hz hw hdiam
  have hp : 0 ≤ density q^(1/12 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hK : 0 ≤ 4*(L+density q^(1/12 : ℝ)) := by positivity
  apply regular_transfer s q L (twoPin y u z w) w hs hD hr ht hscale hsmall hw
  intro a b ha hab hb
  apply diameterOn_transfer (twoPin y u z w) w (correction y u z w)
    (4*(L+density q^(1/12 : ℝ))) hK (twoPin_eq y u z w) _ ha hab hb
  intro c d
  have h := correction_bound y u z w (2*L+density q^(1/12 : ℝ))
    (slope_bound y u v w L _ hy hu hdiam)
    (rightSlope_bound u z v w L _ hu hz hdiam) c d
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

end SFLean.Full.W.AFC13
