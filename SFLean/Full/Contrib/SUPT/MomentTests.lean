module

public import SFLean.Full.Contrib.SUPT.Irregular

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.SUPT
open SFLean.Full.Challenge.V2.Stiffness

def MomentBound (s : SpatialData) (k : SFLean.Full.Thermal.Slab.KernelConstants)
    (C C0 : ℝ) (q : Job) : Prop :=
  ∀ E lam A, 0 < lam → SFLean.Full.Thermal.Slab.smallness k (native q) E lam C0 →
    (∫⁻ x, ENNReal.ofReal (Real.exp (lam*statistic s q E A x)) ∂slab q) ≤
      ENNReal.ofReal (Real.exp ((C*density q*
        SFLean.Full.Thermal.Slab.weightedEta k (native q) E lam +
        SFLean.Full.Thermal.Slab.remainder k (native q) C)*A.card))

theorem moment_test (hmeas : ObservableMeasurabilityStatement) (s : SpatialData)
    (hs : GoodSpatial s) (k : SFLean.Full.Thermal.Slab.KernelConstants) (C C0 : ℝ)
    (q : Job) (hq : InRange s 3 q) (hm : MomentBound s k C C0 q)
    (H p lam : ℝ) (j : SFLean.Full.Thermal.Slab.Trajectory) (hp : 0 < p)
    (hpay : Payment s k q H p C C0 lam j) :
    testBound s q H p (SFLean.Full.Thermal.Slab.testIndex j) := by
  intro A
  have hM := hm (SFLean.Full.Thermal.Slab.testEvent j) lam A hpay.1 hpay.2.1
  have hMarkov := SFLean.Full.Thermal.Slab.exponentialMarkov
    (Paths.ConfigurationPath q.N (length q)) (slab q)
    (statistic s q (SFLean.Full.Thermal.Slab.testEvent j) A)
    ((hmeas s hs q hq).2 _ A)
    {x | ∀ v ∈ A, bad s q H (SFLean.Full.Thermal.Slab.testIndex j) v x}
    lam (threshold s q H j*A.card)
    ((C*density q*SFLean.Full.Thermal.Slab.weightedEta k (native q)
      (SFLean.Full.Thermal.Slab.testEvent j) lam +
      SFLean.Full.Thermal.Slab.remainder k (native q) C)*A.card)
    (fun x hx => mul_nonneg hpay.1.le (sub_nonneg.mpr (double_count s q H j A x hx))) hM
  apply hMarkov.trans
  have hc := mul_le_mul_of_nonneg_right hpay.2.2 (Nat.cast_nonneg A.card)
  have hcost : (C*density q*SFLean.Full.Thermal.Slab.weightedEta k (native q)
      (SFLean.Full.Thermal.Slab.testEvent j) lam +
      SFLean.Full.Thermal.Slab.remainder k (native q) C)*A.card -
      lam*(threshold s q H j*A.card) ≤ Real.log p*A.card := by nlinarith
  calc
    _ ≤ ENNReal.ofReal (Real.exp (Real.log p*A.card)) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hcost)
    _ = _ := by rw [mul_comm (Real.log p), Real.exp_nat_mul, Real.exp_log hp]

end SFLean.Full.Contrib.SUPT
