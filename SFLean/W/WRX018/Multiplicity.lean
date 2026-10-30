module

public import SFLean.Full.Response.MomentumNodes
public import SFLean.Full.Operators.Easy
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.WRX018
open SFLean.Full.Operators SFLean.Full.Response SFLean.Full.Defs

theorem EnergyMultiplicityStatement_holds : SFLean.Full.Response.EnergyMultiplicityStatement := by
  intro hspec hheat N hN L a ha hne e
  obtain ⟨u, hu⟩ := hspec N hN L a ha hne 0
  have hlevels : finiteLevels scalar (torusFormDomain N L a) kinetic := by
    simpa only [twisted_zero] using hu.1
  have hsum : heatSum scalar (torusFormDomain N L a) kinetic 1 ≠ ⊤ := by
    simpa only [twisted_zero] using (hheat N hN L a ha hne 0 1 zero_lt_one).2.1
  have hfinite := ENNReal.finite_const_le_of_tsum_ne_top hsum
    (show ENNReal.ofReal (Real.exp (-e)) ≠ 0 from
      ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))
  apply hfinite.subset
  intro i hi
  change ENNReal.ofReal (Real.exp (-e)) ≤
    heatWeight 1 (minmax scalar (torusFormDomain N L a) kinetic i)
  simp only [heatWeight, ite_eq_right (hlevels i).2, ite_eq_right (hlevels i).1]
  rw [hi]
  simp

end SFLean.Full.W.WRX018
