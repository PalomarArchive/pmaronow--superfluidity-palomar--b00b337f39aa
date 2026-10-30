module

public import SFLean.Full.NCRI.BridgeNodes
public import SFLean.Full.ThermalLocal.TrialFacts

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace SFLean.Full.W.LNX009

theorem RegularityMomentStatement_holds :
    SFLean.Full.NCRI.RegularityMomentStatement := by
  constructor
  · exact SFLean.Full.ThermalLocal.cubic_mean_integrable
  · have hm : 0 ≤ SFLean.Full.NCRI.regularityMean := by
      apply integral_nonneg
      intro w
      have hw : 0 ≤ SFLean.Full.NCRI.wienerSize w :=
        Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      positivity
    have he : 0 ≤ Real.exp 1 - 1 := by
      have := Real.add_one_le_exp 1
      linarith
    unfold SFLean.Full.NCRI.regularityThreshold
    positivity

end SFLean.Full.W.LNX009
