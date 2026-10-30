module

public import SFLean.Full.Routes.Fix.WindingLift
public import SFLean.Full.Routes.Fix.Reuse.RTW072.Projection

@[expose] public section

namespace SFLean.Full.Routes.Fix

theorem windingCorrected_holds_v2 : WindingCorrectedStatement :=
  windingCorrected_v2 windingDetourTerminationFromLifts_v2 windingLiftEndpoints_v2
    Reuse.RTW072.openProjectionHomology

end SFLean.Full.Routes.Fix
