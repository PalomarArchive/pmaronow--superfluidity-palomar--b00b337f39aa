module

public import SFLean.Full.Routes.Fix.Nodes
public import SFLean.Full.Routes.Fix.Reuse.RTW083.Anchors

@[expose] public section

namespace SFLean.Full.Routes.Fix

theorem componentSecondMoment_v2 : ComponentSecondMomentDerivationStatementV2 :=
  Reuse.RTW083.componentSecondMoment_of_animalTail

theorem areaRejectionTails_v2 : AreaRejectionTailsDerivationStatementV2 := by
  intro htail hshell hspan hball hclosure
  exact ⟨Reuse.RTW083.areaBudgetTail_of_animalTail_and_closure htail hclosure,
    Reuse.RTW083.anchorTail_of_dependencies htail hshell hspan hball⟩

end SFLean.Full.Routes.Fix
