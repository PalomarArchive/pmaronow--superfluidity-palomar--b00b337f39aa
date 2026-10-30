module

public import SFLean.Full.Routes.GeneralDyadic

@[expose] public section

namespace SFLean.Full.Routes

def GeometryTargetsStatement : Prop :=
  MetricPackageStatement ∧ CycleStepPartitionStatement ∧ CycleFunctionalsStatement ∧
    AreaPackageStatement ∧ ShellBoundsStatement ∧ ShellConnectivityStatement ∧ ShellGoodStatement ∧
    SmallLiftStatement ∧ LiftClassificationStatement ∧ LiftFieldComponentStatement ∧
    AnimalCountStatement ∧ AnimalTailStatement ∧ ExploredAgreementStatement

def DyadicTargetsStatement : Prop :=
  NoiseLawStatement ∧ VelocityBoundsStatement ∧ FreshBlockStatement ∧ DyadicDensityStatement ∧
    DyadicFloorStatement ∧ DyadicPeriodicStatement ∧ DyadicGeneralStatement

/-- Chapter 6 targets, with all proof obligations expressed using concrete lattice data. -/
def ChapterSixStatement : Prop :=
  GeometryTargetsStatement ∧ DyadicTargetsStatement ∧ ExcessStatement ∧ PropRoutesNominalStatement ∧
    RouterStatement ∧ StabilityStatement ∧ EnvironmentStatement ∧ ZetaLimitStatement ∧ FinalRoutesStatement

end SFLean.Full.Routes
