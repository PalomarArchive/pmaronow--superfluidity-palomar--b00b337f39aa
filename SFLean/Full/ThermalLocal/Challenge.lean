module

public import SFLean.Full.ThermalLocal.Nodes
public import SFLean.Full.ThermalLocal.BridgeNodes
public import SFLean.Full.ThermalLocal.ContainerNodes

@[expose] public section

/-! Mathlib-only target: literal local tests and the deterministic thermal interface.
This package asserts no supply estimate for a Gibbs law.
-/
namespace SFLean.Full.ThermalLocal

def ThermalLocalStatement : Prop :=
  LocalPackageStatement ∧ ContainerMeasurableStatement ∧
  ContainerUsefulLabelsStatement ∧ ContainerWallSurvivalStatement

end SFLean.Full.ThermalLocal
