module

public import SFLean.W.ROUTE.SUPTSpatialCalibration
public import SFLean.W.ROUTE.SUPCSpatialCalibration
public import SFLean.W.CLOSE3.Close

@[expose] public section

namespace SFLean.Full.W.ROUTE

open SFLean.Full.Contrib
open SFLean.Full.Challenge.V2.Stiffness

theorem spatialCalibration_of_routed
    (hbridge : FRONT08S.SmoothCoreBridgeActionStatement) :
    SUPT.SpatialCalibrationStatement ∧ SUPC.SpatialCalibrationStatement :=
  ⟨torusSpatialCalibration_of_routed hbridge, containerSpatialCalibration_of_routed hbridge⟩

theorem torusJointSupply_of_routed
    (hFK : BHYP.FeynmanKacStatement)
    (hbridge : FRONT08S.SmoothCoreBridgeActionStatement) :
    ∀ s, SUPT.GoodSpatial s → TorusJointSupply s :=
  SUPT.torusJointSupply_of_residuals
    (CLOSE2.ScalarFKStatement_of_open hFK)
    CLOSE2.ProductTraceStatement_holds
    CLOSE2.EntropySSAStatement_holds
    CLOSE2.MixtureDPIStatement_holds
    CLOSE2.RemovalStatement_holds
    (CLOSE3.FieldDensityStatement_of_open hbridge)
    (torusSpatialCalibration_of_routed hbridge)
    CLOSE2.SlabLawStatement_holds
    CLOSE2.FreeCutoffStatement_holds
    CLOSE2.ObservableMeasurabilityStatement_holds
    CLOSE2.GaussianEtaStatement_holds
    CLOSE2.GaussianGapStatement_holds
    (CLOSE3.MarkedMomentStatement_of_HFK hFK)

theorem containerJointSupply_of_routed
    (hFK : BHYP.FeynmanKacStatement)
    (hbridge : FRONT08S.SmoothCoreBridgeActionStatement) :
    ∀ s, SUPC.GoodSpatialC s → ContainerJointSupply s :=
  SUPC.containerJointSupply_of_residuals hFK
    (CLOSE3.ContainerRemovalStatement_of_open hbridge)
    (CLOSE3.ContainerFieldDensityStatement_of_open hbridge)
    (containerSpatialCalibration_of_routed hbridge)
    CLOSE2.ContainerSlabLawStatement_holds
    CLOSE2.FreeCutoffStatement_holds
    CLOSE2.GaussianEtaStatement_holds
    CLOSE2.GaussianGapStatement_holds
    CLOSE3.ContainerMarkedMomentStatement_holds

theorem commonThermalSupply_of_routed
    (hFK : BHYP.FeynmanKacStatement)
    (hbridge : FRONT08S.SmoothCoreBridgeActionStatement) :
    CommonThermalSupplyStatement := by
  obtain ⟨s, hs⟩ := SUPC.goodSpatialC_exists
  exact ⟨s, SUPT.goodSpatial_numerical hs.1,
    torusJointSupply_of_routed hFK hbridge s hs.1,
    containerJointSupply_of_routed hFK hbridge s hs⟩

theorem final_of_routed
    (hbridge : FRONT08S.SmoothCoreBridgeActionStatement) :
    SFLean.Full.Challenge.V3.Final.StiffnessFinalStatement ∧
      SFLean.Full.Challenge.V3.Final.NCRIFinalStatement :=
  SPECF.final_statements_of_supply_provider
    (fun hFK => commonThermalSupply_of_routed hFK hbridge)

end SFLean.Full.W.ROUTE
