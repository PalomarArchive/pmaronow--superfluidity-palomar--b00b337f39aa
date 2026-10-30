module

public import SFLean.W.CLOSE3.SUPTFieldDensity
public import SFLean.W.CLOSE3.SUPTSpatialCalibration
public import SFLean.W.CLOSE3.SUPTMarkedMoment
public import SFLean.W.CLOSE3.SUPCRemoval
public import SFLean.W.CLOSE3.SUPCFieldDensity
public import SFLean.W.CLOSE3.SUPCSpatialCalibration
public import SFLean.W.CLOSE3.SUPCMarkedMoment

@[expose] public section

namespace SFLean.Full.W.CLOSE3

open SFLean.Full.Contrib
open SFLean.Full.Challenge.V2.Stiffness

theorem torusJointSupply_of_open
    (hFK : BHYP.FeynmanKacStatement)
    (hselector : FRONT07S.FastSeriesDisagreementStatement)
    (hbridge : FRONT08S.SmoothCoreBridgeActionStatement) :
    ∀ s, SUPT.GoodSpatial s → TorusJointSupply s :=
  SUPT.torusJointSupply_of_residuals
    (CLOSE2.ScalarFKStatement_of_open hFK)
    CLOSE2.ProductTraceStatement_holds
    CLOSE2.EntropySSAStatement_holds
    CLOSE2.MixtureDPIStatement_holds
    CLOSE2.RemovalStatement_holds
    (FieldDensityStatement_of_open hbridge)
    (SpatialCalibrationStatement_of_open hselector hbridge)
    CLOSE2.SlabLawStatement_holds
    CLOSE2.FreeCutoffStatement_holds
    CLOSE2.ObservableMeasurabilityStatement_holds
    CLOSE2.GaussianEtaStatement_holds
    CLOSE2.GaussianGapStatement_holds
    (MarkedMomentStatement_of_HFK hFK)

theorem containerJointSupply_of_open
    (hFK : BHYP.FeynmanKacStatement)
    (hselector : FRONT07S.FastSeriesDisagreementStatement)
    (hbridge : FRONT08S.SmoothCoreBridgeActionStatement) :
    ∀ s, SUPC.GoodSpatialC s → ContainerJointSupply s :=
  SUPC.containerJointSupply_of_residuals hFK
    (ContainerRemovalStatement_of_open hbridge)
    (ContainerFieldDensityStatement_of_open hbridge)
    (ContainerSpatialCalibrationStatement_of_open hselector hbridge)
    CLOSE2.ContainerSlabLawStatement_holds
    CLOSE2.FreeCutoffStatement_holds
    CLOSE2.GaussianEtaStatement_holds
    CLOSE2.GaussianGapStatement_holds
    ContainerMarkedMomentStatement_holds

theorem commonThermalSupply_of_open
    (hFK : BHYP.FeynmanKacStatement)
    (hselector : FRONT07S.FastSeriesDisagreementStatement)
    (hbridge : FRONT08S.SmoothCoreBridgeActionStatement) :
    CommonThermalSupplyStatement := by
  obtain ⟨s, hs⟩ := SUPC.goodSpatialC_exists
  exact ⟨s, SUPT.goodSpatial_numerical hs.1,
    torusJointSupply_of_open hFK hselector hbridge s hs.1,
    containerJointSupply_of_open hFK hselector hbridge s hs⟩

theorem final_of_open
    (hselector : FRONT07S.FastSeriesDisagreementStatement)
    (hbridge : FRONT08S.SmoothCoreBridgeActionStatement) :
    SFLean.Full.Challenge.V3.Final.StiffnessFinalStatement ∧
      SFLean.Full.Challenge.V3.Final.NCRIFinalStatement :=
  SPECF.final_statements_of_supply_provider
    (fun hFK => commonThermalSupply_of_open hFK hselector hbridge)

end SFLean.Full.W.CLOSE3
