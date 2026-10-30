module

public import SFLean.W.ROUTE.Close
public import SFLean.W.ROUTE.UFKCalibration
public import SFLean.W.ROUTE.UFKDensity
public import SFLean.W.ROUTE.UFKTorusMoment
public import SFLean.W.ROUTE.UFKContainerMoment
public import SFLean.W.UFK.Close

@[expose] public section

namespace SFLean.Full.W.ROUTE

open SFLean.Full.Contrib
open SFLean.Full.Challenge.V2.Stiffness

theorem ufkTorusJointSupply_of_routed
    (hbasis : Contrib.UFK.BasisStatement)
    (hbridge : FRONT08S.SmoothCoreBridgeActionStatement) :
    ∀ s, SUPT.GoodSpatial s → TorusJointSupply s :=
  SUPT.torusJointSupply_of_residuals
    (UFK.P_W_CLOSE2_ScalarFKStatement_of_open hbasis)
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
    (ufkTorusMarkedMoment_of_routed hbasis)

theorem ufkContainerJointSupply_of_routed
    (hbasis : Contrib.UFK.BasisStatement)
    (hbridge : FRONT08S.SmoothCoreBridgeActionStatement) :
    ∀ s, SUPC.GoodSpatialC s → ContainerJointSupply s :=
  Contrib.UFK.P_Contrib_SUPC_containerJointSupply_of_residuals hbasis
    (UFK.P_W_CLOSE2_ContainerRemovalStatement_of_open
      (FRONT08S.LocalBridgeEnergyRepresentationStatement_of_smooth_core hbridge)
      FRONT09.KilledBridgeCompositionStatement_holds)
    (ufkFieldDensity_of_routed hbridge)
    (ufkContainerSpatialCalibration_of_routed hbridge)
    UFK.P_W_CLOSE2_ContainerSlabLawStatement_holds
    CLOSE2.FreeCutoffStatement_holds
    CLOSE2.GaussianEtaStatement_holds
    CLOSE2.GaussianGapStatement_holds
    ufkContainerMarkedMoment_holds

theorem commonThermalSupply_of_UFK_routed
    (hE : Contrib.UFK.EuclideanStatement)
    (hP : Contrib.UFK.PeriodicEnergyStatement)
    (hbridge : FRONT08S.SmoothCoreBridgeActionStatement) :
    CommonThermalSupplyStatement := by
  have hbasis : Contrib.UFK.BasisStatement := ⟨hE, UFK.periodicStatement_of_energy hP⟩
  obtain ⟨s, hs⟩ := SUPC.goodSpatialC_exists
  exact ⟨s, SUPT.goodSpatial_numerical hs.1,
    ufkTorusJointSupply_of_routed hbasis hbridge s hs.1,
    ufkContainerJointSupply_of_routed hbasis hbridge s hs⟩

theorem ufkEuclideanStatement_of_HFK (hFK : BHYP.FeynmanKacStatement) :
    Contrib.UFK.EuclideanStatement := by
  intro N κ hκ G hG _ V hV M hM hbound
  exact hFK.1 (Operators.Direction N) κ (UFK.rates13_pos hκ) G hG V hV M hM hbound

theorem ufkPeriodicEnergyStatement_of_HFK (hFK : BHYP.FeynmanKacStatement) :
    Contrib.UFK.PeriodicEnergyStatement := by
  intro N L κ hκ G hG V hV M hM hbound
  exact (hFK.2.1 (Operators.Direction N) L κ (UFK.rates13_pos hκ)
    G hG V hV M hM hbound).2

theorem commonThermalSupply_of_HFK_UFK_routed
    (hFK : BHYP.FeynmanKacStatement)
    (hbridge : FRONT08S.SmoothCoreBridgeActionStatement) :
    CommonThermalSupplyStatement :=
  commonThermalSupply_of_UFK_routed
    (ufkEuclideanStatement_of_HFK hFK) (ufkPeriodicEnergyStatement_of_HFK hFK) hbridge

end SFLean.Full.W.ROUTE
