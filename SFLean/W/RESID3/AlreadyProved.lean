module

public import SFLean.W.CFD31.Domain
public import SFLean.W.CMM30.MixedField
public import SFLean.W.RESID11.WeightedCovariance
public import SFLean.W.RESID12.PhysicalPair
public import SFLean.W.RESID14.Product
public import SFLean.W.RESID14.Register
public import SFLean.W.RESID209.Correction
public import SFLean.W.RESID214.CompanionPair
public import SFLean.W.RESID219.OneParticle
public import SFLean.W.RESID226.Solution
public import SFLean.W.RESID227.Solution
public import SFLean.W.RESID228.Domain
public import SFLean.W.RESID228.Kinetic
public import SFLean.W.RESID229.ContainerColor
public import SFLean.W.RESID230.ColorPartialTrace

@[expose] public section

namespace SFLean.Full.W.RESID3

theorem CFD31_InsideSliceDomainStatement_holds :
    SFLean.Full.Contrib.CFD31.InsideSliceDomainStatement :=
  SFLean.Full.W.CFD31.InsideSliceDomainStatement_holds

theorem CFD31_OutsideSliceDomainStatement_holds :
    SFLean.Full.Contrib.CFD31.OutsideSliceDomainStatement :=
  SFLean.Full.W.CFD31.OutsideSliceDomainStatement_holds

theorem CMM30_MixedFieldSpeciesStatement_holds :
    SFLean.Full.Contrib.CMM30.MixedFieldSpeciesStatement :=
  SFLean.Full.W.CMM30.MixedFieldSpeciesStatement_holds

theorem RESID11_WeightedMarginalCovarianceStatement_holds :
    SFLean.Full.Contrib.RESID11.WeightedMarginalCovarianceStatement :=
  SFLean.Full.W.RESID11.WeightedMarginalCovarianceStatement_holds

theorem RESID12_ColorMarginalCovarianceStatement_holds :
    SFLean.Full.Contrib.RESID12.ColorMarginalCovarianceStatement :=
  SFLean.Full.W.RESID12.ColorMarginalCovarianceStatement_holds

theorem RESID14_ProductCoordinatesStatement_holds :
    SFLean.Full.Contrib.RESID14.ProductCoordinatesStatement :=
  SFLean.Full.W.RESID14.ProductCoordinatesStatement_holds

theorem RESID14_FiniteRegisterStatement_holds :
    SFLean.Full.Contrib.RESID14.FiniteRegisterStatement :=
  SFLean.Full.W.RESID14.FiniteRegisterStatement_holds

theorem RESID2_ContainerSectorKineticReadoutStatement_holds :
    SFLean.Full.Contrib.RESID2.ContainerSectorKineticReadoutStatement :=
  SFLean.Full.W.RESID228.ContainerSectorKineticReadoutStatement_holds

theorem RESID2_ContainerColorRegisterDilationStatement_holds :
    SFLean.Full.Contrib.RESID2.ContainerColorRegisterDilationStatement :=
  SFLean.Full.W.RESID229.ContainerColorRegisterDilationStatement_holds

theorem RESID2_ContainerColorPartialTraceStatement_holds :
    SFLean.Full.Contrib.RESID2.ContainerColorPartialTraceStatement :=
  SFLean.Full.W.RESID230.ContainerColorPartialTraceStatement_holds

theorem RESID2_ContainerInsertionProductRuleStatement_holds :
    SFLean.Full.Contrib.RESID2.ContainerInsertionProductRuleStatement :=
  SFLean.Full.W.RESID226.ContainerInsertionProductRuleStatement_holds

theorem RESID2_ContainerNormalizationOrthogonalityStatement_holds :
    SFLean.Full.Contrib.RESID2.ContainerNormalizationOrthogonalityStatement :=
  SFLean.Full.W.RESID227.ContainerNormalizationOrthogonalityStatement_holds

theorem RESID209_HalfKernelSectionsStatementV3_holds :
    SFLean.Full.Contrib.RESID209.HalfKernelSectionsStatementV3 :=
  SFLean.Full.W.RESID209.HalfKernelSectionsStatementV3_holds

theorem RESID214_CompanionEigenPairStatement_holds :
    SFLean.Full.Contrib.RESID214.CompanionEigenPairStatement :=
  SFLean.Full.W.RESID214.CompanionEigenPairStatement_holds

theorem RESID219_OneParticleDiscreteSpectrumStatement_holds :
    SFLean.Full.Contrib.RESID219.OneParticleDiscreteSpectrumStatement :=
  SFLean.Full.W.RESID219.OneParticleDiscreteSpectrumStatement_holds

theorem RESID228_ContainerSlicedColorFormStatement_holds :
    SFLean.Full.Contrib.RESID228.ContainerSlicedColorFormStatement :=
  SFLean.Full.W.RESID228.ContainerSlicedColorFormStatement_holds

end SFLean.Full.W.RESID3
