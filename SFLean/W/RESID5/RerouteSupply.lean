module

public import SFLean.W.RESID3.RerouteSupply
public import SFLean.W.RESID317.Smoothing

@[expose] public section

namespace SFLean.Full.W.RESID5
open SFLean.Full.Contrib

theorem SpatialCalibrationStatement_of_open
    (h03 : SFLean.Full.Contrib.ACAL17.OneParticleFiniteBridgeTraceStatement)
    (h04 : SFLean.Full.Contrib.DEDUP02.ContainerTensorHeatStatement)
    (h06 : SFLean.Full.Contrib.DEDUP.NormalizationGradientStatement)
    (h07 : SFLean.Full.Contrib.DEDUP06.InsertionProductRuleStatement)
    (h08 : SFLean.Full.Contrib.DEDUP06.NormalizationOrthogonalityStatement)
    (h01 : SFLean.Full.Contrib.DEDUP.FrameEnergyStatement)
    (h09 : SFLean.Full.Contrib.DEDUP12.LabelledKernelStatement)
    (h10 : SFLean.Full.Contrib.DEDUP12.SymmetricMinmaxTraceStatement)
    (h11 : SFLean.Full.Contrib.DEDUP12.DistinguishedMinmaxTraceStatement)
    (h05 : SFLean.Full.Contrib.ACAL19.BosonicHeatCompressionStatement)
    (h19 : SFLean.Full.Contrib.ACAL20.SliceKernelIdentificationStatement)
    (h20 : SFLean.Full.Contrib.ACAL21.TensorBasesStatement)
    (h21 : SFLean.Full.Contrib.ACAL21.MarginalCompositionStatement)
    (h22 : SFLean.Full.Contrib.ACAL21.ProductKernelTraceStatement)
    (h23 : SFLean.Full.Contrib.ACAL28.SeparatedTensorDomainStatement)
    (h12 : SFLean.Full.Contrib.DEDUP16.InsideSliceDomainStatement)
    (h13 : SFLean.Full.Contrib.DEDUP16.OutsideSliceDomainStatement)
    (h14 : SFLean.Full.Contrib.DEDUP16.ColorSlicePairingStatement)
    (h15 : SFLean.Full.Contrib.DEDUP17.SectorKineticReadoutStatement)
    (h16 : SFLean.Full.Contrib.AFD28.KernelPositionMarginalStatement)
    (h17 : SFLean.Full.Contrib.DEDUP18.ColorRegisterDilationStatement)
    (h18 : SFLean.Full.Contrib.DEDUP18.ColorPartialTraceStatement)
    (h24 : SFLean.Full.Contrib.ACAL37.CovarianceKernelStatement)
    (h26 : SFLean.Full.Contrib.ACAL38.MultiplierKernelTraceBoundStatement)
    (h27 : SFLean.Full.Contrib.ACAL38.HalfKernelSandwichTraceBoundStatement)
    (h28 : SFLean.Full.Contrib.ACAL39.SandwichIntegralStatement)
    (h29 : SFLean.Full.Contrib.ACAL42.KernelEnsembleEnergyStatement)
    (h30 : SFLean.Full.Contrib.ACAL42.KernelEnsemblePositionStatement)
    (h31 : SFLean.Full.Contrib.ACAL42.CompanionEnergyStatement)
    (h32 : SFLean.Full.Contrib.ACAL43.PositionCellOperatorsStatement)
    (h33 : SFLean.Full.Contrib.ACAL43.CoordinateThermodynamicsStatement)
    (h34 : SFLean.Full.Contrib.ACAL44.HalfKernelColumnsStatement)
    (h35 : SFLean.Full.Contrib.ACAL44.CovarianceKernelStatement)
    (h36 : SFLean.Full.Contrib.ACAL45.KernelTraceConvergenceStatement)
    (h37 : SFLean.Full.Contrib.ACAL45.PhysicalGibbsRelativeIdentityStatement)
    (h38 : SFLean.Full.Contrib.ACAL50.ColorCellRetentionStatement)
    (h39 : SFLean.Full.Contrib.ACAL50.ColorCloseRetentionStatement)
    (h40 : SFLean.Full.Contrib.ACAL02.HalfKernelExpansionStatement)
    : SFLean.Full.Contrib.SUPT.SpatialCalibrationStatement := by
  exact SFLean.Full.W.RESID3.SpatialCalibrationStatement_of_open
    h03 h04 h06 h07 h08 h01 h09 h10 h11 h05 h19 h20 h21 h22 h23 h12 h13 h14 h15 h16 h17 h18 h24 SFLean.Full.W.RESID317.GibbsRootJetSummabilityStatement_holds h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40

theorem torusJointSupply_of_open
    (hFK : SFLean.Full.Contrib.BHYP.FeynmanKacStatement)
    (h01 : SFLean.Full.Contrib.DEDUP.FrameEnergyStatement)
    (h02 : SFLean.Full.Contrib.AFD08.WeakFieldHeatActionStatement)
    (h03 : SFLean.Full.Contrib.ACAL17.OneParticleFiniteBridgeTraceStatement)
    (h04 : SFLean.Full.Contrib.DEDUP02.ContainerTensorHeatStatement)
    (h05 : SFLean.Full.Contrib.ACAL19.BosonicHeatCompressionStatement)
    (h06 : SFLean.Full.Contrib.DEDUP.NormalizationGradientStatement)
    (h07 : SFLean.Full.Contrib.DEDUP06.InsertionProductRuleStatement)
    (h08 : SFLean.Full.Contrib.DEDUP06.NormalizationOrthogonalityStatement)
    (h09 : SFLean.Full.Contrib.DEDUP12.LabelledKernelStatement)
    (h10 : SFLean.Full.Contrib.DEDUP12.SymmetricMinmaxTraceStatement)
    (h11 : SFLean.Full.Contrib.DEDUP12.DistinguishedMinmaxTraceStatement)
    (h12 : SFLean.Full.Contrib.DEDUP16.InsideSliceDomainStatement)
    (h13 : SFLean.Full.Contrib.DEDUP16.OutsideSliceDomainStatement)
    (h14 : SFLean.Full.Contrib.DEDUP16.ColorSlicePairingStatement)
    (h15 : SFLean.Full.Contrib.DEDUP17.SectorKineticReadoutStatement)
    (h16 : SFLean.Full.Contrib.AFD28.KernelPositionMarginalStatement)
    (h17 : SFLean.Full.Contrib.DEDUP18.ColorRegisterDilationStatement)
    (h18 : SFLean.Full.Contrib.DEDUP18.ColorPartialTraceStatement)
    (h19 : SFLean.Full.Contrib.ACAL20.SliceKernelIdentificationStatement)
    (h20 : SFLean.Full.Contrib.ACAL21.TensorBasesStatement)
    (h21 : SFLean.Full.Contrib.ACAL21.MarginalCompositionStatement)
    (h22 : SFLean.Full.Contrib.ACAL21.ProductKernelTraceStatement)
    (h23 : SFLean.Full.Contrib.ACAL28.SeparatedTensorDomainStatement)
    (h24 : SFLean.Full.Contrib.ACAL37.CovarianceKernelStatement)
    (h26 : SFLean.Full.Contrib.ACAL38.MultiplierKernelTraceBoundStatement)
    (h27 : SFLean.Full.Contrib.ACAL38.HalfKernelSandwichTraceBoundStatement)
    (h28 : SFLean.Full.Contrib.ACAL39.SandwichIntegralStatement)
    (h29 : SFLean.Full.Contrib.ACAL42.KernelEnsembleEnergyStatement)
    (h30 : SFLean.Full.Contrib.ACAL42.KernelEnsemblePositionStatement)
    (h31 : SFLean.Full.Contrib.ACAL42.CompanionEnergyStatement)
    (h32 : SFLean.Full.Contrib.ACAL43.PositionCellOperatorsStatement)
    (h33 : SFLean.Full.Contrib.ACAL43.CoordinateThermodynamicsStatement)
    (h34 : SFLean.Full.Contrib.ACAL44.HalfKernelColumnsStatement)
    (h35 : SFLean.Full.Contrib.ACAL44.CovarianceKernelStatement)
    (h36 : SFLean.Full.Contrib.ACAL45.KernelTraceConvergenceStatement)
    (h37 : SFLean.Full.Contrib.ACAL45.PhysicalGibbsRelativeIdentityStatement)
    (h38 : SFLean.Full.Contrib.ACAL50.ColorCellRetentionStatement)
    (h39 : SFLean.Full.Contrib.ACAL50.ColorCloseRetentionStatement)
    (h40 : SFLean.Full.Contrib.ACAL02.HalfKernelExpansionStatement)
    (h41 : SFLean.Full.Contrib.AMM12.FirstHalfBridgeDominationStatement)
    (h42 : SFLean.Full.Contrib.AMM12.ExitLaplaceExtensionStatement)
    (h43 : ∀ P : SFLean.Full.Fix2.SAND.PathJob, SFLean.Full.Fix2.SAND.PathSectorConstructionStatementV2 P)
    (h44 : ∀ (P : SFLean.Full.Fix2.SAND.PathJob) (D : SFLean.Full.Fix2.SAND.SectorData (d := 3) P.geometry), SFLean.Full.Fix2.SAND.CanonicalSectorHeatBindingStatementV2 P D.K)
    (h45 : SFLean.Full.Contrib.AMM20.NativeCoreStabilityStatement)
    (h46 : SFLean.Full.Contrib.AMM24.TiltedHalfKernelStatement)
    (h47 : SFLean.Full.Contrib.AMM24.MixedHalfConvolutionStatement)
    (h48 : SFLean.Full.Contrib.AMM25.LoopInsertionStatement)
    : ∀ s, SUPT.GoodSpatial s → SFLean.Full.Challenge.V2.Stiffness.TorusJointSupply s := by
  exact SFLean.Full.W.RESID3.torusJointSupply_of_open
    hFK h01 h02 h03 h04 h05 h06 h07 h08 h09 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 SFLean.Full.W.RESID317.GibbsRootJetSummabilityStatement_holds h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48

end SFLean.Full.W.RESID5
