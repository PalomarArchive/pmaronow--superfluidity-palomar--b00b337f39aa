module

public import SFLean.W.CCAL68.SymmetricTrace
public import SFLean.W.CCAL69.DistinguishedTrace
public import SFLean.W.CFD04.Core
public import SFLean.W.CRM06.Core

@[expose] public section

namespace SFLean.Full.W.CFIX
open SFLean.Full.Contrib

theorem SymmetricTraceStatement_of_residuals
    (hspec : CCAL68.SymmetricSpectralRestrictionStatement)
    (hrows : CCAL68.LabelledHalfRowsStatement)
    (haction : CCAL68.ProjectedHalfRowActionStatement) : CCAL.SymmetricTraceStatement :=
  SFLean.Full.W.CCAL68.SymmetricTraceStatement_of_residuals hspec hrows haction

theorem DistinguishedTraceStatement_of_residuals
    (hspectrum : CCAL69.OldLabelSpectrumStatement)
    (hrows : CCAL69.HalfKernelRowsStatement)
    (haction : CCAL69.ProjectedRowActionStatement) : CCAL.DistinguishedTraceStatement :=
  SFLean.Full.W.CCAL69.DistinguishedTraceStatement_of_residuals hspectrum hrows haction

theorem ContainerCoreStatement_holds : CFD.ContainerCoreStatement :=
  SFLean.Full.W.CFD04.ContainerCoreStatement_holds

theorem EuclideanJetTransportStatement_holds : CRM.EuclideanJetTransportStatement :=
  SFLean.Full.W.CRM06.EuclideanJetTransportStatement_holds

end SFLean.Full.W.CFIX
