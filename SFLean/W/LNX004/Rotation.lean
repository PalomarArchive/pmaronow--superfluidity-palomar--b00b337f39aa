module

public import SFLean.Full.NCRI.AreaInputs
public import SFLean.Full.Area.RotationProofs
public import SFLean.W.ARW030.BridgeLaw
public import SFLean.W.ARW034.GaussianProjection
public import SFLean.W.ARW035.GaussianRotation
public import SFLean.W.ARW036.CoefficientRotation
public import SFLean.W.ARW037.SeriesRotation
public import SFLean.W.ARW038.RotationGeometry
public import SFLean.W.ARW039.ProductBridge
public import SFLean.W.ARW040.Rotation
public import SFLean.W.ARW042.RotationTransfer
public import SFLean.W.PATH013.Domains
public import SFLean.W.PATH013.Winding
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

noncomputable section

open MeasureTheory

namespace SFLean.Full.W.LNX004

theorem bridge_rotation : SFLean.Full.Area.BridgeRotationStatement := by
  have hgaussian := SFLean.Full.W.ARW035.GaussianVectorRotationTransferStatement_holds
    SFLean.Full.W.ARW034.GaussianVectorProjectionStatement_holds
  have hwiener := SFLean.Full.W.ARW042.WienerRotationTransferStatement_holds
    hgaussian SFLean.Full.W.ARW036.CoefficientRotationStatement_holds
    SFLean.Full.W.ARW037.SeriesRotationStatement_holds
    SFLean.Full.Defs.Paths.OAIBridge.gaussian_series
  exact SFLean.Full.W.ARW042.BridgeRotationTransferStatement_holds hwiener
    SFLean.Full.W.ARW030.BridgeLawRepresentationStatement_holds

theorem RotationLawStatement_holds : SFLean.Full.NCRI.RotationLawStatement := by
  intro Ω N L a T Q hΩ _hN _ha _hconfig _hproper
  have h := SFLean.Full.Area.normalized_container_rotation
    SFLean.Full.W.ARW040.RawContainerRotationStatement_holds
    SFLean.Full.W.ARW038.ConfigurationRotationGeometryStatement_holds
    SFLean.Full.W.ARW039.ProductBridgeRotationStatement_holds
    bridge_rotation SFLean.Full.W.PATH013.measurable_euclideanBridge
    SFLean.Full.W.PATH013.DomainMeasurableStatement_holds
    N L a Ω (SFLean.Full.NCRI.beta T) Q hΩ.1
  exact ⟨h.2.measurable, h.1, h.2.map_eq.symm⟩

end SFLean.Full.W.LNX004
