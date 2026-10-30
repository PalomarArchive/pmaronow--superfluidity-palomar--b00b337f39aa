module

public import SFLean.W.CCAL.Energy
public import SFLean.W.CCAL.Dict
public import SFLean.W.CCAL59.BulkOrbital
public import SFLean.W.CCAL61.DenseCellCount
public import SFLean.W.CCAL62.Energy
public import SFLean.W.CCAL64.DenseEnergy
public import SFLean.W.CFIX.Sparse.SparseMass

@[expose] public section

namespace SFLean.Full.W.CFIX
open SFLean.Full.Contrib

theorem MinmaxIdentificationStatement_holds : CCAL.MinmaxIdentificationStatement :=
  SFLean.Full.W.CCAL.MinmaxIdentificationStatement_holds

theorem CentralBumpStatement_holds : CCAL.CentralBumpStatement :=
  SFLean.Full.W.CCAL.CentralBumpStatement_holds

theorem FillingSpectrumStatement_holds : CCAL.FillingSpectrumStatement :=
  SFLean.Full.W.CCAL.FillingSpectrumStatement_holds

theorem TwoColorStatement_holds : CCAL.TwoColorStatement :=
  SFLean.Full.W.CCAL.TwoColorStatement_holds

theorem WeakProductStatement_holds : CCAL.WeakProductStatement :=
  SFLean.Full.W.CCAL.WeakProductStatement_holds

theorem SimpleApproximationStatement_holds : CCAL.SimpleApproximationStatement :=
  SFLean.Full.W.CCAL.SimpleApproximationStatement_holds

theorem CloseComparisonStatement_holds : CCAL.CloseComparisonStatement :=
  SFLean.Full.W.CCAL.CloseComparisonStatement_holds

theorem CloseMomentStatement_holds : CCAL.CloseMomentStatement :=
  SFLean.Full.W.CCAL.CloseMomentStatement_holds

theorem ConfigurationLawStatement_holds : CCAL.ConfigurationLawStatement :=
  SFLean.Full.W.CCAL.ConfigurationLawStatement_holds

theorem OpenGeometryStatement_holds : CCAL.OpenGeometryStatement :=
  SFLean.Full.W.CCAL.OpenGeometryStatement_holds

theorem InteriorGeometryStatement_holds : CCAL.InteriorGeometryStatement :=
  SFLean.Full.W.CCAL.InteriorGeometryStatement_holds

theorem ShapeOrbitalStatement_holds : CCAL.ShapeOrbitalStatement :=
  SFLean.Full.W.CCAL.ShapeOrbitalStatement_holds

theorem CellDictionaryStatement_holds : CCAL.CellDictionaryStatement :=
  SFLean.Full.W.CCAL.CellDictionaryStatement_holds

theorem CloseDictionaryStatement_holds : CCAL.CloseDictionaryStatement :=
  SFLean.Full.W.CCAL.CloseDictionaryStatement_holds

theorem SpatialEventMeasurabilityStatement_holds : CCAL.SpatialEventMeasurabilityStatement :=
  SFLean.Full.W.CCAL.SpatialEventMeasurabilityStatement_holds

theorem VolumeKineticVectorStatement_holds : CCAL.VolumeKineticVectorStatement :=
  SFLean.Full.W.CCAL.VolumeKineticVectorStatement_holds

theorem GlobalKineticStatement_holds : CCAL.GlobalKineticStatement :=
  SFLean.Full.W.CCAL.GlobalKineticStatement_holds

theorem BulkOrbitalNormalizationStatement_holds : CCAL.BulkOrbitalNormalizationStatement :=
  SFLean.Full.W.CCAL59.BulkOrbitalNormalizationStatement_holds

theorem DenseCellCountStatement_holds : CCAL.DenseCellCountStatement :=
  SFLean.Full.W.CCAL61.DenseCellCountStatement_holds

theorem GridCellEnergyStatement_holds : CCAL.GridCellEnergyStatement :=
  SFLean.Full.W.CCAL62.GridCellEnergyStatement_holds

theorem DenseEnergyStatement_holds : CCAL.DenseEnergyStatement :=
  SFLean.Full.W.CCAL64.DenseEnergyStatement_holds

end SFLean.Full.W.CFIX
