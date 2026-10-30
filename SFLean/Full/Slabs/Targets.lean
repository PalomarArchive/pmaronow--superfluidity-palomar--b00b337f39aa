module

public import SFLean.Full.Slabs.AdapterData
public import SFLean.Full.Slabs.Thermal

@[expose] public section

/-! Package target in the Mathlib-backed statement vocabulary. -/
namespace SFLean.Full.Slabs

def PropIdSlabsPhysicalStatement : Prop :=
  DecomposedProbabilityStatement ∧ CutDensityIntegralStatement ∧ CutProjectionStatement ∧
  SlabKernelStatement ∧ NullCutsStatement ∧ ProductDisintegrationStatement ∧
  CatMeasurableStatement ∧ CatLawStatement ∧ FullSlabMarginalStatement ∧
  PieceMeasurableStatement ∧ PieceAdditivityStatement ∧ PieceMomentsStatement

end SFLean.Full.Slabs
