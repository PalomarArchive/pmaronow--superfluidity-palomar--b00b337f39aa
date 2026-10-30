module

public import SFLean.Full.Slabs.Package
public import SFLean.W.SLW031.Proof
public import SFLean.W.SLW032.Normalizer
public import SFLean.W.SLW038.PieceMeasurable
public import SFLean.W.SLW037.PieceMoments
public import SFLean.W.SLX006.Laws
public import SFLean.W.SLX007.PieceAdditivity
public import SFLean.W.SLX008.Marginal

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace SFLean.Full.W.CC01.Amp
open SFLean.Full.Slabs

/-- All physical decomposition inputs, assembled from exact proved nodes. -/
theorem physical_inputs : PhysicalInputsStatement := by
  have hP : DecomposedProbabilityStatement :=
    probability_node SFLean.Full.W.SLW031.CutDensityIntegralStatement_holds
      SFLean.Full.W.SLX006.CutProjectionStatement_holds
  have hm : FullSlabMarginalStatement :=
    assemble_full_marginal schedule SFLean.Full.W.SLX008.EverySlabMarginalStatement_holds
  exact assemble_inputs hP (one_slab_probability_of_marginal hP hm)
    SFLean.Full.W.SLW032.NormalizerStatement_holds
    (normalize_kernel_node SFLean.Full.W.SLW032.RawSlabMeasurableStatement_holds
      SFLean.Full.W.SLW032.RawSlabFiniteStatement_holds)
    (coordinate_node SFLean.Full.W.SLW038.PieceMeasurableStatement_holds)
    SFLean.Full.W.SLW010.CatMeasurableStatement_holds
    SFLean.Full.W.SLX006.PairFactorizationStatement_holds
    SFLean.Full.W.SLX007.cat_law hm
    (assemble_scalar_additivity SFLean.Full.W.SLX007.PieceAdditivityStatement_holds sum_split)
    (scalar_moment_node SFLean.Full.W.SLW037.PieceMomentsStatement_holds)

end SFLean.Full.W.CC01.Amp
