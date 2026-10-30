module

public import SFLean.Full.Slabs.Elementary
public import SFLean.Full.Slabs.KernelProofs
public import SFLean.Full.Slabs.Package
public import SFLean.W.LTX011.Allocation
public import SFLean.W.LTX069.Adapter
public import SFLean.W.LTX085.Slabs
public import SFLean.W.SLW005.PathFacts
public import SFLean.W.SLW010.CatMeasurable
public import SFLean.W.SLW032.Finite
public import SFLean.W.SLW032.Measurable
public import SFLean.W.SLW032.Normalizer
public import SFLean.W.SLW037.PieceMoments
public import SFLean.W.SLW039.KernelSymmetry
public import SFLean.W.SLW041.Composition
public import SFLean.W.SLW041.Trace
public import SFLean.W.SLW044.ChainIntegral
public import SFLean.W.SLW046.ProductScaling
public import SFLean.W.SLW047.CutLaws
public import SFLean.W.SLW050.Marginal
public import SFLean.W.SLW051.PairProjection
public import SFLean.W.SLX007.CyclicLaw
public import SFLean.W.SLX007.PieceAdditivity

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.Contrib.CC01.Stiffness

theorem slab_laws :
    SFLean.Full.Slabs.SlabKernelStatement ∧
    SFLean.Full.Slabs.DecomposedProbabilityStatement ∧
    SFLean.Full.Slabs.PairFactorizationStatement ∧
    SFLean.Full.Slabs.FullSlabMarginalStatement ∧
    SFLean.Full.Slabs.NullCutsStatement ∧
    SFLean.Full.Slabs.ProductDisintegrationStatement :=
  SFLean.Full.Slabs.assemble_laws
    SFLean.Full.Slabs.schedule
    SFLean.Full.W.SLW032.RawSlabMeasurableStatement_holds
    SFLean.Full.W.SLW032.RawSlabFiniteStatement_holds
    SFLean.Full.W.SLW032.NormalizerStatement_holds
    SFLean.Full.W.SLW041.KernelCompositionStatement_holds
    SFLean.Full.W.SLW041.DiagonalTraceStatement_holds
    SFLean.Full.W.SLW039.KernelSymmetryStatement_holds
    SFLean.Full.Slabs.normalize_kernel_node
    SFLean.Full.W.SLW044.CyclicIntegralNodeStatement_holds
    SFLean.Full.W.SLW047.CutProjectionNodeStatement_holds
    SFLean.Full.W.SLW047.NullCutsNodeStatement_holds
    SFLean.Full.W.SLW046.ProductScalingNodeStatement_holds
    SFLean.Full.Slabs.probability_node
    SFLean.Full.W.SLW051.PairProjectionNodeStatement_holds
    SFLean.Full.W.SLW050.MarginalIntegrationNodeStatement_holds

theorem slab_inputs : SFLean.Full.Slabs.PhysicalInputsStatement :=
  SFLean.Full.Slabs.assemble_inputs slab_laws.2.1
    (SFLean.Full.Slabs.one_slab_probability_of_marginal slab_laws.2.1 slab_laws.2.2.2.1)
    SFLean.Full.W.SLW032.NormalizerStatement_holds slab_laws.1
    (SFLean.Full.Slabs.coordinate_node SFLean.Full.W.SLW005.piece_measurable)
    SFLean.Full.W.SLW010.CatMeasurableStatement_holds slab_laws.2.2.1
    SFLean.Full.W.SLX007.cat_law slab_laws.2.2.2.1
    (SFLean.Full.Slabs.assemble_scalar_additivity SFLean.Full.W.SLX007.PieceAdditivityStatement_holds
      SFLean.Full.Slabs.sum_split)
    (SFLean.Full.Slabs.scalar_moment_node SFLean.Full.W.SLW037.PieceMomentsStatement_holds)

theorem amplification : SFLean.Full.Torus.OneSlabAmplificationAdapterStatement :=
  SFLean.Full.W.LTX069.amplification_adapter_of_physical slab_inputs slab_laws.1
    SFLean.Full.W.LTX011.AllocationBorelStatement_holds
    SFLean.Full.W.LTX085.SlabsLawAgreementStatement_holds

end SFLean.Full.Contrib.CC01.Stiffness
