module

public import SFLean.Full.Contrib.CC01.NormalCloseInsertion
public import SFLean.Full.Fix2.NINS.Assembly
public import SFLean.Full.Cycles.Assembly
public import SFLean.W.NIX002.Sectors
public import SFLean.W.NIX002.Symmetry
public import SFLean.W.NIX001.Winding
public import SFLean.W.CYW006.Join
public import SFLean.W.PATH013.Domains
public import SFLean.W.PATH008.KernelMeasurable
public import SFLean.W.CYW004.Expansion
public import SFLean.W.CYW006.Orbit
public import SFLean.W.CYW012.Labels
public import SFLean.W.CYW012.StartSplit
public import SFLean.W.CYW009.ProductSplit
public import SFLean.W.CYW010.Product
public import SFLean.W.PATH010.Representative
public import SFLean.W.CYW012.ProductLaw
public import SFLean.W.CYW005.MarkedDeletion
public import SFLean.W.CYW001.SupportedCycleCode
public import SFLean.W.CYW002.Support
public import SFLean.W.CYW003.Coding
public import SFLean.W.CYW003.WeightSum
public import SFLean.W.CYW004.Partition
public import SFLean.W.CYW005.RawDeletion
public import SFLean.W.CYW008.CycleEndpoints
public import SFLean.W.CYW007.JoinDisplacement
public import SFLean.W.CYW008.BoseEndpoints
public import SFLean.W.CYW008.CycleDisplacement

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.CC01
open SFLean.Full.Cycles

theorem normal_cycle_deletion
    (htrace : SFLean.Full.Fix2.OP.TorusDiagonalTraceStatementV2)
    (hconcatenation : CyclicBridgeConcatenationStatement) : CycleDeletionStatement :=
  assemble_deletion
    (SFLean.Full.Fix2.NINS.partition_regularity_v2 (normal_path_trace htrace) normal_heat)
    SFLean.Full.W.CYW006.JoinContinuityStatement_holds
    SFLean.Full.W.PATH013.DomainMeasurableStatement_holds
    SFLean.Full.W.PATH008.EuclideanKernelMeasurableStatement_holds
    SFLean.Full.W.CYW004.RawCycleExpansionStatement_holds
    SFLean.Full.W.CYW006.OrbitEnumerationStatement_holds
    root_partition
    SFLean.Full.W.CYW012.CycleSplitLabelsStatement_holds
    SFLean.Full.W.CYW012.StartProductSplitStatement_holds
    SFLean.Full.W.CYW009.EuclideanProductSplitStatement_holds
    SFLean.Full.W.CYW010.TorusPermutationProductStatement_holds
    SFLean.Full.W.NIX001.euclidean_bridge_split
    SFLean.Full.W.PATH010.BridgeRepresentativeStatement_holds
    hconcatenation
    SFLean.Full.W.CYW012.CycleProductLawStatement_holds
    SFLean.Full.W.CYW005.MarkedDeletionStatement_holds
    SFLean.Full.W.CYW001.SupportedCycleCodeStatement_holds
    SFLean.Full.W.CYW002.MarkedSupportEquivalenceStatement_holds
    SFLean.Full.W.CYW003.MarkedCycleCodingStatement_holds
    SFLean.Full.W.CYW003.MarkedWeightSumStatement_holds
    SFLean.Full.W.CYW004.ComplementPartitionStatement_holds
    SFLean.Full.W.CYW005.RawDeletionBoundStatement_holds

theorem normal_cycle_winding : CycleWindingStatement :=
  assemble_cycle_winding
    SFLean.Full.W.CYW006.OrbitEnumerationStatement_holds
    root_partition
    SFLean.Full.W.CYW008.CycleEndpointsStatement_holds
    SFLean.Full.W.CYW006.JoinContinuityStatement_holds
    SFLean.Full.W.CYW007.JoinDisplacementStatement_holds
    SFLean.Full.Defs.Paths.lift_exists
    SFLean.Full.Defs.Paths.lift_displacement_unique
    SFLean.Full.Defs.Paths.OAIBridge.euclidean_endpoint
    SFLean.Full.W.CYW008.BoseEndpointsStatement_holds
    SFLean.Full.W.CYW008.CycleDisplacementStatement_holds
    SFLean.Full.W.CYW006.JoinEndpointsStatement_holds
    closed_loop_integer
    cycle_integer

end SFLean.Full.Contrib.CC01
