module

public import SFLean.Full.Contrib.ARM.Close
public import SFLean.W.ARM.Dict
public import SFLean.W.ARM.Field
public import SFLean.W.ARM.Permutation
public import SFLean.W.ARM03.Basis
public import SFLean.W.ARM04.HeatComparison
public import SFLean.W.ARM05.KernelBounds
public import SFLean.W.ARM06.NativeHeatAction
public import SFLean.W.ARM08.NativePartition
public import SFLean.W.ARM09.SymmetricTrace
public import SFLean.W.ARM10.Basis
public import SFLean.W.ARM11.DistinguishedMinmax
public import SFLean.W.ARM12.Expansion
public import SFLean.W.ARM13.Trace
public import SFLean.W.ARM15.CutoffMass
public import SFLean.W.ARM16.All
public import SFLean.W.ARM17.Insertion
public import SFLean.W.ARM18.Insertion
public import SFLean.W.ARM1801.Solution
public import SFLean.W.ARM19.Nonzero
public import SFLean.W.ARM20.LowModes
public import SFLean.W.ARM21.PlaneWaveMaps
public import SFLean.W.ARM22.PlaneWaveBound
public import SFLean.W.ARM24.FrameTrace
public import SFLean.W.DEDUP.Insertion

@[expose] public section

namespace SFLean.Full.W.CLOSET

open SFLean.Full.Contrib

theorem RemovalStatement_of_open
    (h01 : SFLean.Full.Contrib.DEDUP.FrameEnergyStatement)
    : SFLean.Full.Contrib.SUPT.RemovalStatement := by
  have v0 : SFLean.Full.Contrib.ARM.StartLawStatement := SFLean.Full.W.ARM.StartLawStatement_holds
  have v1 : SFLean.Full.Contrib.ARM.TorusWeakBasisStatement := SFLean.Full.W.ARM03.TorusWeakBasisStatement_holds
  have v2 : SFLean.Full.Contrib.ARM.TorusHeatComparisonStatement := SFLean.Full.W.ARM04.TorusHeatComparisonStatement_holds
  have v3 : SFLean.Full.Contrib.ARM.NativeKernelBoundsStatement := SFLean.Full.W.ARM05.NativeKernelBoundsStatement_holds
  have v4 : SFLean.Full.Contrib.ARM.NativeHeatActionStatement := SFLean.Full.W.ARM06.NativeHeatActionStatement_holds
  have v5 : SFLean.Full.Contrib.ARM.NativePartitionSplitStatement := SFLean.Full.W.ARM08.NativePartitionSplitStatement_holds
  have v6 : SFLean.Full.Contrib.ARM.SymmetricTraceStatement := SFLean.Full.W.ARM09.SymmetricTraceStatement_holds
  have v7 : SFLean.Full.Contrib.ARM.DistinguishedBasisStatement := SFLean.Full.W.ARM10.DistinguishedBasisStatement_holds
  have v8 : SFLean.Full.Contrib.ARM.DistinguishedMinmaxStatement := SFLean.Full.W.ARM11.DistinguishedMinmaxStatement_holds
  have v9 : SFLean.Full.Contrib.ARM.DistinguishedExpansionStatement := SFLean.Full.W.ARM12.DistinguishedExpansionStatement_holds
  have v10 : SFLean.Full.Contrib.ARM.DistinguishedTraceStatement := SFLean.Full.W.ARM13.DistinguishedTraceStatement_holds
  have v11 : SFLean.Full.Contrib.ARM.PermutationSubsumStatement := SFLean.Full.W.ARM.PermutationSubsumStatement_holds
  have v12 : SFLean.Full.Contrib.ARM.FieldWeightComparisonStatement := SFLean.Full.W.ARM.FieldWeightComparisonStatement_holds
  have v13 : SFLean.Full.Contrib.ARM.CutoffMassStatement := SFLean.Full.W.ARM15.CutoffMassStatement_holds
  have v14 : SFLean.Full.Contrib.ARM.NormalizationGradientStatement := SFLean.Full.W.ARM16.NormalizationGradientStatement_holds
  have v15 : SFLean.Full.Contrib.ARM.InsertionDomainStatement := SFLean.Full.W.ARM17.InsertionDomainStatement_holds
  have v16 : SFLean.Full.Contrib.ARM18.KineticFiberIdentityStatement := SFLean.Full.W.ARM1801.KineticFiberIdentityStatement_holds
  have v17 : SFLean.Full.Contrib.ARM.NormalizedInsertionStatement := SFLean.Full.W.ARM18.NormalizedInsertionStatement_of_fiberIdentity v16
  have v18 : SFLean.Full.Contrib.ARM.NonzeroSectorsStatement := SFLean.Full.W.ARM19.NonzeroSectorsStatement_holds
  have v19 : SFLean.Full.Contrib.ARM.LowModesStatement := SFLean.Full.W.ARM20.LowModesStatement_holds
  have v20 : SFLean.Full.Contrib.ARM.PlaneWaveMapsStatement := SFLean.Full.W.ARM21.PlaneWaveMapsStatement_holds
  have v21 : SFLean.Full.Contrib.ARM.PlaneWaveBoundStatement := SFLean.Full.W.ARM22.PlaneWaveBoundStatement_holds
  have v23 : SFLean.Full.Contrib.ARM.FrameEnergyStatement := SFLean.Full.W.DEDUP.arm_FrameEnergyStatement_of_common h01
  have v24 : SFLean.Full.Contrib.ARM.FrameTraceStatement := SFLean.Full.W.ARM24.FrameTraceStatement_holds
  exact SFLean.Full.Contrib.ARM.removal_of_leaves v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v17 v18 v19 v20 v21 v23 v24

end SFLean.Full.W.CLOSET
