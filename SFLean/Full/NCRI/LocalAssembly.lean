module

public import SFLean.Full.NCRI.LocalNodes

@[expose] public section

/-! Assemble the local package from its individual closed contracts. -/
noncomputable section
namespace SFLean.Full.NCRI.Local

theorem local_package (hActive : ActiveCellsStatement) (hHalf : HalfBorelStatement)
    (hAllocation : AllocationBorelStatement) (hSlab : SlabMarginalStatement) (hTables : TablesStatement)
    (hRetained : RetainedEligibilityStatement) (hFrozen : FrozenEligibilityStatement)
    (hWeights : AllocationInvarianceStatement) (hEncoding : EncodingStatement)
    (hPerm : PermutationExtensionStatement) (hFactor : ReferenceFactorizationStatement)
    (hBorel : MatchingBorelStatement) (hFinite : NormalizerFiniteStatement)
    (hPositive : NormalizerPositiveStatement) (hKernel : ConditionalKernelStatement)
    (hDisintegration : DisintegrationStatement) (hRange : RetainedRangeStatement)
    (hDistant : DistantAvoidanceStatement) (hNearby : NearbyRowsStatement)
    (hHalfProb : HalfProbabilitiesStatement) (hMidpoint : MidpointFactorizationStatement)
    (hCrossed : CrossedMassStatement) (hInsertion : SlabInsertionStatement)
    (hSource : SourceRowDisintegrationStatement) (hRate : SourceRateIdentityStatement)
    (hRowNorm : RowNormalizerStatement) (hTarget : FiniteProductResamplingStatement)
    (hVulnerable : VulnerableTailStatement) : PackageStatement :=
  ⟨hActive,hHalf,hAllocation,hSlab,hTables,hRetained,hFrozen,hWeights,hEncoding,hPerm,hFactor,
    hBorel,hFinite,hPositive,hKernel,hDisintegration,half_range,hRange,hDistant,hNearby,
    hHalfProb,hMidpoint,hCrossed,hInsertion,hSource,hRate,hRowNorm,hTarget,hVulnerable⟩

end SFLean.Full.NCRI.Local
