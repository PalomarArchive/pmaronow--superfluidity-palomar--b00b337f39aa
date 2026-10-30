module

public import SFLean.Full.NCRI.LocalAssembly
public import SFLean.Full.NCRI.InsertionRefinements
public import SFLean.W.LNX040.NormalizerPositive
public import SFLean.W.LNX041.Disintegration
public import SFLean.W.LNX046.CrossedMidpoint
public import SFLean.W.LNX046.SourceRate
public import SFLean.W.SLW003.FullObservableMoments
public import SFLean.W.LNX027.ResidualThirdMoment
public import SFLean.W.LNX029.Endpoint
public import SFLean.W.LNX029.MeshTail
public import SFLean.W.LNX028.Final
public import SFLean.W.LNX030.FirstHalf
public import SFLean.W.LNX030.Reversal
public import SFLean.W.LNX045.Borel
public import SFLean.W.LNX031.Normalization
public import SFLean.W.LNX043.NearbyRows
public import SFLean.W.LNX032.InsertionUnion
public import SFLean.W.LNX044.Midpoint
public import SFLean.W.LNX044.HalfProbabilities
public import SFLean.W.LNX021.CellGeometry
public import SFLean.W.LNX033.ActiveCells
public import SFLean.W.LNX035.Exposure
public import SFLean.W.LNX034.Marked
public import SFLean.W.LNX035.Tables
public import SFLean.W.LNX036.Eligibility
public import SFLean.W.LNX038.Invariance
public import SFLean.W.LNX038.Coordinates
public import SFLean.W.LNX039.Matching
public import SFLean.W.LNX038.BridgeProduct
public import SFLean.W.LNX042.Conditional
public import SFLean.W.LNX042.Range
public import SFLean.W.LNX043.DistantAvoidance
public import SFLean.W.LNX049.RowNormalizer
public import SFLean.W.LNX047.FiniteProductResampling
public import SFLean.W.LNX045.RowLaw

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.CC01.NCRI
open SFLean.Full.NCRI

/-- The remaining source-row obligation is its physical conditional-law identity. -/
def SourceRowIdentityStatement : Prop :=
  ∀ p : Local.Parameters, Local.standing p →
    (configuration p.Ω p.N (Local.side p) (Local.r p)).Nonempty → ∀ i : Local.Row p,
    let μ := (Local.markedSlab p).restrict {z | i ∈ Local.rows p (Local.expose p z)}
    μ.map (fun z => (Local.sourceKey p i z, Local.pathOf p z.1 i)) =
      (μ.map (Local.sourceKey p i)).compProd (Local.sourceRowKernel p i)

theorem source_row_disintegration (h : SourceRowIdentityStatement) :
    Local.SourceRowDisintegrationStatement := by
  intro p hp hcfg i
  obtain ⟨hkernel, hmarkov, hkey⟩ := SFLean.Full.W.LNX045.sourceRowDisintegration_initial p i
  exact ⟨hkernel, hmarkov, hkey, h p hp hcfg i⟩

theorem local_package_from_leaves
    (hFactor : Local.ReferenceFactorizationStatement)
    (hSource : Local.SourceRowDisintegrationStatement)
    (hVulnerable : Local.VulnerableTailStatement)
    (hFullCollision : Local.CollisionReversalAssemblyStatement) : Local.PackageStatement := by
  have hPositive := SFLean.Full.W.LNX040.normalizerPositive_of_factorization
    hFactor SFLean.Full.W.LNX039.MatchingBorelStatement_holds SFLean.Full.W.LNX035.AllocationBorelStatement_holds
  have hDisintegration := SFLean.Full.W.LNX041.disintegration_of_local_nodes
    hFactor hPositive SFLean.Full.W.LNX042.ConditionalKernelStatement_holds SFLean.Full.W.LNX035.AllocationBorelStatement_holds SFLean.Full.W.LNX039.MatchingBorelStatement_holds
  have hInsertion := Local.slab_insertion
    SFLean.Full.W.SLW003.euclidean_bridge_split
    SFLean.Full.W.LNX027.ResidualThirdMomentStatement_holds
    SFLean.Full.W.LNX029.EndpointExclusionStatement_holds
    SFLean.Full.W.LNX029.MeshTailStatement_holds
    SFLean.Full.W.LNX028.IntervalCollisionStatement_holds
    SFLean.Full.W.LNX030.FirstHalfCollisionStatement_holds
    SFLean.Full.W.LNX030.BridgeReversalStatement_holds
    SFLean.Full.W.LNX045.halfBorel
    hFullCollision
    SFLean.Full.W.LNX031.CollisionNormalizationStatement_holds
    SFLean.Full.W.LNX043.NearbyRowsStatement_holds
    SFLean.Full.W.LNX032.InsertionUnionStatement_holds
  exact Local.local_package
    (SFLean.Full.W.LNX033.ActiveCellsStatement_holds)
    (SFLean.Full.W.LNX045.halfBorel)
    (SFLean.Full.W.LNX035.AllocationBorelStatement_holds)
    (SFLean.Full.W.LNX034.SlabMarginalStatement_holds)
    (SFLean.Full.W.LNX035.TablesStatement_holds)
    (SFLean.Full.W.LNX036.RetainedEligibilityStatement_holds)
    (SFLean.Full.W.LNX036.FrozenEligibilityStatement_holds)
    (SFLean.Full.W.LNX038.allocation_invariance_holds)
    (SFLean.Full.W.LNX038.encoding_holds)
    (SFLean.Full.W.LNX038.permutation_extension_holds)
    (hFactor)
    (SFLean.Full.W.LNX039.MatchingBorelStatement_holds)
    (SFLean.Full.W.LNX038.normalizer_finite_holds)
    (hPositive)
    (SFLean.Full.W.LNX042.ConditionalKernelStatement_holds)
    (hDisintegration)
    (SFLean.Full.W.LNX042.RetainedRangeStatement_holds)
    (SFLean.Full.W.LNX043.DistantAvoidanceStatement_holds)
    (SFLean.Full.W.LNX043.NearbyRowsStatement_holds)
    (SFLean.Full.W.LNX044.HalfProbabilitiesStatement_holds)
    (SFLean.Full.W.LNX044.MidpointFactorizationStatement_holds)
    (SFLean.Full.W.LNX046.crossed_mass_of_predecessors SFLean.Full.W.LNX044.MidpointFactorizationStatement_holds SFLean.Full.W.LNX044.HalfProbabilitiesStatement_holds SFLean.Full.W.LNX021.CellGeometryStatement_holds)
    (hInsertion)
    (hSource)
    (SFLean.Full.W.LNX046.source_rate_identity_of_disintegration hSource)
    (SFLean.Full.W.LNX049.RowNormalizerStatement_holds)
    (SFLean.Full.W.LNX047.FiniteProductResamplingStatement_holds)
    (hVulnerable)

end SFLean.Full.Contrib.CC01.NCRI
