module

public import SFLean.Full.Winding.ScalingNodes

@[expose] public section

/-! Proved assembly of the physical winding package from explicit closed leaves.
Every remaining analytic or probabilistic obligation is visible as an argument.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SFLean.Full.Winding
open SFLean.Full.Defs.Paths

theorem assemble_subgaussian
    (hgauss : GaussianLatticeBoundStatement) (hend : EuclideanEndpointStatement)
    (hdom : DomainMeasurableStatement) (hsmall : BridgeSmallBallStatement)
    (hfinite : NormalizerFiniteStatement) (hpositive : NormalizerPositiveStatement)
    (hjoint : EuclideanKernelMeasurableStatement) (hrep : BridgeRepresentativeStatement)
    (hsplit : EuclideanBridgeSplitStatement) (hkilled : TorusKilledSplitStatement)
    (hsymm : TorusKilledSymmetryStatement) (hboson : SymmetrizedKernelSplitStatement)
    (htrans : KernelTranslationStatement) (hdiag : PartitionDiagonalStatement)
    (hfactor : OverlapFactorizationStatement) (hhaar : TranslationPreservingStatement)
    (hborel : KernelBorelStatement) (hcs : OverlapCauchyStatement) (hperiod : OverlapLatticeStatement)
    (hlift : LiftExistsStatement) (hunique : LiftDisplacementUniqueStatement)
    (hdisp : LiftDisplacementMeasurableStatement) (hwmeas : WindingMeasurableStatement)
    (hsector : WindingSectorStatement) (hshear : NormalizedShearStatement)
    (hsquare : GaussianSquareStatement) (hweighted : WeightedShearStatement)
    (hsurvive : ShearSurvivalStatement) (hsectorShear : SectorShearStatement)
    (hraw : RawLaplaceStatement) (hnormalize : LaplaceNormalizeStatement) (hlattice : LatticeShearStatement)
    (hsignedBridge : SignedBridgeStatement) (hsignedRaw : SignedRawLawStatement)
    (hsignedW : WindingSignedStatement) (hsignedLaw : SignedWindingLawStatement)
    (hsignedMom : SymmetryMomentsStatement) : ThmIdSubgaussianStatement := by
  intro N L a β hstd
  have hz := hpositive hdom hsmall N L a β hstd
  have hf := hfinite hgauss hend N L a β hstd
  have hp := bose_probability N L a β hz hf
  have hw := hwmeas hdisp N L
  have ho := assemble_overlap hjoint hrep hdom hsplit hkilled hsymm hboson htrans
    hdiag hfactor hhaar hborel hcs hperiod N L a β hstd hf
  have hi (t : R3) : laplace (bose N L a β) (winding N L) t =
      gaussianBound N L β t * overlap N L a β (shearVector L β t) / partition N L a β := by
    rw [hnormalize N L a β t,
      hraw hlift hunique hend hsector hshear hsquare hweighted hsurvive hsectorShear
        hjoint hrep hdom hdisp hwmeas N L a β t]
  have hl := laplace_of_overlap N L a β hz hf ho hi hlattice
  have hm (t : R3) := (hl t).2.2.1
  have hmem := winding_memLp N L a β hp hw hm
  have hsig := hsignedLaw hsignedBridge hrep hdom hsignedRaw hlift hunique hsignedW hdisp hwmeas N L a β
  exact ⟨⟨hz, hf, hp, hw, hmem⟩, ho, hl, hsignedMom N L a β hp hw hmem hsig,
    variance_of_laplace N L a β hp hw hm⟩

/-- Theorem 1.3 is the MGF projection of Theorem 3.10 in full. -/
theorem assemble_main_winding (hmain : ThmIdSubgaussianStatement) : ThmMainWindingStatement := by
  intro N L a β hstd t
  exact ((hmain N L a β hstd).2.2.1 t).2.2.1

theorem assemble_scaling (hmain : ThmIdSubgaussianStatement) (htails : CorIdTailsStatement)
    (hfinite : FiniteScalingStatement) (htransport : ScaledLawTransportStatement)
    (hlaplace : ScaledLaplaceLawStatement) (hmoment : GenericRadialMomentStatement)
    (htight : TightnessFromMomentsStatement) (hweak : WeakLaplaceStatement)
    (hsymmetric : WeakSymmetryStatement) (hcompact : CompactScalingStatement)
    (hlower : ScaledLowerTailStatement) (hweakMom : WeakMomentTransportStatement)
    (hcov : ScaledLimitCovarianceStatement) : CorIdScalingStatement := by
  intro N L a β lam hstd hlam hbound
  refine ⟨hfinite hmain htails N L a β lam hstd hlam hbound,
    hcompact hmain htransport hlaplace hmoment htight hweak hsymmetric N L a β lam hstd hlam hbound, ?_⟩
  intro c hc hvar
  exact ⟨hlower htails N L a β lam c hstd hlam hc hbound hvar,
    hcov hmain htransport hlaplace hmoment hweakMom N L a β lam c hstd hlam hc hbound hvar⟩

theorem assemble_main_scaling_upper (hmain : ThmIdSubgaussianStatement)
    (hmgf : MainScaledMGFStatement) (hdensity : DensityMajorantStatement)
    (hgeneric : GenericRadialMomentStatement) (hmoment : MainScaledMomentStatement) :
    UniversalScalingUpperStatement := by
  intro a ρ β hρ N L hstd hthermo
  refine ⟨fun k t => hmgf (assemble_main_winding hmain) (N k) (L k) a ρ β (hstd k) hρ t, ?_⟩
  obtain ⟨d, hd, hbound⟩ := hdensity N L ρ hρ hthermo.2.2
  intro p hp
  have hp0 : 0 < p := by linarith
  have hg : 0 < Real.Gamma (p/2) := Real.Gamma_pos_of_pos (by positivity)
  refine ⟨(3 : ℝ)^p * p * (4*d)^(p/2) * Real.Gamma (p/2), by positivity, ?_⟩
  intro k
  exact hmoment hmain hgeneric (N k) (L k) a ρ d p β (hstd k) hρ hd (hbound k) hp

/-- Restriction of the stronger auxiliary upper result to the exact headline regime. -/
theorem assemble_printed_main_scaling_upper (hupper : UniversalScalingUpperStatement) :
    CorMainWindingScalingUpperStatement := by
  intro c₀ α₀ κT a ρ β hreg N L hstd hthermo
  obtain ⟨_, _, _, _, hρ, _, _, _⟩ := hreg
  exact hupper a ρ β hρ N L hstd hthermo

end SFLean.Full.Winding
