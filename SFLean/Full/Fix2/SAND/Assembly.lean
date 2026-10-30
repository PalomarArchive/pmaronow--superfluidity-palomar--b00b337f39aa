module

public import SFLean.Full.Fix2.SAND.Paths
public import SFLean.Full.Fix2.SAND.Trace
public import SFLean.Full.Thermal.Sandwich.CompleteAssembly

@[expose] public section

/-! The normalized comparison is assembled from the corrected path and trace interfaces. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
namespace SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich

variable {H F I J L : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def SlabPathBinding (D : SlabData H F I J) (P : PathJob) : Prop :=
  D.moment = P.moment ∧ heatTrace D.original D.beta = P.partitionReal ∧
    D.beta = SFLean.Full.Thermal.Slab.beta P.q ∧ D.colored.time = SFLean.Full.Thermal.Slab.delta P.q

theorem integratedPathDomination (P : PathJob) (R : ℝ)
    (hP : P.Valid) (hfinite : P.KernelFinite)
    (hsingle : SFLean.Full.Thermal.Slab.MarkedKernelStatement P.s P.constants)
    (hmarked : MarkedColorDominationStatementV2 P)
    (hmoment : KernelMomentIdentityStatementV2 P)
    (htrace : KernelTraceIdentityStatement P.law P.outer P.colored R) :
    P.moment ≤ R / P.partitionReal := by
  obtain ⟨hZ, _, hM⟩ := hmoment hP hfinite
  have hbound := labelledDominationV2 P hmarked hP hfinite hsingle P.colored
    (Filter.Eventually.of_forall (fun _ => rfl))
  rw [hM.2, htrace.2]
  apply div_le_div_of_nonneg_right _ hZ.le
  apply integral_mono_ae hM.1 htrace.1
  filter_upwards [outerKernelNonnegativeV2 P, hbound] with xy ho hb
  exact mul_le_mul_of_nonneg_left hb ho

theorem momentTraceDominationV2 (D : SlabData H F I J) (P : PathJob)
    (b : HilbertBasis L ℂ (Lp ℂ 2 P.law)) (i : H →ₗᵢ[ℂ] Lp ℂ 2 P.law)
    (A T : Lp ℂ 2 P.law →L[ℂ] Lp ℂ 2 P.law) (p q : ℝ)
    (hcount : Countable L) (hsfinite : SFinite P.law)
    (_hbinding : SlabPathBinding D P) (hP : P.Valid) (hfinite : P.KernelFinite)
    (hsingle : SFLean.Full.Thermal.Slab.MarkedKernelStatement P.s P.constants)
    (hmarked : MarkedColorDominationStatementV2 P)
    (hmoment : KernelMomentIdentityStatementV2 P)
    (hreal : TraceRealization D P.law P.outer P.colored b i A T p q)
    (hproduct : KernelProductTraceStatement.{0,0} P.law)
    (hrestrict : SymmetricTraceRestrictionStatement D.original.basis b) :
    P.moment ≤ trace D.original.basis (outerOperator D * testedOperator D) / P.partitionReal := by
  exact integratedPathDomination P _ hP hfinite hsingle hmarked hmoment
    (kernelTraceIdentityV2 D P.law P.outer P.colored b i A T p q
      hcount hsfinite hreal hproduct hrestrict)

theorem slabMomentTraceDominationV2 (D : SlabData H F I J) (P : PathJob)
    (b : HilbertBasis L ℂ (Lp ℂ 2 P.law)) (i : H →ₗᵢ[ℂ] Lp ℂ 2 P.law)
    (A T : Lp ℂ 2 P.law →L[ℂ] Lp ℂ 2 P.law) (p q : ℝ)
    (hcount : Countable L) (hsfinite : SFinite P.law)
    (hbinding : SlabPathBinding D P) (hP : P.Valid) (hfinite : P.KernelFinite)
    (hsingle : SFLean.Full.Thermal.Slab.MarkedKernelStatement P.s P.constants)
    (hmarked : MarkedColorDominationStatementV2 P)
    (hmoment : KernelMomentIdentityStatementV2 P)
    (hreal : TraceRealization D P.law P.outer P.colored b i A T p q)
    (hproduct : KernelProductTraceStatement.{0,0} P.law)
    (hrestrict : SymmetricTraceRestrictionStatement D.original.basis b) :
    MomentTraceDominationStatement D := by
  intro _
  rw [hbinding.1, hbinding.2.1]
  exact momentTraceDominationV2 D P b i A T p q hcount hsfinite hbinding hP hfinite hsingle
    hmarked hmoment hreal hproduct hrestrict

theorem coloredComparisonV2 (D : SlabData H F I J) (P : PathJob)
    (b : HilbertBasis L ℂ (Lp ℂ 2 P.law)) (i : H →ₗᵢ[ℂ] Lp ℂ 2 P.law)
    (A T : Lp ℂ 2 P.law →L[ℂ] Lp ℂ 2 P.law) (p q : ℝ)
    (hcount : Countable L) (hsfinite : SFinite P.law)
    (hbinding : SlabPathBinding D P) (hP : P.Valid) (hfinite : P.KernelFinite)
    (hsingle : SFLean.Full.Thermal.Slab.MarkedKernelStatement P.s P.constants)
    (hmarked : MarkedColorDominationStatementV2 P)
    (hmoment : KernelMomentIdentityStatementV2 P)
    (hreal : TraceRealization D P.law P.outer P.colored b i A T p q)
    (hproduct : KernelProductTraceStatement.{0,0} P.law)
    (hrestrict : SymmetricTraceRestrictionStatement D.original.basis b)
    (hheatpower : HeatPowerTraceStatement D.original)
    (hholder : PositiveTraceHolderStatement D.original.basis)
    (hpositive : CompressionPositiveCompactStatement H F)
    (hcompression : CompressionPowerTraceStatement D.original.basis D.colored.base.basis)
    (hnormalize : NormalizedCompressionIdentityStatement H F)
    (hmult : MultiplierCalculusStatement D.colored.A)
    (htracepos : PowerTraceNonnegativeStatement D.original.basis)
    (hfacts : SandwichFactsStatement D.colored)
    (hsandwich : LipschitzSandwichStatement D.colored) : ColoredComparisonStatement D := by
  exact coloredComparison D
    (slabMomentTraceDominationV2 D P b i A T p q hcount hsfinite hbinding hP hfinite hsingle
      hmarked hmoment hreal hproduct hrestrict)
    hheatpower hholder hpositive hcompression hnormalize hmult htracepos hfacts hsandwich

theorem coloredComparisonOfLeavesV2 [Countable J] (D : SlabData H F I J) (P : PathJob)
    (b : HilbertBasis L ℂ (Lp ℂ 2 P.law)) (i : H →ₗᵢ[ℂ] Lp ℂ 2 P.law)
    (A T : Lp ℂ 2 P.law →L[ℂ] Lp ℂ 2 P.law) (p q : ℝ)
    (hcount : Countable L) (hsfinite : SFinite P.law)
    (hbinding : SlabPathBinding D P) (hP : P.Valid) (hfinite : PathKernelFinitenessStatementV2 P)
    (hsingle : SFLean.Full.Thermal.Slab.MarkedKernelStatement P.s P.constants)
    (hmarked : MarkedColorDominationStatementV2 P)
    (hmoment : KernelMomentIdentityStatementV2 P)
    (hreal : TraceRealization D P.law P.outer P.colored b i A T p q)
    (hproduct : KernelProductTraceStatement.{0,0} P.law)
    (hrestrict : SymmetricTraceRestrictionStatement D.original.basis b)
    (hheatpower : HeatPowerTraceStatement D.original)
    (hholderspectrum : PowerTraceSpectrumStatement D.original.basis)
    (hholderdiagonal : DiagonalPowerTraceStatement D.original.basis)
    (hholderproduct : PositiveProductTraceStatement D.original.basis)
    (hdiagonalH : CompactDiagonalizationStatement D.original.basis)
    (hdiagonalF : CompactDiagonalizationStatement D.colored.base.basis)
    (horderH : OrderedResolutionStatement D.original.basis)
    (horderF : OrderedResolutionStatement D.colored.base.basis)
    (hrespowerH : ResolutionPowerTraceStatement D.original.basis)
    (hrespowerF : ResolutionPowerTraceStatement D.colored.base.basis)
    (hcompressionminmax : CompressionMinmaxStatement H F)
    (hact : HeatActionStatement D.colored.base)
    (hstrong : HeatStrongContinuityStatement D.colored.base)
    (hheat : HeatPositiveCompactStatement D.colored.base)
    (hsmooth : HeatSmoothingStatement D.colored.base)
    (hpair : SpectralFormPairingStatement D.colored.base)
    (hmult : MultiplierCalculusStatement D.colored.A)
    (hregular : EvolutionRegularityStatement D.colored)
    (hderivative : FormEvolutionDerivativeStatement D.colored)
    (hforms : FormDomainPairSummabilityStatement D.colored.tilted)
    (hgramdiff : GramDifferentiationStatement D.colored)
    (hgramlog : GramLogDifferentiationStatement)
    (hgramtrace : InverseGramTraceStatement)
    (hortho : FrameOrthonormalizationStatement D.colored.tilted)
    (hbessel : BesselOccupationStatement D.colored.tilted)
    (hfilling : ScalarFillingStatement D.colored.tilted)
    (hcontinuity : GramLogContinuityStatement D.colored)
    (hendpoints : GramEndpointStatement D.colored)
    (hpowertrace : BasisPowerTraceStatement D.colored.base.basis)
    (hattain : EnergySumAttainmentStatement D.colored.tilted)
    (hvariational : HingeVariationalStatement J)
    (hhinge : FiniteHingeComparisonStatement D.colored)
    (hintegral : HingeExponentialIntegralStatement)
    (htonelli : HingeTonelliStatement J) : ColoredComparisonStatement D := by
  have hmoment' := slabMomentTraceDominationV2 D P b i A T p q hcount hsfinite hbinding
    hP (hfinite hP) hsingle hmarked hmoment hreal hproduct hrestrict
  have hholder := positiveTraceHolder D.original.basis hholderspectrum hholderdiagonal hholderproduct
  have hresH := resolutionExistence D.original.basis hdiagonalH horderH
  have hresF := resolutionExistence D.colored.base.basis hdiagonalF horderF
  have hcompression := compressionPowerTrace D.original.basis D.colored.base.basis
    hresH hresF hrespowerH hrespowerF compressionPositiveCompact hcompressionminmax
  have hfacts := sandwichFacts D.colored hact hstrong hheat hsmooth hmult hregular
  have hsandwich := lipschitzSandwich D.colored hact hstrong hheat hsmooth hpair hmult
    hregular hderivative hforms gramPositivity hgramdiff hgramlog hgramtrace hortho
    hbessel hfilling hcontinuity logDetIntegration hendpoints
    (positiveCompactBasis D.colored.base.basis hdiagonalF) hpowertrace
    (spectrumSelection D.colored) hattain hvariational hhinge hintegral htonelli
  exact coloredComparison D hmoment' hheatpower hholder compressionPositiveCompact hcompression
    normalizedCompressionIdentity hmult (powerTraceNonnegative D.original.basis) hfacts hsandwich

end SFLean.Full.Fix2.SAND
