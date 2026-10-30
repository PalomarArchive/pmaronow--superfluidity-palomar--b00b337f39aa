module

public import SFLean.Full.Thermal.Sandwich.SymmetricColors

@[expose] public section

/-! A single target assembled from the open leaves, with the small leaves discharged. -/
noncomputable section
set_option autoImplicit false
namespace SFLean.Full.Thermal.Sandwich

variable {H F I J : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable {Y : Type*} [MeasurableSpace Y]

theorem coloredComparisonOfLeaves [Countable J] (D : SlabData H F I J)
    (μ : MeasureTheory.Measure Y) (outer tested colored : Y → Y → ℝ)
    (houter : OuterKernelNonnegativeStatement μ outer)
    (hbound : LabelledDominationStatement μ tested colored)
    (hmoment : KernelMomentIdentityStatement μ outer tested D.moment (heatTrace D.original D.beta))
    (htrace : KernelTraceIdentityStatement μ outer colored
      (trace D.original.basis (outerOperator D * testedOperator D)))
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
  have hmoment' := slabMomentTraceDomination D μ outer tested colored houter hbound hmoment htrace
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

end SFLean.Full.Thermal.Sandwich
