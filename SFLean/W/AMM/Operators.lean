module

public import SFLean.Full.Contrib.AMM.OperatorLeaves
public import SFLean.W.SDX007.HeatPowerTrace
public import SFLean.W.SDX008.CompactDiagonalization
public import SFLean.W.SDX009.OrderedResolution
public import SFLean.W.SDX010.Resolution
public import SFLean.W.SDX011.CompressionMinmax
public import SFLean.W.SDX012.HeatSmoothing
public import SFLean.W.SDX013.SpectralFormPairing
public import SFLean.W.SDX014.EvolutionRegularity
public import SFLean.W.SDX015.Evolution
public import SFLean.W.SDX017.Heat
public import SFLean.W.SDX017.Continuity
public import SFLean.W.SDX017.Multiplier
public import SFLean.W.SDX018.Gram
public import SFLean.W.SDX019.GramLog
public import SFLean.W.SDX020.InverseGramTrace
public import SFLean.W.SDX021.Frame
public import SFLean.W.SDX022.BesselOccupation
public import SFLean.W.SDX023.ScalarFilling
public import SFLean.W.SDX024.Gram
public import SFLean.W.SDX025.KernelProductTrace
public import SFLean.W.SDX027.Restriction
public import SFLean.W.SDX028.BasisPowerTrace
public import SFLean.W.SDX029.EnergySumAttainment
public import SFLean.W.SDX030.FiniteHingeComparison
public import SFLean.W.SDX031.HingeIntegral
public import SFLean.W.SDX032.Hinge
public import SFLean.W.SDX042.PowerTrace
public import SFLean.W.SDX043.DiagonalPowerTrace
public import SFLean.W.SDX044.ProductTrace

@[expose] public section

noncomputable section
namespace SFLean.Full.W.AMM
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.AMM

variable {H F I J : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem allRealSandwich [Countable I] (S : SandwichData H I) :
    LipschitzSandwichStatement S := by
  exact lipschitzSandwich S
    (SDX017.HeatActionStatement_holds S.base)
    (SDX017.HeatStrongContinuityStatement_holds S.base)
    (SDX017.HeatPositiveCompactStatement_holds S.base)
    (SDX012.HeatSmoothingStatement_holds S.base)
    (SDX013.SpectralFormPairingStatement_holds S.base)
    (SDX017.MultiplierCalculusStatement_holds S.A)
    (SDX014.EvolutionRegularityStatement_holds S)
    (SDX015.FormEvolutionDerivativeStatement_holds S)
    (SDX024.FormDomainPairSummabilityStatement_holds S.tilted)
    gramPositivity (SDX018.GramDifferentiationStatement_holds S)
    SDX019.GramLogDifferentiationStatement_holds SDX020.InverseGramTraceStatement_holds
    (SDX021.FrameOrthonormalizationStatement_holds S.tilted)
    (SDX022.BesselOccupationStatement_holds S.tilted)
    (SDX023.ScalarFillingStatement_holds S.tilted)
    (SDX024.GramLogContinuityStatement_holds S) logDetIntegration
    (SDX024.GramEndpointStatement_holds S)
    (positiveCompactBasis S.base.basis (SDX008.CompactDiagonalizationStatement_holds _))
    (SDX028.BasisPowerTraceStatement_holds _) (spectrumSelection S)
    (SDX029.EnergySumAttainmentStatement_holds S.tilted)
    SDX032.HingeVariationalStatement_holds (SDX030.FiniteHingeComparisonStatement_holds S)
    SDX031.HingeExponentialIntegralStatement_holds SDX032.HingeTonelliStatement_holds

theorem operatorComparison [Countable J] (D : SlabData H F I J)
    (hmoment : MomentTraceDominationStatement D) : ColoredComparisonStatement D := by
  have hresH := resolutionExistence D.original.basis
    (SDX008.CompactDiagonalizationStatement_holds _) (SDX009.OrderedResolutionStatement_holds _)
  have hresF := resolutionExistence D.colored.base.basis
    (SDX008.CompactDiagonalizationStatement_holds _) (SDX009.OrderedResolutionStatement_holds _)
  exact coloredComparison D hmoment (SDX007.HeatPowerTraceStatement_holds _)
    (positiveTraceHolder D.original.basis (SDX042.PowerTraceSpectrumStatement_holds _)
      (SDX043.DiagonalPowerTraceStatement_holds _) (SDX044.PositiveProductTraceStatement_holds _))
    compressionPositiveCompact
    (compressionPowerTrace D.original.basis D.colored.base.basis hresH hresF
      (SDX010.ResolutionPowerTraceStatement_holds _) (SDX010.ResolutionPowerTraceStatement_holds _)
      compressionPositiveCompact SDX011.CompressionMinmaxStatement_holds)
    normalizedCompressionIdentity (SDX017.MultiplierCalculusStatement_holds _)
    (powerTraceNonnegative _)
    (sandwichFacts D.colored (SDX017.HeatActionStatement_holds _)
      (SDX017.HeatStrongContinuityStatement_holds _) (SDX017.HeatPositiveCompactStatement_holds _)
      (SDX012.HeatSmoothingStatement_holds _) (SDX017.MultiplierCalculusStatement_holds _)
      (SDX014.EvolutionRegularityStatement_holds _))
    (allRealSandwich D.colored)

theorem NativeProductTraceStatement_holds :
    SFLean.Full.Contrib.AMM.NativeProductTraceStatement := by
  intro _ a _
  exact SDX025.KernelProductTraceStatement_holds a.pathJob.law

end SFLean.Full.W.AMM
