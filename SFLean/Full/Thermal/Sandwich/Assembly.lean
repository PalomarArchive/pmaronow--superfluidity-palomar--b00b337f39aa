module

public import SFLean.Full.Thermal.Sandwich.Majorization

@[expose] public section

/-! Proved assembly from individual continuum, Gram, and scalar leaves. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators
namespace SFLean.Full.Thermal.Sandwich

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem lipschitzSandwich [Countable I] (S : SandwichData H I)
    (hact : HeatActionStatement S.base)
    (hstrong : HeatStrongContinuityStatement S.base)
    (hheat : HeatPositiveCompactStatement S.base)
    (hsmooth : HeatSmoothingStatement S.base)
    (hpair : SpectralFormPairingStatement S.base)
    (hmult : MultiplierCalculusStatement S.A)
    (hregular : EvolutionRegularityStatement S)
    (hderivative : FormEvolutionDerivativeStatement S)
    (hforms : FormDomainPairSummabilityStatement S.tilted)
    (hgram : GramPositivityStatement H)
    (hgramdiff : GramDifferentiationStatement S)
    (hgramlog : GramLogDifferentiationStatement)
    (hgramtrace : InverseGramTraceStatement)
    (hortho : FrameOrthonormalizationStatement S.tilted)
    (hbessel : BesselOccupationStatement S.tilted)
    (hfilling : ScalarFillingStatement S.tilted)
    (hcontinuity : GramLogContinuityStatement S)
    (hintegrate : LogDetIntegrationStatement)
    (hendpoints : GramEndpointStatement S)
    (hspectrum : PositiveCompactBasisStatement S.base.basis)
    (hpowertrace : BasisPowerTraceStatement S.base.basis)
    (hselect : SpectrumSelectionStatement S)
    (hattain : EnergySumAttainmentStatement S.tilted)
    (hvariational : HingeVariationalStatement I)
    (hhinge : FiniteHingeComparisonStatement S)
    (hintegral : HingeExponentialIntegralStatement)
    (htonelli : HingeTonelliStatement I) : LipschitzSandwichStatement S := by
  intro hS q hq
  obtain ⟨hzero, hend, hcontinuous, hinj, hdomain, hpositive, hcompact⟩ :=
    hregular hact hstrong hheat hsmooth hmult hS
  have hder := hderivative hact hsmooth hpair hmult hS
  have he := evolutionEnergy S hS
    ⟨hzero, hend, hcontinuous, hinj, hdomain, hpositive, hcompact⟩ hder
  have hdomain' : ∀ s ∈ Ioc 0 S.time, ∀ f, evolution S s f ∈ formDomain S.tilted := by
    intro s hs f
    rw [hS.2.2.2.2.2.2.1]
    exact hdomain s hs f
  have hmin := frameMinmax S.tilted hforms hbessel hfilling
  have hr := gramLogRate S hS hforms he hdomain' hinj hgram hgramdiff
    hgramlog hgramtrace hortho hmin
  have hc := hcontinuity hgram hS hcontinuous hinj
  have hv := finiteEigenframeVolume S hS hr hc hzero hend hintegrate hendpoints
  have hi : Function.Injective (sandwich S) := by
    rw [← hend]
    exact hinj S.time ⟨hS.1.le, le_rfl⟩
  obtain ⟨b, x, hx⟩ := hspectrum (sandwich S) hpositive hcompact hi
  have hlog := hselect hv b x hx
  obtain ⟨hsum, hbound⟩ := scalarSandwichPowers S hattain hvariational hhinge
    hintegral htonelli hS x hx.1 hlog q hq
  obtain ⟨hfinite, htrace⟩ := hpowertrace (sandwich S) b x hpositive hx q hq hsum
  exact ⟨hfinite, htrace ▸ hbound⟩

def RealizedSandwichStatement (K : Hamiltonian H I) (A G : H →L[ℂ] H) (δ : ℝ) : Prop :=
  HeatRegular K → 0 < δ → A.IsSymmetric → G.IsPositive → MultiplierProductRule K A G →
    ∃ L : Hamiltonian H I, HeatRegular L ∧ TiltedForm K L A G δ ∧
      ∀ q : ℝ, 0 < q → FinitePowerTrace K.basis
        (multiplier A 1 * heat K δ * multiplier A 1) q ∧
        powerTrace K.basis (multiplier A 1 * heat K δ * multiplier A 1) q ≤ heatTrace L (q * δ)

theorem realizedSandwich (K : Hamiltonian H I) (A G : H →L[ℂ] H) (δ : ℝ)
    (hperturb : BoundedPerturbationSpectrumStatement K A G δ)
    (hcomparison : ∀ L : Hamiltonian H I,
      LipschitzSandwichStatement (SandwichData.mk K L A G δ)) :
    RealizedSandwichStatement K A G δ := by
  intro hK hδ hA hG hprod
  obtain ⟨L, hL, htilt⟩ := hperturb hK hδ hA hG
  refine ⟨L, hL, htilt, ?_⟩
  exact hcomparison L ⟨hδ, hK, hL, hA, hG, hprod, htilt⟩

end SFLean.Full.Thermal.Sandwich
