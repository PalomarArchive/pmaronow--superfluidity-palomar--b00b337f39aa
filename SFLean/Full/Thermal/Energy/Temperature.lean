module

public import SFLean.Full.Thermal.Energy.AnalyticLeaves

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Thermal.Energy

inductive Window where
  | inverseDensity
  | logarithmic

def temperatureWindow (w : Window) (p : Parameters) (alpha0 : ℝ) : Prop :=
  match w with
  | .inverseDensity => p.T ≤ (density p)⁻¹
  | .logarithmic => 1 < density p ∧ p.T ≤ (alpha0/16) / Real.log (density p)

def alphaWindow (p : Parameters) (alpha0 : ℝ) : Prop :=
  alpha0/2 ≤ p.alpha ∧ p.alpha ≤ 2*alpha0

def spatialRegime (p : Parameters) (b : ℝ) : Prop :=
  parametersValid p ∧ 1 ≤ p.alpha ∧ 1 ≤ density p ∧ p.T ≤ 1 ∧
    0 < b ∧ b < 1 ∧ radius p < scaleFactor p b ∧ scaleFactor p b < 1/2
where
  scaleFactor (q : Parameters) (a : ℝ) : ℝ := a*Real.rpow (density q) (-1/3 : ℝ)

def TemperatureThresholdStatement (alpha0 C Cf Ccut b : ℝ) : Prop :=
  2 ≤ alpha0 → 0 < C → 0 < Cf → 0 < Ccut → 0 < b → b < 1 →
  ∃ D0 : ℝ, 1 < D0 ∧ ∀ (p : Parameters) (w : Window), parametersValid p →
    alphaWindow p alpha0 → D0 ≤ density p → temperatureWindow w p alpha0 →
    p.T ≤ 1/4 ∧ spatialRegime p b ∧
    lowerConstant p.geometry*p.alpha*(p.N : ℝ) ≤ rawLower p C ∧
    IncrementTemperatureCondition p Cf ∧ Ccut*p.alpha^3/(density p)^2 ≤ 1/4

def RawEnergyFamilyStatement (Cins Cf C Ccut : ℝ) : Prop :=
  ∀ p : Parameters, parametersValid p → 1 ≤ p.alpha →
    Ccut*p.alpha^3/(density p)^2 ≤ 1/4 → VolumeOrbitalStatement p →
    ∃ d : ThermalData p.geometry,
      MinmaxBasisStatement p d ∧ NonzeroSectorsStatement p ∧
      GibbsStateStatement p d ∧ GibbsEqualityStatement p d ∧ GibbsVariationStatement p ∧
      EntropyPerParticleStatement p ∧ RawLowerStatement p C ∧ RawIncrementStatement p Cins Cf

def RawEnergyNodeFamilyStatement (Cins Cf C Ccut : ℝ) : Prop :=
  ∀ p : Parameters, parametersValid p → 1 ≤ p.alpha →
    Ccut*p.alpha^3/(density p)^2 ≤ 1/4 → VolumeOrbitalStatement p →
    ∃ d : ThermalData p.geometry,
      MinmaxBasisStatement p d ∧ NonzeroSectorsStatement p ∧
      GibbsStateStatement p d ∧ GibbsEqualityStatement p d ∧ GibbsVariationStatement p ∧
      EntropyPerParticleStatement p ∧ GeometryMeasureStatement p.geometry ∧
      GlobalKineticStatement p ∧ KineticEntropyStatement (1/2) C ∧
      InsertionPartitionStatement p Cins Cf

theorem rawEnergyFamily_assembly (Cins Cf C Ccut : ℝ)
    (h : RawEnergyNodeFamilyStatement Cins Cf C Ccut) : RawEnergyFamilyStatement Cins Cf C Ccut := by
  intro p hp ha hsmall horb
  obtain ⟨d, hspec, hn, hg, heq, hv, he, hmeasure, hkinetic, hentropy, hinsertion⟩ := h p hp ha hsmall horb
  exact ⟨d, hspec, hn, hg, heq, hv, he,
    rawLower_from_kinetic_entropy p C hp hmeasure hkinetic hentropy,
    rawIncrement_from_partition p Cins Cf hp.2.2.2.1 hinsertion⟩

def RawEnergyConstantsStatement : Prop :=
  ∃ Cins Cf C Ccut : ℝ, 0 < Cins ∧ 0 < Cf ∧ 0 < C ∧ 0 < Ccut ∧
    RawEnergyFamilyStatement Cins Cf C Ccut

def RawEnergyNodeConstantsStatement : Prop :=
  ∃ Cins Cf C Ccut : ℝ, 0 < Cins ∧ 0 < Cf ∧ 0 < C ∧ 0 < Ccut ∧
    RawEnergyNodeFamilyStatement Cins Cf C Ccut

theorem rawEnergyConstants_assembly (h : RawEnergyNodeConstantsStatement) : RawEnergyConstantsStatement := by
  obtain ⟨Cins, Cf, C, Ccut, hi, hf, hc, hcut, hnodes⟩ := h
  exact ⟨Cins, Cf, C, Ccut, hi, hf, hc, hcut, rawEnergyFamily_assembly Cins Cf C Ccut hnodes⟩

def TorusOrbitalSupplyStatement : Prop :=
  ∀ p : Parameters, parametersValid p → ∀ L, p.geometry = .torus L → VolumeOrbitalStatement p

def UniformEnergyStatement (alpha0 Cins : ℝ) : Prop :=
  ∃ D0 : ℝ, 1 < D0 ∧ ∀ (p : Parameters) (w : Window), parametersValid p →
    alphaWindow p alpha0 → D0 ≤ density p → temperatureWindow w p alpha0 →
    VolumeOrbitalStatement p →
    ∃ d : ThermalData p.geometry, MinmaxBasisStatement p d ∧
      EnergyTargetStatement p (lowerConstant p.geometry) (Cins+5/4)

theorem uniformEnergy_assembly (alpha0 Cins Cf C Ccut b : ℝ)
    (ha : 2 ≤ alpha0) (hC : 0 < C) (hf : 0 < Cf) (hcut : 0 < Ccut)
    (hb : 0 < b) (hb1 : b < 1)
    (ht : TemperatureThresholdStatement alpha0 C Cf Ccut b)
    (hr : RawEnergyFamilyStatement Cins Cf C Ccut) :
    UniformEnergyStatement alpha0 Cins := by
  obtain ⟨D0, hD0, hD⟩ := ht ha hC hf hcut hb hb1
  refine ⟨D0, hD0, ?_⟩
  intro p w hp hw hDens htemp horb
  have hh := hD p w hp hw hDens htemp
  obtain ⟨d, hspec, hn, hg, heq, hv, he, hl, hi⟩ := hr p hp hh.2.1.2.1 hh.2.2.2.2 horb
  exact ⟨d, hspec, energy_assembly p d (lowerConstant p.geometry) C Cins Cf hp hh.2.1.2.1
    hn hg heq hv he hl hh.2.2.1 hi hh.2.2.2.1⟩

end SFLean.Full.Thermal.Energy
