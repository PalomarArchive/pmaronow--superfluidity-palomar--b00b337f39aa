module

public import SFLean.Full.Contrib.ACAL.Energy

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.Contrib.ACAL
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def CentralBumpStatement : Prop :=
  ∃ chi : ℝ → ℝ, ∃ C : ℝ, 0 < C ∧
    SFLean.Full.Fix2.THM1.CentralBumpStatementV2 chi ∧ ∀ x, |deriv chi x| ≤ C

def RemovalProfilesStatement : Prop :=
  CentralBumpStatement → SFLean.Full.Fix2.THM1.LowProfileConstructionStatementV2

def FillingOrbitalsStatement : Prop := ∃ C : ℝ, 0 < C ∧ FillingOrbitalStatement C

def FillingVectorsStatement : Prop :=
  FillingOrbitalsStatement → SFLean.Full.Fix2.THM1.NormalizedInsertionStatementV2 →
    RmsSymmetrizationStatement → SFLean.Full.Fix2.THM1.FillingVectorStatementV2

def FillingMapStatement : Prop :=
  ∀ p A k psi, SFLean.Full.Thermal.Spatial.FillingMapStatement p A k psi
def FillingSpectrumStatement : Prop := FillingMapStatement →
  ∀ p A k psi, FillingIsometryStatement p A k psi

def ColorSpectralizationStatement : Prop :=
  ∀ p, parametersValid p → SFLean.Full.Thermal.Spatial.ColorSpectralizationStatement p
def ColorMarginalDomainsStatement : Prop :=
  KineticEntropyStatement →
  ∀ p, SFLean.Full.Fix2.THM1.ColorMarginalDomainStatementV2 p
def ColorEnergyStatement : Prop :=
  ∀ p, parametersValid p → SFLean.Full.Thermal.Spatial.ColorEnergyStatement p
def ColorEntropyStatement : Prop :=
  SUPT.EntropySSAStatement → ∀ p, parametersValid p →
    SFLean.Full.Thermal.Spatial.ColorEntropyStatement p
def TwoColorStatement : Prop :=
  KineticEntropyStatement → ColorSpectralizationStatement → ColorMarginalDomainsStatement → ColorEnergyStatement →
    ColorEntropyStatement → SUPT.EntropySSAStatement →
      ∀ p, parametersValid p → SFLean.Full.Thermal.Spatial.TwoColorStatement p

/-- The filling energy constant is an input, so it agrees with the vector constructor. -/
def ShortagePenaltyStatementV3 (Cinc Cfill : ℝ) : Prop :=
  0 < Cinc → 0 < Cfill →
  ∃ alphaMin eta Csmall a B D0 : ℝ,
    2 ≤ alphaMin ∧ 0 < eta ∧ eta < 1 ∧ 0 < Csmall ∧
    0 < a ∧ 0 < B ∧ 1 < D0 ∧
    ∀ p : Parameters, parametersValid p → alphaMin ≤ p.alpha → D0 ≤ density p →
      p.T ≤ 1 → radius p < 1/32 → Csmall*eta*p.alpha^3/(density p)^2 ≤ 1/4 →
      EnergyTargetStatement p (lowerConstant p.geometry) Cinc →
      FillingVectorStatement p eta Cfill →
      (∀ A k psi, FillingIsometryStatement p A k psi) →
      ∀ A phi Cphi, interiorSites p.geometry A →
        SFLean.Full.Fix2.THM1.ShortageProfileStatementV2 p A phi Cphi →
          SFLean.Full.Thermal.Spatial.ShortagePenaltyStatement p A phi a B

def ShortageLocalizationStatement : Prop :=
  WeakBasisStatement →
  (∀ p, parametersValid p → SFLean.Full.Thermal.Spatial.TwoColorStatement p) →
  KineticEntropyStatement → ∀ Cinc Cfill, ShortagePenaltyStatementV3 Cinc Cfill

end SFLean.Full.Contrib.ACAL
