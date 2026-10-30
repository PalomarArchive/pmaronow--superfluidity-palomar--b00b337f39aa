module

public import SFLean.Full.Contrib.ACAL.Profiles
public import SFLean.W.THW076.ProductIdentity

@[expose] public section

noncomputable section
open MeasureTheory Set
open Filter
namespace SFLean.Full.Contrib.ACAL
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def HalfKernelStatement : Prop :=
  ∀ p d, SFLean.Full.Fix2.THM1.HalfKernelConstructionStatementV2 p d
def TiltConstructionStatement : Prop :=
  ∀ p d, SFLean.Full.Fix2.THM1.TiltConstructionStatementV2 p d
def MultiplierDomainStatement : Prop :=
  ∀ (p : Parameters), geometryValid p.geometry →
    ∀ G (hG : multiplierValid p.geometry p.N G) (u : Jet p.geometry p.N),
      u ∈ formDomain p.geometry (radius p) p.N univ true →
      SFLean.Full.W.THW076.expOnJet hG u ∈ formDomain p.geometry (radius p) p.N univ true
def TiltStatesStatement : Prop :=
  MultiplierDomainStatement →
  ∀ (p : Parameters) (d : ThermalData p.geometry), parametersValid p →
    SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d →
    SFLean.Full.Fix2.THM1.HalfKernelSquareRootStatementV2 p d →
    ∀ G, multiplierValid p.geometry p.N G →
      Integrable (fun X => Real.exp (2*G X)) (equilibriumLaw p d) ∧ 0 < tiltMoment p d G ∧
      ∃ sigma tau : State p.geometry p.N,
        stateValid (radius p) univ sigma ∧ stateValid (radius p) univ tau ∧
        tiltRelation p d G sigma ∧ companionRelation p d G tau
def TiltFiniteEnergyStatement : Prop :=
  KineticEntropyStatement →
  ∀ (p : Parameters) (d : ThermalData p.geometry), parametersValid p →
    SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d →
    SFLean.Full.Fix2.THM1.HalfKernelSquareRootStatementV2 p d →
    ∀ G, multiplierValid p.geometry p.N G →
      Integrable (fun X => Real.exp (2*G X)) (equilibriumLaw p d) → 0 < tiltMoment p d G →
      ∀ sigma tau : State p.geometry p.N,
        stateValid (radius p) univ sigma → stateValid (radius p) univ tau →
        tiltRelation p d G sigma → companionRelation p d G tau →
        finiteKinetic sigma ∧ finiteEntropy sigma ∧ finiteKinetic tau ∧ finiteEntropy tau ∧
        Integrable G (positionLaw sigma) ∧ Integrable (gradientSq G) (positionLaw sigma)
def SquareRootSpectrumStatement : Prop :=
  ∀ p d, SFLean.Full.Fix2.THM1.SquareRootSpectrumStatementV2 p d
def WeakProductStatement : Prop := MultiplierDomainStatement →
  ∀ p, geometryValid p.geometry → SFLean.Full.Thermal.Spatial.WeakEigenfunctionProductStatement p
def TiltEnergyStatement : Prop :=
  (∀ p, geometryValid p.geometry → SFLean.Full.Thermal.Spatial.WeakEigenfunctionProductStatement p) →
  ∀ p d, SFLean.Full.Fix2.THM1.TiltEnergyStatementV2 p d
def SimpleMixtureStatement : Prop :=
  SUPT.MixtureDPIStatement → ∀ p d, SFLean.Full.Fix2.THM1.SimpleMixtureStatementV2 p d
def CompanionSimpleStatesStatement : Prop :=
  KineticEntropyStatement →
  ∀ (p : Parameters) (d : ThermalData p.geometry), parametersValid p →
    SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d →
    SFLean.Full.Fix2.THM1.HalfKernelSquareRootStatementV2 p d →
    ∀ G, multiplierValid p.geometry p.N G → 0 < tiltMoment p d G →
    ∀ tau : State p.geometry p.N, stateValid (radius p) univ tau →
      finiteKinetic tau → finiteEntropy tau → companionRelation p d G tau →
      ∃ F : ℕ → Config p.N → ℝ, ∃ tauSeq : ℕ → State p.geometry p.N,
        (∃ M : ℝ, ∀ n X, |F n X| ≤ M) ∧
        (∀ n, Measurable (F n) ∧ symmetricReal p.N (F n) ∧ (range (F n)).Finite ∧
          Integrable (fun X => Real.exp (2*F n X)) (equilibriumLaw p d) ∧
          Integrable (fun X => F n X*Real.exp (2*F n X)) (equilibriumLaw p d) ∧
          0 < tiltMoment p d (F n) ∧ stateValid (radius p) univ (tauSeq n) ∧
          finiteKinetic (tauSeq n) ∧ finiteEntropy (tauSeq n) ∧ companionRelation p d (F n) (tauSeq n)) ∧
        (∀ X, Tendsto (fun n => F n X) atTop (nhds (G X))) ∧
        Tendsto (fun n => 2*classicalTiltMean p d (F n)-Real.log (tiltMoment p d (F n)))
          atTop (nhds (2*classicalTiltMean p d G-Real.log (tiltMoment p d G)))

def CompanionLowerSemicontinuityStatement : Prop :=
  ∀ (p : Parameters) (d : ThermalData p.geometry), parametersValid p →
    SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d →
    SFLean.Full.Fix2.THM1.HalfKernelSquareRootStatementV2 p d →
    ∀ G, multiplierValid p.geometry p.N G → 0 < tiltMoment p d G →
    ∀ (tau : State p.geometry p.N) (F : ℕ → Config p.N → ℝ)
      (tauSeq : ℕ → State p.geometry p.N),
      stateValid (radius p) univ tau → finiteKinetic tau → finiteEntropy tau →
      companionRelation p d G tau →
      (∃ M : ℝ, ∀ n X, |F n X| ≤ M) →
      (∀ n, Measurable (F n) ∧ 0 < tiltMoment p d (F n) ∧
        stateValid (radius p) univ (tauSeq n) ∧ finiteKinetic (tauSeq n) ∧
        finiteEntropy (tauSeq n) ∧ companionRelation p d (F n) (tauSeq n)) →
      (∀ X, Tendsto (fun n => F n X) atTop (nhds (G X))) →
      ∀ eps : ℝ, 0 < eps → ∃ n0 : ℕ, ∀ n, n0 ≤ n →
        functional p (fun _ => 0) tau ≤ functional p (fun _ => 0) (tauSeq n)+eps

def SimpleApproximationStatement : Prop := CompanionSimpleStatesStatement →
  CompanionLowerSemicontinuityStatement → TiltPositionStatement → KineticEntropyStatement →
    ∀ p d, SFLean.Full.Fix2.THM1.SimpleApproximationStatementV2 p d
def ShortageDifferentialStatement : Prop :=
  TiltPositionStatement → HalfKernelStatement →
  ∀ p d, SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d →
  ∀ A phi apenalty B a Cphi,
    SFLean.Full.Fix2.THM1.ShortageDifferentialStatementV2 p d A phi apenalty B a Cphi

end SFLean.Full.Contrib.ACAL
