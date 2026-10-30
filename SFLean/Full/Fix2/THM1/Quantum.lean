module

public import SFLean.Full.Fix2.THM1.Profiles

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Fix2.THM1
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def SpatialObservablesStatementV2 (p : Parameters) : Prop :=
  geometryValid p.geometry → SpatialObservablesStatement p

def ColorMarginalDomainStatementV2 (p : Parameters) : Prop :=
  geometryValid p.geometry → ColorMarginalDomainStatement p

/-- Matrix identification of the actual positive square root, with an absolute integral. -/
def HalfKernelSquareRootStatementV2 (p : Parameters) (d : ThermalData p.geometry) : Prop :=
  ∃ A B : Scalar p.geometry p.N →L[ℂ] Scalar p.geometry p.N,
    B.IsPositive ∧ B.comp B = A ∧
    (∀ u v, inner ℂ u (A v) = statePair (gibbs p d p.N (fun _ => 0)) u v) ∧
    ∀ u v : Scalar p.geometry p.N,
      Integrable (fun Z : Config p.N × Config p.N => star (u Z.1) *
        halfKernel (gibbs p d p.N (fun _ => 0)) Z.1 Z.2 * v Z.2)
        ((configLaw p.geometry p.N).prod (configLaw p.geometry p.N)) ∧
      inner ℂ u (B v) = ∫ Z : Config p.N × Config p.N, star (u Z.1) *
        halfKernel (gibbs p d p.N (fun _ => 0)) Z.1 Z.2 * v Z.2
        ∂((configLaw p.geometry p.N).prod (configLaw p.geometry p.N))

def HalfKernelConstructionStatementV2 (p : Parameters) (d : ThermalData p.geometry) : Prop :=
  parametersValid p → GibbsCertificationStatementV2 p d → HalfKernelSquareRootStatementV2 p d

def TiltConstructionStatementV2 (p : Parameters) (d : ThermalData p.geometry) : Prop :=
  parametersValid p → GibbsCertificationStatementV2 p d →
    HalfKernelSquareRootStatementV2 p d → TiltConstructionStatement p d

def SquareRootSpectrumStatementV2 (p : Parameters) (d : ThermalData p.geometry) : Prop :=
  parametersValid p → GibbsCertificationStatementV2 p d →
    HalfKernelSquareRootStatementV2 p d → SquareRootSpectrumStatement p d

def SimpleMixtureStatementV2 (p : Parameters) (d : ThermalData p.geometry) : Prop :=
  parametersValid p → GibbsCertificationStatementV2 p d → HalfKernelSquareRootStatementV2 p d →
  ∀ G : Config p.N → ℝ, Measurable G → symmetricReal p.N G →
    (Set.range G).Finite → (∃ M, ∀ X, |G X| ≤ M) →
    ∀ τ : State p.geometry p.N,
      stateValid (radius p) univ τ → finiteKinetic τ → finiteEntropy τ →
      companionRelation p d G τ →
      Integrable (fun X => G X*Real.exp (2*G X)) (equilibriumLaw p d) ∧
      0 < tiltMoment p d G ∧
      functional p (fun _ => 0) τ-freeEnergy p p.N (fun _ => 0) ≤
        p.T*(2*classicalTiltMean p d G-Real.log (tiltMoment p d G))

def TiltEnergyStatementV2 (p : Parameters) (d : ThermalData p.geometry) : Prop :=
  parametersValid p → GibbsCertificationStatementV2 p d → WeightedMinmaxHeatStatementV2 p →
    HalfKernelSquareRootStatementV2 p d → TiltEnergyStatement p d

def TiltRelativeEntropyStatementV2 (p : Parameters) (d : ThermalData p.geometry) : Prop :=
  parametersValid p → GibbsCertificationStatementV2 p d →
    HalfKernelSquareRootStatementV2 p d → TiltRelativeEntropyStatement p d

def SimpleApproximationStatementV2 (p : Parameters) (d : ThermalData p.geometry) : Prop :=
  SimpleMixtureStatementV2 p d → TiltRelativeEntropyStatementV2 p d

theorem colorDomain_assembly_v2 (p : Parameters) (hp : geometryValid p.geometry)
    (hs : ColorSpectralizationStatement p) (hd : ColorMarginalDomainStatementV2 p) :
    ColorDomainStatement p := colorDomain_assembly p hs (hd hp)

theorem twoColor_assembly_v2 (p : Parameters) (hp : parametersValid p)
    (hsp : ColorSpectralizationStatement p) (hd : ColorMarginalDomainStatementV2 p)
    (he : ColorEnergyStatement p) (hs : ColorEntropyStatement p) : TwoColorStatement p :=
  twoColor_assembly p hp.2.2.2.1.le (colorDomain_assembly_v2 p hp.1 hsp hd) he hs

theorem tiltSpectral_assembly_v2 (p : Parameters) (d : ThermalData p.geometry)
    (hp : parametersValid p) (hd : GibbsCertificationStatementV2 p d)
    (hhalf : HalfKernelSquareRootStatementV2 p d)
    (hc : TiltConstructionStatementV2 p d) (hs : SquareRootSpectrumStatementV2 p d) :
    TiltSpectralStatement p d :=
  tiltSpectral_assembly p d (hc hp hd hhalf) (hs hp hd hhalf)

theorem diagonalTilt_assembly_v2 (p : Parameters) (d : ThermalData p.geometry)
    (hp : parametersValid p) (hd : GibbsCertificationStatementV2 p d)
    (hhalf : HalfKernelSquareRootStatementV2 p d) (hw : WeightedMinmaxHeatStatementV2 p)
    (hc : TiltConstructionStatementV2 p d) (hs : SquareRootSpectrumStatementV2 p d)
    (he : TiltEnergyStatementV2 p d) (hr : TiltRelativeEntropyStatementV2 p d) :
    DiagonalTiltStatement p d :=
  diagonalTilt_assembly p d (tiltSpectral_assembly_v2 p d hp hd hhalf hc hs)
    (he hp hd hw hhalf) (hr hp hd hhalf)

end SFLean.Full.Fix2.THM1
